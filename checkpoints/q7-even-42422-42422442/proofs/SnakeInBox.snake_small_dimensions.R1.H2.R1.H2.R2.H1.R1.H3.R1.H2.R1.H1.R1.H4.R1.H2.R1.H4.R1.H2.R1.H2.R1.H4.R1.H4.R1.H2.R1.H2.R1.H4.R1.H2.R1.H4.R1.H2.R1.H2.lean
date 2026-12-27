import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918823944785068062) (lf 57349) (lf 57349)) (node (lf 385065) (lf 7896071241543333707806) (lf 385065) (lf 385065)) (node (lf 64327135043605) (lf 9298167931624653324364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 1044942872669356040) (lf 16443662515) (lf 16443662515))) (node (node (lf 5167489029) (lf 1135002774548742190) (lf 5167489029) (lf 5167489029)) (node (lf 1564827) (lf 9298023796645367906344) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1130531059214909452) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 7674728330355460833316) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12819095695) (lf 1144037461594194016) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 9371864818334892130348) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1130531060825522212) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 31338833174537) (lf 7527172387765978988572) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 9371864822732938641460) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 1130533262801600592) (lf 68726792478765) (lf 68726792478765)) (lf 3309929))) (node (node (node (lf 1335443) (lf 783718705078321192) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 9298113863140357341214) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 139654889193596) (lf 14430134471) (lf 14430134471)) (node (lf 139104664461493) (lf 1099005860212703240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918828892453707908) (lf 12214362166) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8389107765) (lf 9298113868637915480104) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 1130511268139532302) (lf 1827031) (lf 1827031)) (node (lf 17249067261) (lf 1099005860212703288) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351843) (lf 7822131141761518780444) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 7084369475098456277038) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1130531060959739942) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 127554691580068) (lf 9371954881531346681884) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886822541) (lf 7822338321638029361206) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 1130534364192292972) (lf 15906480301) (lf 15906480301)) (lf 3309941))) (node (node (node (lf 107763146522757) (lf 1144006672784883747) (lf 107763146522757) (lf 107763146522757)) (node (lf 65424767508503) (lf 7527046293573482151976) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 107762541953032) (lf 778323) (lf 778323)) (node (lf 140204310421687) (lf 9076861010750892507148) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 663567) (lf 1135014321366990912) (lf 663567) (lf 663567)) (node (lf 4362592303) (lf 7895990184446622285868) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 137999715434516) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 8560226107782356140102) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 6715389547731715719196) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 9371846805035894243374) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 138005084799032) (lf 16577798375) (lf 16577798375)) (lf 3293511)) (node (node (lf 7315234853) (lf 9371702681051725103134) (lf 7315234853) (lf 7315234853)) (node (lf 16040845511) (lf 9298059838636526469184) (lf 16040845511) (lf 16040845511)) (node (lf 16040911023) (lf 936825693675814920) (lf 16040911023) (lf 16040911023)) (lf 3539325))) (node (node (node (lf 4899020807) (lf 11543273516) (lf 4899020807) (lf 4899020807)) (node (lf 11511056563710617616424) (lf 9371729708147047514152) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056395) (lf 17181138952) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 1153035863346249742) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044238822162438) (lf 1135019264605519939) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819226783) (lf 9371765739143089799212) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 114359611818006) (lf 1892581) (lf 1892581)) (lf 3227927)) (node (node (lf 127004935774343) (lf 9371729701549977747484) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 139649654702126) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353596925313064) (lf 140754334285892) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3318163)) (node (node (lf 7449468967) (lf 9297942726354516951070) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 9371954901322555981888) (lf 15101206733) (lf 15101206733)) (node (lf 17248936145) (lf 1098968476816801800) (lf 17248936145) (lf 17248936145)) (lf 918841536836894748)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937332641822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 532521) (lf 7527172388865490616350) (lf 532521) (lf 532521)) (node (lf 14295916741) (lf 9372081008709192351820) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056519836713138) (lf 936857579513495560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049483) (lf 864790095440904244) (lf 95118293049483) (lf 95118293049483)) (node (lf 2056371) (lf 8265042157312772997160) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 1130534357749841932) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227999) (lf 8781587017975575740452) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12953313437) (lf 17046683715) (lf 12953313437) (lf 12953313437)) (node (lf 46734412161093) (lf 9371900847131911159852) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1130537657895387172) (lf 7315693637) (lf 7315693637)) (lf 3260711)) (node (node (lf 2751766537) (lf 7822338307344378200092) (lf 2751766537) (lf 2751766537)) (node (lf 100344237589254090412032012) (lf 9298167918430513791028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 1107999867945271376) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3244397))) (node (node (node (lf 2483101701) (lf 900827139132686376) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864341) (lf 9371909846634584522782) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 85221680726024) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 7674485122781442850828) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3154370575) (lf 918839888039215168) (lf 3154370575) (lf 3154370575)) (node (lf 12953559221) (lf 9371909852132142661672) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 1130517865209397262) (lf 1826975) (lf 1826975)) (node (lf 17249067201) (lf 1099009158747635768) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 9297870667660967264284) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 9297978763947629002798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 1400875) (lf 6346436652957855711262) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 116560447045686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1130537662861443182) (lf 139104127393965) (lf 139104127393965)) (lf 3277175))) (node (node (node (lf 2617319431) (lf 810742495423397932) (lf 2617319431) (lf 2617319431)) (node (lf 135801968418983) (lf 94569274638376) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 114359611817992) (lf 1827037) (lf 1827037)) (node (lf 140204310192311) (lf 7674584203072756809742) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1225023080049508360) (lf 963880284506996808) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 4228309023) (lf 9371729710346070769708) (lf 4228309023) (lf 4228309023)) (node (lf 17248821457) (lf 138001863180308) (lf 17248821457) (lf 17248821457)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 94568469331996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 9371864819434403758126) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047)) (lf 3244363)) (node (node (lf 130303739125925) (lf 7084324430306089467934) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065159878) (lf 8265060184905422045248) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718443) (lf 140746883694600) (lf 17114718443) (lf 17114718443)) (lf 3441023))) (node (node (node (lf 5033271307) (lf 1144021519279570988) (lf 5033271307) (lf 5033271307)) (node (lf 499739) (lf 8264952085320225423400) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 137998104690700) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366109) (lf 134148203675668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1302683) (lf 963886881576763476) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 138005219033110) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 127005875298439) (lf 7822239228152575868956) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035269) (lf 8264961099116549947444) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 1130531063107223622) (lf 15638241449) (lf 15638241449)) (lf 3490145)) (node (node (lf 131403384971407) (lf 7527082316872943042590) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 112163608428616) (lf 14027432137) (lf 14027432137)) (node (lf 17248886993) (lf 891803990382395400) (lf 17248886993) (lf 17248886993)) (lf 1008913529384468508)))) (node (node (node (node (lf 1335429) (lf 1134996726899245086) (lf 1335429) (lf 1335429)) (node (lf 92487031301390908245950482) (lf 7822338308443889827870) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443416773) (lf 139652204838996) (lf 16443416773) (lf 16443416773)) (node (lf 68727329300565) (lf 1098987168514752520) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 112710479093893) (lf 12080144436) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227824150015983770) (lf 7822338313941447966760) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 1130538755796418572) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544365527102) (lf 1153049058962374692) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1581213) (lf 1144052856904466556) (lf 1581213) (lf 1581213)) (node (lf 97926681115943860034904130) (lf 9298167914032467279916) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 137999849816102) (lf 6778560549) (lf 6778560549)) (lf 3326251)) (node (node (lf 57727112224777) (lf 9298077833243826683932) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 7379562420672666271798) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 1062977065811017832) (lf 139104127639757) (lf 139104127639757)) (lf 3211631))) (node (node (node (lf 4630618117) (lf 1008898681950502947) (lf 4630618117) (lf 4630618117)) (node (lf 1098981675319574692) (lf 138549069316126) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843415) (lf 10402054152) (lf 1843415) (lf 1843415)) (node (lf 2023543) (lf 7674593209172499939340) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911367) (lf 963875879145463872) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685058205) (lf 138549740404776) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 1130533258372415502) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564759124213952) (lf 1153030369411907652) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88255274378863047984037892) (lf 6641584557038233780252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7822284274044454305838) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 138001863180344) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 11611234443) (lf 7084306415907579953182) (lf 11611234443) (lf 11611234443)) (node (lf 14027415695) (lf 123157516910646) (lf 14027415695) (lf 14027415695)) (node (lf 1648386740300103782) (lf 140754334679156) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 918828892922937388) (lf 4764852231) (lf 4764852231)) (node (lf 135252682399922) (lf 6715398561528040243240) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810587) (lf 129752774836232) (lf 1810587) (lf 1810587)) (node (lf 1144050111280234678) (lf 882783596854050830) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 46731190509587) (lf 954875276826345507) (lf 46731190509587) (lf 46731190509587)) (node (lf 8523341855) (lf 7822230229749414133804) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 138004279394324) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 9076861048134287851600) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 7084333436405832597532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 8265105211006091182126) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1130531062973005892) (lf 15503777959) (lf 15503777959)) (lf 3457357)) (node (node (lf 846771849111306380) (lf 94568603549726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978771065127054) (lf 116561118134336) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203773452463) (lf 140747017928712) (lf 140203773452463) (lf 140203773452463)) (lf 878294296783290396))) (node (node (node (lf 13624254603) (lf 918841538044854318) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558540946620442) (lf 7379517376979811090472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 747682759690207244) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675216444) (lf 140751447654422) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478164980977407000588) (lf 1144030866671910996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17248559295) (lf 9371810775139363586092) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 137999715598372) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 8486322021408760414342) (lf 9371765730346996776988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 7822284277342989189172) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1130534361642156102) (lf 7315742763) (lf 7315742763)) (lf 3195235)) (node (node (lf 1071961176664260774) (lf 7084369466302363254814) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 138551887888456) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753462198480) (lf 107756703383560) (lf 140753462198480) (lf 140753462198480)) (lf 1135014318951071772)))) (node (node (node (node (lf 1597575) (lf 1144001175226966046) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 9298077834343338311710) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 139652339056726) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576213) (lf 1062963868517138440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918820095354028164) (lf 954870335600754742) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362575901) (lf 9298077839840896450600) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 747682759824424974) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099734106302) (lf 140748628885542) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 303139) (lf 6715326497336932417564) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 9372080991117006307372) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 1130512369261789222) (lf 15638241445) (lf 15638241445)) (lf 3424567)) (node (node (lf 57728185999369) (lf 9298113862040845713436) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 105565330604086) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1130537662458789992) (lf 15906676941) (lf 15906676941)) (lf 3309935))) (node (node (node (lf 78582687194285503361908741) (lf 13087604776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 134153036538020) (lf 6641602578033813061672) (lf 134153036538020) (lf 134153036538020)) (node (lf 1843401) (lf 91269867290632) (lf 1843401) (lf 1843401)) (node (lf 69826975031351) (lf 1153029266142167052) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206178758790) (lf 12886237248) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16980091037) (lf 7084333445201925619756) (lf 16980091037) (lf 16980091037)) (node (lf 193520556802128) (lf 1130538755930636302) (lf 193520556802128) (lf 193520556802128)) (node (lf 3219847) (lf 9076734940747651481668) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 92369446043676) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430052551) (lf 9298023799943902789678) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 127553751547960) (lf 7986798663) (lf 7986798663)) (lf 3293509)) (node (node (lf 8633859947400709554314) (lf 7895963155152276619294) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730767) (lf 9372080996614564446262) (lf 16040730767) (lf 16040730767)) (node (lf 1958123) (lf 747674506507681800) (lf 1958123) (lf 1958123)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 963864884028997667) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558581) (lf 7895990182247599030312) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 134150821412872) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 1098956382189060110) (lf 2056315) (lf 2056315))) (node (node (lf 10182981059645083369476) (lf 1008918473160097859) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114341567) (lf 9371756731943835041836) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 17181925396) (lf 843843) (lf 843843)) (node (lf 3277077) (lf 9076870070726705397868) (lf 3277077) (lf 3277077))) (node (node (lf 96218610196615) (lf 7895990175650529263644) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101532530700077023300) (lf 123156980039726) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1621353597059760168) (lf 1130534361507938372) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3539285)) (node (node (lf 8707709974640019669132) (lf 7084333437505344225310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 117660629778496) (lf 5436448841) (lf 5436448841)) (node (lf 17248936173) (lf 90163711868936) (lf 17248936173) (lf 17248936173)) (lf 878300893853155356))) (node (node (node (lf 7453250302387237781643) (lf 11677319203) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548443) (lf 9371765736944066543656) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 891797947766325260) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719069) (lf 7674593222366639472676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345229) (lf 1144031966183538774) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 7822338316140471222316) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130512369127571492) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 57727112241189) (lf 8265006121918684200988) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 9371810779537410097204) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 140754334302278) (lf 16040943787) (lf 16040943787)) (lf 3178857)) (node (node (lf 8781505959233624260750) (lf 100066161770526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 9298113888429124780108) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 134148203675656) (lf 7986913395) (lf 7986913395)) (lf 878296495940796446))))) (node (node (node (node (node (lf 548871) (lf 918841536971112478) (lf 548871) (lf 548871)) (node (lf 532527) (lf 8265006123018195828766) (lf 532527) (lf 532527)) (node (lf 12544308438262509879364) (lf 9371954907919625748556) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880275) (lf 1098986069003108360) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020136461) (lf 1135002771931029550) (lf 3020136461) (lf 3020136461)) (node (lf 2056383) (lf 9371810772940340330536) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 1062934733606715404) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 7674737337554715590692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14966579343) (lf 1144037463741677664) (lf 14966579343) (lf 14966579343)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1062939682415673380) (lf 7047258181) (lf 7047258181)) (lf 3326245)) (node (node (lf 57728185999399) (lf 109961632350236) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 116560312827956) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429645) (lf 1071971070926241872) (lf 68726792429645) (lf 68726792429645)) (lf 3342697))) (node (node (node (lf 7158066364012550996100) (lf 878297596123529256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579221) (lf 9371900839435329765406) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650899) (lf 16844546056) (lf 16577650899) (lf 16577650899)) (node (lf 139104664330421) (lf 1108013059601661960) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1171471) (lf 13087719478) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 9371900844932887904296) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 891797947900542990) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002337) (lf 140753058463800) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368227) (lf 7895918118056491204636) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 7896026214343152943150) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1062940781927301158) (lf 16443547813) (lf 16443547813)) (lf 3391803)) (node (node (lf 127554691580068) (lf 138548935098396) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132676) (lf 8265060179407863906358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 1099008061853302892) (lf 139104127590605) (lf 139104127590605)) (lf 3162487))) (node (node (node (lf 1105927) (lf 1144006675268616232) (lf 1105927) (lf 1105927)) (node (lf 65424633258007) (lf 7822194198753371848744) (lf 65424633258007) (lf 65424633258007)) (node (lf 778315) (lf 138001863180296) (lf 778315) (lf 778315)) (node (lf 135805995245751) (lf 1107963581577723918) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 106505) (lf 1144019869408149568) (lf 106505) (lf 106505)) (node (lf 4362592287) (lf 8264925065921484406828) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 91269867290644) (lf 17248821469) (lf 17248821469)) (node (lf 3391749) (lf 8707800060372300988486) (lf 3391749) (lf 3391749))) (node (node (lf 125906229502117) (lf 7084324429206577840156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 7822338317239982850094) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 138005219033144) (lf 15638257863) (lf 15638257863)) (lf 3342663)) (node (node (lf 7315234829) (lf 6420241643651337650206) (lf 7315234829) (lf 7315234829)) (node (lf 14966907023) (lf 9371846814931498893376) (lf 14966907023) (lf 14966907023)) (node (lf 2089199) (lf 1044912086343319560) (lf 2089199) (lf 2089199)) (lf 3359103))) (node (node (node (lf 4899282953) (lf 13087637548) (lf 4899282953) (lf 4899282953)) (node (lf 1405154423445291048) (lf 7379508369780556333096) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1663131) (lf 17181925384) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 9076861011850404134926) (lf 2056435) (lf 2056435))) (node (node (lf 237595) (lf 1135019269370642508) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 7379562415175108132908) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 138004279394326) (lf 1990885) (lf 1990885)) (lf 3277079)) (node (node (lf 100617059360903) (lf 98966515908636) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399367) (lf 9372080992216517935150) (lf 14027399367) (lf 14027399367)) (node (lf 15638257865) (lf 936857584546742342) (lf 15638257865) (lf 15638257865)) (lf 3375457)) (node (node (lf 7449468943) (lf 9371729702649489375262) (lf 7449468943) (lf 7449468943)) (node (lf 1712333) (lf 138551351017536) (lf 1712333) (lf 1712333)) (node (lf 17248919785) (lf 140748494503944) (lf 17248919785) (lf 17248919785)) (lf 954870333855924252)))) (node (node (node (node (lf 1106053) (lf 1008913529518686238) (lf 1106053) (lf 1106053)) (node (lf 1369129474180087848) (lf 8265042151815214858270) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16443416787) (lf 117661971955796) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 1044943972181000200) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093899) (lf 963877534721294388) (lf 112710479093899) (lf 112710479093899)) (node (lf 1400987) (lf 109962437656616) (lf 1400987) (lf 1400987)) (node (lf 16980353181) (lf 1098963530625744908) (lf 16980353181) (lf 16980353181)) (node (lf 69826975227967) (lf 9002947946860493013028) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 15100797085) (lf 17047249022) (lf 15100797085) (lf 15100797085)) (node (lf 55531042086981) (lf 117659287601196) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 1130538757407031332) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 7046766629) (lf 7896125283639350624284) (lf 7046766629) (lf 7046766629)) (node (lf 100344827885064449117683724) (lf 138550545711156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484331) (lf 1130538760359821392) (lf 16980484331) (lf 16980484331)) (lf 3309933))) (node (node (node (lf 4630585349) (lf 918841537642201128) (lf 4630585349) (lf 4630585349)) (node (lf 64324987297813) (lf 123155906297886) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 137998238859272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135041812513849524) (lf 1152999579327774732) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 96217938911371) (lf 918839882200670272) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953559213) (lf 123156577386536) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 1044920335231418382) (lf 17114587295) (lf 17114587295)) (node (lf 17249050849) (lf 140753863868472) (lf 17249050849) (lf 17249050849))) (node (node (lf 29140078370853) (lf 9371657643955939688476) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9371765740242601426990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1130537658029604902) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 3154485291) (lf 6420223629252828135454) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 9298113876334496874550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 1130538762373087342) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309943))) (node (node (node (lf 4764803079) (lf 864785697394393132) (lf 4764803079) (lf 4764803079)) (node (lf 135802505322663) (lf 9297933724652820332584) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 138002668584968) (lf 1810643) (lf 1810643)) (node (lf 135805189939383) (lf 747675607227482126) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 7084360466799689891884) (lf 8523341879) (lf 8523341879)) (node (lf 1843409) (lf 114359611818004) (lf 1843409) (lf 1843409)) (node (lf 3383707) (lf 1153049061244076102) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 9297933718055750565916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 116559910174766) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 936856485035114564) (lf 16040911015) (lf 16040911015)) (lf 3293515)) (node (node (lf 130303739125901) (lf 7527046288075924013086) (lf 130303739125901) (lf 130303739125901)) (node (lf 999913480043151502) (lf 112163071557696) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140203773485231) (lf 78069083783176) (lf 140203773485231) (lf 140203773485231)) (lf 3506559))) (node (node (node (lf 5033287691) (lf 819750794189783086) (lf 5033287691) (lf 5033287691)) (node (lf 1007677) (lf 98967321215016) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 85221546573836) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366077) (lf 1108015258624950292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269907) (lf 1008922871206674499) (lf 1269907) (lf 1269907)) (node (lf 4362592313) (lf 8265006130714777223212) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 17181925398) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 6715398561535624495238) (lf 8264961085922410414108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012101) (lf 100067638165556) (lf 15638012101) (lf 15638012101)) (node (lf 15638012073) (lf 1062958374113345606) (lf 15638012073) (lf 15638012073)) (lf 3514795)) (node (node (lf 105015105872015) (lf 98966650126366) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206733) (lf 9371864833728054919240) (lf 15101206733) (lf 15101206733)) (node (lf 1153052362330144976) (lf 936839987327189000) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 1134993975838007326) (lf 1597573) (lf 1597573)) (node (lf 12282405043) (lf 7896125284738862252062) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 9372081013107238862932) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329300533) (lf 1107994367903711240) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 112711552835717) (lf 1135006073083625524) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548349) (lf 7896125290236420390952) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 140747891376140) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 9076861023945032040484) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1843357) (lf 6198817663272125448220) (lf 1843357) (lf 1843357)) (node (lf 97926681079912863791333380) (lf 9371954890327439704108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 882796796832153638) (lf 15906709733) (lf 15906709733)) (lf 3211569)) (node (node (lf 3825541129) (lf 9371864809538799108124) (lf 3825541129) (lf 3825541129)) (node (lf 130305886871749) (lf 7527136373262611120182) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725)) (lf 3244399))) (node (node (node (lf 2483200005) (lf 1008898686447255592) (lf 2483200005) (lf 2483200005)) (node (lf 134153036538034) (lf 139648580960286) (lf 134153036538034) (lf 134153036538034)) (node (lf 1761481) (lf 16844505096) (lf 1761481) (lf 1761481)) (node (lf 69826975260759) (lf 936825693676175372) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10671480967) (lf 1008911880586788928) (lf 10671480967) (lf 10671480967)) (node (lf 16980091061) (lf 139649252048936) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818524) (lf 1071941932995690510) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 7379454319987958022172) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 7896071250339426730030) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986864231) (lf 138001997414456) (lf 7986864231) (lf 7986864231)) (lf 3178821)) (node (node (lf 15772000427) (lf 7379454321087469649950) (lf 15772000427) (lf 15772000427)) (node (lf 16040730823) (lf 9371954895824997842998) (lf 16040730823) (lf 16040730823)) (node (lf 1648378493627318318) (lf 140754334695542) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 918841537910636588) (lf 2617434119) (lf 2617434119)) (node (lf 135252212596902) (lf 7084333443002902364200) (lf 135252212596902) (lf 135252212596902)) (node (lf 1827027) (lf 138004547862536) (lf 1827027) (lf 1827027)) (node (lf 1112522164304265398) (lf 936826793187803150) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46732801122323) (lf 954875276826345539) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 129752774836244) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 1153055658985029712) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 7379481341585722294300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 117659421818926) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 1062957274601717828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277139)) (node (node (lf 1062952877763674276) (lf 9297933719155262193694) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1071978770662473870) (lf 9298113881832055013440) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 127550328307720) (lf 16040911023) (lf 16040911023)) (lf 774708756574732316))) (node (node (node (lf 11476787339) (lf 954858784151683107) (lf 11476787339) (lf 11476787339)) (node (lf 1564861) (lf 7896026211044618059816) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 85221546852364) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 140753058463766) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164998020038606868) (lf 14362001475) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559293) (lf 7527172396562072010796) (lf 17248559293) (lf 17248559293)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 8486322024707295297670) (lf 7379562406379015110684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328511995280900106) (lf 8265006135112823734324) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449960523) (lf 1130537660177088582) (lf 7449960523) (lf 7449960523)) (lf 3228003)) (node (node (lf 1071952929991475342) (lf 7379517371482252951582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 139651399532616) (lf 14430150867) (lf 14430150867)) (node (lf 140753462165712) (lf 108856349229064) (lf 140753462165712) (lf 140753462165712)) (lf 1144021518205829148)))) (node (node (node (node (lf 1204363) (lf 1144021518340046878) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 9371864810638310735902) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 138553498501216) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1098992666072973320) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918828891447050372) (lf 1008913531129298998) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389140541) (lf 9371864816135868874792) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 1130494775464869902) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099733975230) (lf 891820483057057848) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 7084261378811794538524) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 7527082325669036064814) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 936839992360697894) (lf 16443613413) (lf 16443613413)) (lf 3178809)) (node (node (lf 128104447402149) (lf 9371900838335818137628) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 9371810780636921724982) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 1130538761970434152) (lf 15906676909) (lf 15906676909)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 1134999473395925027) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 6715389554328785485864) (lf 1499191) (lf 1499191)) (node (lf 123159665344712) (lf 137999849668616) (lf 123159665344712) (lf 123159665344712)) (node (lf 13798732086116386390070) (lf 8707800028486463782924) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 122893) (lf 12885450816) (lf 122893) (lf 122893)) (node (lf 9298023808193998979228) (lf 7379481350381815316524) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843423) (lf 140754333843470) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 1153035866970128452) (lf 3260675) (lf 3260675))) (node (node (lf 99517145063557) (lf 9297915703657241051164) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503794375) (lf 9371810776238875213870) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 138004279394360) (lf 7986798631) (lf 7986798631)) (lf 3342661)) (node (node (lf 1417261) (lf 8264898036627138740254) (lf 1417261) (lf 1417261)) (node (lf 16040681671) (lf 7527172407557188288576) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 76969572139016) (lf 16040943791) (lf 16040943791)) (lf 3441021))) (node (node (node (lf 13355835527) (lf 963864884029186092) (lf 13355835527) (lf 13355835527)) (node (lf 31339772813353) (lf 8264925063722461151272) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 138005084798984) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 1107963581578018830) (lf 1024123) (lf 1024123))) (node (node (lf 47830836371475) (lf 13691543628) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819292335) (lf 7084369473998944649260) (lf 12819292335) (lf 12819292335)) (node (lf 876611) (lf 16844783638) (lf 876611) (lf 876611)) (node (lf 3326229) (lf 9076897092324469669996) (lf 3326229) (lf 3326229))) (node (node (lf 127005338443943) (lf 8264925057125391384604) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101424440460528091144) (lf 9298167915131978907694) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13282128667113555558440) (lf 1130537660042870852) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359063)) (node (node (lf 1062952877763625100) (lf 7895990176750040891422) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223437) (lf 9371909865326282195008) (lf 6510223437) (lf 6510223437)) (node (lf 16040960209) (lf 891802890870751240) (lf 16040960209) (lf 16040960209)) (lf 878301993364799516))) (node (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (node (lf 2056381) (lf 7379562412976084877352) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 936833944040112140) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 8560036937906308562980) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282651873420) (lf 15033172035) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 7896125292435443646508) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 936838892849070116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173)) (node (node (lf 3825541159) (lf 105563585773596) (lf 3825541159) (lf 3825541159)) (node (lf 1925323) (lf 109963242962996) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 1044949473161969744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625)) (node (node (lf 3154485289) (lf 9297978755151535980574) (lf 3154485289) (lf 3154485289)) (node (lf 14430134419) (lf 9371900864724097204300) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 17180327944) (lf 7986896979) (lf 7986896979)) (lf 878297595452440606))))) (node (node (node (node (node (lf 286739) (lf 954849988058832926) (lf 286739) (lf 286739)) (node (lf 368681) (lf 105563719991326) (lf 368681) (lf 368681)) (node (lf 12544200348022960848916) (lf 138552156323916) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880243) (lf 1107993268392067080) (lf 16577880243) (lf 16577880243))) (node (node (lf 5167620109) (lf 1135014320159031342) (lf 5167620109) (lf 5167620109)) (node (lf 1466539) (lf 7527172394363048755240) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 1130533258238197772) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 8560226089090658467876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552459918) (lf 16912449603) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1130533259848810532) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 57727112241161) (lf 9298059818845317169180) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 117659824472116) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1130534362313244752) (lf 68726792233005) (lf 68726792233005)) (lf 3178861))) (node (node (node (lf 1089541) (lf 864783498371137576) (lf 1089541) (lf 1089541)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 85221546491912) (lf 14967038151) (lf 14967038151)) (node (lf 134705544077493) (lf 140753058463752) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080497675) (lf 900827140743299136) (lf 2080497675) (lf 2080497675)) (node (lf 8389107757) (lf 8265105207707556298792) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1130512367651176462) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002305) (lf 1099008059235991608) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1400995) (lf 8264852999531353325596) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 8264961095818015064110) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 1130533259983028262) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 15570641062) (lf 139648446742556) (lf 15570641062) (lf 15570641062)) (node (lf 8117504253868195217548) (lf 112162400469046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573)) (lf 3211639))) (node (node (node (lf 1006706695) (lf 783720904101576748) (lf 1006706695) (lf 1006706695)) (node (lf 65424633159703) (lf 7895981175048344272936) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 108862053597192) (lf 680011) (lf 680011)) (node (lf 140204310323415) (lf 78069083848718) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 663565) (lf 1144021520621748288) (lf 663565) (lf 663565)) (node (lf 8523358271) (lf 95669054717996) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 16844783636) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 9002947965552190685254) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113757855906) (lf 7527046286976412385308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 7896125293534955274286) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 17181925432) (lf 15638257831) (lf 15638257831)) (lf 3457353)) (node (node (lf 59926403915789) (lf 6641602572536254922782) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040648847) (lf 7822338327135587500096) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 1098955282677071880) (lf 17114718383) (lf 17114718383)) (lf 3383707))) (node (node (node (lf 9740205152082650513412) (lf 1135001672419401772) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1405158271937331240) (lf 7527082322370501181480) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9224371956932425629850) (lf 698136016963354636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 9076870019049658892302) (lf 2056427) (lf 2056427))) (node (node (lf 253979) (lf 1144026466477916236) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 7527136367765052981292) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 129752774836246) (lf 1876163) (lf 1876163)) (lf 3293463)) (node (node (lf 127005875364007) (lf 9297969746852769595420) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 7379517383576880857140) (lf 15638012103) (lf 15638012103)) (node (lf 15638257833) (lf 1130517868967493702) (lf 15638257833) (lf 15638257833)) (lf 3408225)) (node (node (lf 61026049777679) (lf 6715425577628246376478) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712329) (lf 139650862661696) (lf 1712329) (lf 1712329)) (node (lf 15906709713) (lf 91263223513096) (lf 15906709713) (lf 15906709713)) (lf 963877533110681628)))) (node (node (node (node (lf 1138821) (lf 10603749406) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 123159530176596) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415253) (lf 1062958370958917640) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835723) (lf 12080021539) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056363) (lf 9298059825442386935848) (lf 2056363) (lf 2056363)) (node (lf 9298167940976408625308) (lf 1130537656284774412) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14093884496544902529118) (lf 9076734923155465437220) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1581215) (lf 1144052854756982908) (lf 1581215) (lf 1581215)) (node (lf 46734412128261) (lf 9371909854331165917228) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 140748495478820) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 31338833158153) (lf 8265060165114212745244) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 139650057355316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 140751448268880) (lf 15906726093) (lf 15906726093)) (lf 3342701))) (node (node (node (lf 1409392645) (lf 954870334661230632) (lf 1409392645) (lf 1409392645)) (node (lf 134702322573477) (lf 9298167906335885885470) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150857) (lf 10402037768) (lf 14430150857) (lf 14430150857)) (node (lf 1103514964915290292) (lf 7674584201973245181964) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671480971) (lf 918841539252813888) (lf 10671480971) (lf 10671480971)) (node (lf 16980123837) (lf 9298167911833444024360) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1130531059349127182) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 7674737355146901635140) (lf 17249050817) (lf 17249050817))) (node (node (lf 55528894275589) (lf 6346436651858344083484) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670170696942895236) (lf 7379562416274619760686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1130538757541249062) (lf 7986815079) (lf 7986815079)) (lf 3506497)) (node (node (lf 90068884478223274941366282) (lf 6641584558137745408030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 9371900852629469298742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 140754334629998) (lf 1957999) (lf 1957999)) (lf 3342711))) (node (node (node (lf 1543626759) (lf 878307491996762156) (lf 1543626759) (lf 1543626759)) (node (lf 104465887019174) (lf 9371720700947792756776) (lf 104465887019174) (lf 104465887019174)) (node (lf 1810635) (lf 127553751547912) (lf 1810635) (lf 1810635)) (node (lf 1144050111280365782) (lf 9076545759876487626766) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5570224147) (lf 13423370312) (lf 5570224147) (lf 5570224147)) (node (lf 4228243487) (lf 7379508371979579588652) (lf 4228243487) (lf 4228243487)) (node (lf 2105569) (lf 138002668584980) (lf 2105569) (lf 2105569)) (node (lf 3178761) (lf 9076861042636729712710) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 9371720694350722990108) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9298113871936450363438) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 1130517868833275972) (lf 16577781959) (lf 16577781959)) (lf 3391821)) (node (node (lf 103915460010125) (lf 7822194193255813709854) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074081079438) (lf 9298077853035035983936) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040943791) (lf 936826793187459080) (lf 16040943791) (lf 16040943791)) (lf 3539327))) (node (node (node (lf 9597722763) (lf 878307492130979886) (lf 9597722763) (lf 9597722763)) (node (lf 516123) (lf 9297969753449839362088) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 738675560435449868) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 936838887815544854) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 14227767363) (lf 1269899) (lf 1269899)) (node (lf 4362575929) (lf 105564659515436) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 747687708499165220) (lf 1892547) (lf 1892547)) (lf 3473693)) (node (node (lf 8486322024707362447522) (lf 100066027552796) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638077641) (lf 9371765743541136310324) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 1130533262130511942) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539297)) (node (node (lf 131403384938639) (lf 9297969747952281223198) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 9371900862525073948744) (lf 1728595) (lf 1728595)) (node (lf 140753462198504) (lf 1044926379994693640) (lf 140753462198504) (lf 140753462198504)) (lf 10469531676)))) (node (node (node (node (lf 1138823) (lf 1135014319085289502) (lf 1138823) (lf 1138823)) (node (lf 12148170899) (lf 8265060166213724373022) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 123159664394326) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329169461) (lf 140750776483848) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552966797) (lf 878307492667850806) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362575925) (lf 8265060171711282511912) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 85221680791566) (lf 6510338079) (lf 6510338079)) (node (lf 141304358953199) (lf 936839987327336486) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1843393) (lf 6346391615862070296604) (lf 1843393) (lf 1843393)) (node (lf 97926681115941660810297348) (lf 138550008840236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1130511269750145062) (lf 16443580645) (lf 16443580645)) (lf 3244337)) (node (node (lf 7046897705) (lf 8265096193911231774748) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 7822284278442500816950) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1071984265065775208) (lf 130307900154029) (lf 130307900154029)) (lf 3260783))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 4630683653) (lf 4630683653)) (node (lf 134152566751396) (lf 9372080983420424912926) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843413) (lf 90170355646472) (lf 1843413) (lf 1843413)) (node (lf 65428660084791) (lf 1098955282677432332) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11745222791) (lf 1008913531800387648) (lf 11745222791) (lf 11745222791)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 1130534357884059662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 8707800059272789360708) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 7822176177757792567324) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 8265006131814288850990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 114359611818040) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 11745452171) (lf 7527028273677414498334) (lf 11745452171) (lf 11745452171)) (node (lf 14027382927) (lf 138550679928886) (lf 14027382927) (lf 14027382927)) (node (lf 13503584176538450182190) (lf 639588113840177160) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3375485))) (node (node (node (lf 4764917767) (lf 954857684640227372) (lf 4764917767) (lf 4764917767)) (node (lf 135252682399910) (lf 7379481348182792060968) (lf 135252682399910) (lf 135252682399910)) (node (lf 1827019) (lf 130852286480392) (lf 1827019) (lf 1827019)) (node (lf 1144050110474928310) (lf 1062927584633225230) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 46732801187861) (lf 954875284275494988) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575599) (lf 98967589650476) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 138004547862548) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 9076861061328427384936) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120685952352403462) (lf 7527055294175667142684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 9298122879135705120814) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1130533261996294212) (lf 1908841) (lf 1908841)) (lf 3391829)) (node (node (lf 1062944631225090188) (lf 9371720695450234617886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 9371900858127027437632) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 108856348950536) (lf 17114718383) (lf 17114718383)) (lf 878296495806578716))) (node (node (node (lf 13624270987) (lf 954870335063883822) (lf 13624270987) (lf 13624270987)) (node (lf 1548467) (lf 8264961092519480180776) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 882790748511567884) (lf 6241820701) (lf 6241820701)) (node (lf 114852565098911132447113276) (lf 1108015258624950294) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606860) (lf 14362894422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441922748) (lf 109962706092076) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 1130511269615927332) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 1384489) (lf 7822284264148849655836) (lf 1384489) (lf 1384489)) (node (lf 1679563) (lf 105565196386356) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 1130538759688732742) (lf 16040960235) (lf 16040960235)) (lf 3309923)) (node (node (lf 1071961176664260750) (lf 7527091324072197799966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 9372081006510169096264) (lf 16309199059) (lf 16309199059)) (node (lf 140753327947984) (lf 114354578456584) (lf 140753327947984) (lf 140753327947984)) (lf 756694358199435294)))) (node (node (node (node (lf 1335435) (lf 774711505823563816) (lf 1335435) (lf 1335435)) (node (lf 16308920467) (lf 8265096195010743402526) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672326) (lf 139653010145376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 134706483601589) (lf 1107999865461932040) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 918828892453707914) (lf 12214255651) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094074925) (lf 8265096200508301541416) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 137998239203342) (lf 1843423) (lf 1843423)) (node (lf 9445881521099197104318) (lf 1098992666072973368) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 352291) (lf 7379409283991684235292) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 98967723868206) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1130517866820010022) (lf 15906676933) (lf 15906676933)) (lf 3211577)) (node (node (lf 11342758052) (lf 117658213859356) (lf 11342758052) (lf 11342758052)) (node (lf 130306960629957) (lf 7896107283534492270646) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484301) (lf 140754334580840) (lf 16980484301) (lf 16980484301)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1134999476013858856) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 7084324435803647606824) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 10402332680) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 9076734909961325903884) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 122889) (lf 13087801408) (lf 122889) (lf 122889)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 16844505108) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 1153049061109858372) (lf 3293443) (lf 3293443))) (node (node (lf 125906229469349) (lf 9371702679952213475356) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909063) (lf 7527172397661583638574) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 129752774836280) (lf 6912794663) (lf 6912794663)) (lf 3162439)) (node (node (lf 7315234859) (lf 92369580261406) (lf 7315234859) (lf 7315234859)) (node (lf 13624729743) (lf 7822320312737077985344) (lf 13624729743) (lf 13624729743)) (node (lf 17114718439) (lf 882782497342062600) (lf 17114718439) (lf 17114718439)) (lf 3473789))) (node (node (node (lf 13356032135) (lf 963877534184423468) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558569) (lf 95668786282536) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056403) (lf 135250333057032) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 8560226076996030562318) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 13690830915) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 138001863180310) (lf 942147) (lf 942147)) (lf 3162391)) (node (node (lf 100616656707719) (lf 95667980976156) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614661) (lf 9371954891426951331886) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 1130538759554515012) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359067)) (node (node (lf 1433647) (lf 8264925058224903012382) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 123158187999296) (lf 6510223433) (lf 6510223433)) (node (lf 17248936169) (lf 936838887815544840) (lf 17248936169) (lf 17248936169)) (lf 864780749122306076))) (node (node (node (lf 1946263563) (lf 11677491246) (lf 1946263563) (lf 1946263563)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1130517865075179532) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131228) (lf 936838887815708708) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 680003) (lf 112161729380396) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1130517866685792292) (lf 1876069) (lf 1876069)) (lf 3227941)) (node (node (lf 2751782921) (lf 9298023790048298139676) (lf 2751782921) (lf 2751782921)) (node (lf 1663115) (lf 9371846808334429126708) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1130531063778312272) (lf 1941613) (lf 1941613)) (lf 3228009)) (node (node (lf 4362461229) (lf 7527136360068471586846) (lf 4362461229) (lf 4362461229)) (node (lf 8929188018558074372242) (lf 117661435084876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 891820483057057800) (lf 16577896691) (lf 16577896691)) (lf 864780749256523806))))) (node (node (node (node (node (lf 548883) (lf 963857187447791646) (lf 548883) (lf 548883)) (node (lf 532525) (lf 9371810767442782191646) (lf 532525) (lf 532525)) (node (lf 12544308438262509879316) (lf 139651667968076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16309182643) (lf 140750642249736) (lf 16309182643) (lf 16309182643))) (node (node (lf 5167751181) (lf 1144021519413788718) (lf 5167751181) (lf 5167751181)) (node (lf 1466523) (lf 7822320299542938452008) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 1071941932861472780) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 8707800041680603316260) (lf 2089087) (lf 2089087))) (node (node (lf 1302685) (lf 16913031292) (lf 1302685) (lf 1302685)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1071946881670430756) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 3825541157) (lf 9371846795140289593372) (lf 3825541157) (lf 3825541157)) (node (lf 59928551661581) (lf 123157382692916) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590604) (lf 1130537660848177232) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195245))) (node (node (node (lf 1409359877) (lf 878307491728326696) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864357) (lf 9298122870339612098590) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577650887) (lf 137998104625160) (lf 16577650887) (lf 16577650887)) (node (lf 1135041812513980628) (lf 1108015258624950280) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080497671) (lf 918839882200645667) (lf 2080497671) (lf 2080497671)) (node (lf 8389107741) (lf 117659019165736) (lf 8389107741) (lf 8389107741)) (node (lf 2089183) (lf 936833944174329870) (lf 2089183) (lf 2089183)) (node (lf 17249067233) (lf 1108015258624950328) (lf 17249067233) (lf 17249067233))) (node (node (lf 1466531) (lf 86871887822876) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 100067235512366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 1071947981182058534) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935)) (node (node (lf 15570641060) (lf 9372080982320913285148) (lf 15570641060) (lf 15570641060)) (node (lf 8707800064226900869260) (lf 9298077847537477845046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 140754334613612) (lf 130307497500845) (lf 130307497500845)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 878297596391964716) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407855638) (lf 8264916056523206393896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 138001997414408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323383) (lf 1107963581577740302) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 663561) (lf 918844288233209928) (lf 663561) (lf 663561)) (node (lf 4228309039) (lf 9297942734051098345516) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 107762541953044) (lf 17248821469) (lf 17248821469)) (node (lf 3514795) (lf 9076734941847163109446) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 7822194192156302082076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 112161863598126) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 891820488761327684) (lf 16577847527) (lf 16577847527)) (lf 3195211)) (node (node (lf 95119232770189) (lf 6715389548831227346974) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845455) (lf 7896125303430559924288) (lf 16040845455) (lf 16040845455)) (node (lf 1958063) (lf 1107962482066030600) (lf 1958063) (lf 1958063)) (lf 3408255))) (node (node (node (lf 2885787659) (lf 1135014320024813612) (lf 2885787659) (lf 2885787659)) (node (lf 516157) (lf 7822230227550390878248) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 85221546557452) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 936838887815544852) (lf 2072701) (lf 2072701))) (node (node (lf 1286299) (lf 1144026468625399884) (lf 1286299) (lf 1286299)) (node (lf 9371810785588483047582) (lf 7822284272944942678060) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876131) (lf 138004682096662) (lf 1876131) (lf 1876131)) (lf 3326231)) (node (node (lf 127005338427527) (lf 7084369465202851627036) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027399365) (lf 7527091336166825705524) (lf 14027399365) (lf 14027399365)) (node (lf 15638241481) (lf 1044943975603830854) (lf 15638241481) (lf 15638241481)) (lf 3473761)) (node (node (lf 96218744414351) (lf 7084360459103108497438) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843409) (lf 7896125307828606435400) (lf 1843409) (lf 1843409)) (node (lf 17248919761) (lf 882796790993436680) (lf 17248919761) (lf 17248919761)) (lf 1008895937198424092)))) (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (node (lf 3691421747) (lf 9371846796239801221150) (lf 3691421747) (lf 3691421747)) (node (lf 16443482325) (lf 138552693194836) (lf 16443482325) (lf 16443482325)) (node (lf 68727329415221) (lf 1071965570347876360) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 95118293049477) (lf 12080930868) (lf 95118293049477) (lf 95118293049477)) (node (lf 2056347) (lf 9371846801737359360040) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 1107970729880502284) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 1153035864822644772) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1843359) (lf 1144052852273938499) (lf 1843359) (lf 1843359)) (node (lf 55530505150469) (lf 123156845821996) (lf 55530505150469) (lf 55530505150469)) (node (lf 7852564517) (lf 140754334023716) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 57728185999397) (lf 112160655638556) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114897932) (lf 9372080995515052818484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726061) (lf 140754334384208) (lf 15906726061) (lf 15906726061)) (lf 3162479))) (node (node (node (lf 2483134469) (lf 963877533915988008) (lf 2483134469) (lf 2483134469)) (node (lf 103366241173668) (lf 9371954882630858309662) (lf 103366241173668) (lf 103366241173668)) (node (lf 1761493) (lf 16844488712) (lf 1761493) (lf 1761493)) (node (lf 1135041811574325428) (lf 1153011673955860492) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11745222795) (lf 954868679756505152) (lf 11745222795) (lf 11745222795)) (node (lf 12685058221) (lf 9371954888128416448552) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 1062934733740933134) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17248821441) (lf 8560181070686570725444) (lf 17248821441) (lf 17248821441))) (node (node (lf 88253503491431971867082756) (lf 6420223628153316507676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 7527136368864564609070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 140754334040102) (lf 7047274567) (lf 7047274567)) (lf 3522881)) (node (node (lf 11745468587) (lf 6715371534432717832222) (lf 11745468587) (lf 11745468587)) (node (lf 14027415751) (lf 117659958689846) (lf 14027415751) (lf 14027415751)) (node (lf 69826438291503) (lf 1130538762775740532) (lf 69826438291503) (lf 69826438291503)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 900827139401121836) (lf 2617368583) (lf 2617368583)) (node (lf 1107989974220161190) (lf 6641611585233067819048) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 138004279394312) (lf 2056413) (lf 2056413)) (node (lf 1144050111280365750) (lf 1153012773601722382) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 115460667555987) (lf 1144024269602144328) (lf 115460667555987) (lf 115460667555987)) (node (lf 8523341871) (lf 7527082324569524437036) (lf 8523341871) (lf 8523341871)) (node (lf 17248821457) (lf 127553751547924) (lf 17248821457) (lf 17248821457)) (node (lf 3211529) (lf 1153049061915164752) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952419553314) (lf 6641611578635998052380) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259986953) (lf 9371900848231422787630) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1044942876092203076) (lf 16577781927) (lf 16577781927)) (lf 3440973)) (node (node (lf 130303739076749) (lf 7895981169550786134046) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159822) (lf 9371864829330008408128) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 1107963581577674760) (lf 17114718439) (lf 17114718439)) (lf 878288799225069596))) (node (node (node (lf 11476770955) (lf 900827139535339566) (lf 11476770955) (lf 11476770955)) (node (lf 1007679) (lf 9371756729744811786280) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 1130493675819008012) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347516) (lf 134148203675670) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286173) (lf 1135023662652096579) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 9298023798844391161900) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 1130494776941264932) (lf 1892515) (lf 1892515)) (lf 3490077)) (node (node (lf 8486285992611741450374) (lf 9297978754052024352796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044949476249747652) (lf 7379562419573154644020) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 1071965573368102982) (lf 7449976939) (lf 7449976939)) (lf 3162467)) (node (node (lf 855780147877691534) (lf 9371756724247253647390) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 123158724870216) (lf 5839167571) (lf 5839167571)) (node (lf 130857723298000) (lf 140748628738056) (lf 130857723298000) (lf 130857723298000)) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 1144003926154002462) (lf 1335431) (lf 1335431)) (node (lf 16308936883) (lf 112160789856286) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 138552827412566) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 1044949469739221000) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 774704907278172292) (lf 900827140072210486) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362575917) (lf 112161460944936) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 738675560569667598) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 1044926379994841126) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123158188507292) (lf 6641539521041959993372) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115943859833552900) (lf 139649520484396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 891803996086911014) (lf 15638241477) (lf 15638241477)) (lf 3195187)) (node (node (lf 7046766601) (lf 116558702215196) (lf 7046766601) (lf 7046766601)) (node (lf 130306155323589) (lf 8265006136212335362102) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 1130534363923857512) (lf 16980484325) (lf 16980484325)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675319574692) (lf 6420241649148895789096) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1745097) (lf 137999715434504) (lf 1745097) (lf 1745097)) (node (lf 69826975162455) (lf 7674728317161321299980) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11745353871) (lf 12885426211) (lf 11745353871) (lf 11745353871)) (node (lf 16980091053) (lf 6641611587432091074604) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818512) (lf 1130537656418992142) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195139) (lf 9002947964452679057476) (lf 3195139) (lf 3195139))) (node (node (lf 95119098552453) (lf 8264898035527627112476) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 105564793733166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 138002668585016) (lf 7449927719) (lf 7449927719)) (lf 3227973)) (node (node (lf 15772016811) (lf 7822176178857304195102) (lf 15772016811) (lf 15772016811)) (node (lf 14966988943) (lf 139650191573046) (lf 14966988943) (lf 14966988943)) (node (lf 17114718443) (lf 76967290437640) (lf 17114718443) (lf 17114718443)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 954870334929666092) (lf 4765048839) (lf 4765048839)) (node (lf 1107989974220161190) (lf 7527055300772736909352) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 138004682096648) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 1071934784022183950) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10182981046450943836164) (lf 963882476215304259) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953575583) (lf 9297969755648862617644) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 138005084798996) (lf 827459) (lf 827459)) (node (lf 3195157) (lf 1153056760107286632) (lf 3195157) (lf 3195157))) (node (node (lf 100617059377319) (lf 7822203199355556839452) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 9371909855430677545006) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 1071964473856475204) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424597)) (node (node (lf 1062952877763674252) (lf 6715398556030482104350) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 8265105220901695832128) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960233) (lf 114354578178056) (lf 16040960233) (lf 16040960233)) (lf 878297595318222876))) (node (node (node (lf 13624500363) (lf 963877534318641198) (lf 13624500363) (lf 13624500363)) (node (lf 1548459) (lf 100066832859176) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1130511268005314572) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 747687701855387684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 1135024766928781398) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 9298059827641410191404) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 891802896575283236) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 2751782949) (lf 7896071240443822080028) (lf 2751782949) (lf 2751782949)) (node (lf 15772262603) (lf 9298023803242437673012) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 140750777180230) (lf 15906726059) (lf 15906726059)) (lf 3342691)) (node (node (lf 1071961176664227982) (lf 8264961087021922041886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 116561923440716) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 127550328602632) (lf 1990771) (lf 1990771)) (lf 878294296917508126)))) (node (node (node (node (lf 1597579) (lf 878296496611885096) (lf 1597579) (lf 1597579)) (node (lf 8929043885775664726162) (lf 116558836432926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12617996332616565440534) (lf 9372081019704308629600) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461525) (lf 140751447654408) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7527046286980775231620) (lf 12215148598) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094074909) (lf 116559507521576) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 882790748645785614) (lf 17114603743) (lf 17114603743)) (node (lf 9408965512754617893054) (lf 140751447654456) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 417827) (lf 7526983236581629083676) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 9297969756748374245422) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 1044926383417786406) (lf 15906676901) (lf 15906676901)) (lf 3277113)) (node (node (lf 127554691580068) (lf 123155772080156) (lf 127554691580068) (lf 127554691580068)) (node (lf 121509793800333) (lf 109963377180726) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484269) (lf 1071986464089030764) (lf 16980484269) (lf 16980484269)) (lf 3195253))) (node (node (node (lf 13221798021) (lf 1135014319756378152) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508519) (lf 7379472340983537303592) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 16844783624) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 1153035863212032012) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5435940873) (lf 1135012670153392192) (lf 5435940873) (lf 5435940873)) (node (lf 4362592311) (lf 7822203208151649861676) (lf 4362592311) (lf 4362592311)) (node (lf 17248821471) (lf 90170355646484) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 9076861041537218084932) (lf 3318163) (lf 3318163))) (node (node (lf 125905424130181) (lf 6420241642551826022428) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430036103) (lf 109962840309806) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 138004682096696) (lf 16040927463) (lf 16040927463)) (lf 3211591)) (node (node (lf 3020201997) (lf 9297915704756752678942) (lf 3020201997) (lf 3020201997)) (node (lf 16040681615) (lf 109964048269376) (lf 16040681615) (lf 16040681615)) (node (lf 1958119) (lf 891789696731021320) (lf 1958119) (lf 1958119)) (lf 3506557))) (node (node (node (lf 108862792384647) (lf 11544059948) (lf 108862792384647) (lf 108862792384647)) (node (lf 35737953542185) (lf 9297942731852075089960) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 138005219033096) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 9076734911060837531662) (lf 2072827) (lf 2072827))) (node (node (lf 10256632915856606773254) (lf 13691805772) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325175) (lf 9297978762848117375020) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 138001997414422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211543)) (node (node (lf 127005875314855) (lf 9297942725255005323292) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 138550143057966) (lf 13490512069) (lf 13490512069)) (node (lf 1621353597059530792) (lf 140750642962500) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3391835)) (node (node (lf 3154436111) (lf 95668115193886) (lf 3154436111) (lf 3154436111)) (node (lf 14027432137) (lf 9298167925027583557696) (lf 14027432137) (lf 14027432137)) (node (lf 16040927441) (lf 1044925280483049480) (lf 16040927441) (lf 16040927441)) (lf 878307490923020316))) (node (node (node (lf 3020005387) (lf 13087653934) (lf 3020005387) (lf 3020005387)) (node (lf 1564843) (lf 105564391079976) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 1044920335097200652) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 1044925280483213348) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551960982613777399822) (lf 1135030259721961539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 9298077842039919706156) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1044925283906158628) (lf 7315726437) (lf 7315726437)) (lf 3260709)) (node (node (lf 7046766631) (lf 9371810766343270563868) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 112162266251316) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1062963871671484496) (lf 68726792478797) (lf 68726792478797)) (lf 3260777)) (node (node (lf 385069) (lf 7822284265248361283614) (lf 385069) (lf 385069)) (node (lf 1744981) (lf 123158993305676) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 936856480001851400) (lf 16443662547) (lf 16443662547)) (lf 864777994370547742))))))
set_option maxRecDepth 524288 in
private def p29347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c06c43959ffa0e540238e6c872b3fbc03283951fe63a0a804c0bd1c910e561ca8e8d00963fd439e87b10d9a3fbc803c04b00c93fd629c8f9c8da30e8419543959fea3fbc1ca8e7900921b440325003894211927f4cf9f1fd21cf21cac3951d06104e180854106ca104a1cac1231d0e1504025839502de400c802cfef00c9400e0ee86d30e4e1e6c05e8e4903da3a242b786cf8a6a16ca1cfc5351f390e5605e80c31c9238b47478cfb19fa15a42b581031d023fbc02585dd099a3a2429a86ce82070bfc01e832b065a0e7c1ca840908ca12840818fad094e055c328424b80963e72124c24904960a42800c7270f591ce63d9877109bd05c609181708d7f1afc39c4fff8a860d8428b856c9ffb064c73e4ffb823601247d1c53b1f453fe617b802b06293fde2fe86770c4d3fd62f18e8e8da31b443b0870b0092046c74785dd1d1214dc7f04ff38d9a1ec436e854306020d941a084271d1a39b47f982411cf93fce2a1830106ca0d047368047082e03840658e669fe3046c29e81529fb33f647444fed9fda3a227f7c0271ccd3fb62ee8e8e9fa33f443864fc3847a08a43828fc29fd7002c00c852108220cb27eecfdd00c93fa63d887358d9a0192367c06505ee1b3c36987b30e4e1cd43a18315066e0ffc20b843a9fcf15747f2cf9d1fc73e143bc4fe183c205427efc4f10c4d3f7636987270e863e727edc22901b13f6634a8e8e86670be41994fd59bba3f547ebc03d018638b27eace6d1d1a090420b8ddd060210bc19684fd0a42145c7458e850bf214b40cc863d0f521e5c3bf85589deb0bfc77a4fd3805601927e8c7270f0615627e7c53908360cda7dccfb900961e047e6c06504ab1d84368425384a609f412a4fcb8a2a15b27bec1191ef93f2631382170c553f0e08d8fc29f8f046c11f818302a63e3c2af4fc5823606040a88f9500c93f0e298805302a53f0608d80cb047a054c371c0e10e121e5c3714239827608d611c827504693c9602e8f249f7f129c2e186969e5f0b8c797429785360a5414b8ad69f7b113c22482df0d3518be1ba83ca8c5718bc271862a9f770f441e4807501713ee6297855c9f6f14940a54fb580da025a7d9c5fd0c5138ee0438e3a9f630b7417081729f5f0b6c12641c58f621cf47ce4131823200bc0e281309f5b01b405c47c980da026a32ac6610cbe1ac2328c65109d619523d7c1230a9e05ca38cc2d51e61091e12387c90f5e1c620d8c1d303b606c404c4fab80da02627d4c0ed01ce02627d3c3f50c111e7e3d9879e9f4b04940d880229f4708fc0a94fa1802e13ea7cfc53d1f3b0be419a4f9b85f2015c19b4f9984260a427cbc1230a9613ea7cac72f0d993e4e24e83ca9b8f03140638dc68df71bec3d986ce8e2b1e9c38a4f918ab605447c7c72f0ef13e361ab834b188d335e6a0822519ad3e2e20187bb0eaf1ebc3ab47b789f6198c30184648d8b1edc3628f898eca12ca7c3c46d0cd90c4e17b83129f0b1ec439e4f83823204c2337c65b0cdd19b632d866c9eff198c7bf4f8185ee140c1a883129eff17fc2324f7d844a141401981328e0b098c38287b10e353dee0d7807301713de631186809eef129408240a189560b9434e409d813a00340504f7589020c641d24f738cc2128c324869a9ee3187c30c84fa887f0a942c28672871f1da43b5872c87170e2c21f838e9edf0b6434e4683890e1a0a35cc65f0d021a0c2fe851b09f51ade00486b90d6d0e46038839101353db625a86911ed71f0c3b14f6985c61a7a7b3c517064d3d96295855e9ec714140984f6185be1a62209c42706811036206841308c93d7e25681169ebb01cc0f380b89eb7086c1484f598426093a7abc7030e393b96772898f010e252234fc6610d3d1c7e3cb871e9eab0bfc090803f00453d4e1f984649ea312042324f4f9e96157236bc7b30dad3d362d987790f1f1ec43c747a18552045a35fc6bf0f4132ce65a8cb308c93d2e381877a9e93149401f832a9e8f1d8439c47038f661bea360c6c10e0501e607680789e8b15242a881f09e7b11f41ba83e107493cd61da8f3c8de73cd43794f438b5a07d27a0c5e705e91b2e37986cb1e7f1d8c25a4f3d876607d279dc66102e6152c2a7869e9e73048c0b94f37816e07d279ac7c50ec53cce05b8f31835e07d2797c661094e175434e4f2d824615440b946d98f2e1b623c4c7a70f113cae2fe86269e53197c3414f278f661cd2792c55102e11d6e3e2875a9e471bac3b24f1f9e3e281c088892a9e3f043478f4f2185563c2a78fc10712fd1a6633086989e3b157478dc7350f661dea596c2c5059e2cb278cc1af03e13c5e270864e9e2b1b1c3df4f1380f615f47854f118a8e193a4f9c2d113e5095e12b8f0f850a07e2786c125024e0a42785c1af03ad3c2632f82b70b521a1277bc65b1ded3c1e77c82ee9e0b1cac375c7b90dd53c0e09a82af03a13c06181830508c93bfe1098efd835e0abc1484efb81c611ec0794ef99de61caa77bc47b0ce13bd6290832c8edf1be4397c7b10e091b26364872e8d6b1ad43b784de9de71ee43db4ef18e523bbe3e286f29ddb1f2c37bc76b0ded1f0e3e287c29dd701ec0eb4ee9855e074a773c7c30f8a1ca2363c6c70ddd3b96041808515f93b8e071846f053203ca770c0e5092a0b0c07e44b986ee0e8a25bc4b9087a12da76fc57b0516119276ec37b0791) (ReplayFast.packedGroup 6 0xcde17c833682a3046c0a8414f8236053a349c65d0d251a3e32e868e8d1b197434646718cb619c2339c65b0ce51a4632e86908de31cc437847278ed61da235dc7270d751b4e39386d28e1f1d8438746bd8ec21af23a0c7610e811b963b086e48e971e743a847458f3a1d1236ac79d0da91c5e3dc87168d871ee436140398f7200e23a4c7b90e99111e3e2844687e31e5c1f847478f2e1ea21b9c7a706e51c463d9871084231ecc10841ad8f6606b2359c7b10d65137e3bb84de8e4b1dd426f47238ee6137a223c75d088d1c5e3af844687e31d4c1f843738e920dca388c74706e51c3e3a5837284e31c9413846c38e4609c2108c717042106b638781ac8d771c440d640398d8600e2004c6bb00111ace35980088d7b1af4004439f80a20e7a7bec0571fe13dde0918fb09ee704847db4f6f8cc63e9a098c50b02613db63308fbe9ecf015c7cf4f5d81d23dda341c65f0d05063e0c78f7c9e9319847b74f2d85fe3d9a784c0591eb9033e07580ce8c13198c30441b9824a06e234bc6610d2d1a6e330869a8d3b198434e416f824605ba0b6c12302d903ee07380fa829704840a54149824205220a2c1210289051e090814682d7048c0b5432985fe0ca2197c2ff065d15ee332857a8d03197c340467f8cbe19fa33ec65f0cf90d061808340843f049c10f43fd860a0ff2082c0e902091a1632f86849def0a9c77b432b85fe0caa193c2ff064d3bfe25385b49d1f0b7c7b940a18cc20282746c05d1e593a2e17f8f489d13121c7844e2d87320caa0edc28504fe093a0a9c531023638b40a941d583aa09dc0ed4e87889a0f3a742c5c70bdd3a0e1018b3e9d03171c2f94e6782fe399a368c51d0da139f616d8efe8ddf1bbc138876b0e491c36393870c9cf306542ad4e6d86ea0ea23c1c5470f05399e08d81e11f2139260c18fa31c5b3e3c2ae4ddd88b610aa67ec4a906ea0f2267dc4030f471d943aac7b90ea91e562548116862b0bdc18a47878236054a3c1c6950c991cf628d8ff68e3714bc7ce4705804e0192373c0af00450cd608d8fe082073774081870506aa3a041a183351cfa1b9c2138fd48dcf3774081870506aa3a041a183350dce065c7338e7d060239b438d83410a9a15447468253048229da38dc10300ba3fac73c8fc31d151c166ee86e7066a399c08181970e7a39b40138103032e011c03286d30e4e1e0c38d8e8d0e0a2a2a38dc0270206065c02380650da61c9c3c1854d0e364022382c103032e1c123b8c07108c91cf62198a8a8e37016c180810306820d7c1e28e811d1214ee281852b0ab50cd67418ddd0096040c1a7852f05f214ec19a470582060d7c7408503068614b42ad46e7820615540d345b58baa3da229dc103069e065c39e87b10d9a4012261c70d09be1c9c3bb439587861192132c5b309be1e443d9877082e7014c7e0410382e639e473e8ddd0092040c74284c300b6099428a8e8b072a3a343828e66872b3a142898e8709c639f473681731cf208f472481810092040c2a184270c9a1a1c7ec811b0a6e07942b781530dce16d2132c10302e63a142a1839506860992261c1731cf239f46ee8e850206150c180839506860d0420b900f09863a2c29d84131d1914ee0c080490a763ff2261c103072a0d0c742854302e61454132c19d0ad907ae2498f6c82e73774742810300ba39b40238e7d08263a341208543072a0d0c1808341082e05cc27e85170a2a144c7408e8b1d0e0bdc2fc80051d120f1480440058a6600120b9ce85020601742098e8d02e614cc7f64173a0120e541a18e850206150c73e805d1cda104c746824106020d0421084a1082e33f467d83bd078a1194744826502e63a2c2fc863d0f521e5c3ca87870b6505ce0918cfd19f638b40b981eb03ce3da4747840f098619e43158fc90d620aa414842659cfa064c7368e8d0482048c0ee81731c5a3a2c2fc863d0f461ec438d820304c938b62078e8f098619e47e4825105a60b7c3584103820637723c3ce8f0bba178c80e470584521c12196c7b30f0d040e7418103202a0cb21e8c37508c90f361e6845507a11eb628684010c2d1c160c0823f0e0a3e8a3c9c7a70f251e960e18509070e4032371c24508361b8c7f8410382063a0a390c5b30dcf1c34393879a8207040c6ee832d9cfa0e541a18e850692067474085170ada1504746832d1cd9040e081901e8db71f143908270820739f473681031d1a0cb46ee40058ade18f43d287ad0f661c9c3b886e709be0014070432d883614e41ca83431d0a0d247f78e8105fe145c36d8fd706591b6e12084111c5a3a2c36d85f92025040e7428545072a0d0c6ee83491d02145c081856c9c5b0ffc2088e671d16032c7ed410399fa33ec06181031c590e561ca901700b6407e72480bd1bb9405e80b8394a03b3a242b78e86a03717f432650198da61c9c3a18332a02f39b46ee8e831cfa010c7f790151cf206047cac0651f2a400280ac0592011400611e8ff0872b0e546ee4f2582463c927fecfa30bf218f4800870c8dbb0bfc19644d58f621b721cace851cfa0e547fe8fef0a860c0427e84d509a20d9420983410ada3a34736841702ea011c12080650da6404e39387ad0c791b4617f803d0da13ff67fe8e83072a012c2688fef1fb940461ba83ce9f47046c7d1500f847a39b27e2c0490a763f12806c56f0b11402e06580e09fe7)) (q (ReplayFast.packedGroup 6 0x1cc624182b30e6143860ab81a4a1bf15ac0d08121004604fc27d50dd8b1a166427d50db89261974071846f0e2d43660da81f4a1af0bfc18183a2a1ab165c2c584faa1a7186c31084faa1a313ac270862ca19f16741d550cd82ae3ebc0d282850bba07c2865c46f216543261ba80910745431e23790b3218b3c8c25950c388de430685990bf9e4612d2048c5210dba024407d50bd81fe42ee37984b2a1731f0c77782d1211a03fc2d680a307a542de2508ddd07a542d61f19010a1670a8c04180f49d83124c24a8a069d673acc70b83491d8142c61a283531be542be1a983511c4942b675d8e0706ae3af2855c15703e542a60ae8252a14f16ac2f750a585721a02840c48b2101428e7e4822e83ef05640ce41f383ee09fc0f9443f88d6414421f50a18b3a0e8a84fc15704a542767bf83fca12b1a9c2e29094a1371924128509982ae425e0ed81f0a12b0b8c34e50938a9e05b2848c3fb019d423e1568f28a0fb01640b547bba0fa1eea846c2d109361a42845c4a31e9101e61be8078a113147c0a34f4381463d0a843c4a71e91051628f8144a10b109c1a050838a46147c342508185723ca283fc477087d41f63ab8406a0f7058c7d750798b36163c27d5077858a1a3a833c2a10c2a19c2351c47f056e127c35182df1e521a6c34e859320cd418615b9060a0e717548395075835e41ce17181f4a0e304d4117506f826a0672836c21304653be677c8670a0d7147436e506188fe41822e7c16d1d1a173c1e650698a9605b2833c5470d7141963e18690a0c70fdc06747598de21d62830c6ab20a5417e0e8905d8a3e052282dc2a708f615f43395059826a08c282bc60b0465415602c8022a0a7167c79450518f7e413e39384aea09b0b44347904b9dda03fa824cf7f0c59411e14281d2a08b09fc0e9503d8816119281dc6390d1d1bb6376838881ef035407b46ed8e961bb2811c52302891ef63de874b07193b4631882509c4f055c0f746d98a1e089c36c40d981b240ec71383b9018e3b427c8c0591f211436200850c9fbb00ac3ba475d8a4a0d9c3ae47b180b21ec276dc23d04c13b661d983a89dab00ec0a34e638a4a398a766c19b02913afe0b78e7d02e13a9e01e83289d27149401f832e9ceb06e41484e6b8af206e2017c5050a563d3c0174e4180920cd206cc0d91c82030c7134e63807e1b72269c3af02671094210846481b3408c76a8ea71c4e134c1a18357069e0d547688ecd1d7e00f41cc90411d160ca427e85211d260ffc76d80291cd639d411580cb01b204ca269d03d1d4e389c7ee8e63008a01947ee8e631db2408c76a852b1d4e1b3412a878f0f02134c2ad4fdd9fba3b3481183b50bdd410e0f283aca0830d743ae503da07a389a7eece27207a3f727f3c52b1fcd3f768118ed51c4e012c76c852b1fb9408e71380c71da2030c72083691d7e00ac81d83b51d9a408c76c853500963f767538fdca07f071437c43698a2e0da43aec03d0eb940860cd9020872b0ef41ca43358a6e0cd281dd03b1cc540f60138e6a8a1f089c287503b817a389a287c50f026540e629a903786923e7281ac6d300c90dde1bb857a9eaf084c12846d99eae098a06cc6d901b1408e7139023069200f475f50338aa205ba811ce2706860d341a490229d4f3a9c0c98e26a0630d2c2ad4f1d9e3a0c4a017c02f037e3e0a817c035044a04ca3c3c053047a1e1a816c523029140ae10982db04a140a61578f0aa04f14640a3500387e6400a812c4811cd9408e7688ebf0a2e1d72810c5450a32407e0b8816f029239f40a3501d8a4a052280bc27f03ad1bfe29281468db31b6437f4f8f8a623e3a1d6c531030a05421d3c3a7089a0eb23dcc53d00ae07843dc50158b4217ba809c55f06ea11241e44f9183da152c79c47b183da1ec273dcf911cf5403e16e82509faf1d8c25945778aee3f5a804c2d305e9401625987170ec9134e2698fe28eff084c11747478a9e05ba31ec63d0e8e1dfa800c21b1edd3ff63e386909fef06dc27d4ff183ea0a140da8023019e3fbe229845b079d3dde7bb8fda9fdb033c0114fe383c616ca7f0c5031fcd3f6e25481049fb315e47ebc06f03711d460bd87509f030e047c04fd586ea0e8a2abc4ff0aad3f3e28e832e9f1f3e3c7b14fc78bfa1e0a7e1c5c70be13f06280855c9cf700c473d450d8a1a0c527dfc5030ee53ee625482dd02093ede7ce8fe309a13ec61e783751cef01c404c47b38a82406a2b0c7b31cfe05fc73b455f86ea0e92268c56109a2157a7d3c51d1cd93e7e255810486f30de403c425785b6095a7c8cf1b1e753e3e7c78f3a9ef33cec28180350ef63c9c18a4f63809e077c29881509e77140c2ad4edf8a920d0273dc3831f01014602887c48f731ee47b34e678a021582724c45308b60f2a716c37d00451f167b3853d03be1ee63a1870d02a11ece0ca817b1cf51ec62a5816e8f3b11243ce47a98aa20d023d3c54306811e7622683ca8f2f11bc25947778a623f1a3bac34f1f711dce2988e668ed713fc73c47698a623922371c0570dc51d860918f3a8ebf199476f475d85fe38b23a9c2f91f9d1d4602b90008e9b04647b1443f8cb610fa398c65f1ef103ce07180f281ff039407f46758cb619d2097c119025d04ce08c813281eb038c07a40f781c603da078c0e301e10c4617b8310862f0bdc18b40fd81ca03f20aac11b02a9) (ReplayFast.packedGroup 6 0x14741b3839706551b3e0c680648b5f13a42d541298252314409480c319050c1e0c98d3c82530c1c612812906c303146244129860e04a461283b9017630a2183c0c3025216bc06383b918f5071605e8ca682530714094819318e6030c09441318f163d1c1894129838a04a4098830706c2061c61e4131984a04c462a856f03ba31043d287850f1e1c820e2c131025200940e286cf06c207042858f830df21e3c62a81dd0ade1c862d9853505160a046128c45018a3cd462446cf851607741408c550ade309406287a518921e1479a878f0d9e3112389c7030e250d86620803f186907160988129004a0d843e281c50a163e0c37c878f05160a040ee80c7018631ec6438f350ade16cc29a8c7886c30a2c140813103ea077407580ed1eaa031c0618c7b190e0d8479a856f18f214d402585b31f3a1d043cc436198ea0d241b044f5876a360a1b0cc7518f20d4c1da8c7a838b030c6364177892a42f2098c13101da03a405d8177017230a20bbc0c3026309e414581d7025204c40bb87c508a21164231845f0ebe00946368c250a1606247c186f90e5e07141b08e4118e10d862b78c6d0a1600940c48f830dfa1e242c487030ef61be426a81190022004c1b08c7f0a8a3ce427a8c7519da0bdc39086b50bee15a427d47218a6a31e41da85af817a319227acc7318da0464008801304f20a1c28b8c67045e13ec11285f710922adc35a85330b5e323c3208ad886c314ac2ad8343069e31e43d48e8d18ce31ac20b823b008e402a0e2c2790516075c07680e90fa628da0bbcc8701863152098c2790516075c23180eb08a203b47aa83ab0262355c643838703862bf2098c45108c603b40758f55075604a413c828b03ae15bc0bb81c518ea3094284813118e205bc2a8854518f231fc1a4804b032e3f9a098c17d026107160e18361070e2af41008a4082ef03b40758f55004a04ec0bb81c506c3030c6204317884e09420e2c1c301ce0e1c28487a5157a2514567878b03c23d1c189831701aa330c616819b06aa333a0bbc1750ade03b40758f55004a31d46128509026231c40cd8c7318fe0d5429590e50ed631ec3bd8f271f0104c60f0853700921c840a8412984f20a2c0eb846301d60a0422880ed0262071409081291eaa13d401183ab060205dc87981c31fba321c63a8c7918e243ac0f881e118fe15ac612834910dd05de13c828b03ae071407680eb0242008c22884631eaa0eac07388510faa05dc0428c8282ef09e414581d708a2118c07680eb038a3d541d58121004604a409882811fba07c40bb41c5826209e414581d701d60a0407681c50f8a21441b081f10246008c17f90f319da347c8718c7f0bd2324a68fc0e721d90d863e28177a1ce05dc23180eb08b203b41b081230046344e18083d28fa7078c05c8c648f8b1f148748c82838b04c413c828b03ae118c075828108a203b41d582ff0046048c0f8817706c2439c3e281c519051f160df81c31a050d861b081e303be349a1b0c46308b2114422f8c9903430784659417781da03a405c413184f20a2c0eb846301d60a0422880ed21e243cc09881ef02ee06840908f5500460eac180836118e2319463a8c79009e1f141a48c2486c3070c1b090e683430a0413c828b03ae43c409881ef21e6118c075845101da07140e181a121ce008c17f83ab06c321441c38d1303be327a0e2cc7118ca31b40ef81c121cd068613c828b03ae43cc0e181a107c6039c0e187d3010a21420d0c2790516075c879813121e205dc40e84e708c6116422883a9079621440d08cec82ef43c4231845102ea05dc27a83610bbe0ea40e244f581d603b468f417782ea05da098d0f304f20a2c0eb90f108c611441dc83a9026205d40e2817798e205dc0bf8c6d204e31fa0e2c0eb01da070c4288ced070a3d5468d8177020504c61e283b901d603b427a81c310a233b41c282ff1eaa346c6b18023020614f402b84e702620cac37c8343038913d61dc80eb01da43d463681c110a233b417f802309f2139c27784f5103a437c19550f5878a31e41dc8c7b01d603b40908f55004631d467683451056231c76cc56b06dd347e0a3812109ca008a429c2c305dd214607580ed10a2214c0114ced99da0e141c08c7499db31ec1c38d4a86c30d840c5817f19d90d8667f81771a3d0686231845103423b6419541a186c20682878c0eb01da048c01190f121e743cc64150ef837e43ba879c0c318a143c6228846305fe0eac1808fdd0382142c42990f118ea31e401b90f318fe14bc1a3818b1e9f3d3c3a650f388a2118c17f83ab0382214c8788c750702177c63d50f185fe0e1c1c28d4b05fe17846af4fdd89ca0c0417f80e71fba070c877c85321db02143ea4fdd98ea31e46368509028e05d40cd8c251fba31fa871c2790516075c641855501d603b464385ef21d6048c871802302ea062c272814718d943ae6438c8309fe09e414581d701d60a040768c7103e2078487381c118da04847aa802318ea0c0463c8057068e1dca873c0eb01da211c4228022a1c714ac27f80eb01da048c01182ff060231d463c83470ab61de47c290e721c643a60e08c6ca1cf439c0cb8c24a1cf03b40758f5518ea14ac09190e500460c0463c834704963092872c0ed01d63d5463a8025184a0d542ad878104aa019405e804b18ca0ed463c50e3860231e41a383e5109d))) (q (q (ReplayFast.packedGroup 6 0x186022804f0bca011400583610076018426a44f58a2240ba26ac00b04f20a1c2098365045e32540638ccb020636246708d3501c308941208b6480c301140058361007613d41a9804f060e1794665806106a60d0c3d384170206104c2888d8919c2032c69a902f04821be426a80e089eb002c1b0803d018e1d32022c04f005a01141a186d109ea0d3c1aa8ad90e7e351a27ac045005a013c1a186d11a9e0d2427a8d6688bf048401d8022808b0114016845f09eb031c05e8c831af5117e0278d6708be33fc01d84f488bf012c22f8d4f00560c1c02780e70a22031c05e8d7b19560e6c1dc809d1b2a06ec29a903f1f0513d606381291af5117e02781c5807a0e847d44045805a013c07380ed008a031c0e28025005600a401386bf198e027c27a8734838b031c022876f005a011406381c50602117c612803d0e9b352c39fc0bd076a327a22fc02d008a031c0e2845f009e03ac076874d1eaa13d40818d831a36141439f474d9a1a02f464f44f58a3a410222fc04f0d7e002c7d441c5818e0114016804f08be002c02d81290389117e06380450ede13d428180c7008a343405e8c9908be1cfe024877289eb031c022802d0ede0c04612803b060e013c07380bd09ea1dec3c08f270e06095439f8065013a21240dd83b50e9a040a3b7c3c50766071227ac53b08bf118c22c845108be13d465946c18a0614c42ad4045805a013c3b78045004a00ac01480270d820e8466346c181ce03b404f81cf197d0116183804f01ce03b402280c7013204a404b873f0376073c39d86c102051cfe1bf83970d7d0116027800b0e7e1eb41bf80451e4e0e5c06386be8e7f00ec005830703760114381874d017a031c64b83b902050116022873f017a031c38d8ca30772358a022c0ed01d2012c02480451a2e328c0f680b88f5b039c04e46c18d821d323b7c02d060e013c07380c70ede012c29787ad1b060e6c094809d004a00ec0dd8d0710a340fc3a647ad8a5e0c1c02780e70f5a1afc7d4809d004a00f401d81bb19e614147a747ad8a5e012c1838fe50a751dbe183804f01ce35bc6b1839b0252319404e80250076351c0dd8cf70a763d2c3a64735839e040a35fc39b0742352a1cbc50306250d761ae83971d150c1e02786bf060e05d40168c4d02a2062c61a46bf860e0da60cb8c7e860f0c1c0ba802d02a300ec0a8430798c2062464741798d7e1eb20a8c51f039e051a094c39b1f51013e4288d7f009e04a41b68d908253314402788511afe04a41b18d6a8253065c297804b0252354c015804f06861cd40258129060e354a027c04f1aa604a64288d7f18ca00b2027c04f02a2314402c812882a305e40278c51005605446728d2318a235ac0be80431f2a34f20a8c15118a105e662883491ad60546027805b025302f4657404f825205446c888511afe31946a9850306d235ac1d98d9f009e009401d8c511a060d540c8817906260dfc62c417990a235fc6328d531e4e1dec29d404f82a236444288d7f06d235ac1d98d9f0a560c046328d530a0603ac07380ed012e309401183b50376348c0908caf1a06013c0f2803702f21dba632c03d07323ea21b4c1511b2221446bf8c590732354c1a388511afe31641cc8d5306fe05446c88c510a0614bc015836906253166145827901ce03b404c809d0076074a1b4c04b0e660c1e7c2903682a331444288d7f02520da46a980e918b20c1c691804902fa31946b583490a7a3d9c4d987430e1a05440ee80a91f5a32ba632cd2302fa21446bf828b01d609e4140828701da0c041da83b30a8632bc6cf81f903ca2084011803b1f96340c6698da3046e08ac527430798b221446bf828b050215140b78f3518b2048c4288d7f02520da46a98d6b06920c1c14580eb04f2039c0768829004600ec0e983e3013931664288d7f02520da46a9817519a6316468185111a7a40bc37c8f85017a32bc1da83b91ad6367c025903898b305d44288d7f06d2354c01580eb01da048401d819b0046348c18080491ad60d247f44c2581d603b4091805d00451dbe3b78f829283118c073845101da027404b803d074521460638c508f8b126c07f478b88f60a9c33947519de20bba38fc05d20651c2617481168dc7118c22c84cf8bae09862f283c881af039c07484cf022d01fe3c58c5080fb1b6c3b1402d805a02ec05e8c24805b0d840168c2518ca214402d805918f231c4635817d18e61d44384870b0e3e0954639804301ce03a4265811705d2319c76d802704520194645834306923fac63a402d818630a4061836100b230e408d805b188a0be461880c51892010c145827901ce0a0414380e909961f1408b8c2d187a093417480cb005a05ec11e87510dc61c1c3848c5d0dae1adc38f807d00fe098406b894104520ffc0eb873d18b1355e2978f3a9a730c041e44d2788c611642eb83ce9a3f171c0f84d0d85160a0407680e901720f140f84ccf8b8e02e2661c2271471329e24d904c992b0a041438c9388260942647c5e31a1931862f18c60990f04840114c83876a32aa63fc1931a711dbe3b7815098db31141a38c4095b32b641aa83571a952b66624835118812ade3bd8558909301140238c9486c30d84424885090df13c42d54851818e030c63d48498fa604a21b0c1290fa60d8461247d38bce1f1613c80e7050203a426582f5022d1e2e2ec8c608e43) (ReplayFast.packedGroup 6 0x1f22852d0791ed213ea84dc2af210b071c11750679a9e3b6a82ccc8f0de9410e31382328b972e1c60e85cb1dfe0b8c2e29042a0ab039c253837509123efc1e4504d840e2c3a7fbccff1fed410e1038b0f035e3c642a78d4f1fb1172e60e8b870b963e3c81fc56b21c13da62b385ee8b97084c2e282e30cc206bc77e8f1908a21164019802d02463da42be8c5907ca33fc86b85cb1c4d40ee2008f78a07302b401147618ec201641cd503780f61dba819c28504ee0a2c7d340ab8156008a689c3031a2540c61428277046540be10b860882f305e4286498d88ee11ec4c64f3385c63cca807c2af090a03ec0e78234a0170dec2bd4ff7835e0abc78c81f52052074c091806d00b2316409a8141203e3bf42768fe9842a008a7f3c21709f51b8e152847b0dc634d27f2c20514f93f7607d8151046d389e3238e269fb307c47ca81f49f9b15343294fbf8cc23da4232854d0c0610a4329494188a2118c4a083a89f4f3c347fb82909f430b0c15f89f680ef3f640dc807707512b0e101820715853e7e01d8fb49f2b01640b84f8f8412081c5234f738dfe08da7b1cb35040229f27aac21705213d3e05480fe9e97138c27086529e83076411b46fd8f121bf2783c2911e1a06cc27d4d39860634e2778c03d065d3b6e104820314b53b3618c83a29cf701cc0dc4e4189560b9434f4e278c8213ea6d1c1b306ed0f7e1ef83a69b3f0afc7834d958d920bba6c8c56b0bdd362624c80fe9b071bac2674d7f87be39b26bdc2b5012a075a2e5c5cb06ed35be15a80951e1535ae16e82909acf04d46b1c849045d354e0d9857a9a9f15ac6834d4781ba126407e4d3d827a069a69ac47b2165349e1048203040e2abc5ae8b13026a06bc7744d23827a13ea0ecc28503b1346e2dc85bf09f5345e109900e9a1b0f942f94d07826a069a681c4a1079d33fe157814319ef06bc0e94cf38b76170427d41eb8cba07aa672c52f206133861a88e7a812314840484c6186ea31822abc52b0aad334e025903699970b7c84d4cc7890e433a65fc2b1046532ce1579058805f062c0174caf8092410a1f8c2fd07e1084608f82108d77047435d41ad823a06b21b9c2fb06e51c4617d87108e1f0bec3874c958936325263fc2cb18fd31d624e8c748edf0a9c3b7473588fa1cd2655c47320cd143601a850c994714647664c9f82fe3d8a3a9c0550ea531ae2548c6a984b0c0461246ff807e1bfa64cc48b21491ea602e87a8992f00fc7b94c9585a21a3a647cef320ae3bda645c2b30c4608ca641c1571f5d31fe24b903a98f3127c16f869a98eb0dd41f083ce81230c9c244809098e711d48594c7189363bbc3e18c6d81fa090434744cf88f2133a635c2e1016e0412633c3c908ca1534214834098cb124c2594c619f4e0e9262ecc5109f6198c10b8efc98ab08543e94c5182b6170478c4c49846a08bc300821509f617043e94c41845e30e62f18848986b1aa47a4479789221e5a618c27303a530b605180fe93e70b2c4f94c2989662d967b5868e95b30b6c713485185ba0932050c5c3014121261428275026a074a3e9c1f103ea01b482a47ad855e1dd682382308ee70abc09a904720b11dbe23d80f48e9b09fc139873f8b42075a39ac37507c20ea2380c0f50dc71bc43e086728d3301643d743ad875a0f3a29ac48901f514b62d486828a231b2c07f44d587c639b2267c08501e9117e85a8375075b3eb402d83c8873b0b8c2e2869887370b947cf439387260e742324307805214143ba422580920eb20f6c48106ea400a0e2c5410ad9063e52e820314fd054e07580ed08bd0386213865080ff15348424045847a054a019c045060e03841a1803306be31041b28c4d06020714612802d185a00ec61a807f18aa14ec3bd8703031d01fe022807e838b0d7c6208365189a140c1a18c391f1e30a41e28c39068631543b98053186104a61288e8c81c30384022802d009e1b440198129189a1f4c56c4129805a04a4016800b00761e9c2f2841318ba30d46168c3104f20a1c6248c3d192a08bc120822507ba10c45b440e1808a00b4019804f04f20a1c0e28c4d186207b402d84131a1a317429a8c3d192a30d4616822f01c107b63e98d26838b0114027802d0da231040198307038a140c005839b0ef614ec2ad8c550a5a3b7c2138c5c838b00b4094804e8067013c13c80e7050203a401984cb1e82045a019c04500660714027802d0da231b46208503188a14bc183846308b2312481887791f0a0f241e58f6703da30e21cdc703007630b461a818f831e30f20e2c4cf008a3132019c343099e01140278033005a31146268c3900ae071463285db18823efc62a41c5899e00b402781c506dd00ce1a184cf008a0c1c02780e7005a3114626852f006631941cd81291882027401d8f3b037630d43bd870309a900ce6268c450a5e048c1a18307009e03ac07380ed06de0bfc01e83a10046027c02181bb039e30b461a803310a1135601b85111f05133e371804e8253039c076809700c3168404c4045809e118c22c8045099e0114027846308b201841b0805b0bae13541e740618602018461281290d7f016c6864129809e01142eb846308b20f3c0278061025114d60cd815083db03b407481ed00b202e227ac0191f41135602785e50089098627a8fcd0e010186027804500c21354231845904c1135602785d70089)) (q (ReplayFast.packedGroup 6 0xf8c2f84c3da0f2300e80584fa9747192416b82bd04fa306c1578ba304022d625d1ca5b13762abc7a786f5191e044449b4b259206045a324c0670c922f72481c2af21e5202e10b864e8fd338940c58de28c932e8c3248c1b1016300c09181110fd206bc157813503a615f40198c5c90172e8c324913902ca058c088810d055e0bd40918c1b19fe1aa42e38719014630f440587e912060b443e28b250de930f689786630cca13ea1b4c369189a065461e513997461924088810d035e306c77685c70e32028c60e8a2b05a21f1437a8b25133d3bb62ea8eff0a9e3f6261cc3471c112e8e32485c71e312d761688eec964b0a9c5d148b584260932380c2a708f61c02459c7c10ce9018603081d08c93019c3248b251ec604d445988b5055e08bc0d382171092151483c4b25a0de019c7b186498c9204d415782f5045e04d461c81a68c93451c60d810d0c91277661f8195189d256e224844d07a5192615782f502222c9410982510c6219244ad89dd191e1f1c64a86a916b9192615782f502222c94109825104021922799c5e90bba0f32552c2af227119263188213154a3ccc4dd8649194e2aba592c71f20d2424c83e913f0d522c928a5c54f04a145263138230a28f41bc8a04c03826a0abc117847b054e0a144248f030afa300a82cc56509f52a9649b9059154945162a0869ea2873dec7d681d6a2832d6489fc201155544f619c84a1079144ee117828503a144e60a18515046144de6a28d9d0332318a89ac54f00b205ba592d0b716492d462a0864e87fb0ff42324b25964a2d445ae89dd189312641688c7f01ba3122899c4a920720412898c141045d44ae047912aa25f39f465980ed006600b4011857d01263162776c1af03de3c6405185ad1dda1f12896c54503e144ae15780891fd208ba894c2d50b8e3cc262eccff0b1e3172776ceed2119449e0d78d62a24b0b8477e4cff8b3633fa6b1c2e11ac5448e04781d0a243121407d511f89420b7c3249110a23b11dc1c28672a23702542448e6ca23312ac1728760a22f0a1411b5115853619c2889c6490d3d44462e1869e9f43056c2b281a480cf019c8264f378426320a6b1c5c71e6d019e03382b31ac63e827fbc5ad1fed443e2cf884888c7118c2bd46938c6216b434941d9855e0764117510d826a0752033c067183535fe1ba83ab1afe398a885c68521a644260db900a8b930dec2e4857a954b2a9452d51078cf23c0486951058a9e07c2881c13b045d174617185d103e2153c72051019ffe0e9a876c5c321d943fe3508f2ea1fb129c85a50fb8566358e09a859f1ac51a0e2ce8682a1d316840e950558532133a7fbc0a321693e861048aaa9e87129c2e183ac9e67296c05489ba9da336543e64d2787b20c241c54c5584fa0a1462a4c6d8b8a0f8c82a4c499dda03f2589ced1192919be25485c70cdd26361038b1280cf019c826489ba1b2008a419c21520c519be05b90b48b97049c7f440678b960abc633820900ce039c337821305b639f465f822f0cc619942918121026a20d427d8cf302ca3c62337c2c5035e0abc14d8833026a3c0c337823503a608bc04787b50f82146c2c7812704fa1b2462482ef113631c4083880a90670abc879829b14ea2a5423b8107137625ac33888330c1609f465f496b858a43a2419c2af21e62a5423b88330ce619c42be860b19fe32fc14482171a4d019e162829b00ce084c64182db035e24dc5d187c70dea31ac4dd87e7a11a3d0c3e24067858a06bc157829b00ce04d478181d300f615f42d0858f0b3600cc4c686730f6a1efc3e086c70d921dbc4b582ef0fd21f9c6388c5d05c22492033c2c503ba0a6c49b8a7500ce2e8c17787c70dea31ac4dd849b18d9349e337883521f633cc2be8ff6999731ac08b4c0380f61c025d1cef30dd611ec3b7867300f615f481449018baa3cca2e5c2210b96319c1578c0301ce2e8c48089030412349c557858f0b3604d462e827d045d2e8e15790f301ce0a6c33082e30b8a332c7fb8f0d0afa163c2cd81071f42082487d87c10d920bbc5d188fd18b943ee339866f08ee2a52601c2210b960a6c87d89a108f6349c2be85a10ce6300c3df86c7099d43ee63381af0536198417185c520ea32cc78c81230412332c87d90fd0f7e0afc7d086c7113629d44b580ab01263c0a665c5c505c63c643308213199639f43d4845908c600cc1e4857d07c63fda87ec5c505c63c6409181af055e0a6c87d87bf0f821b1c36482ef174604d478181d300f615f42c7859b0ede00cc3f48c5ca1f717141718f19035e3bfc2a7866f1fb143e633281b3052143de25090b49e9f126c7a750f584fa09cc11950e98f6a1f042b8cc711b29019e23d82af03761cac87486eb1de61dbc2678ef70ce6019c28385708cdf0abc09a866ea1e7025429a50f1842e08ba876c4a70d3940e605990388cdf08bc11a88490c1615f433750eb826a067a552c9bb1b122a92633c20316b11e3685a83750166319a35dc47b0ce515c62b886bb0f1a1622874c72b0e52196c0718c8f041a1b6a873c2cd01fd1b9e05a86e6996703ac10a8efc8163085c2fe8cb2815702c40555067828208d26c4c0a9059a36222e7d07d0b9d2cd61008b3495873c5477b45cb8b962b0c2e59067170d439622a8d5297472aac12e8bb092d725ac2678ba2a1c70fa480a50df82823eaa867cfad0016) (ReplayFast.packedGroup 6 0xf941a05231892a0b0c85e522f88b60f4a916c2330bfa48a2915c833207148a68c39042a44f0ac40739121090a071c78082370c4a13ea912c2070406082451b52238412063a88bc6a10b8615a42f184fb0c4e0dec88b857aa4430f741ed8be8a43f124420e521d8076069a90dc6a924332bb40ff8b36a42f21b40ff884ca42b13dc276865295b72c840ff8ada945f0b141618a2ea3fb0cf421546bb854e1bac779876f0d7601ec8fe52138a4618a2130c02b04c1483e78482488df7019437d8f8294fb005c90784fa81f303e41d187c883b7055c0ed8ad884b7096c53a8a6904b229f2908c25f17b9483e27a801f0171483610f8290a41704ec0ce52098c0a087a07bc29f08ea03da123c0dd048d43ce15a90f2a37f121415a808f01f5408e1678f4e89870b6c8df4145a046051433f414f8236130c0a747b7853619ca2bcc54d0f6d01de2bc807697670b241688bb29af716846bd4675854219d2296c2b70a59481e2d691f2a40b0adc14852038272067a82cc56920b1005e00e801701711a5634a8da31c4d48062ea91f2a3ff0aac17a51fd8afa0752303c60707f6087a8dbc259236d47ee15b85a923623a228fcc59f236219fa8dec2d5055646f28eccbdd23b22ec28fbc21b049d47d60ab82db16b93a1e2248e86a3e7055c16d8f18a3e347b406280c71b9147be73080bd1c3d47b671f80c31c3d47ae331821d052147a600d800f01311f9e77787c30fcd479e05d87c4a3cb17d41dc85eca3c746e478a8caa8f9b0a9c3e651e1826e069a8abd1570b11477e78a8b348f9b1f1c3e68d9596e636528eec1210246067a8edc21904a1476612c8b86a3af0bfc181919d198d444e16f9112a3ab150c27d51d3890e167426a4e6d890e16741ba8e6ca3a31a8405051cf8bfa4344327425782ae095a8e6c2db02ae473437b87cb192a423431885ad212d47363e280a3238d472e2be85eca39307c41428c82a38f171c8554b73854e2dca812c07b204907a610c8c8280e707a40394247859618e41238c7ea38b193412851c38076470628c8148a37f3bbc3e18b13050a1f9a8dec1af1e261f1c37a87e6a37714640ea51b9853e11d406a80f2a36f0afc1774f13854e11ec3758ef31e251f9e16887e6a36b06bc8da4d478592351a8daceed0baa3c62789c76f1e2619ca80ec6eb01e53bee01f901c96e71bac7798efb04523bda5b4c5150c51096e12d8b6904be2e5a12dc25b04ba2dca8d9c2d505e922ce23d82a711661dba8d8c1d703a600ec81651ad803a004404c45618ac246b48d7c18b031237da8d6c1870ac146ae01d822ea3532ec460e86391829454631191a3233131566798c5480cf019c8a851a78cee435410b8cbea34b084c76a51a382a208d28d0c0150016026a8cfc0131745467600f8013012d31c61658c710dd1466e24d82d101f94666159862309061a128bac2d118e11f1616887c480cf45d416a80670d5a0acc17a519787ca158c19d836e9ee70ac47b98414a327146428a823489e316b405181f289d313c42748652a31f161437151738a9e194a77ccef905dd019e0339150a097049409181f080cf04440334bdf85623b548904bc9a11a0b4424d904a974708bc8c3814692f3056c27d464982b607ca121d1951f6906a63e18ba30cba0b240728eef0f861f1412180a30db606a40fa4067a2e6045c03389790c92019c5758bdf1a6a1bc43e0917520fe19bc5e45173a32645cc102821322ea0b54154905722ea463c0ab88b484870b2c24d8c95048603f28c9d17323260aa48ba82d505ea1aa460d82a5133e1b8c69a81bd0dd2267c071865b055208cc10686db183a0b2c5d85193a2e6182c8c94f558cc63d528cac03b0469464e4cf8ac31835463e8c78aac9ea707d40f7854b02e139ae2408f5280e701cc735478d9c8212ac330878c9a1b15ac68651918dd642ca8c7cac3126d3c5e2fe8f170c4d46361589102a31708cc8c38f7f0c4d4626090812704613b568c38ed5045d2c4e3e18b12a30f08bc2918232a30b129c2e1837507c60eb28c1c6310855460625483cd0792040473a517f8e921d541c48445080545961ba83e3079e16e48b24d6b842635aa8bed17d1e9d348e65f8235042e348a8b1c37522c545f637b8270a2f7121c2ce8684a2f315ac0d250258afa0f8c8124e6d9cda0e8c8bbc03d1f6945d65ac81ff22e7192458751719f5a002c7da516f89020e8a8b6c4a9216945ae16c90eca2d3153c3274ac3958634d2459c6f11165458616c9160a2cf39ec1484e7588c201d41bd8e74a2cb0f8c1e785bf09f643748b1c5210745458635490eca2bf1ba41678eef1e9d457609a8234a2b7167c67b51458a7e4512782cf0505dd45667d6800b1f55455e3c4877c8ba701e42e9802302ce07e28aac33d1879454e2548f008c9319248a8c06717b94506142822d03a53d8e15780fa9db73b6c7b14649855e19248a08135208b1ab42cf904505e9448e1578141224545063249141055e453e16a86ad05e945360a181d2a28f1a9417a513f855e18842d2867ea2731ab42cf85eca25f02140784b35854e133a324cb3500ce192416a8bdc9d2f064c0cb817d1d2d2e8e2d6908c966b192413e82af20e2019c3248ba305b229f4033864917460b6459a4ba38c9209f4157907100ce2e8c7b14de3854e3bea62ec33b07992e8e324827d055e41c45d14c4d8b42)))) (q (q (q (ReplayFast.packedGroup 6 0x170c25380b106ea0f24720854d05ca03a402d8d390cc20d042cc8775055e1684786873d0d2a194c7e682170bfa071c11b47758b8602c425383750792016c720854d068202dc1728d3900de1a8435487750ec221442f18a53834a28f2428ca530bdd1dd62cc8e410a9a19043ba45998b323da23bac2130c4e090c39e90dd0246214239ec5ef074e15ac7ff40b18d5201bc0588f5e89f307f4579442989f6412c53e42c78d7e0e52058c4ad00de1a8424684a70b8634e433080e905ca390427c82af1e1a02c4322863f085241e476e85ef09f6146428a877481630b9433080e909f20abc7868bcd094e0b1c05980ad0b863904256806f0d42123469c84e91e96321c1e4845b05ca198407482af1e1a390405885ef0e7a419c0118603842a033a058cf4b228a194c058856c89f32f3425382c7016e170c72080b3015a03a4256806f0d42123469c866109f2191431f84291dba180c8c985ef0e7a147c11a460389f6189c0908234885310a41ca44f985ca1d8472084e91e9616ac2f791450ada194c27c82170c06482c7f64bcd8b86390417280e9058e129c69c8661179a0abc78690750672191431f8edd214941d6172866101d20abc78685c31c821a842538d391e960abc91682151f92419c8994c87877a15e25e6c433058e02dc2e18e4109d21a847a585ab0bde1aa4529c56b14790b1e354806f058e3d7a44ac059116914d69188209040e26a2163c5c3094e0b7c34f86470c82084c69c806f01d20b1c04e8fab235a0abc87c814120f2389c91c8236858f03a42e184a705be1a7c3238641042634e433082c7055e43e478690791c4e46ec2f742c7816e43aa0e5c46d08d62862037c4a70b862f3485a82c700de041c35086a903960f542f48a5320ea10bc68384b70ec63bbc44a8535190e02a45998d4716413efe2369114990f08241018a591a8e294256dc08905622b6c13e822f019e321a56dc0890562039c7868adb038e44aa529c06f058e2f3415886a9039617a42e1912114a63efc90e83909f7f170c03782c7179a129c24280e707a63efc875d21b1fd3081c1018ac4988307fc5994a5397be09f414281f51479072e25385c3216a0ac489083cf079a0df47f4809b20ea3a340e590eb026a31020e5c4a70b860ac489080e7085e294c2f781cf039608bc13e8fcc9fd30ac489080e7235610bc13e82851f992f3607384a70cc20b1c2428f010562448403781070d421aa42e18bcd08ca3fa41fb83e3247e46fc88282e3244548fe3e4840b23292f36158912101ce129c33084851e020dd45e691bf220a0b8c65992239e1a1b9a882c0a31f5a01648378894979b0dd43e490cf085e46ac1718eff050a085c8828652912b2254236846b179a082454c50bd88da11ac5e64fe9894e0f2425383bd1f7e0eb27e6c69f1eaa3f3256dc2b101ce3c344eccfe90521212685e849509690b1e15886a113b20b1c09a8235045e21242cd8fc8858f0b1c2e189d920ea1a8425390b5241e01bc08386a9112a14d491180a9166d294e2a183650ada3f2c28c823493b3170c16382b10d4227641718eff15b607d24ecd23f0bd2129c2e182c700de294c91e49c9939207fc4ec4a538562069c0d2813b1d1a0f4c226839101f528f69128a53040228f291fc4a70b860b1c85a82b10d420f3c226837d01f648ec04d523da44a486a91dd1ab232a3f2428d92398a2a17ba34cc4eb09c2189a273c121024e139a163c2c721e61a628dac44d07911a66163806f01ce1a84330869905c646d477e8cff026a45267e4823495b70a1491646998d42483c16380a300de041c15886a90d32179c8a1805920de225629a914902ed1a6634c82bd020e1aa4350920f058e028c2e184a702ee2b6c7dd805911292b6e05186a1241e1a6415e8177058e09fc08386a9077a3d0c78185348d331a8490782c715b6041c354806f0b86129c34f869920de028c29a9149a4620b341648b2095b71a84163920f020e170c253869f00de1a6435480a302ee225683785358a6a080c10489aa8a6b276410089b089cf13e42739148858f225417182bd00de041c15886a10d5214d490780a302ee48dc56d82c713b148de10382031385489e24a82c30a213dce7b989b0a17b285c4e8907f14613dce10289c8936b0f6c4da4eed859a05da44ac5c3094e0ac433080e71e1a028c03781070d421aa49138285042a085c7768f7318da1b9c9078d3907aa48e43b28ef3246e125485e92310592225291cc4b5092a203a91bc8030ff241fc40a4f738a6a3dca91ac20715893dce350920f0d52028c91a923715b6276424a8f72a46f483c9188207138548d691a8adb058f0b1c0bb81ff139148d6918923383fa27420b9c53702e528f60ff8a3ca22f0f741ed8b3c95730f6c5424a5394a6081455c4535a30a14d2776c5c3094e1a7c0068013001602e40f88eed0a9e04ec88b81a6a44f170c253869f05621a84916520f88da11ac2348bf8a343081c5244bc787b62f1a7b9c2c9217901be08382b101ce170c253866104260b7c1488f0d0d3e19043239235241e01bc87c922680df129c2e190b50562448403791a1246501be07384a70cc2121478082b105be084c148912100de170c34f8f0d08b60dec71381b90c4a42ac7b9520f8426483c12652358b86129c16f869f0d42084c158922ca467170c25382df0d3e191c88f83d3079e) (ReplayFast.packedGroup 6 0x450a57fc24307ca014c03784ad15fe370c1b7921d1b75370e1218aff07ca01bc25685671b7736ec15486ad058d36ee3588117056612a405680b3174635fe69c85ca95ff090c1f2805300de12b457f836f07ca044435887730bdd2bfe2f1824307ca014c15886bf01f61f24419c37506d60e8a412c81d040e2092121c05307ca090c1578141106644ec1b748338486050415785e3063f48dc0e94243895a01bc02983e510660dbc18f803f15fe0aa4356824295ff1ac411a86770bdd20ce256806f00a6004400983e50d7e178c2b185671b76442427d8db9042e1ac41548833007e08ba419c3e500a612b403785e30ac6159c6dd86bf221236e435882d5055220cc4cc8013002213ec10b81dd004a0d0c119822f247648b43058d7f04a23e546e38dc315fd371e4c78dc39c620f6c6e08e19070e37fa57fcdc3092612cc8638765191e2bfa6e1cc0915862c026ddc01100261afc00680e909520f2476e84fb042e36e435882a905ae39d26dcc011002629161598a3ba1a61a12419c01100260f9435f80e7056203ec047803d232e0dbc2f185671066442c91d48338022004c00684a923023b747f346bf889246d22ccca3b149a291462489a88847108c24984b30eca3bcc49c90c71dee292a211c93d156a2b0c52640f9892630a2029c0f906720f0c1de83e5095a014c33d82a90d5a1afc21185e307fa12348718599058f051c16344238d7e1ab419c805b07860ef418083e50bde3ffc21146bf984a1afa211c2a905e204341fe844f091a0e9c0368fb51f5a172c77e43fd87fa462a029c0f906720cec02d83c3077a0c041f28343095a19ec15486ad24760d8421185ef106648b4914805b06c20aa401282f1021a3d5400681e703ba014a6dbce971b6e05fc0ca8de49b6f3a5c6f6817b1bed014e7188db71bae385c6f58e1d00a637d26dbcdc7018a36e46e18db700a636ea718c0c7018638f47188fc51c65014e02987768847178c211467b86720f0c1de83e500de12b435882b306ca17bc2be867b0cee00cc1fe82329aa7121c1d143fd842a0ff2437c4e310dd20ce008800f042e0ff486e848c8ee7165c2ce832e8847003c91d90f9091a462c1fec289042e0ff207cc33906760f0c1de83e500de12b41588301022203e42f784230d62173e245859f0b3a1f2407d44238222004435882b121aa122c33b82171fb903e615883010bc63ffc058800f01f1104e24483a2858f45245d140f985621ac4058848b0d0a008407d90d31aa603e2121d0a3046902c607386b100fe122c84e868480ff039c358865509161192037c06f00fe1aa47a0407f884602c403786a10b86129c3b9837507c60f2402d824308260b1c03f8efe858f170c1f184a706ea0f2402d84810cc20eb4875855f08120b1a209c4a70b860f8c69c8375079215ac7ba859921c617bc8c2857d0b1a0b8c77f904b0066173a121c5c307c6129c1ba83c900b6120433080e91c821e3453d84131eea438c1214773884602c403786a920ea179c2f483b11ebe129c33080e9016e02b40598a7b034e1dcc41981210276008c90b8203040e211a83ad101084602c403786a90b8612b408b84a71a7203a472080b7015a10bc4198ced2072482c11c921b22321ea42a786251dba41d2676c12119d9486e90d8411047148e67458234a43704ec020521588da11bc49d50758cc2084c16f869f0c82389c78390748b5f13842d7442380de1aa42568423022d44160ea81d303620a148d550a78c4a08c281ec46d08de11ac4c84f6f8c3a3dba2e7c5ab090215e2006c00d001602e2211c39b0b8639042e78c6b05ca03a405886a9094e19841d88a7b01661d1c21788b5046a48542114a7b881e40f2211c121084648aa2e7c39b0b86129c35486a10162440490d83c906ea3b7488280b3016e173c69c8e4105ca03a4330883314f63a2c85382af1e1a44cc89dc03d227548de142822ea4470f6c5dd50a7a14e487628e85ee94f720cc1e48375089a116c1b88edd1a72105430586250c3a10bc45a865309de44cc85381410ac2010403d85ef0afa29ec1ee84b70eca1d247798f87153211ac1c64a7b94aa080c53d521b8b8602cc03f8e40a28b19cc54c84cf1275441605984a71c820b948a2856d0c4a145c20983c908b6113420a5101886e02c2783c2af1e0d43e688085ee933311b42378469133143ae34a8e8ca17737741e44ced824606722e7c4a70b9e1d1c16f869e809f33b402750a5877a04ca4ecc1210a3e27642d550758022027a099c1330875276615781c9028227627e6c51d064d3bc628e8ef09ed30b7c32091f681631aa403780b11e830e6c7af43af875e04cc19f8c5906c1108e0a08a3c81af0abc886813519ee4562058c0b1076212b403786a107c612341f286a90b86129c330811701ae39042118464990f045c05b8a3c8847108c21d46f38de603f2058c0b1095a01bc354839b022d2f3624a90bb01f9247e0438083123d27267a58f2a90a30abc01e8f4081631aa403780b11ebd1cf691b89c88d2b170c253911f05be0d04323869e8163170c25380b106ea0f243508e410a9a1a5419c863f0e7a40542d087610c4e1dcc2b64761828614543d6473d80de0b9425385c301620dd41e48e410d2a02dc88f87610c7e0ce42a680ad1a721cf490580970eea17bc8ee90dc8eeb178c2b486dd074d1cf605b923c8d2b)) (q (ReplayFast.packedGroup 6 0x35c2f7857d0b3600cc0e2805b00b222541e4906f08b610ac3188dc71b6e37920e2c4a11a720abc7bd8fbb1eaa455206bc2af0bc61d8406b81d7038a0a2c1468fc49bbb04344a84dc3a47602624a8c287055e014c03784ad0d62167c4a8837507c6121c8bd8d530752188401e86dc95cb0abc05781af2052074c01d809892a30a1c256806f0d62167c32a82af00a6254408b80e709161a1407d8dd7011e10ec25084f9213608bc780900b0522048437390d305ce192c6e14951850e12b403786b10b3e1954157805301d212a405680b3020e040421d89510bde0ed46438603013206c427284ed15ca443480f88b4990f0abc0a090671bae08ba572c30509ee13b4541c64f0855254621d84f9055e03a40808f0d0952167c2f487611a7237744a89132949b0a6407a4951a21e440a499c12503a51f06235846917891dd6235846916851bc68ca87c885db06942f785af1e710a1e029806f095a0a1c17687c10d620aa408687c107c60bc40888efd12661dd437885ef0afa00ca499c13b220608e402085211f911bc667683e30eea17bc0d2906b1e12404c7aa830112650bb637886ad095a0a1c5268117020202cc05b80e90566197c02982ed0bd206940d3813b0c0613b42798f391cf63e62301c11701d204047869133087613e61fd860285db1bc435684ad050e293408b80b700a63dd404e86ad09f212dc3b286eb1286432c4a88085099e38cc71b82ed15c60c24573495195ca080c55e494392a2250c101893e92a3081c0ff895089f30f741ed911709f22eea526c2b3020e122c07d87c9219e3e840098011047219dc88546f1850e01bc25686b1021a29341ea85e70bd20694784900b095a1ac40d28059034e04ec3e48361027a0aa40868f0905e204447aa86f11dca2a0c865876f16292a0e3f7842902b625740ff8948949b12b403786b1055237b402980a314991bc690786f0949b12b4358810d241e3dd437184b70ec61d9477786eb1de629348658afd010a2cd471b8af706122c1a526c4ad0d6204440868a439fba26a64c7907f13451b8e1ee83db14123f3c5f54287895a01bc02982870f821ac41f182a902223bf4521857d0066178c08682f109ce028c54186e3096e1d8c3b28eef0dd63f9c8658a4d0f8a26a2541c3e306ea36dc21d8f0909423d5469c83c91267154486e46e387ba2a3449986e3147d290e1f18375075243e435f47c187c639b2143c0530f820a1a489c4b702ee1d944df8c8f12251f061ea80a300de12b43e086ad0a6a321a424d07d0e8e3d5a29ac2b3020e122c07d807b096e1d9c36a87631dde03244248a830a6a081c2348a4295072a0c3e28f7290930824102806315c51f0605184ad0d6204340888fde8de31bac37887650f8221227efd20f096e1d8c3b28eef0dd63f7c7f390b315fa2cd45254fe7927a1f144894fdf840a3f7457e8b3516293f7648a87c5129905be051816f1355295e0ff8a5f231e295a4d5d20f096e1d8c7778db71bca1f144d581ff135105be02c816e9f9f0b440bb4287850e1ab42568fcf190d37766ee856d0a861afa7e7c2b3020e122c07d8ed5234a1f24867827d050a46540f88fd90cee15142f74f9588d611a41048a908ac307040814287895a01bc35882a905e2043408882870bde15f42d78e9704660a141098f951fb20034844856114922ac437189389f8b10ec85284a121750a1e256806f0d62014c088848d05522bfc14382891bb93d060c381891be9377621d90a50942464c1e481c51bb92ae61ee8ab882df05bc2758f409eeb3a2c1938f638a4208d27a0c05902de41f42708213208539b615984871cda45ec2ce90c89e0f084c45a825103363cac1184efda4763ed274bc51b1fbe16aa6f6d23b0f912bfe4c4856d046613ac31349898a2a146411847958bc60e8c0f3c5170db9014e029856b1a0e079a3b9c46d08d22f4a33dc63917b10ef64bf8085179d079e029856b07ca17bc2be803300de079c1b783bd0d5a06940d38e9306ea0f2422b848f09523c2408882a901460bc414882131332163625987651de61bac3b18eef07861f141fec927218e27421e1c3c301fe099c164867317710f0e4ea90b312550ef61f280530ad6079c1b785ef00de12b435887950ee5079e029856b07ca17bc2be8033095a0c041de83c3067619ec15486ad19da06941fe858d21ba21447aa81e71cf5214616982d51d190ff619c82a907fa0444246483388de11ac23489888f2b04ec0d34243807e2142029c05307ca090c57f879506de17bc80a8fce8f2b1e543568aff04860f94029806f0bc637b435f810d106626640518fab205210cc73ace310ec61d9477786eb1bee1f1471eca1714622cd44934e31896612dc24a849107b6284a6fbc7631dde2d8460c8d89146537b608887949bcb298477689c09b8f124c6148ca7059e0b2c4eb479595fe0abc12183e500a61afc03784ad0d62167c34286211b8e0dbc197837522361e541e44dc7895a01bc35882af0b3e0f9435f86850c36188432a85631bae371c6f28ded00da3f5404c4ded855e075c814827f051606cc783915314f9379615782ff065e0dd41e484591e0e09fc0e981211879371e15786bf0d0a375c7b1911b0146041c6e34dd7855e45026e3c0e7055e426c117900b0522048415e90d31b8e11ac23488d49b8f05dc4074dc3855e39f41298dbb80b2) (ReplayFast.packedGroup 6 0x341c3d88db7078a171c2f0811701d2441c8bd90670726035c30143c3824224ca18cc2af03a6437c0eb407f80fe1ac2039c48b0d09005e00b80530b7216fc2e385e10bb201bc8cc8073077e12b435882a905e204340b78437078625048b78321081105be312861d14f9005e02980730b7216fc1e285c70bc217742ec806f002e0aa435682f1063204448b8816f12820e9c7aa8a7d0a4a3d8a0b7d171001a01cc1c9816f005a34f4204cf5514f905be3d88db7157205ba1c9c36f1d263d8c1974319821a005a080c36f05fe0c6c27d401780a60f1c2dc85bf077e171c2ec806f095a1ac41598101002e045c03fc07f09160c1451d4101895a01bc35882b30caa014c03985c70bba1e547c88a5281930b140f5405380a60e4c06483e30bce0404572876100de12b42b34101872603242f48d070bce0f8c1ea80530ec20abc080806f228601646db840b014612dc3b18eef1bca1f144de412fa32a3eaa064c05307261d84157806f095a1ac420481af19fe0b540f880c906ea168480a916f03a6151418c8d7e8193014c08084ad07261d8403786b1081202d416a8553035e07c40ee82e9055e06ec0518221207a2b942f1858f1a0e157c0e8822f00f63eac1098025007a3c941b786e3020612dc3b386d5019206241058713025d157e2be8033035e07c405780b5085e10dc3d483b11d7e13b44ec4553a09606bc0f88cff055e039c1c691bf1eaa154c2f181cf1a0e44ac11784ed1745154e2f781d30a8a408461e840f86020ec2204c393095a014c3b0806f0d6210242f18d070afa168408080a305e2103c21b84291b6e01644244429a07a2ae46f284b70ec61d9477786eb1de63f9c3e29145054e26fa207c4ad00a60e4c3b0806f0d620bc420485e31a0e16842be8101002e0e348078fad0c16187400c805b00b2225483c8db70aa619442168ab9096e1d947798f87156110261c980530ec201bc15781012286016c35f840906ea446c8b784d5063201ec02c80a320de103c1ee84b70ec61d943b38eef0dd61b540648063242a3f9c6f2876f0f8a26fa207caa5167e3bb45064409895a1d8403786b10146044481e842f1ce90ec622b846107910e4e080805300de0e4c1f183e5076e179c1d89199014612b435882a9081202d416a83c30c3a044404e8361085e29ec57082891f5e09440b2864c881711b42358a988787028c378838d07851026867838d095a466435882a901460bc41e186250c3a102c2078ae10ebe084c45a914b14f90f0e119821315c10e4e0808053014601bc25684290bde15f41c983c3022e0aa435682f1086e10bc3e48375090210242af828503e21ea41ba83c9091e35ac2c6455f890208cc208855f23563ed2204c213190608bc76a86ff07490f0e2f7838d0ace188c2ce86f0872712b40378053085217bc2be80330202028c2e7811722e20aa435682f1086e10bc3e4837509020e94204841104660a241098393091e2bdc25b87630eca3bbc3758ef3078635ae236846f13450f0e1e187c513a242cc4934af787ba2a942598b3f0ec61d940ff80c51dde1bac7ee876f15ed2a96236846f13091f262d78ae104260944119861d0c99173e00685ef0562173c2b3c1110d6110a6256806f00a6178c8cc86b108520dd424084d522de0c8c0888fb4885312b403780530bc6466435882f1055204040518aa5221210a42b387c9219a2b823e4d1930ada15142a08f5915c1159e825838d23261bc43e4861d002646ac27d8285225910a62b185671b222e8c119861d233e10a25d1c28504263f62552c4ad00de014c2f191990d620bc415481010146433c1c68aa50ad62b8410988b5033608ba570d03d0dc612dc3b187651dde1bac7798950954b014c08084ad219e0e348c985e3233240f4006806f0d620aa40519027174608d414282170c16402c53e856308461b8c7a0810293bb0f6c1ee8980925b003c10a8ba2871b0ac4890410180a601bc2568d6b02010dc63ea8c8f10cd0406256806f154a17bc5708101016602dc0298aa5095234e44ee88491b6e17bc2be80ad01d237b455c84b70eca1d247798e3305521ab4084903d125a371c03d809923564654144860b14f63e1c1b8838d1531371e6ee922b0282371c2088234925b12dc3b28ef30dd624b2719c4ad00de02dc3588761147937b621b80529bbb048409281d09b8f05040204d6b8bce295a570c59d1485277667689dd034d2a96029806f095a178c52bd199148704343584a418132050482391aa93bb04ec9154951a07a290c85989d102ee1f141648ae0925b209c4a88a4114962cd4496495194ae26a2413c20504022b12411c2171edd1e560748d6a8ec3167c8cc428793ba064c0cb8d3a81af209c101882280a70a1c029895101ae0f8c2d090150d5a0abc1788aa50ec21e540d78f1903a615146bfc1350ad91e561f190150b420dd400691430f2a016c35f4aa587c640541ba82af095202dc05680b31a720f2455281350ad206747838e8c954b40542a185a1055e43e42b6923b0b962a9206bc9510d5a0a1c15784ad1bba044424680d7076e179c1d88ae522b2075c2cdc2850516462a06bc9510222014c14382af0d5a0bc425680d7016a02bc0d78dc303a20d840a08f55087648a42508d7e838b1b2c3e240d79bba25440889159095a1ab42468287055e139c178920f00a6028c037843b0942))) (q (q (ReplayFast.packedGroup 6 0x1bac81e831f0b3227441688f4f0049033677986eb207a0c7c1b8400980fe014c00b806f079e0f541f183e50bce12dc3b187651dde1f0c0b782a90d5a0bc408883af085e002438c80cd1b6e22d44de849507e2118e05490e687e329645308c4914a103363ca8e8b02861ea44ad83c1082a18746eb85350a9e3d5c81e84b70eca1bac71e84b70eca03341f880a9059a244a1f8c02514c1033610087651bee00964ae8c8f16aa3124594400987fe3bcc3758221125a118c09187a912b60f04389860b0c4a187429a852909da153c7ab89510b1a077486c81670046009481e8ef30dd60c7c4e880e5092a029c05285990cba0b448468c95179a002438b85730b661e4436b871112923fcc897400985fa17ec066841907e22164004459996022c6459a894c8b1b40f441384228a6b19347ab817102da442427a4463a07a36dc45a831f0b310ebe0b7811105e21ab415483cf0bce0f941f183d5095a01fc029801700de10ec273848d094213e4689853508c6321c3ca8143075e0f4c02f8e2c875f0f8c1d7833d0cc619e229ac4a10a6a0f04215922d0a9e084c4054535867a26a2231d03d096e1d9477986eb1b6e07cc4de89ab063e02a451b416f879e0f5425b87630f86179c1f283e3095a01fc029801700de045c358865505624664245843b01f61b5425083af0c42186c68983c1085605bc1e1808f0cf22b6c2a7805e82df18c4256811709161b54310919902de14d413e8285016207d42a78db7126648944d84429815229821e7c4ad00fe014c00b806f079a3a1c7f785ef0afa19dc15486ad05e20444497837b085e1ea46db81f3116a48544de849509661d9477983cf202a1c4c214860b01523e1c52f43cfa42a16321bdc3cf0afa00cc78683cd06023a1c21d813309f20cfc1bd837d06ea118c6e189d91f9a0102497c017079e12b4037807f1d0e014c2f78677055215f401982f11e1a044435683cd06020cec21b8339135224bc83c82171eaa072411749a98e3e3c945d18979a45a0942497c9991b6e07cc45a858d937a166424a90c70b1a02a44974677822e1ac415880fb0cee468a499c0a9192a29822a1cced0ad9014e00b8f3306ca150c18085e91fde3a1c2f1807f00de12b48c980b10ada033c676805305521ab41788111046608bc8818135033622d4231843b0f4e10441dd8fd511372b843afc0bd017603046e044638602340c19f8e2c80a717a479983651d0e178c08b84630d620ac407d80532332128421d4463855e17a42f18f331d0e0f3c1e183010a861ac43af8a450516118a1e7c45708c20f3a3afc5e90bba3a1c2a185e306021d7c8728a44912b0abc424c121024e08ba229c0c7018a36d21e0c453245d0eee00a800b012d00861e083bb00411f2688489788f5b056444d46f38de612d2371c55109f5154e24a86e90dd63bbc3b2840981fe030425a416f856205ba058c12701610e861d08ef081630a1410b8c0280ff154c03f85d90b7216fc2f085dd0952005c03784ad1a0e10243ce810d0161102615785d9078616e42df83010812434c5214409855e0f0c3d6823302861022194cdf1068e37ca121c243065119e627d81b31879154e00b807f00de12b437184a9216a154c1e983cd06fa179c52182af0ec210ec0838f5d1482405a2a9c10d095242d407486550d621d842cf875f087617bc1d786790aa51e5615791048ebf167c15785e90a860f3c1e1844d06f6035a371c017095242d403f806f095a0f9462e83cf089a11841bd837d021a0abc25480e90d62167c06b8db91bba041c04c407f80de12b403f86e30bb2295a371c10d002e12a485a86e300fe01bc25686b12332188c24185e7079e116c389d23908291b8e03f801700de12b408686e28de3048411746e387ca12a435891990c46120c2ec83cf079a116c1af841480ff005c03784ad00fe043435886770aa51b5615986848c07413c3e545cf96ca12d22cdd0650ec5163e0ff8af08acf124c83b455f8406081c5644553a1ea3f6a204c2171a3501fe086807e863f42cc4d4407f863e01fc2f481a519da17841f284a901d2005c03784ad0d621954635840907a610ec226837b01ae153c85b44099f723a3218fc10d18d628f20b7ced501f501fe00b806f095a01fc676816f0bba16fc2dc81a5021a12a407486b10caa035c3ce805d1eed05be03f8ced095203a400b806f095a0f3c1e685ef089a11841bd85431486035e159816e80ff043403f40b1895a1ac4159865501d23c0434286210c36441c7cb8db7106d01fe06b85c71479008635882b300fe008405840d78952005c1e783cd0bde1134230837b021a150c25480e900de12b435882b301ad0c6615985b90b7e0dd4243917b1aa6458c6dc86dc82df441c34240d78d0a441c0928d631479014e85a85e9079e0f341bd837d0a8636e404d401780a617642e385bf0b72005c15780d7063205bc3d6814314fa085c1194319821a12b403780530bb2035c8cc86b081af014c03785d90bba17842e385bf0b72005c06b86ad1a0e1ec46db811113320abc1e183c7078a0efc05182f1021a0c642a9831f055e050c7318a7d07460e9c22884088aa7040410b8de50466124c30584b30ec61d9477790b91de63f9c77b89be86330abc2568319091a166a204c1c71ea9035e256806f00a617641df85bf0b720f1c00b82af078601fc32a86b10bba) (ReplayFast.packedGroup 6 0x314c62d84d10ef61de41968f270f1e073c62b83b318960e8c1c083110496161c30a8b7e8497197c60286150b022b3a0e7cc4f18a616b4295856f0bde0ed47f18c2a80cb092c2c8819b00ca313c2978c3f0666310c0e78c4b06261d043c0876b18a6179c631431380ca30cc12585910336019462780550e35073e2c8819b00ca313c281824b0a5e05d46728ce10ef61de46138f271f0a0c4c0e7851f18a5073e29786650cbe1c6c189800118a60e5c0e7885886671644198866508c2198c22b82ff0a4a3e5c1e4803f84f60a241b3803e849716440cd8065189e0cc413d828906860d1c7c68c43189600fe01f8e6280cb0cc42c8819b04f60a24413806506860d342118e631afa00fe2088233007d01962c8819b104e012c12587430da601940138cd084970ccc2bb852904950cce2c8819b104e012c6a8802b066601960ba80648667012c3668f8506663fd46cd433380961f4c20b8332912b4064032485986fe16aa413c34f0a5e012c0ba8fb69017012c7f047d38cc619842a7864c8f930d1c286479d8a060d547fc4721993e0cd4390403f807e325a390cd851aca0f14654403f807e0a3413d87208ebb13fc2808da51b0e0d746b9405180a235a41da80bd195901463dc80510f3a365a390c75d0e42075a3ddc7b91b2d1eb629280c3190241043d2c0c71af91e761dc8cac8f2b16646bc476986a6359438cc5e91af11c4e2f48c628df71994331830123a91bc63328461051e115c2278d5d1a920c042bc46d79fa23fea36ac0cd1cc51b0620886268cef0ed465846579a3a345468c835d1a49180e02487688bf70ecc62b45cd86aa3f4a022c049060219943318661024215dc27d84fd0b9a17ec2e5804519d117ee33186610bf5173633186610b9a17ee2e58d9a8b9b198c33083551aba172e21386568b730d3c1aa8d488b473e1438d459b89fe15622c8c1a50aca16422cccd610692318a2c8c12105120a0c12681a50a32163433286630aee13ec0d2830105120a0c126856b0b2216642cd8c5f1aea0d246ae459b914608fc1228cda8b3330ec68c83491a29164622b845d060210ac1448283049a198444b88c9119e18e46a18d2d047a33a22c6c6630cc22d422bbc6650cc6048417f852509f5053e0f0856f029d139e2738d110d8234c2273c3010cca198c09084e709f614a42a48f3b1eca356229acda10a763552273c51f0a46139c2988e671a55139e3b58fc11b4910a62ec8d60884735a46a88349189d0c4e1a283810a123e74000831282f308a40bc43f186ea3d421e7c1c103121bea098c53d1f3500c61c3803102621e921d7ced120ed0ea6249860320ed0e4e24985ce872309fc17a437b855a19fa1bbc21718a90dc615686ad0d050d7e2c88376863f168c30f8684863b32ac30a87ba81e70a7c0794307859e03e20c8c191060d0a2e2e6910884f30a2c019857d04f2075a18cd04b0fa50b0624490c882df126c85c416d85962c82010c299004104ce07591ea820304044438eed1035040605882d101af0b3c3fd40b18926166c259408b858a0b0415f8b2a80ff0a94338407793e231fc50340219e0a03d200bc493092a12445144009801201bc256801700ee0ac42dc85bf0bc21764358848b0daa03ec6dc86210c3613d4010808b21ae172c3788a44804316fc2ec86b10b72122c6dc82b101f6195407385e10bba008425080d7003a225404d40218d62122c6dc9199087600841c940778222005e00485bf0b8e17842ee85d90b5a01fc00b806f095a02c40808077094210bc31786b113320cfc0b78f391b6e06944de849509661d8c3e1908d0852379203bc07f095a01dc08b410186ea16e42df82b32332354c243831905fe0c741d48a45003a0f0c04b40cd882208ca03bc009019a1ab415480b10b7e171c2ee807f00de0bc403b8d0702da36dc90a831e80ef00242dc85bf0b8e17842ee85d900fe005c03784ad128204cc4cc84e7087601dc119821702023a346db81a5063f26f41f882ed81523bb203bc9990c160bb469e81a50c4e3a347aa879d00ed0bb60b68db7084504ce1ba85c7090245bc03b90d708220c847aa91891a3502c603f84ad022e00242e385e10bba176403f806f0d5a04cc2178433016105be21782a904260b4c4bc40b185520bc4058821312f102c62d6816f1a0e41a46db89bd157212dc3b187650f86423449e80b1156905be04e889a82671ab400485c70bc2177403f806f0265033615482d3019904ee24a8f88826740f415485ad1c620bc43b187651dde1f0c3758ef3019a04cc68390691b6e26f41f8908d01523792099c09d0ebe2542066c21304a23f1c11940b18dd61dbc03d82af03ae0a146474053991e1dbc1428eea804b12541688c28801312b4029801700de00248ee8d07034e069409d802501ce0ac408886b10caa122c07d80b1019a0f342f783010aa2469a066c3e5072210ec09984a107a502c62179199086e179c3d483cc804b002402984ad00fe069c09d81a51a7a341c8ee8017022e0aa435682f1004a02c41e685ef0602154402e8c2506f63fc40668e8706be0dd486e83a50aee3d52066c5ef1a0e3a5c83682ec81630f942f3843b094213e468987ad016242dc7ab8e8c816348b42a780b0804b01bc21784370f520f344ad83c107aa0f8c2f38713096e187411687630eca3bbc012815f2389009606687c91de6)) (q (ReplayFast.packedGroup 6 0xac1a08129019a00fc264850107aa19541f482e9050e14bc2ad877d0e2a197c3308aab152e2acc558846d092610fc183820a80ab00ac1a083d5019a197c330805509922fbc5f98bf10a5e11b424984af0ec61d943e18ef30d1e1a3413382cf0ce615bc7a6855680ab04a489b802b00621404297860b019a15743bd8f2706d900ae1a081291b363544331866102921384326841719c6313c02a80cd00560a1c44a4149868204a46cd80311a763544305803f0cca198c13d844f051211740908233082a33440a482290802004c53384fb189e153c0c08d2080630d0409481851a7636646cd8031066e34840c08c4e866f197c29186630ab100c60c281291b32197c29186630682366c31383371b26484c01f8d51019a0ffc66880350a120c5439b87150e663e1413d82891b3a132432a85e105d2365c018839f190232b476a81bb041607740f091351a410cde2f38d9c830b061428184ff072d061619b877b0ef21e047938f8504aa06146ad8c5b0a7314bc66941859f0a03340c285391992310c02587048b0f3e143328663105213ec2a78f671a2914e629180cd0cc6197c31383ff062a000438d43378a5e033429c855b030b148c2978341019a198c32f85871a8634c466280350c4e0ffc18a87331f0a06143e98cdb082e015419b41859a22061461f45878332060c61d85230cc6197c62f85598c4e10bc3e94539819a39e46a044df951a2a1c30a8a6286830d04094803f09be34ec318833108ae0a0c144845d19c610ac128841b048229ca26fc129050d0d0626f8129050e033401f866106820f945474341819a14e479d87791f0a0d046698c62868314e40668f3b0ef23e143a985590d120f5417c85e70992161c0668f3b0ef6140c01f866304f6196432f86610512308c62980310682309c62d803b0a460524617922907fe3de22c3c5391015156667585e119cd137e6988d610252354429c80cd0bce35543b587791f0a1d4c66e43418ade17e439c811d023e2104418883b0d160d021b6cdb11ac21f2466c43418cd219ac03ec07d095d04a61b68713068200fc28c85df019a19941468663050604842f484df105213ec2a281f1025234ba26fc5e909be151427ec17d1a5d137e28c80cd0cca198c13d8283024213ec17a820911490d062ef85e91b5904a60f08a54819b0d0c1a080cd1d1604a426f85e90b31137e26f834d0692353226fcc4b068a310a094c343019a3a2c0948341188e1da46a440cd868204a41a180cd1cc6137c1aec03f08c2113c1d28151074503361a0803f04f60a241ae91c3019a0d0401f835d02a204a4230844f0746137e2f4879486bb00fc230844f06ba1bfc1d285e507550d76146827b0e7d0d061a08129068600fc13d828908461b5477d434182520d0c01f83331df6398c199827b05120332199c5b9188e0d1c62141559f1a312c1a78d6482530554094824b0666354412587ac866704a41a183570682065c1808331007e1994230828f08ae113c09083330dfe149477d85771d16398c0dd83110af20884294854906fe0ffc26f835d1b5610446d485f90c2e1e7c55b435d8aee14a42ac80491d160dfc01f86ff03761dec3bc832d0e5e32bc80683310e420d7433b44df8cae34a42b791570b350cce01f8d4d09be356c1998d151e4a1ea411d83b3082e109c6ac8d5d0a5615642fc863c866714c41d98d590ab21de43978caf0665137e1808331007e1994230828f08ae0a0c22782890242148c18885790de2093c69883171a290d060948331068613fc1a08d4d072f35542f38d608683398c208875c862f08fc53b41558252092c1a1803f189e310c37f8e8b02aa13fc2d08c5282ab04840948c430a4a0c4461d84570602113c3328461051e15e462f824b189e0d0c73183ff0aee14a401f8efb0442104462d85f90c2e1e7c3bd817f0ab104a609086630cca0c040aa84fb0a520c44094835106aa140c6258c3b076a30ac0bf8fd1193d0c4e62b8c3b051a0a0c0f8817f04790556094835106aa0d0c62585230a3e140c17b828305120ed4189804300ba30cc61d8c5318b630ac29883b318ae15bc0f2815518be09340364155823617e412284df0e1a0552189c4e10682105c1d983b50a46147c28182f718a6316c6158c57084e30cc62f804d0bf200141208c3e8253092c0948c4e8497048428c86fa847b07845284129868634ec01f82830512338c0328d21049a08f40c0803f14ed01b633186610a9a172a032cf25062e1ea201fc28d05060a242c8819b00da0d0c01f85510f5215dc094824b189e0d4c0328d7c84970d0c3d4828d05060a241aa835100ca312a094c3430f520a341418289188635441ab8d4d00cb3cd42138128807f01b403285910336311c6b4835706aa359401f8d48839f17846bc406d80da01942c881cf033635a4125817509a21e0412a813f8626337a036c24b039e16440cd817505121174090830100ba0c44291813f072e030c05e8c8100da32b21cbc301018602f41cb828908ba323465b806d80da3fb21cbc4d10ef61e0479382550a1a32f4189c0470b99092e189824b039e01946a48d4d017a0cce1da8ca08627092c032859102421494188803f1ac905e62fc81788623199433183010dc5092e06381cf80ca16440cd81750cca1184331844f0242313c62383010aa215dc27d8c4309fa147c2918139027a) (ReplayFast.packedGroup 6 0x47408f86c280ab015447e805701b3132c26684bb098a36346c78f0080ab015c25b805501b2233417f87650dd63bcc3b7878b00f615f41ef405580aa073c3b2820b8dd63bcc3b783870f15073e02b84b681b3015c25b8055119a1d9406c843711a9052604286ec80ab015c02a88fd02921dbc0ccc6eb030b1d9425b41498602015c17f81491d7601ec04288df074e1764809417f86020bfc76c414987ca233202ac05505fe3aec6a68d4b02fd015e466843911fa11ec02b81430eca10cc0a44057830a1d9402b41858dd63bcc1ea82ff03071dbc03d878b0afa0e9c46f405788720f5423d830111fa237c25984950926203c02b890a829305242594181858a0bba0bfc4bf098e3c020a4c4930922123c1ea83010606033447c4143854e1bac779911d0edd04fe1ed880282630e0c1c0870081b31bac7798de308023bda066c5c30791015e2e18cfc80ab132426082ff1abe358425e8f0080a3142c1e7403f808e00a436740318c4641b2015c03f00563bec13d828900620d9c36a4031806201540288d8680ab00ac29286630cbe1b02028c02b007e3bec13d828920ad00c6018802b0aee149417f803f0cca118414784570506113c1448121018e311c61f824b062215e42a48c4f1876093c022cc5f047e0c4a018c33107aa199401582ff0cc614941a0802b0aee00c4063833107aa03646274031819a00c40638c3b18ae05fc3dc4031818e00ac2bb8547019a30ec62f80570eee30fa015c02b018e00c2015c03107aa00ac022824b076217746bc40458056311c018803f024201146278c531886054428f8055184e0c442958051187501561808031007e1994331812102a2147c18884fb0a5215246448d2900a305fc670404580620f541ae803f18860e041438a96806b0e140e1900c806300ac01a8031189e092c6234031806a00c401580451ad200ac38c4045849600d401880cd007e0a34141804500aa01446904045849605f40988d20806b04fc0188035005617ec0224035827e00c401a802b008b073c6b84035827e00c401a84ff07660d8c2aa80cd007e0a0c1448d3f0332050c032824d19ce34a453882410089050e2a8854d1a52180c6d5413f806204fc295803509fe033401f828d0506050c62181970ab61de4397814900aa34520a4c1e10449050e0668555050e14ec3bc878f006204fc29580350ade00fc0a185b303ba078438f8c3a828700fc0668031006a14ec09f80bd0ef21e3c295856f051a0a0c2d983b51e6a078438f8c9a827f00ac0668d49028614ec3c08255027e311a0a1c02b032a34ca01ac02b006a35b42f38d78806b00fc12580351b26054464080c3189d00d61d9803f051a0a0c01a8055025305fc0944035819a048401a85350a3e0c4427340358ef21cbc09080351b42147c1888d29193e0ed465a40358ef21cbc01a8131807e046e146828300ab3cd438f4035806a179c69281e1044a314a01acd2f03c208946314031805635941258d7d1a6e06540188d871a9a0334268877b1e4e14346664031805635941258d7d0602353433284610cc60a3c22b844f0242148c188857909f614a46c58d1d0a0634dc0c186d7189500ae01a802b00aa35f40188197189501560158331076200d401585dd1b1d00d6018803f006a01542ee80c119761ec427e8c6280ab00d4018803f0236030402a411b806a00ac198846108ae0f2c018803f0f62046c094c1971875046e0bf803080ab32b43d88d2102f634ea01ac33100560ec2018c02b006200d46aa842900a900d6015803106ba033401f86650cc6197c33081210afa00d46a8852f09fe156c3bc812910522a345428585147e17bc09885871f2e357408d8d148263033401f844f0cbe11742918143082a137c6ad4129806a00ac198836e82373e1439782f902363df409886350c721ad455a857f153500d6018802b0069036629f83b0806b0cc46b085dd076100c6015835d007e03640c281290a3203642848031006a00ac066803f024205240c083ff062a1cec369900718950606331865f0c4d05263328663089e117420a8d8715161004416818082530364018803500560d74066803f089e11740948523082a0524297820b2076361a105cf811e36355a0a4cd7d1b320e042008a90825303642848031006a00ac06686630cbe0524297855b1ef21dec1ff84011e4e3e04094414981b200ac1ae8331019a00fc6be838106de2a1206cc03100560334331865f01b2360428f81491afa14bc7bc83ff080204a63138d8681b300c4015835d01b20cdc1058129007e0e0c54884011b4a01542eb8d98841714bc670803101b20cdc29780cd2076082a19bc6630cbe148c31340d9806200ac066844f08ba105419b845708c20cc41e4812108ae198c2308665007e0334198852306da0f2c3d8803f0506198414480d9154e2acc3188639049e29da1b6c42d105213ec2df83c886833e5c1d840d9819a00fc06c81510682031464843418cc619843d987d30c9a34842a387ba81b319846c987b301b10cde1ff852f1ef1082e01f8da502a23232094c03f025205440638c52830b0e0454b41818ac613ea0a4c5e31b1d04a60638c2680ab0cc41d8403180563334018835d007e2a5a018c03f07020e0c66a815118d100ae0158031019a01540948c630a5e3f043bc8f850a723582094c055025244da02ac0550062))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc168876512223bcc1124143800213cc27285f30bde1ab42d540d782220c52017c02f07c6050a017c14309e6197c27285ab04ce00bc189802b0cbe0a1c0d380d6862709ec14185e905e900be01785e91b4d00be17f8d55060235b40008d93068e00ba133c013003e026a125c6c50ce5062e01585608287000420740d9851a152204bc34b0495013e00084cb012d00d6451890b0c7223d2000c00111fa044c00088fd006a11f41f580d90b420bfc181919d074900d60c58313006a050c471403586c6062c00088fd09e6139400982ff003e131425d809904ce16ac0278f01010a0bfc01a8c85070231da1b1c18b000223f4009801f0626131425d809904ce1fc427984e505fe16ac3ea804f0b0a021c6428f00862700041f388fc84cf00641b08f0104f60a3401581d08317000447e84bb098a0064009801f0cbe4184780809f06c1035e415883f0b0a207a01bc8e7010a1fca01ac4cb18f631f426284bb1e0100062d68001006a062c06b8401019216b40008035031600dc06b8401115a1f7c24981eb096a099c29440d7820e062c01a84930b5a12dc2e387630f86035a01bc18b006a00042d6803681af423406b8690831700041ed85c710e2062c10188ac83170f6c00080350b8e21c42d68493059e1a443e586f7204604fc08485ad006a0f6c00085c710e20b3c20080b0830b0f6c1ee88c6806b03340c588c5006a1ab40c24035819a000447383db019a062c4628001006a004c00f83131c7e044404c4313819a00d40c588c50002239c00c801f0176021473087f30212333a0c5c5c7019a080c443418582220a3a01ac0cd121616b400083d5006a00de08681110a0100d600083d5019a16b446f88bd121611ac0644001806a0dfc180830305fe061425e848907c6104c1d285d91d763b24767853b0a5e140c01b810302a205d479d8f1d0ef200042d14185830a0c4c2f084de830b00d406685ad051e1fbc237805503d61494168810d0851040670385571c2900de281803703163c7201ac30305fe0f5418980350746104c066828f08ce16b408080550b8e0d8c3eb41018b5a171c1b18884806b00d42d0857d07aa0c4c06685ad0ab2244423685c7030a04022acc5590f961bdc2ad88152046171c442455b8ab21f2c37b87c71de611b433982a50ff2408c2e388468ab3124c2d6908d0d220b3c2e387fa806b0f54189857d0b4200d42ac81090aba156c43382071181156e236855b0ce515761ea83130afa168401a8559021203343da87c30aba21a446281fd0cde221a2aec5ad09261a4416282cf0b8e21b22adc29b054a21322acc0cd0b5a1fcc3f887d5092611b415285c70ce61f5c3da82cf20c900d62d083d5062612b401a80cd1222219c24990c68aaf0d1c71245498056074a29dc30105fe3aec76483471d9d14e685790ac88470ccc21145358546070c07a45299b061d92147c28f1221149646080c912211466249849510351436015828d04f6074a285c2ad228d1406200849303d612d413382d10eca1f3c6c1880289a30c04182842a898f11bc23487e2897f0d3c6ff44bd86060bfc2ef85d708250d9e258874b0ecd0336268836709a2198406684a70979033625f84d1019a041c40740cd898e0c0418184a70b860f4c06680a307aa489a27fc38f05dd13f6865886689cf01bc87644df8a5a475a268c3150d42131c17484ad0142045a214c4290f9d131e25385c3186a22f2260c59d210112fe236846b11c512f607384891e0110a602a8814819b0c0418184a701991006237846b0fc10f7e15b859f0cfd0f3e15b90528627121c189439fa3721d642034367894e0d9a1cbc4e509ee18a4316838789060e16356859f211d0e0e356873086db0ae407d432986520d3c1aa8e9a86cf197c073848b1e010d8e16780b086bb0b1407c43438fb61fcc63f87e486831d947798caa866f0f6c25a43158fde0154483431386060bfc850428f80aa1fca112c8e720fe21a2017c02b1a0a364c6d0802f1909061640d80a9110d060e16a8f18828701543f04131892a0b2437940d988fa435a04bc49d1a71015602a8035012e0c04181830501b2133425d84c5068a35dc6bc8464812f0bfc26684bb098a35846af8f00806b050c0ba805501de0c04112818306a604c41a283511c2a382c2ee85e31c1e383428480351bb600dc0e08f830dfa403201ac50906020d4c1a883451c16311c62281750032004c8108de9216214dc01a87850e5e1e1c6ea40358602004c00f8035201a36fc0dd8096830708940c2818311f9082e1aa8c3883070bfc25b87650dd63bcc1058182844b061417f82251bfe23f425b87650dd6030c3b7424b86ae37f2112c30105fe08940638dfc844b015417f834d1c0e01541a5834d05fe380402a8185069a11ec2ee822500f61dbc375876511fa12cc2478d38844b0bfc0628dbc8287061402a8143068613b4272830105fe092c6ff8e09068e0892125c34309da1394180824b068a0d442b68e0a84970d0c27684e506020bfc6fe834b0ada38020a1c18500aa0d0c27684e506020bfc12581430eca12dc1a9834d06ae15b4757414380aa0bfc3758ef302861dbc3c5807b0afa0e9c031882a849701540318834828701541a184ed09ca0c0417f814304163ab41a782258ada3aca0c2c18511f9073e10982af20e106161f183d5030a1bac59a88de80af) (ReplayFast.packedGroup 6 0x1b4406c4051838631ba021c5dd0bd20ec201fcc63007e010c6ce805100da00ac0c88d0e80a336cc0218d9d007e318c0158d0f032235e402881a71e4901466a2802b1a1e318c0c68d2f03460c5a021c03f008616346d940439a8a01a401f802b04f60a2402a823116d60904675403f98c600fc6ce8043024601746bc83110056343c6a28029031a08ec36c8db10a4235841aa851b1b4e33ac0238050807f01746bc803f05060a24649405d8002010c0918d450056343c332828d0cc609ec144805d1b3a151427d85150a2e144c4c48db10b32369c0e9822703822b3202ec02b1a1e0644631404385060a24126403f85060a2401f824d007e35140158d0f18c60634332866308ae0a0c02c815d00ba05a40b18cbb020a35e427a80431b3a0d3c52a80a91365010e6a2802b1a1e318c0c6827b0512145428b89891b6216641138a62807f35140158d0f18c60634332866308ae117401f805d1af233ac0218db30856090420d8a73173a05842cc834f09ea145c6ce40438cc619848b4403f807e36cc021806d80da35e2021cd2f1a8a00ac6878c63031a14f4021870b017d010e697853d007e36cc6a2802b1a1e318c0c680291e8e010c6d8850f0df21cbc05fc78719d5010e32f86611e2e3fac2c683ff1ac21e746ce403f9a8a00ac6878c63031a00a469780431f461c1c381850f1b621c2c12a823f19d600fc0668d79067e02fa066cfeb0b3102fe6758d2f008600ac687802902320a3422b828300b632ec08280bf1b1e0ecc6d681f903ca21ac4eb8b2301b6029435e40558056198c13d865f05120152034c02b1a1e198c32f8221044e2da46d84055845e2da2027c2c3053211bc2a980f4806b170c3c6402f850a09dc11740138002054c1b04001809e23f40668013000218c406b400180aa00044854013805e203c48580350003329c051890b009e23f4009802f0a3241dc3e5872700020c0425b83d5079900d601a84ed09ee193406888cd0026242c02788fd00020f7425b87631dde1f1481180a310fe095c03440d180260f940bf8069841220e202ac02f101d00de23484b2805f00bc0838314805f00bc074865f0906454a017c013020e043c133828f006e0b1447e84c718ca03e43b1876d0c621f0c364802f06860b747ab87d9052a0bbc12f82030fa2427c3eb402f820e043c133828f006e23f4263801318ca1d9437587630f8600bc074805501a246e4034888b11ee431c10182090cbe217443b882f221e4492068c02f002600040a190c70406082442b887523e620b2034c107021e099c147803711fa131c00982c501f218cc63287630f8631fc017876d0d9206043b286eb053203d477180b10cba0fbc8dc80d121b615cc03480130532038c86382030412098c38e81ad04221b6a01bc8fd098e23e43f988fd006e3c8c3cb428f84ce041c08788fd098e004c1808305094a10ac31882f30ec61d943e186eb0ace00de3f988fd00260a6401b80f484cf043c1334013802622f2077c7570e9d00de03d80ef06060bfc066828f198e00da179c00106020c0c25984b7091e0f541e442d788de31941c7818084cf033447e4225852a214a0c0c2990301035e25084d0803f0b64285401381ae004c00f81110b3e0dc435683df072e0aac52081b9a02e0bd20c2c2ab236501f6249833680331a947a44013809e23f40098111003211bc3e882050fa9006600c807c813746443b2407d809e23f404d83d50026044408681b9040a1fe200cc10d0222026c1ea804f11fa006406681848033026c1ea804f11fa125425a87650dd61d8c77781110026408c03e82d51dde1f14051800109da00643f381f3050a2c4c0b841b98fee06e424a90be8373207c85987d0830b21a440d87f3092a43020a1c8f111d231fc44c40138222004a03ec84721661f5a017c493092223e2009c013005e050c16b804f11fa026c1ea807c828700642768013005e0b4c79c82d704e6026c35684ed09e613dc2728a7d00020c044ad8f290bca0692017c019233a0d84009809b07aa013c47e810d005e0bd4156807d885212540a187d703fe1f52017c01f09e606e404d83d5005e013c47e82f305220834356842901ca12540a187d70faa1fc40d582a508da0b3432d807c828f039432e82d122f9050e2378055217e13f2009c09b002617a400c82d5022246741b0809b07aa00bc02788fd000246cc13b82ad021a07d484383b71e02119c214828f092a04fe3f38f3e80271394009813f23660aa40a1413f89ca004c09f81438296069a09fc04f001223f204dc00105fe026c1808111233a404a04fc46d1f9d026e02788fd013e061409f814306023b0c17f8eb5013e38641a4809a8287050c04f804f11fa000427984ed09ca0c0400984f70b56178c15680cd2012193c17a8267028e0b5c0a58731087629f485b414789e6139427685ab055a050c2f18147201200641338f390339051e04f814309e613942f185ab055a000427683011f961afc340409b918e213c009801f013638ea09fc57d009e23f400085f10d5a00041808303120e237c431843f091e0f2204fc14301ae1ab40888013027e13942b581470206004c00f809f21de38fa09fc30100020f340518303079212a4253848f009e23f427984ed09ca13dc53e813f0222013c47e840104ce1ab41124267800213cc27285f123660ab42d5422582ee)) (q (ReplayFast.packedGroup 6 0x7740918125058a0bbc394872b0f863bcc34885ad03e20b84133880104ef11dc3db4263850e15f40ee82eb06860d1c13b87c71de60cd441e826704c50d1e143834309260d1c0898808868f04946b143439086205c170826284ef048c09286910b5a07c41708276866b1edc23b88da86070c0c4294247841e091a199c47900410cbe15b915a863b018415b859f07850c660549226862f00240334315853e133a030cced00c22094104820510950c4e44f8259111d06361f7818c86231a9c0504305893e4252181c7291dde1f0c17f430184b20a6c6cf867085ff1f14278908c85e711b4259428f89261a42144c02903d90a1e171827b8246049468f41fb89160db2030c06119da0b5443d883703f6217a13bcced0fe9078e0f181e11c9d09861f48ecc80c333b41308123024a20740ff8d1f104100761558011024a048400e80610785099e40882e11101098e091812523ba175c0f84261840a048c09282090402212c42282d51a3d095e2c582570d3a112422a8f2904ee15ea12bc27304fe3ca4226857a84ab035c7b041918c8a0642127c137033909363af84531b9a030c714424b84960b54154800905e9092e16a82a905ea1abc033423d847a092c0ca81931bbd092e11e8e7f032e376211ec187235d02ae0fa904b0155005600a800b013103f63a880fc846311e404280208457196c2398716844f0e24222840484230a643e387cb0dd61bdc8f380f4836f06dc1af41f987ba12da0f2c30906b5062e0c5869a8387124401b41c18c8a18fc01f41bf88de31920d1c49508c506862d48d6e833f124c23486c5195502be3d1840680f306bc04480af00f106462518696831b11d406a839e8317151c7948575008505fe0d78c311e3105a624d816882d71ba43da876f0f1601ec2be873482d30b4477787c30f8a1a4405185ad18e9058601e83a1065e1484342400180020dda0aac0010cf1054e0008a44829b00048b241438002174a094c0011a45046e0008d1a82330004899410980021b9a082c001207102ae00080aa81c300047d340d9800240ca06bc0011c4d03460008318819b000483c40bf800233ca04fc00121a901b600090dc80cb0004869405d80021a8a02ac0011f49012e0008f96808b00047b8404380021ae201fc00109f5008e000802280530a243308283008600fc0228055005204a42aa802b033e05547c6804b0665011612680e0807f00fc02a80290086019402e8531025200ac0aa83c5008a0d5c69b81031b16141436b4045805615540cf82890506093c0228c3e80cb010c0148055007e019461d834f076a3462032c0430052015401f82890506093c0368065187e0d3c1da8d3280db00a402a8c5f069e0ed46ba4065805615540cf8129062d017668e8357187500fe02a80430052155401f802b051a198c141819f03de0174032806d1936078c69485e10f06109c05f406d8cc6077c03685e10f06109c06640658052010c0948a5c80bb0a3414181ef005615540cf812900ba035c0328a5d03be01b465085e106a232a2032c28d050607bc0158555033e04a432f86611936133452e8ab115662aac167806480bb0a24141824f051a07bc0158555033e04a413d823114ba29ac53b805d1a2233bc1138d2a80bb00ac144827b0462077c02e8c9c80cb078c23680b080bb00ac11f8d0b1b5e32e411381df149d015602180290aaa00ac0d18029008604a4545405188da124c12540438052155401581a700ca00fc02e846108ae0a0c144804300b20f4c2f083ca8097015401f84c9005609ec32f86610512035c2f38231009629b45378a3914d201442498399087e2992032c03f005201742aa802b051a09ec1418289050e069c04f8155084613242f085e701ae015432a81f50462028c025865f0cc228e4032805102120e6404e409f807e00a42aa802b034e0a1c14682830cbe19845468a8f099a1954544846d092612cc3b187e7021a26ca034c3ef08e60c72032ca6d14de26b404f8a6880bb155401582830512069c03240438e8e09440b54029805200fc0158665051a198c13d865f00862da42f485e303a603640688069009600ac146827b03a6298c51c805d06a60d3408281c119ea3ffc67c41059aaa3ffc6b640d9800233b482c406981a200ac61f8c3700d2330c62d40d18056034461f8187186d03460158189032633c2021c27b0512262406886fb008503462778542809700ac0258cf11a1208a4660404b99ae089c1158cc480932fd44c38b7d23c62fb2014c03f0056340469d818704f60a2462781a70052012c1188d99044e143c53186f90e5e01240688d5108460d4c08d8d7c81a300ac6808055147207040df80d88093313c0158d011a76061c69080491f460cd46cd8d97020a1784068404b989e012c08c87a4809700ac6808c4f1a76061c6b481430096035c6a8826119a1046601581a705060a2408c811b020a093a08cc02b034e34ec79281051a42366c11f81188287035c21141198056069c6808d3b030e0a34141814d0bc2365c0f8823c820b198c141866105121534126864e81b332043688d9281af198c32f85210d8103460aa8d7d189e0d346b440cd99520d2c65240bf9a4234641a58d1c80db118422b844f08ba077c0d04069805630dc0e08c5280bb062c6c04051805601740288d0480bb07040df8c8480ab00ac146827b03a2) (ReplayFast.packedGroup 6 0x1244802865b23a224120f6c003065a22ec14c80df04d60b9433080e9079611bc8e884e7223e241444888a1078e096415f88ed05de00840f6872b0e5a23747798727223a12da06fc0df10190cb68b080df065a0ec2137c2b70a5a0c9c7e685210cfd09ae196890881bf000c1e5846f01be09ac24a84b30eca1bac07a826f017605da196c3cb0926000c23782fd05f61974071900484db120c022867c84af16dc12b414986460462048c2b901220e240fd4007892a11b4161840880071fb400383cb000611b432e80df0291000e136800707961fb4001865d01ce044408388b10ffe037c235846911560484457426d8796001c32e87ed0006041c136832d100e037c23588d721e6081c42d432d8cba039c1e2832d1026037c235812111c10f1632e8805078a037a196c65f0cba039c40680df08d60cb41e2c3ff21e6081c42a426d89261974234826d10190e8619f90b6871b0fcc242842d0c4646641c686d108290e261d0807284d30e5421540078fda001c134890512120d9e35090810b16165c1e2432d83da237217cc5bd03210bde17184e684d3000c47940078796001c0a4c1071019037e17e82fb01ca12548024007892a0fa2001c7ed07960f8446e83e10922000c1ed846b05ee0bec1b381fa8007052408883cb0922100432d800311560f6c17e82fb020e12c43ff876301ca111a001c49109ba001c00182fd09b2135c26d82f905360fd410382f304d21d8c3b2875b1de6487c20f86730406090406f86df0dc21b9419687930f56162431d83db0b6603220a4c8e1029223fc235849107b60bdc17e82f905f6101425887630eca1d6c3a4921f071218c40438865056a03ec242810711de0f4c4094405829223fc235849107b60bdc17d836688030524236847711b10ffe0a483ff11d611c446c43ff88d211ac46943f58cb609b21e9c46901ca12441e9865d121e12cc3b18eef03463bfc44143d388d20f4a1f4c0e505f60bf432d846d0e2e1d9417943c788e60f1a1f0c111117643cc103886087a712441e9426d85fa0bec072900484d30bf417d84b304da1d8c1358269088d0f661ec83f084db0bf417d801d04da09bc80243d987ee0412008c4a70021058615c848b02c207ea1e9c2fd05f640121b3c07b06ce0e221e5c8fb029304540a488ba81df0e2407784048763043440c422b86ea0f8423e8f2f066a3d0c0068f3d18c21b72114c16902d505260a488dd021e10c421c82fd05f623cc40680e50586126421a88ed0796241411582290dea0ec448443cb86ea0fac23e859d0d56474c6a9867d007a3bd2114c11304521fb21d8c46301fe0ec443e43c785ee0bf465586151f15052608987ed0872232c1ec8148878b07047b643c38dd640da114c47b058a081c071829b0cb60bf417d8497088e1ba439487b51bc61dbc17782030ce21edc03d822910fa15f443090291121052617b82fb20aa11e40a443b78afa01ca1d9c29b10a50ec605185d518e90e962539110874704e42b481a6873f0e34158908517bd09d60d782750432074c785803b00450d5616d815723910d3e1a78ebd06923b2a1a7c355069e3ac2149c293122d0e661ab83979e460c521c7c59f0d4242021c0c47700f90dde16d909886db016c3d34363970e303430a8c1a86c312d4249849514650d7e2d08f2086af11ac03e43518b3e0024840401984fa3c3a008c011003109560088254838300440e04001802200020aac01102a9054e0088152829b00440a64129802204a208dc0110235046600881188213004408441058022041206bc01101ad033600880cc817f004405f409f8022027a036c01100d90196008806480bb004402e404580220112021c011008500fe008803e80470044011434b80de02821a3c28108b21a721a1d0ad0a723b3c1aa8e1e866b170c87e431f88da0c768288caa862704e467b415982b202d40f943039812133c4d340cb8196013435942eb87ea0fc2039c2b900e507360e681c704910a4e4948cab12410a3686291b8806b03a401a426189020982105c35104150a26295859a84af1a8412b4031856600c2143c487063d036613f80d884f716546d1414389de050a13bc2b11da900d61f1803484873f34121415582360552133c27d174508de15b904481b30a3406c4019855a0b6400c418b8436182200cc6a503160062092c12508d62a5a0bfc2b90d421a0a092c12306e204948798127a34229fa092c46f1271048e236840b08de24ec0888a8121e6081c5254121885a0a22030c1af1af5007627f84b28023018400e80111172080c43d40958cbe4812008c061012a099c0918011024a048418e88bf024e05fc1e181d504e60ad403d81ef1f561f743b786e90baa02dc1ba83c7078a230c0b787fc824f0c7445f8123024a15f414385a1118622a423b8277024e1ed477787c305fe358c3fe4127824e0484339866d0542182c11b888884ef0c7445f847705260ad433991df0fb9099e030801d8222007204ac09500c1098e1718290812b0254091812104c616842e3817e84c7048409291ad03a209cc13d409582420ad404a829b052a0cbc4248892812b049409082b503a202541e1857d04120cbc143826304f60b6c13388490625099e091885306061cac472890d1de609da131c2870afa049413182eb058a099c177843d0e563bcc3db8d6310210bae083881684cf))) (q (q (ReplayFast.packedGroup 6 0x4d40fb40cf841226f203ec07d019e10bc234846d08ea304c5ea820303422d3a067c42f019d001e3da87bf1dde1c9c00340cf80fa2f9487980cf04062d82067c107180e2e3460883db06c21d9477984091956308203ec42f00fa43cc065c46b08d22fda03ec42f21e60c0406780cb04062d1c5a583db00fa032491387630ece02f42d680a30f861d1464a8631216e0cc419c81e5167d032e18080cf01962e0c5bf83db00fa032491387630ece16b405187c30e8a325431890b706620ce405e81e516f5032e0d78301019e0b140dd8417052a032c2048c0500fa1d8c3b68eef0f861f9c3648ee1192a0b6c1778241176910260fd808f00f2171c2cf832f098201cc81683f90c0205642044301a1e6033c08383010947080c4ef4301858a285c4f58a1f00fa0a54180876d14621b2426382ef04b227e2238c295236d0c762388a1e8197128c1ed80ca86030b142498cab0c2a08243da87bf06020c743e187270d220d5c2d691f313e9033e21780cf21e61f02067cb7517a2132416880f902ee02a431880b10b5a028c85b833f033e2f8c59b807903f6023c0674479811211e2264c1071409131e15a80e7035e0b6c20684c18b3e0cbc03985230c590fee2cf8f0a819f008c1fd80cf04fa3cc223ac46908e912f610c8094894b022401140cb81821f1465386f50dee3bcc3e58fbf0f6e32ac84685f90c2615bc80688d10a66032a251c495019212d491387630eca1db40538ef30d92127a112cb29163e0964112449f8f8632547778ee11f7e1edc1d985f90a0e45d4002448f826a0cba23fc59f00e511f6234846b142111d62358bfa88e30a6c655867113d6182c104915d13790c7623689b5063a26da22cc20313c5115e30a89ea88a706bc25182e30b8a16d4889863f0c8a3f64066831302a90f9e15a907086330e04000804f055a46cc238839d0002013c1c0859f02d614b420382ad23fe09fc16c81d3026a26745fe83db06320d821cec10d009d0e0600086ad009d0c663b286eb062a2e120b5c111009d05a606b839c809f0004027847f20c21aac0b4859d098205ac33e42e182ae47da0b5c3eb1282127426a814d22ee3f520b4c001009e41840b4809d0d560f9c8f841698226013e0278c14829b0dd47bf814c809f2f641c0800102d22f64879804f015702ac08b404fa1e6167424384d5066601ec1018457009e276a055ce89065e148c15b859d1e1600ec0d780e901560b84816809518a2180405f827b007d05a65ec838117b205ac18c81690406115c5a283e9a0aa3c8c1ab431988a600042cf85c7063208241f483d507b60f742f78a930ad62f9a1f4c5c700020adc2cf8f0b011201cc1978523007606bc0838493096a1d8c77787c3144a1f9c17f827d06a240b40ac815b004605542ff80ce863311ac5fe416b97b20c64000816b21fe081c5864319800211f4000847508b20c641ed83e888b300042cf82b71e16316422c8c188633101c18c8203168a276c042804e88fb0e3c60c4475a3a2449c23a4479811e008a22ac10903e90c664ac83191245101e237846b13150f162d28593007d00060008c1682d3449c08b4001800205a408a840682d70f1422a416980020454000845308fa2f641048479133a2a9c51283050b8e47cc247816902d5123e60c8bfd010a037c5d7448588f6084464a447d8226000223cc10f000111d61018b5688af25dc10189588003305422b800122c204345128c19133a071624a846d05a2154c3b780c501760712238cb5304022a9a22bc1110003115c0008116889f031425a40018002101e5ec8381840e2c2a000cc1517b20ad422780e708ae116403081af04120e0400b840708da171c3588a25000211c425a83db17f911c623682b50ec61d947778ef301fe3efc3db80a3085a15f40f991bf19ee328c2f64001856a06bc67f813522463c0c000822e8703101c14d89b915522a4c1c087630eda1f9c36482db05de45d45394459835e198417185c505223c641d28249849218148b9444f878a1154227845717ae2ccc50081a31dde1d8c5eb8a01092a11b48798bc70969115e635845288ab2b041018ae888a72f64227c20316a5113659a8f230701112614f80f4888b068c7778763092a11ac19b442d885a2e121f8c56921c1052633084ab07e20fdc1728148887b169c313442d8c2a302a214c3f50801014e37580528847457c59a441f892a1b2c0d14169983205a4512440f8b661e4c202440d8cc63d6a205c1351dd110260678022880f0b141618a2881971e2420240038006032a0a7c003029d00160018004880b000c391440180061c921ffc0030e710fd600186bc87e7000c35b43e984062d121f0c4730c2a19d2055c2e101d2168415781af19fe40a47aa850d012602fc65980aa87a70b7c35390ec879706bc17080e90cc212ac2da85c50ba20a4478c86050492194a132c003054a0b4423684b503d61d8c3b287c31de6325403f86730bf214cc283858104c90f1e02780bb018a489a1e2c20718810ec678987648713084c6474275819a09d219dc48b07090cce2cf84a90cbe03a4744848723a60dd41f18d531efe148420680930236055436e833b19f90cb61ef859f227e186c08d81550ac617aa17ec72905f73bbc135cc2d066907b6156914e81bf11e4168833318e22932001c26b01be000c1e5846f01c60bf417d81ed11e6) (ReplayFast.packedGroup 6 0xbc4155801b08660934014809303b20e8c2d086dd00aa190c325803f036609ec25c81d3094a11440e6405584a6094410c815d00a90766023801b049a01ec219810d02221aa435685a1133207641da83dd009227cc25081f720210ed625b80718ec61d9477786eb08ba1124263401b808e0bc415584ad022210cc126801b0d5a0ed479980470d5a09347538029095a478468380990c5601c425f43b5886600a42128421084e0ed412891e1026e0a142f181d2838f1bac3b78982803710cc0148047022212b435681c71e66044400a81a5003613ac79c41c7884a1084746824f0769006e08882f1055647840d38d071f5202640e3801b241912fe68184bf0bb2177409c8526897f128468183b507f2046a0c5c643031512962ee81a488c32fac1838b3c88bb2c7420f89ea876b123404c8fa90ee10d3e79084a503a5090612081eb14c105ee1a7819302f50d4602c81a485bb06bc155905f1e410a660868046848702b42324241883e27040f1c2cf03c507ce746907d20d2424c85b41e383c607aa061c1f31ba2030c71541f3817a02ec6e4417b82f637aa0ccc17b1bdd05b60eb851f03a1050620681f281e702fc0c140ad88ba181c14840a188c244f4014408b8ad2480a023c42f008e12b46658047095a045c0cc808b01420f742198bbe81430a64050804701e60504296899901162f940b681eb0b5a02b487b4199895a011c08b82990142011c07981411066128404584330332033c12083df0486186c318864f0a820d4419e81008483033c0cc802909f202840748833095a12345f283b5166e0b3c18381eb0c6216b412084d3020242dc2f28c87020909067388ebb1d3e090416e43b5876a2f0a21ec4ad19950b765ca8b9306122e4214cc00901e5090e89f83df079e186c22591fd02a907661578d6683330c9c29082428117011c2568117224e130425f829901e6050404583330331022e25686b108de022c10181d907c631342d682dd149a01ec8f842dd8dd21f0c1478b6083b30a640ccc203168e0f6c0cc84ce82830abc10982dd212244c408c40ad815a02cc15784f9004605040499067045e076410b85a9087912fe02384ad097e045a263c95d0346249a25fc04718d612fa260c2e509ce03ca1e3c46f078d0e9e236846f12f90c8e1918093074d128e5c78c132372269a1f3cb8d094630421bcc37507c60f22079c42f06f210cc07983330c56449c1f18047095a131c35884c1063a135c1f344c189a2089426c8bf107ba130226cc19f23c6269226bc3dd1da513461018b1c8993478c5f844c781e60f8c2e18cfd084e3902079c047095a03cc08b44a580763eaa079c433008e129406784b70eca1bac4198b7512f60c5407980d5178912968938047244212dc3b286eb044a1294260c4b70eca1bac8dc84bf84062572252c4a520aa080c58d44a58406253a251d1b91349127e1018b5e88b328444f491e3143110261ed841e87cf2ef44b98b6f23c62f021dacbbb12e611345e043b39dde1f0c1d0c7c51fee42321c6c3db14110de62568047022d0d461a88bc304062d021a8c493165a173a02ac055011a008a131c661035e098a07dc2b508f203ea1a7cdf502fa3a5219fc5e91b6d017e24a8510808f017c1c7842f008d08961018b4a8323115c50f404780be0ad4083804708a643cc9078225223e0644251923101522c9c12c8b1c86530f6c50b4225a41e2cdc11284b709660f6c24a89fc844b1d8c77781a31409064603784e71eda09f49164047820e017c15a8191008e114c88f90f3044a483c25b84b307b6125450b42258eda1b2410189df07660892023c1910c56017c343831d21e63aac2e18ea90866033c7378df91cd23a7402380270bce17a47528ea1017a030c2b781970a56396471a85b1076a3a9c3cd83292069064602f82b500de170c2738f6d032209fc31f80cd229a055218ecb7517c618545e8430184b2007210fc21f09d605c2177c2c50ec615c43b641f78b5a02c20f9c5a70b2a00fa02ac05500450796759820b097e3ab20b6c2cf02d906861ee83db17d504061a7810080ab01541bc40cf87ba488a047c3f90c1101f6047813703a9017e03e8903019e017c236846b08ea0e34604405f885e033c5f2805f00fa033c0d08203041229820d0c13507ce457487d8fc92326069a02fc07d020e240c067805f06c2059e1ed8c0680bf01f408380cf03ca0b0c24a87631dde03fc051805f00f213e40d081af056a039c21980291cfa171c89181f30046059c79285c7216e099c916405f80f213e4073865f08fe07ec30d86211cfa023c05f8023067e42dc8b4805e83cb281c22c8a0709f2068410489c0819f01f448180cf085e1f0403e8903019e11ac23481e504062d0a0f2c07d1206033c27c81a11f29033e217807d019e13241688493096605dc07c80b10ec6028c05486310b5a3bbc3e18b3709f206840fb40cf819e0bbc0f28c65082e1d8c3b2876d1dde1f0c77986c903461f1484680a7093e2d7a0f2c0cf00fa07ec632808909f2023c01181e50ec50bbe067807d18ca13e40d087631dde1f0c3e28c95211a028c31885ad03ef40ac85b8f2505fd079677787c30f8a325484680a30c6216b41d040cf819e01f20d0c1af0341033e083890303ca1d947798351019e0c7410189e0819f13e40d780cf03433c0c0d09123094907961ab8a168343)) (q (ReplayFast.packedGroup 6 0x27c04c42558b7a09520dac1b5004506e61568483211e1a042cb858b0c3206e4022416984ae1a840b485971e51034601d80d084eb06d40f1427380f607ea134c67b1731090e63f89f8848331fc48c409b813612da11ec51d0a420dea10fc3db087d07ce2e0864883c70b6c7cc405f8056017a0ecc2731e25038e07190b305461bba0dcc11b037107563548e8e83a345844d240ad88d602b20e6c33902dd07060d38e8b020106e62b185f282df1f0c250816f192a116c8c141b1810a021c49f419987ca0cb20a4c0e90291062616d82e082fb0a141cf417b8cc60baa0afc2b707f5055600d8318829f06bc56c40fd858603f20a5c537029d050e084814282670adc2cf8684824711b409140658d42095c032412385360072032c2b301860194225867f0b2e027c0e0902e81870acc032868081730c341858428815b10fc83f858508861ef204cc2b30c4219fa047c58f167501d60a5803b03f501c625081b12091017e0d780ac80b703340ea9128806700cc0e6827880931d94779804880a7014c74c817d1bf5014e0c981988093416c0294047832e0624748401b808e012400d81848093012402f801b008e0aac14c85a100e247948a1916b07c631342df900900b601d4219856c80eb128427185171e22048c7ea40498866017c00d8c4d00be011c088801b0a5a0dd415582f5050212841418e6b05b20af413f810d0b5a16843a6840b00f626641da80b107ba0122038c05f00360f8c0c1405f808e043421981110036023c8ac80712442017a038c2ab0b3e06e202fc08f008e043400d80710266044405182ab2012422c81e8075017205ec10082cb00be277a047c133008e043421982ab0036402403881f3211607641ea808f070a0f7c89c895b0a2a057a047c111207a01d40f1821e80e3011c1558111021a006c8ff827f00e245640eb81d101460af42508133011e06941a888511f760f54219859f1d1640f4080805f1419023e0238111021a006c8ff827f055601c48ac81d70866179491091ec80e3011c088801b23fe0aac80480c3002a023c8378070811f21440474071808e04cc088801b0306030c1d184a1021a01ec1ea91ff050600b484581a5049e159404c815506fa0fe4232846700e20d8210fcb5f168e11344ae41d98be617c41e685130672057e19e856c826710cc023801b03b2087c08681330a7e15b40af811122b104ce023801b03b200b41df83b9094216fc2fa859f019a198c1fc8465095a0444099421f855640247c8810d001a0bd4088827f1f56075c2eb81a483b3076400d85df0305076602382ab003640240ec81f3047a011c086801b0556087c1ea82f51b6e0af409281f30b5a09020ecc01b008e16fc08881a51e7200540ec85db049908f6023801b22d5087e00d818283b30aac0dc418b85a610320c1d1ef018e03046e84137814e02941fa40a19e5219fc24190d08037011c155801b035e092c050835f0b42024c0e981370306328c1f18e84826f171c00d40ad82c6071c00982908143011c00d82d5035e0aac01680a10222103402a81d9019a0752050c047003600b42568111031607640ea86ad0bb2179c08882d5035e0aac0508291015a04ce217848c815b0444155824b035e0b5405684a1072a11941df818302663eac007920904d104ce05a84a104960b540d782ab03a204dc08482dd0266056c54141d9808e44a400d405582ca015209bc00f026e087a0eac1af05560d3a016c033005a07362be8c58838f086c0b282748363197c241900282f72c9c20f89f882bf144c8dd4123889610aa00dc433008e1ab4091817b07aa011c00d82ab0bce04348a1815f00b20cfa0bdc0470d5a05ec1ee84ad008e006c091831709420aac086800d02222a2c0d8823d1b6e41746dd41b18bc617748e081d508be06c20bdc0470036048c250810d02be05ec38f87b100b23eea0c5c6a9008d048e250801b008e1aa435681c707aa17841f18123067e1c7c0f983c11f7212dc3b18eef0f86044481e842b0c62062c4ef8c9500e9048e091810d0171071e02386ad0d5200a400d824d00f607641ed83dd038e07342ee90f717d1073625083691b6e08f438f81f31c92073421541c7957229545468a8f21e643dc16781c7092616b47fe41d9803607dc121817b032a1c7c79981d88487011c356801b02460a6405c41f79ca602f46fa41d99c2e02f472e415f824602e652e841f1379023e3d78f390a9642da03aca33083e2d8202ac64b04a5006e217801b008e0aac02a810d094216848a1805b06a217741bc40558866006c02382f1055604440869159005a0e8c02a81f706a206947bd914302be09ea02ac047095a0aac178801b022204348ac802d0d5a0c5c315848d07461aa4419802900ea0d442f1856503ae0554142808f0c62076402a83db07ba118202ac83306c20ed43b187651dde3bcc0c5805512ba32540428b4880eb128405c8f7b00ea090a13dc40d019907de2f1856503ee075a0ecc7cb0dee1c9c0c59117096d006e217801a8317068c0e583071465006e0c583e30035062e00d8047095a062c0ec41f7850a06cc1288643007d062e35685e907460c5c31581a502be05541fc818a83b3011c0888833021a006c1ea84ad0d521ab42f485e1062e0d840d287630eca3a343e18ef3076a42dc3188055083e32545b040558526021422c401b808e) (ReplayFast.packedGroup 6 0x2f8c83f83b3092a033c4538264801302040238111002603b40888b99059200240bb40558186011c02a82f70286125458b84b31e6e2c5414d82ef15b9054e1f181528187030c234846b05e22be2061c081008e01549188009814607cc004848b2102162c06141a982221dca0a1c46d08d22c1a02ac08102222bb2009c2b30cbe41b430d8213230e1dfc83d82db00aa004a040c08103da10f2093c2ef09862b7a040c999008e049c16a8081092a12cc3b187650dd6050c86381fb05d60b8479b82a5035225b20a1c9491332020424a84b30eca3bcc37587631dde049c16a82a9008e07d400084f9162a0a9c647876f1dee19cc142821700f6182c2be8239046a0a2c0a1813d007d07ee354827083eb011c0cbcd471e6e2b72093c081092a065c1038126810331ac1fe849303ea020417b892a81030bdc04041f585ee27520cbcaed078e25220bec46d08de252a0bcd0c7134505c6217800082c331ac4e8412795da431c4bd410198d603f60888a0481db0bc43e04025972a2e6c23482690049038610389d08123037407e405381da09d2023cc6b095a07d402380092365011e2568c6b022e014c0fd8277042e0a1413e915101c210cc04880092102165c04f8151017e3d140f88545008e040454540e1895a10ec0048317210205848cb809e80a712b4635811703ea038417b805317be05f42178437032e09f410b8127232615b405f912c824f194413e84ad0d62049c545804702e208b40bc412782023cd41a14053895a31ac0fa80e105ee099c8c982c70016014c219856d09d61a642e08545245240c413e81f080a712b435880010ca210ec093836500a5099e17b84ad0d6231ac0fa85c70be617b41f1886f0b5e099c91440e185b6084c815907b1f5e0594836877f230e17f40158013802603820fac2b10f41065e20881f482e337ec0cb8ea282532eac63f8c1280a7014c0b88545025206540cb8dfa84c311a40e183ef19f501ae07284b30ec63bbc3b282d1016203e43e2919b00ae15bc299863308321014802806b06e503c623790c501e1064e1ba826082f306540c98e011c42374c0bc8e2283eb1bfc11a41efa03a1d92094ced71d96106c7394047808e1fa2025c1f3056206dc0f781f50b76012c3128128836b06d47a941b7850a0d3c06c4153856616748bd84870c42186c05f81b70bde15940a94271855246ca04cc54f2035019633084a707a1005e0aa809900ca0134167800102220dc42039161002e09c423184090dea2bec8c8898a84e3273c49183211425083623583db06c10266026809900ca08341388111207a0bb2138c1110706097641982ec841b10bc088837102472664176406d86ea0f8c2508379075a0cf403684d481330134167801b03fe2742040c099218d0196027806504060132032c42f00ca013404087c108122f2a040c2cf0101012615780488133124c519406f8dd63bcc3b790250f150196027804d0406013404c842f05e20b3403284a1092a1dcc25987631dde1f0c1d08be480cb019403783350b86028c1a381210ee605da04cc2cf009a05549198a048103006c39e404d963a00c60268031059e277c154811112ba02045628155092a11b425987630eca3bbc6478d4704262c9a040c495218d013601882cf13be2cdc14d82c3092a0394236865b0966048c3b287270dd63bcc7df82810c1602044ae804d0a6a2b12040c2b1197e41b41068b2704e209740de8a5d22ba2b12026c2af092a11b402484b280630b3c01889df16be04441c1837d0d5a125415484b30ec61d9477786eb06be40240aa8d47164d00c6167838513be2d7c59b8b53006211ac2348b4706322d2a018c8790586125407284b324622f343b2804d01b603743a48755164e02640188b611696197407c80b107de18dc319900500d615cc2d987910e220fcc1ff80b908060f6c040850707150e1659b801b24690df6237846912ad0da606e8130862f0acc34142cf859e0c5c0868b3686bf25748658ac4859f0434167831716e90d2e3b281c2859f0d2c167434f827a429a167c317021a2f941a782cf06be006c1b4846f01f10da63188d1704d10d7e1a78493218e2bb21a8cf9106f10d3e086810712f50cfe1578388865b0f74258432187b6430a18cc2b30631046e2df837502f6046c036832122dd0536243814d22f50c5e101831716390c66311917a862f080c18b832d06962d841998b4706ae1d94375905506310cb61a5810705d2250c1038ac905e20fa455e43178696080c5af82e9095a1ac45b083170633041c4ae4317858a124c1748207089a2b145a38209031e313409a85ad0d763ff2183c207128d0be6237846b131d0bc615980090d050bae60889a518e62c5a170cb152196268a16ec9a721962c6213dc7650f2d01ce2d2861f00e509b62418619026509567ff85ee8433086483140458d42095c12a804483b70b4477787c30f8a028c855869303b5047e534820f14e901d615c848b210601d2022c2570d4209b40228597023e027a032c6a105f2019204cc2570d4209ec7de8647013106ce0d985c885b34844555411f81ae400208ec11d023e1b6a165c3091c710a8e0958e2e85330aac8a7410387ca040a148cdd723610a0e15b85a5062507260d782db097900be0e4802e84c7039c15a8262850311b43db427b8d42095c061825589c2095204cc64101ae)))) (q (q (q (ReplayFast.packedGroup 6 0xdfc3b187651dde1f0c5f2865d140a039423187c52336325484680a3014a16b4299810101c210dc5df88b717c60f7413240e18ee61c5c20c80e0820315cc2d9870f0f3101c600480b7000a039c0808127024201c2093c04f03862f4421b81f9177d040607680b7001e001476087631dde1f0c23181010f8a423405185ad21ee1f0c84685ad192a3bbc3e280a30b3a09a459b837507c60f348558255082504060028be480e30ae48bd859d0912039c1ba83e300e20b0418d841281db003c0028a0481c343dc0274005816e081c00280e1020a1254080843702fe03b2080c2c3092a0402082c207001e2742080c2fb0ec503b657a83dd096a11b458a40e1840e0014070843703f22bd2070c005040e02dc073800f0ec63bbc4e881a302420402002c207016e003c00280e113a2125416182fd01d9038624487631dde038424a82c304d503863b686c90eca3bcc00489c5139a11c46558203138e274c4e182b902d10016103800f000a038424a8105028612ca082c207000a003c07082c3092a02dc07382b901da1ca477780ff01460534250804f03862c12076c49500aa080c2388209160a2b145248add08d20cb481f8af480e30dd403840e1939a27542348c64800b081c00780090ec61d9477787c31de6274424a82c31dc2068c07f80a7020a0a5c0a180e10ce20a042838b1701da0bbc2b38005051d04167778495058603fc05181a3040e02dc07382b9029a1284080c04f01db3bbc6a38add162e130c56240e18ec6002414b8b19024e2b1a002c5f90009033e1a081c2803b0b1400e40c385a20b3459d40b7801e3d7a059c96f195625a2048c49501030f6c040405580122b52020c00f140900fe12c8090806f249c007c10d020e002401b8055073602dc16780b323a20aec067809d0b860b941d284ab01d210dc217839d01c20f54007810520c608641fb821d1e96194c7d9832b0a9a1afc20a400f8b860e94330800f01861a5432386410d7e0f2476e803f08b60c9420a852300810386248903d095e1d943758943062a430c57e40cf806e015424084370069030e274920922cd0156086803700aa023e217804e80ab041c02a407f802e2e9202ac03700aa01fc04783db07ba10dc579408f80fe01541ed8207021a31ac0ff8b2e81030e5c25a4055806e015403f83dd021a10dc571866f04062aea03fc10d00fe11bc24884b50ec61f0c02a8b1718fe2bb456e83a9040618c41048ac5213e292203fc94900ab04342488055218e0f7401b8207086e25ca02ac4912186081c4bd405392f6012e00b896c808f01bc13d4037820e00dc023810d17a1011e6358055006f043401b8c6b243100de023803718d60b3c8f1820323a22d7a01bc037009604346358053092601548638ae680a7014c5ea4055840e080c55f4053961207f45a7404b806e012c086897480970c1c01bc0470096014c249805523721bac3b2803680ab014c249810d0012431c565405398d60434047404b808e11a463582cf23721bac3b28c650abd011e635810d128500c64bf8c7f12cd005e63f8ee708e1004e07583f700c900261108009059e004c02380130442002400b82cf0062249c24890c6808f044439e403184420154009c04700260884004803100a611b40ff820315dd011e110811100260024018805303fe05f2009c221001200c40ff801304420024018820315d9004e1c1822100120b3c023873d0442002416780130096011e023807f04420024018805304061dca023c22100fe0ba402381a9133101fe040807f04420024167873c8103088400482cf00fe004c025407f8442002401881ff00a611a403f8221001200c41018ae680ff044402983711065015600482cf13a1004e1108009002e0b3c00987970eca1bac86589d080a70884023c00905da00c2009c221001200c423782ec8013004c103800918d6011c502800918d6012e0888926808f020402980010922431c009c1610013014c0618009002611b41038b1480271254259400981860b0c03f808102d6002402380130562014c24a87630eca3bbc7798d4701fe028c0f9805520e61944411804b04fa32fc3058fbf040e2b7a061c07f0222014c24a80c3096611b45f140c380fe02040b58047002604443b18eef1a8e2e6203fcc6b095a1c2463584ad022e014c0408001008e07ec03f846d08de269c79b8c4912dd01fe0fd82d50552014c040800101c2030c0238495001212d41ea80cf0dd21ed4170807f054a182c3398235046640c42be813d042e02fc2f7819b03e1033e77780cf1e6e351c5db40e18186011c02987630eca3bbc3758ef3010200046a38f371732011c029800903f6033c070804700a6002415481fb019e0b7403f860b20da432c4b840e188da0b72067c2d505521f0c77787e705fe056c02a40c380a612540be84b3008e014c3b18eef0102065c0004081885e0022009c2b1002600ac3bf4055836e187481840538012188c0238239191608d4818827d042e085409e80bf08a900964fd8a3518fe289a009c2b1042607a4029907b231a008a004c013001231ac0704013801204040404009808e002423684690196054c607400980aa081c0408047022200240b5849509661d8c7778d4705ee3cdc012400980aa081c02a804700120bdc04081a9022212b4358849503ba12cc3b187651de6171c2508d0d17ca) (ReplayFast.packedGroup 6 0x33c101895d169604f415f8b2701260e9209ec0cf169603bc0fc85a103262cfa06bc03501224584001801b009e033c24882a108da04f415a82252242080c4ef8007007e19cc59382090afa129c2e182df0432063c0d9869f08f2035c0ae808a827b00d410189df078e257201ad16100062cdc01a897b21e6041c08ccbcb088a281201ad1610122000c00d804f019e2f44248846d01362f2c2408127140a168401a4093895603a40bd837502920b9424082190232024c1d586470199049e23682ec8123000c0938091040624045af4091824e0a548b0801b009e1244518803f176a0b7c1018b5f078e268c13185d500f2024478c412b9dfe175401b8f18824f45845f14121a17a43cc1d34035832600d208dc1af05563c8413c8140820b05540014023a122008a005c00b1e71028e0518be48207064c4c340eb835e125423784b501d607643b240ff8eca1db407786eb0d9246e42388baa81df0a7c3b28d950ed903b6109918681d7124c237813e808b124c237804481c30f8c08d40c385b6425a05bc285052102b617482d88147105c134409182c6071a01bc7d3006d004625480108027120400940878586030a038c0eb039101060dd804080d31a9c1154055856e47e201bc2850491004607483d880070104001800f022201540388011006e0244043849500d2026e1ed90bf1669021e8b08086812300244a589d301222b5a01bc04100aa2bf2008c041000600dc02a801107aa1ab40dc83db07ba2bca008c041000600dc241801100aa0444007808700e2125425a87650dd6002457e8949062a2b52043c009138a24544e5839913a901c6237846b1289015601b807100aa05c2038c069000600dc02087970eca0dc40378b1480d301040018111129101561b88002808300dc21b8041092a431c0018111130601542368041000604441ee87eb00e2074202ac0410006044402a8985055a1ab41b8898108d646cc04340558006044402a89a3000600dc15686ad06e2120c340908f0c32027c2b281a50aa2070202ac003022201540018111001201a4102893080d3000c15686ad02220dc40048145013a24e477282a280ab081449d4041806e10dc0209161000501060018111001e249c5068a3307ba124c8614037800600dc020916116120154020803700d2003c4e681c5160d01a601b800f0082273424a800915a2000c1b88af908d60f6c25a87650dd6044418a894680ab04444a34041806e000c020811100d101060018111006e01040018371092a11a402a8ee515fa252407b83db217d01a60048ad5162a01968f1894880870a7c0324041801e274401bc003022200dc0078a1f092a431c4cb40378006044403480430082000c04d80a319561ed43df86c7219600dc0e681d08147010402180690006003c51882e10dd245840e68c20813711a4001800f0012026c051896321661ba48b081cd1719028e48b84571585026e0048b8a80d3000c0888043000201a40678491218e02b2034c001092205e2021c0030222010404d8043053a000c1b8809d0d5a11a403282ed03da25540d880688137003c001837108d2285c49383db0135010e00183710d5a003c051800306e2002402140a3813a002448f89e900d30f941ed8e3e8083000c0888009014601a4051846907ba026c01b8495015a0c7c02040ad8012258a051c4690006003c0518371015a431c04d8495071902b61b882ad123a453c04340a3800611a4356837101460f7404d809d1dca0b2c4c740a386e21ab411e832680cb11a406a8064811f06ac0a3408792a6277420f40759e3e067c494406d9e3e0904491406996f613244c14065892a07bc259404392c6010c5bf40458fce3f5a021c4950641010624a899913460a34607402793d6287c51289271462001606a8068800701b45768027092a03b423583db096a1d8c0368003001e0014047402780da0102002ceef140a125410f8be308d6102459b8d47173201141028be503b629fa001c06d000a1f0400480ed00ea000c18e808707b602b425b8bd30eca45fc18484331781000e0768009001e02dc03680050f8201d407084b30ece1d143b287490ec63bbc50288b717a2021c1ed804317ca0b44058919b0f8a02940b7833106722efc0778065040a349c1ac835b004e000c3bc828880eb03b403680050f82003c05184b30eca3bcc83f8be300da00143e0800f014612cc3b18eef009e03b405b800900ea040c07f40438572122c0214103940a2dd46a383db08122e6459b903f14fe04ac08140ff895a10ea077cbd106122efa076c06d000a2f2a032cbd100ca2efa070c3671d81028e2488495140101c624a841f04c901b6002820715fa041424a820708d601b40388337052a11ac16184950ec61db477786c901fe214c0518add04be102452491c7158901c614a846b05861254180406d840e015200ec4930039019623583d7061201943b284af0886110407740658e921d54113404384ae1a8464c90d100863db2002c071016e1224073800f00ca01b4002812680db01c405b848901ce003c070806580ca170c88f83f918da01b2070c7630eb63bbc03880b70912039c027849101da129c03283350b860de41f680a3066203fc15e83a50c621072038c00515da003c0028ec100e203840fc8121086e0bcc5e04121800a003c03880e11d821dcc25940e19d82)) (q (ReplayFast.packedGroup 6 0x6600c80070052000c00791f50412049200cc00f0006044400381210f8201cc00c4029800e11ac08c4007805201c402b8105000e04ec77982d11892000c00781dd174a2ed41ab9115015e182c1048b6b22ba29da014c07100ae0414003813b0e92312432e80e50922010400781dd174a0f6c1ab80c90752489c3b185330c66029c0528eef2336036c20c84470ae600e4014407180ae000c0078105000e3124038810505a2312400781dd174a2ed45cc8357049602bc5b5407185322e6202bc003008701340074029820a000c23f8ba5113a2dac3118ba9017209cc09f8260800f003c00181af020a004c0218029009a015c00380dd02620f6c0d082091702353c54d400780262ee45b6829b000e19cc2be8209081629e202bc00f0006010c02680570209013615a80e7009900a60218003056a0414073800f0026122c0af832f02660224291802900ae01c406e8167026101c600780e700060ad40af8089065e122c09985230052004c5b6848f041229e202bc49100260a5401f8bb6805306bc16d840d017e00a2021c003056a039c0078043009b01e42e38028808704140888013179e2e6c1ed8368805306bc16d840d1e32059402f80cd03a5006624581af056a039c16d8071081a025407d80bf02c602d400c402782c62d72008c59f026606bc8f991b0801f0414248804d004e12a407480570086003c0088029004e032c1674043809a010c01384a9005203a40098b6312c2000c236809b00222d2202bc02700520b3c001833300ae032e0708399168d015e01480ca809b0414013810d00860134001802700520b3c07880570732024c5988b4d16860b1409e40f1808601340148027059e0ccc070839901262d0a070c04300522572026c029004e0b3c0098b4f01262582014c04d0406010c0018027095203a401480110086009c0a082ce81ab2f141cc89748053009c04082ce80230f8c2d080e103260c8c8b68029002102ee0098667006a0004248846d17f6026c4cd4093812646e2026c10d004d0126009846f08d6264a023c491002625fc5ea83bd01aa03c2021c107004f010c4ef804d0086000c0aa80bb004e012402389268093000c07e8154804f000c0aa801b0cce000c50f8027124e01240e140fd892203f2043c08712360cfc4f840fd88da285c04d892681ef004c51940bb808602ec51883710406281205dc043000602ec0aa8013142e28c41068203056e1d8c50287c30d5a402412140bb82aa01340218013125628d407b8a1b06e202ea07bc59f08de124400983db0406021425a8a070eca0e1c356837b0dd6288c30580f722fe27bc1848199141d021e4f380cf13fd0136021820301f9010e043849500060554021804d01960b445af846d015e12ca021c0870086068c2228eef0ec607e40938003180a16840c98bf08233004c60340f98b42064a057c2a10cba125407287630eca1f0c08e8ef30d221a3c02886710c6e18cc2b78613081d021e0218087015e03e4080c387000503e64ae83c7166d02be00180430b3e0e1c0d18eef0ec607e4101811903262efa043c043057202bc009800301ae04448908155010e032c6248b37168e2c9c23583db04320e4c10484790c6242a40c740cb80262d82057c0d70222080c08c40438196010c0578123019702bc06b8035000204040208111009a483c06582d101f22d0c4398b31169a0f6c00382811f7e07ac1c985830afe183c299840e81f30134168865d092a039404883ef019e40140bb8bcd01f202c459c857301b618dc31980388203483c17640cba41e004c176804d16c6033c5a740af895a02bc1b880cb022d034e009846f08d2266a065c0d7015f02bc12e8043809a25740218b4a815f00d40b5848b092a03940098003067604cc043860b02021974065804d0eea2d2c5a38879166e0fbc13080af07b648c41d480b1200a0c2c18680d30c6e18cc2b981370801032e05480cb02ed0406009847505da2d8205dc203140d0246168865d092a039423483ef01f205dc05890050c6e02940804057809a257c06789568073029405383570eca11ac168865d01ca0a5400e8057017602f47f1879107e60ffc0d6830f025a1b0c11180388027004c0488009055e006c0a183cb059d050e04882f7002601341018091001245842568b25002601348b081188123004c0488143059d02460098147012227ac1e3896281230524001801b01210526009804d0406051e009916116e905161e389648287240400140af83860fbc0574081806a013c24882f912f602045e5414192f62f4400191b902aa024e375834a8027024c8e88012827f182c1db838a8127000c009838f012500de77f85d5006e07c2095d1db215211e206bd0f30005024e8b08f5e806b006c00140138006006c01a801301230ad413180e705c604aa009c03501224584001801b009e124423680930026035c4c783db096a1db4364847112da4804104893881af11b404d83c71202285a009c03501224584001801b009e033c06b8013132d035e049803501224584001801b009e033c1e380d71202287a06bc003002600d2049c03501224584001801b009e033c248846d17a225ec04d8bcb002706bc00985a120e60f8c1918108806b035c083803501224584001801b009e124423680930406257404d8b468127035c172803501224584001801b009e) (ReplayFast.packedGroup 6 0xcc00c8b8a800f007400780030026001c89382a708de041424880030032003c00d82c5078e08244d680250f8e1f2c3758727089e03d2012cc7f051e481c4f2401b889a04140018019001e07744f380eb01220f745b8843716dd001e0018019000e003c00d8b77028a449c4f6401b801e000c00384ad0156004c00c801b0dd61d941ab8b7e8037007400c801a8027007400780030032004c5bc83c7224e27ba00ec0070032258a00dcb7f20aa2dd200cc019003a00ac00780130006041400d81af00621e5c3b187c3006a00e416a80330fce009201cc10500621e5c3b187c3006a31fc3b2803916e60b5c5cc4039820a00c43cb87630f8600d463f8bb4806b00c408287970ec61f0c77780030036004c01a80331772351c0124035806204143cb876d0d92004c5db847117c900c60828491001e000c0d78007006a00e416a803108da12cc3b187c30fce31fc08689188063000c00782d5021a00c201cc035020a1244003803908da12cc3b187c318fe25b201cc97d002e25ba01ac1050922001c0098971134e11b425987630eda3bbc3648d4708e23c7a019c00f02aa0aac1d88796805700e400782db003a00640018105035e0aac086802b08de0a7c3cb87650dd63c4c224807b04f205b40c58033008a0e6450c8035023500ce0078f21000e004c2d083028057003c001810d020a124416d8007005600c423684b30ec6130c4934031801e06bc00389290fce1d8c1ab81f9132203e44c2402b800e004c4d2401d8032040400e8031001e000c082803308de00aa019c105000e014a018c031006500d60b280f28067000c00c838700060adc00c8483001e00cc74482870c3202fc00840338006007400c848300660b1415b8007001e0be402080b08067001c4bd401d803a00c6007800308de0414015c7970eca1bac224807b02bd007600c80070026041401587630eda007477787c30d9225c42388d4700620434495402b820a12440018007002612cc0fc80490b52040a00ec01d0006001c0078013041224f414191f304da02fa00ec003000e004c1c3897e8033001c00780130032266400e8033092612cc3b187650eda1f0c37586c900560a7c0828449237231fc03d8129000601445b9857d03023c845ca402b800e00644cc8033092612cc3b28ef30ec61f0c00e80b318fe041200ec00700322664019849309661d94375803523720a7c0078003008e00ac162801d016203bc12f85ad23e62a82023c00f000606bc0038999092612cc3b282db05560114789810d144100ae001800700322664019849309661d943758035020a46e414f8ef30cba003c11d802b06fe2f4c0288ef70a0e01ac6358086806b00cc00c80071332003c0018105006a0a54162801d0162097c2d691f3009500d60038999092612cc3b1800f006a25d4261810d124100d6003800f0026067c4be84c3021a01d2019c019000e004c01981050f2e1d9437583e68067001c009899b134e033c0824019805600d40198105000e003c00c805708de011c0df4057802e001c007896908d2070c023c7650dd6011a00cc00f00ae11bc04987970ec61d943e186eb18fe11245ca807b0032000a02bc06d00ae1d8a036c00703860dc44ba4057801e000c0d78417000e004c3e1803105aa1f9c086806c80670414007802b082e00cc01c4043800e3d7a01ac105000e034c24884b30eca1bac00983e680670ab40098003035e3a242d490d123620c4c80d81890c5900ae003800f006a20cc0158001092212cc3b187650f861bac779803318fe000c0218295058a0074058825f0b5a015c8f980ff0165015e025809301de2a82025c007126a033c49d4043801e00ac0038833006a000424884b30eca1bac0198003035e1d8c3e18c7f1de6004c02582d500860aac05987e71e2600960868024809700d40008033000e035404980cf12f9010e01a80010dd600cc7798007001e000c15584c3021a0a4c789839901262fe2019c0070026128c06780ba8057001c419800f0056124c25987650dd6041402182c506ba02c431885ad0066011e001815f00f611240254033801e030c0b282db0006476c15b81af006610341e281d701a2074a021c003001e001c14c80808073001c21e800e8057001c419800f0006041424884b30eda1b24015804708e2010c0af832f007608247d5814f0071010e003801312e2024c5d64039800e004c49e8093154500ae0018299001d00a62b7840e803316a47904007801e000c003801900c200a40018107020a00e40e580430056015c1ed83dd13d228246a782091369015e1628491001e06bc1c984b50c721d944f289fb1de60a04104857d081626ba015c04300520b140078003020e00e40e581af056a00ac4f483db041207ac90389ac8057039c0154043805204140018107002e010c4fc40398006041c01c805708d611f43b089e880af015c01482c5020e0ca40838105072618e44fc40578072122c32f8029058a003c0018107056a039c73e89e908d60f6c0f580418b5a004201cc029020a041c00b89f90442122c00182b50036003c16d83cf065e04cc0af8011007640b47e3812a8053035c014402b8efe00ac0f14029820e041402b8111002627f403b8f6b06ad0066003810701ed001e007800300c20414001800708d611a42368029189200645d08ba702222e4c3b0807f16cd))) (q (q (ReplayFast.packedGroup 6 0x1961a2802280ab0dac02a403f807e0062030c47308f601aa02fc06500f9016e731803680ab10d47964053899a47c2024cb170c722b72021ce03018e3ada01fc2b30d561a0a01bc36f012e008a014c5a10171008e0248bbf0052260c01f8bf3006e010c506802300a62bd4830822917e1014e0248207177d012608a80368087043c01b403f807e45845df403f806e0c14741403980f2015c0c68060804700a44c18be900462e7c7418085006e0c1406f8bf28053044c01b4023806e008c1e98bf28047081c1018af5167e47d41048a8a8043398c117401f8222007c010810d004600a200fc01f0d52012401481af0222043416982ab008e2d740b28039005a062c02d403982ca06bc16982ab016e046c046805e805300a4100803280530434010802900ce006403c811100ae007c039803f03ba408c37a86ad008600e201fc07900ee0b540d791bd0fce01c437491fb062a014a014c03f005200ca01fc111008a00fc024810d0032007c02390230dea1ab47798043010201bc05a8ef680871bac8dc802500de025201fc0490052007c088810d00321ab401cc0470066408c37a86eb008a00e40408315015500e659a80a6805306bc0148ad903d2055c1278108805304440868023808e000c02491bd00890086354801f803e0434155900922c200840018049008e408c21191ff0dea029c1e1874c804300640118044803f06140194017855a402200ad1b91e2a0f82004c021002a02d418e80090c2a010c4d182091562127c8dc86eb0e561ba414a83051842126c0ed91b7176900266078009003e10b2004cc0f016a005c0148c110012265c0878229006900a605a8017021e10e40344017802e00a48b0831c80532fdc00b80b5060a2d2c004899720aa1ba47778d89062200d200bcbf71822125c60780150042002418e8997058a005c3e68207040608c43488ba9160a2d2c12f85ad23e6030a00fc431016900560108015016a007c0858962802b00d400a804312c5008608a80b4803f02d400a810f0069005618e8b8b1706184430684730536223405a820704062b5458e8015060a2dac5c6896b04221214846878b0a6600a200ac31d171602d4087803509a20c145c691f504120302001c025003a006400182b7002a1ab41c88054802b009400e80390032000c011859f056e02cc057815f065e06bc03d801523d200ec8d88fab036a04cc15e8467000e00841048056800700ac102801900f201d4001829d017e007c08681ed00ce01cc0478076807300941b880bb004a007401c8371022d00e61b88333007d0076013802500720dc400e403980724584044c027003900e60128027003a00e40f68041806607fc0154039804a009c00e8019055a1ab417a827f03da04441c3859f046e0f7c0eb80a10272473c31680151f5a17dc79c91791d2605d401c8049034a00cc0458e4f03c2010411f8bc90111022e05e80a903be379c045809b0612024a020ce431c9a373c0638e5f0bbe10ec732841702e6391a01cc039017a37ea01cc1751ca2396c72a8e4b0a12069401c85df1cae052c1228e44807f010401f401d80320072061cab101832a7c30a8a6a817f081c0dd803e817700640214027821e04340038c6b004d025e05d81e50416025a05dc1e501760d4c1a28e0a817738041a68eae814709a40518bda81730fac2fa40b7855643a200ec01d022d000e001811e816b000c1b140b38006096a058c003176502be0018eda815b000c5ad40ab80063002053c00317fd02960018bb08137000c50e409580063032049c0031415024600189248117000c50a4089800627da043c00315a502060018b8880ff000c588407d80062c0a03cc00314d101de0018a5a80eb000c5234073800626ea038c003155901b600189a080d7000c4ca406780062aba030c0031539015e001893680a7000c54a405180062aaa026c0031459012e0018c1e8093000c60e4047800628aa022c003133d010e089801c8083000c7c7401d8046007201fc0031fca2baa01cc1f70182031c6e5403780062fba011c1110226008a01ac1911461008e0018023006a1ac4018801b02d601348ec842f06c618ac755403580620ad400d845302d5008e018801b02d606bc15a807908fe167c19785c7236201f42918159085e18b430080228067000c5ac4031800e009e0018c668037002408980188013044c004400f8c0a17043264009802604440018009000e003c1508bb1020e28ac24c803e8013002400d8061003b00c4003401b8006001c0078667003a0d8c82680030432002416d82b5020e006c8908a2b183a009c23c401d800e0074018c2070057000c587401d8006002416d8007001e0a8407382b5035e041c00d840d145e00740568ef908ee2ffa00ed1f302ae022c05f40118b8a0b8c0ab83771ed207c432383f101b1003e083801d004a000c007904d000d003e00184970d0e105c00891d9001e00ac14a8a2f075d00ae0018b97048e280a012c0031835004615a80e700120b6c0d7840d0916025423f859f065e004405b8139017d0076001801d004a26345f040258006306c87f8008803b000c60e801b8012098c17181af056a105c07380368033000c033401380062e1a007c00323510026089800316b2080c0888113000f2f74001c00f000600248938003001e092c0214003801e000c00e80070532) (ReplayFast.packedGroup 5 0x24219800b004e10e400c8437003e000c81f801700e2030401c4003840a011400180830cce004405a85c5007222cc2b591ca801b0024219800b004e10e400c8437003e1ab43548381003602d41028039207e00440014009801e10bc00680190012007c01380150222075400b80b5004a00840ff820500662b0c011402580fe07fc10280250159005e3568016804b07b4026804b239a01c2011c05701224734036402180be021a00ac00f085e0034004801f004e000c08891610023018432d8019008a00ac04a8013008e029400a80b1041e0142007c009001a003c33382ad0d5a4024001400f803e00ac01280010016009c0ff8033001e011469a86e91dde02946a38046801f001c008800e8037021c03e807f000a2522006c1150011002e00d816a801302240898431086a008400684cb099a008c2b2802d005e0674004802907763e7c01d806280131594005802720c241bc004402f9e7201640c1400b9cc6079c005819c805b008404480230976132c0068431086a0c14328802d006a00dc01780551cc6079c0ce803d06a2093201bc7a70b8e056201ac049009d00be01780c71c0a0194709402f9d723b1c0338e1c805b022401080230aca15a426684cb086210d40139061005a16840668327001204d415790f0801318ac0c1836d001100b604484cd09963f0a006c0890042008c0108089005e00b40138021011200dc0178431086a418431584cb099a060c1b6800d03ce002601f8009006900fe021803f018e019c762403f9c22019470d402f886200ba01bc431039e00b4017c305001d00b67f492188053132c0294023886210d426581a5034e1ea402d40218046022408984350042132c26684c5046a398c0c191f1025e05447ea40238112044c2188435004200a401680230996386c6fc80c5032a061c6e28e2123863782016ca6b0052013c54f818d127100a6034802914fe41848d0402980d20824102906115d900860448027086a10c408984cb099a008401b8029005a434434c9061099a132c01f809d23e100b67e58e80805328f417390610c561a641578fcb0bea00a4066802f005a3d5201bc05d20c227247b64021886a008463c803700bb0c1451e403780ba18ac79582af01d90086218843500de01cc157821300d60084830922d15fe094c38f803680e743443158fcb203609bc12987a9006d01be51e82db00d643443158fcb203617d4128821b013d01ae16d902b013222d2034c0c304120c72031c49d00c63b7c7d84063893a18bc73b8f92801f0d5484f800f190501260518207009101460de80e2800f01441048205000e007c015402380c6008a033c3490045)) (q (ReplayFast.packedGroup 1 0x4c0048439086e10cc000804f0062001c04a903f000a0072000c0090872007c0208001001210e400f800300550006004843303da0002001c205001a) (ReplayFast.packedGroup 0 0x2421c84330016011400484390032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29347 : (runProg 6 (evenMask 217) (s29347,get4 s29347 0) p29347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s29347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4218,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5262,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2156,Z5809,Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R Z6842 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z260 8),Z4414,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1491 93),Z5371,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z6080,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3207,Z7523,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z758 80),Z4706,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5480,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6380,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨Z997,Z5148,Z997,Z997⟩,⟨Z1936,Z5624,Z1936,Z1936⟩,⟨Z2743,Z6612,Z2743,Z2743⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4258,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,Z5296,Z1307,Z1307⟩,⟨(R u108 Z2217 108),(R (R Z5872 u60 60) u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2990,(R Z6871 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4503 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1507 29),Z5401,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6132,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u120 Z3292 120),(R Z7720 u92 92),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5066,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z5521,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6428,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3589⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5186,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1969,Z5673,Z1969,Z1969⟩,⟨(R u120 Z2776 120),Z6676,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4309,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1370,Z5318,Z1370,Z1370⟩,⟨(R u45 Z2302 45),(R Z5990 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3038,Z7029,Z3038,Z3038⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4548,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u29 Z1555 29),Z5425,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2472 108),(R Z6180 u74 74),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3328,Z7770,Z3328,Z3328⟩⟩,⟨⟨Z926,Z5090,Z926,Z926⟩,⟨Z1815,Z5550,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z6524 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩,⟨⟨(R u24 Z1108 24),Z5207,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2020 103),Z5715,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2820 120),(R Z6723 u68 68),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4359 u60 60) u124 124),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1434 u12 12),Z5339,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2325 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7151 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),Z4615,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1593 93),Z5453,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R Z6262 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3425⟩,⟨⟨Z972,Z5114,Z972,Z972⟩,⟨Z1847,(R (R Z5585 u60 60) u124 124),Z1847,Z1847⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6568 u64 64),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3756⟩,⟨⟨(R u24 Z1155 24),Z5233,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2058 103),Z5746,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 Z2874 120),(R Z6803 u68 68),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4234,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5268,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u108 Z2164 108),Z5816,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2942,(R Z6848 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z281,Z4426,Z281,Z281⟩,⟨(R u93 Z1495 93),Z5377,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z6088,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3228,Z7542,Z3228,Z3228⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4727 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1723,Z5493,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6392,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3503⟩,⟨⟨(R u24 Z1001 24),Z5158,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1946,Z5645,Z1946,Z1946⟩,⟨(R Z2757 u56 56),Z6622,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4276,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1323,Z5302,Z1323,Z1323⟩,⟨Z2229,(R Z5958 u68 68),Z2229,Z2229⟩,⟨(R Z2994 u124 124),Z6893,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z4518,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1527 93),Z5407,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6140,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u120 Z3299 120),(R Z7727 u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨Z1760,Z5530,Z1760,Z1760⟩,⟨Z2575,Z6436,Z2575,Z2575⟩,Z3614⟩,⟨⟨Z1042,Z5193,Z1042,Z1042⟩,⟨Z1974,(R (R Z5690 u60 60) u124 124),Z1974,Z1974⟩,⟨Z2780,Z6692,Z2780,Z2780⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4319,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1401,(R (R Z5324 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2313 109),(R Z5998 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3044,Z7087,Z3044,Z3044⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4568,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1565 29),Z5430,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2478 108),(R Z6196 u74 74),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3339,(R Z7775 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z933,(R (R Z5099 u60 60) u124 124),Z933,Z933⟩,⟨Z1822,Z5558,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3665⟩,⟨⟨Z1128,Z5211,Z1128,Z1128⟩,⟨(R u103 Z2024 103),Z5720,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2827 103),(R (R Z6730 u64 64) u68 68),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4368,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1471 29),Z5347,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),(R Z6036 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3175,(R (R Z7245 u74 74) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4652,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6288 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3451⟩,⟨⟨Z982,Z5131,Z982,Z982⟩,⟨Z1856,Z5593,Z1856,Z1856⟩,⟨(R u120 Z2667 120),Z6580,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3762⟩,⟨⟨Z1190,Z5238,Z1190,Z1190⟩,⟨(R u120 Z2068 120),(R (R Z5758 u60 60) u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2883 120),(R Z6809 u68 68),(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4246,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1278,Z5278,Z1278,Z1278⟩,⟨(R u108 Z2176 108),(R (R Z5851 u60 60) u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2963,(R Z6853 u68 68),Z2963,Z2963⟩⟩,⟨⟨Z291,(R (R Z4459 u60 60) u124 124),Z291,Z291⟩,⟨(R u93 Z1499 93),Z5383,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z6096,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3235 u64 64),(R Z7556 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4732,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1733,Z5501,Z1733,Z1733⟩,⟨(R u49 Z2532 49),(R Z6408 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3525⟩,⟨⟨Z1005,Z5163,Z1005,Z1005⟩,⟨Z1954,Z5653,Z1954,Z1954⟩,⟨Z2768,Z6654,Z2768,Z2768⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4293,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1355 u92 92),(R (R Z5310 u60 60) u124 124),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5966 u68 68) u75 75),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2999,Z6963,Z2999,Z2999⟩⟩,⟨⟨Z343,Z4531,Z343,Z343⟩,⟨(R u93 Z1532 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6152,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3313 u124 124),(R Z7740 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z906,Z5075,Z906,Z906⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R Z6496 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩,⟨⟨(R u93 Z1076 93),Z5197,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2007 103),(R (R Z5699 u60 60) u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6708 u64 64),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4334,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5328,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2317 109),(R Z6010 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3048 u124 124),(R Z7118 u92 92),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z466,Z4593,Z466,Z466⟩,⟨(R u29 Z1569 29),Z5436,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R Z6212 u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,Z7810,Z3357,Z3357⟩⟩,⟨⟨Z959,Z5104,Z959,Z959⟩,⟨Z1830,Z5572,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6548,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩,⟨⟨(R Z1142 u88 88),(R (R Z5219 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2028 103),(R (R Z5735 u60 60) u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2831,(R (R Z6747 u64 64) u68 68),Z2831,Z2831⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4388,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1483 29),Z5353,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),Z6050,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3181 u64 64),(R (R Z7376 u64 64) u75 75),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4672,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u80 Z1642 80),Z5463,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2515 113),(R Z6360 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3458⟩,⟨⟨Z986,Z5137,Z986,Z986⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨(R u49 Z2688 49),Z6588,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3767⟩,⟨⟨(R Z1196 u88 88),Z5247,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2107,(R (R Z5786 u60 60) u124 124),Z2107,Z2107⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6829 u68 68) u92 92),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4251,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1292 93),Z5283,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,(R (R Z5861 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2978,(R Z6858 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R Z295 u72 72),Z4488,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1503 29),Z5388,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6118,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3259,(R (R Z7587 u64 64) u92 92),Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5061,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5508,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6416,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩,⟨⟨Z1009,Z5176,Z1009,Z1009⟩,⟨Z1963,(R (R Z5660 u60 60) u124 124),Z1963,Z1963⟩,⟨(R u120 Z2772 120),Z6664,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3824⟩⟩,⟨⟨⟨Z61,(R (R Z4304 u60 60) u124 124),Z61,Z61⟩,⟨(R (R Z1359 u74 74) u92 92),Z5314,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5978 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3018,(R Z7000 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4542 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1536 93),Z5420,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6164,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3320,Z7746,Z3320,Z3320⟩⟩,⟨⟨Z922,(R (R Z5085 u60 60) u124 124),Z922,Z922⟩,⟨(R u103 Z1796 103),Z5540,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R Z6510 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3639⟩,⟨⟨Z1091,Z5202,Z1091,Z1091⟩,⟨(R u103 Z2013 103),Z5707,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6718 u68 68),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4345,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1414,Z5334,Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R Z6018 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,(R Z7125 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z483 u12 12),Z4603,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1583 93),Z5442,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2497 49),(R (R Z6232 u64 64) u74 74),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3417,Z7844,Z3417,Z3417⟩⟩,⟨⟨Z968,Z5109,Z968,Z968⟩,⟨(R Z1839 u44 44),(R (R Z5578 u60 60) u124 124),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6556,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3715⟩,⟨⟨Z1146,Z5224,Z1146,Z1146⟩,⟨(R u8 Z2043 8),(R (R Z5740 u60 60) u124 124),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2868 120),(R (R Z6795 u68 68) u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4140⟩⟩,⟨⟨⟨Z244,(R (R Z4409 u60 60) u124 124),Z244,Z244⟩,⟨(R u93 Z1487 93),Z5362,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6066,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3196,Z7493,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z712 80),Z4692,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5474,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6368,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3488⟩,⟨⟨Z993,Z5143,Z993,Z993⟩,⟨(R u109 Z1906 109),Z5607,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R Z6600 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩,⟨⟨Z1200,(R (R Z5255 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z5800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R (R Z6836 u68 68) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4220,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5263,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R Z2157 u44 44),Z5810,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2933 113),(R Z6845 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4415,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1492 93),Z5372,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),Z6082,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3208,Z7531,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z759 80),Z4708,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5489,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6382,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3496⟩,⟨⟨Z998,(R (R Z5154 u60 60) u124 124),Z998,Z998⟩,⟨Z1937,(R (R Z5635 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2751,Z6614,Z2751,Z2751⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4260,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1310,Z5297,Z1310,Z1310⟩,⟨(R u108 Z2218 108),(R Z5874 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2991,(R Z6872 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z300,(R (R Z4504 u60 60) u124 124),Z300,Z300⟩,⟨(R u29 Z1508 29),Z5402,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z6134,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3293,(R (R Z7722 u64 64) u92 92),Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5067,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z5526,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6430,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z5190 u60 60) u124 124),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1971,Z5675,Z1971,Z1971⟩,⟨Z2777,Z6678,Z2777,Z2777⟩,Z3850⟩⟩,⟨⟨⟨Z88,Z4310,Z88,Z88⟩,⟨Z1376,Z5320,Z1376,Z1376⟩,⟨(R u45 Z2303 45),(R Z5992 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3041,(R Z7051 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4550,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u29 Z1556 29),Z5426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2473 108),(R Z6182 u74 74),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3330,Z7771,Z3330,Z3330⟩⟩,⟨⟨Z927,Z5091,Z927,Z927⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z6528 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩,⟨⟨(R u24 Z1111 24),Z5208,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2021 103),Z5716,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6725 u68 68),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4360 u60 60) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5342,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2326 109),(R (R Z6028 u64 64) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7165,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4616,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z5454,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),(R Z6272 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3427⟩,⟨⟨Z979,(R (R Z5124 u60 60) u124 124),Z979,Z979⟩,⟨(R u108 Z1849 108),Z5586,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2660 120),Z6570,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3758⟩,⟨⟨(R u24 Z1158 24),Z5234,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z5750 u60 60) u124 124),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u120 Z2877 120),(R (R Z6805 u64 64) u68 68),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4236,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5272,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u108 Z2165 108),(R (R Z5840 u60 60) u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2946,(R Z6850 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z282,Z4448,Z282,Z282⟩,⟨(R u93 Z1496 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2365 109),Z6090,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3229,Z7543,Z3229,Z3229⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4728 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1729,(R (R Z5496 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2529 49),Z6396,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3505⟩,⟨⟨(R u24 Z1002 24),Z5159,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1947,(R (R Z5650 u60 60) u124 124),Z1947,Z1947⟩,⟨(R u120 Z2762 120),Z6624,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4280,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1327,(R (R Z5304 u60 60) u124 124),Z1327,Z1327⟩,⟨(R Z2241 u75 75),(R Z5960 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z2995 u124 124),(R Z6900 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z340,Z4519,Z340,Z340⟩,⟨(R u93 Z1528 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),Z6146,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u120 Z3304 120),(R (R Z7731 u64 64) u92 92),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z894,Z5072,Z894,Z894⟩,⟨Z1761,Z5531,Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6440,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩,⟨⟨(R u29 Z1044 29),Z5194,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z5691,Z1975,Z1975⟩,⟨Z2785,Z6696,Z2785,Z2785⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4326,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1404,Z5325,Z1404,Z1404⟩,⟨(R u109 Z2314 109),(R Z6000 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3045,(R Z7096 u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4579 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1566 29),Z5432,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6202 u74 74),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3341,(R Z7786 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z934,Z5100,Z934,Z934⟩,⟨Z1824,(R (R Z5569 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6538,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3668⟩,⟨⟨Z1131,Z5213,Z1131,Z1131⟩,⟨(R u103 Z2025 103),(R (R Z5722 u60 60) u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2828,(R (R Z6737 u68 68) u92 92),Z2828,Z2828⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4375,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1472 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),(R Z6038 u75 75),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3176,(R Z7285 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4655,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u24 Z1611 24),Z5459,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2512 113),(R (R Z6292 u64 64) u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452⟩,⟨⟨Z983,Z5133,Z983,Z983⟩,⟨(R u108 Z1858 108),(R (R Z5595 u60 60) u124 124),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2673 120),Z6582,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3763⟩,⟨⟨Z1191,(R (R Z5244 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u120 Z2070 120),Z5760,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2887 120),(R Z6810 u68 68),(R u120 Z2887 120),(R u120 Z2887 120)⟩,(R (R Z4177 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4247,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1281 93),Z5279,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,Z5852,Z2179,Z2179⟩,⟨Z2964,(R Z6854 u68 68),Z2964,Z2964⟩⟩,⟨⟨Z292,Z4462,Z292,Z292⟩,⟨Z1500,Z5384,Z1500,Z1500⟩,⟨(R u45 Z2385 45),(R Z6098 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,Z7559,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5057,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1735,Z5502,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6410,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩,⟨⟨(R u24 Z1006 24),Z5164,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1956,Z5654,Z1956,Z1956⟩,⟨Z2769,Z6656,Z2769,Z2769⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4294,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z5311 u60 60) u124 124),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5968 u68 68) u75 75),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3011,(R Z6984 u92 92),Z3011,Z3011⟩⟩,⟨⟨(R u103 Z344 103),Z4534,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1533 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6154,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3317,Z7742,Z3317,Z3317⟩⟩,⟨⟨Z907,Z5078,Z907,Z907⟩,⟨(R Z1787 u39 39),Z5536,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6500 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3632⟩,⟨⟨(R u93 Z1077 93),Z5198,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2009 103),Z5701,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6712 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4336,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5329,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2318 109),(R Z6012 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3049 u124 124),(R Z7120 u92 92),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z469,Z4595,Z469,Z469⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),(R Z6214 u74 74),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,(R Z7816 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z960,Z5105,Z960,Z960⟩,⟨Z1831,(R (R Z5574 u60 60) u124 124),Z1831,Z1831⟩,⟨Z2626,Z6550,Z2626,Z2626⟩,Z3703⟩,⟨⟨(R Z1143 u88 88),Z5220,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2029 103),Z5736,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2832 103),(R (R Z6758 u68 68) u74 74),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4393,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1484 93),Z5357,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),(R Z6058 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),(R (R Z7387 u64 64) u75 75),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4683 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u80 Z1648 80),Z5464,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3460⟩,⟨⟨Z988,Z5138,Z988,Z988⟩,⟨(R Z1894 u39 39),Z5603,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2693 49),Z6592,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3769⟩,⟨⟨(R Z1197 u88 88),Z5248,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6830 u68 68) u92 92),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4252,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1293 93),Z5284,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R (R Z5866 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2979,(R Z6860 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R Z296 u72 72),Z4496,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1504 29),Z5389,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z6120,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3260,(R Z7688 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5062,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5512,Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z6418,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3581⟩,⟨⟨Z1019,Z5177,Z1019,Z1019⟩,⟨Z1966,Z5662,Z1966,Z1966⟩,⟨(R u120 Z2773 120),Z6668,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4305,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1360,Z5315,Z1360,Z1360⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z5980 u68 68),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R Z3021 u60 60),Z7011,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4543 u60 60) u124 124),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1552,Z5421,Z1552,Z1552⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6168 u64 64),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3323,(R Z7747 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z923,Z5086,Z923,Z923⟩,⟨(R u103 Z1797 103),Z5541,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),(R Z6512 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3641⟩,⟨⟨Z1095,Z5203,Z1095,Z1095⟩,⟨(R u103 Z2015 103),Z5708,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2817 120),(R (R Z6720 u68 68) u92 92),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4347,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1415,Z5335,Z1415,Z1415⟩,⟨(R u109 Z2322 109),(R Z6020 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7126 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z525,(R (R Z4610 u60 60) u124 124),Z525,Z525⟩,⟨(R u93 Z1590 93),Z5443,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2500 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3420,Z7846,Z3420,Z3420⟩⟩,⟨⟨Z969,Z5110,Z969,Z969⟩,⟨(R Z1840 u44 44),Z5579,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2651 u56 56),Z6560,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3716⟩,⟨⟨(R Z1147 u88 88),Z5229,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2045 8),Z5742,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2869 120),(R Z6797 u68 68),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4144⟩⟩,⟨⟨⟨Z247,(R (R Z4410 u60 60) u124 124),Z247,Z247⟩,⟨(R u93 Z1488 93),Z5363,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z6070,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3198,Z7495,Z3198,Z3198⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4699 u60 60) u124 124),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5475,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6370,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3489⟩,⟨⟨(R u24 Z994 24),(R (R Z5145 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5614 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,Z6606,Z2731,Z2731⟩,Z3794⟩,⟨⟨(R u24 Z1202 24),Z5256,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2122 109),Z5801,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5265 u60 60) u124 124),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z2158 u44 44),(R (R Z5814 u60 60) u124 124),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2934 113),(R Z6846 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4416,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1493 93),Z5373,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),Z6084,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3209,Z7540,Z3209,Z3209⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4723 u60 60) u124 124),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5491 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩,⟨⟨Z999,Z5155,Z999,Z999⟩,⟨Z1940,(R (R Z5640 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2754,Z6616,Z2754,Z2754⟩,Z3810⟩⟩,⟨⟨⟨Z35,Z4270,Z35,Z35⟩,⟨Z1321,(R (R Z5300 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u108 Z2220 108),(R Z5954 u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2992,(R (R Z6873 u64 64) u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u8 Z302 8),Z4516,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1509 29),Z5403,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6136,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3294,(R Z7724 u92 92),Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5068,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1758,Z5527,Z1758,Z1758⟩,⟨(R u113 Z2558 113),Z6432,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R Z5191 u60 60) u124 124),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1972,(R (R Z5677 u60 60) u124 124),Z1972,Z1972⟩,⟨Z2778,Z6680,Z2778,Z2778⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4314,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1380,Z5321,Z1380,Z1380⟩,⟨(R u45 Z2306 45),(R Z5994 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3042,(R (R Z7057 u75 75) u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4552,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1557 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z6192 u74 74) u92 92),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3331,Z7773,Z3331,Z3331⟩⟩,⟨⟨Z931,Z5093,Z931,Z931⟩,⟨Z1819,Z5553,Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩,⟨⟨Z1114,Z5209,Z1114,Z1114⟩,⟨(R u103 Z2022 103),Z5718,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2822 120),(R Z6728 u68 68),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3881⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4363,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5343,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2328 109),Z6030,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7168,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4618,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),Z5455,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),(R Z6274 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3428⟩,⟨⟨Z980,Z5125,Z980,Z980⟩,⟨(R u108 Z1852 108),Z5588,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2661 120),Z6572,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3759⟩,⟨⟨Z1167,Z5235,Z1167,Z1167⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z5751 u60 60) u124 124),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2878 120),(R (R Z6807 u68 68) u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4243 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,(R (R Z5274 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2170,(R (R Z5844 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2952,(R Z6851 u68 68),Z2952,Z2952⟩⟩,⟨⟨Z283,(R (R Z4457 u60 60) u124 124),Z283,Z283⟩,⟨(R u93 Z1497 93),Z5380,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2381,Z6092,Z2381,Z2381⟩,⟨(R Z3232 u64 64),Z7544,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4730,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1730,Z5498,Z1730,Z1730⟩,⟨(R u49 Z2530 49),(R Z6398 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3506⟩,⟨⟨Z1003,Z5160,Z1003,Z1003⟩,⟨Z1948,(R (R Z5651 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u120 Z2763 120),(R Z6626 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4288,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1342,Z5305,Z1342,Z1342⟩,⟨(R u108 Z2270 108),(R (R Z5962 u68 68) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z2996 u124 124),Z6951,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4520,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1530 93),Z5410,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6148,Z2435,Z2435⟩,⟨(R u120 Z3305 120),Z7733,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z903,Z5073,Z903,Z903⟩,⟨Z1762,Z5532,Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z6444,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3618⟩,⟨⟨Z1065,Z5195,Z1065,Z1065⟩,⟨Z1976,Z5692,Z1976,Z1976⟩,⟨Z2787,(R Z6700 u64 64),Z2787,Z2787⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5326,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2315 109),(R Z6006 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3046 u124 124),Z7105,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4580 u60 60) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1567 29),Z5433,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6204 u74 74),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3351,Z7789,Z3351,Z3351⟩⟩,⟨⟨Z936,Z5101,Z936,Z936⟩,⟨Z1825,Z5570,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6540,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3672⟩,⟨⟨Z1138,Z5215,Z1138,Z1138⟩,⟨(R u103 Z2026 103),Z5723,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2829 103),(R Z6740 u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4380,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1475 29),Z5350,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z6046,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),(R Z7312 u75 75),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4663 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u24 Z1617 24),(R (R Z5461 u60 60) u124 124),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3455⟩,⟨⟨Z984,(R (R Z5135 u60 60) u124 124),Z984,Z984⟩,⟨(R u108 Z1861 108),Z5597,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2678 u124 124),Z6584,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3764⟩,⟨⟨Z1193,Z5245,Z1193,Z1193⟩,⟨Z2083,Z5773,Z2083,Z2083⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6812 u68 68),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4248,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1286 93),Z5280,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2187 u74 74),(R (R Z5854 u60 60) u124 124),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2965,(R (R Z6855 u64 64) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z293,Z4472,Z293,Z293⟩,⟨(R u29 Z1501 29),Z5385,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z6106 u75 75),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3242,(R Z7580 u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5058,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1736,(R (R Z5506 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6412,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩,⟨⟨(R u24 Z1007 24),Z5173,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1957,Z5656,Z1957,Z1957⟩,⟨Z2770,Z6658,Z2770,Z2770⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4296,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5312,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5974 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3015,(R Z6989 u92 92),Z3015,Z3015⟩⟩,⟨⟨(R u103 Z345 103),Z4536,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1534 93),Z5417,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6156,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3318,Z7743,Z3318,Z3318⟩⟩,⟨⟨Z920,Z5081,Z920,Z920⟩,⟨(R Z1788 u39 39),Z5537,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6502 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩,⟨⟨(R u93 Z1082 93),Z5199,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2010 103),(R (R Z5705 u60 60) u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2813 u39 39),(R Z6713 u68 68),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4343,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5330,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2319 109),(R Z6014 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3050 u124 124),(R Z7123 u92 92),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z478,Z4596,Z478,Z478⟩,⟨(R u93 Z1581 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),(R Z6216 u74 74),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3395,Z7835,Z3395,Z3395⟩⟩,⟨⟨Z962,Z5106,Z962,Z962⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨Z2628,Z6552,Z2628,Z2628⟩,Z3708⟩,⟨⟨(R Z1144 u88 88),Z5221,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,Z5737,Z2030,Z2030⟩,⟨(R u103 Z2833 103),(R (R Z6770 u68 68) u75 75),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4396,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1485 93),Z5358,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6062,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3183,(R Z7390 u75 75),Z3183,Z3183⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4684 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5470 u60 60) u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2517 113),Z6364,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3462⟩,⟨⟨Z989,Z5141,Z989,Z989⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5605 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z6596,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3773⟩,⟨⟨(R Z1198 u88 88),Z5249,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),Z5788,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z6831 u68 68) u92 92),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4254,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1299 93),Z5293,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2210 u44 44),(R (R Z5867 u60 60) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2982,(R Z6861 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4501 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1505 29),Z5398,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6128 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3261,(R Z7709 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5063,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,(R (R Z5518 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6420,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3582⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R Z5180 u60 60) u124 124),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1967,Z5666,Z1967,Z1967⟩,⟨(R u120 Z2774 120),(R Z6672 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4306,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1368,Z5316,Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R (R Z5986 u68 68) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),Z7014,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4544 u60 60) u124 124),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1553,Z5422,Z1553,Z1553⟩,⟨(R u80 Z2470 80),(R (R Z6172 u74 74) u75 75),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3325,(R Z7758 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z924,Z5087,Z924,Z924⟩,⟨(R u103 Z1808 103),Z5542,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),(R Z6514 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3642⟩,⟨⟨(R u24 Z1099 24),(R (R Z5205 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2016 103),Z5710,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2818 120),(R Z6721 u68 68),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4348,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1418,(R (R Z5337 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2323 109),(R Z6022 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7146,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z531,(R (R Z4611 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1591 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),(R Z6256 u75 75),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3422⟩,⟨⟨Z970,(R (R Z5112 u60 60) u124 124),Z970,Z970⟩,⟨Z1845,Z5580,Z1845,Z1845⟩,⟨(R Z2652 u60 60),Z6564,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3733⟩,⟨⟨Z1148,Z5230,Z1148,Z1148⟩,⟨(R u8 Z2048 8),(R (R Z5744 u60 60) u124 124),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2871 120),(R Z6798 u68 68),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4146⟩⟩,⟨⟨⟨(R u8 Z249 8),(R (R Z4411 u60 60) u124 124),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1489 93),Z5368,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6072,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3205,(R Z7514 u92 92),Z3205,Z3205⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4700 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5478 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6372,Z2522,Z2522⟩,Z3491⟩,⟨⟨(R u24 Z995 24),Z5146,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5616,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,Z6608,Z2734,Z2734⟩,Z3795⟩,⟨⟨(R u24 Z1203 24),Z5259,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2133,(R (R Z5804 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z6839 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5267,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2159 u44 44),(R (R Z5815 u60 60) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2939 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4420,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1494 93),Z5375,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),Z6086,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,Z7541,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4724 u60 60) u124 124),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6386,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3500⟩,⟨⟨(R u24 Z1000 24),Z5156,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1943,(R (R Z5644 u60 60) u124 124),Z1943,Z1943⟩,⟨(R Z2755 u56 56),Z6620,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4272,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1322,Z5301,Z1322,Z1322⟩,⟨(R u108 Z2223 108),(R Z5956 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2993 u124 124),(R Z6876 u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u8 Z305 8),Z4517,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1510 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6138,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u120 Z3298 120),(R Z7725 u92 92),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5070 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,(R (R Z5529 u60 60) u124 124),Z1759,Z1759⟩,⟨Z2574,Z6434,Z2574,Z2574⟩,Z3613⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5192,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1973,Z5678,Z1973,Z1973⟩,⟨Z2779,(R Z6688 u64 64),Z2779,Z2779⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4316,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1383,Z5322,Z1383,Z1383⟩,⟨(R u45 Z2312 45),(R Z5996 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3043,(R Z7066 u75 75),Z3043,Z3043⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4556,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1564 29),Z5429,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2477 80),(R Z6194 u74 74),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3337,Z7774,Z3337,Z3337⟩⟩,⟨⟨Z932,Z5095,Z932,Z932⟩,⟨Z1821,(R (R Z5556 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6534,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3663⟩,⟨⟨Z1127,Z5210,Z1127,Z1127⟩,⟨(R u103 Z2023 103),Z5719,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6729 u68 68),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4364,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1468 29),Z5345,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z6034 u74 74),Z2329,Z2329⟩,⟨Z3158,(R Z7207 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4620,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1604,Z5457,Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R Z6280 u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3430⟩,⟨⟨Z981,Z5127,Z981,Z981⟩,⟨(R u108 Z1855 108),Z5589,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2666 120),Z6578,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3761⟩,⟨⟨Z1186,Z5236,Z1186,Z1186⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5755,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2880 120),(R Z6808 u68 68),(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4244 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1255 29),Z5276,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2174 108),(R (R Z5850 u60 60) u124 124),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2953,(R Z6852 u68 68),Z2953,Z2953⟩⟩,⟨⟨Z290,(R (R Z4458 u60 60) u124 124),Z290,Z290⟩,⟨(R u93 Z1498 93),Z5381,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z6094,Z2382,Z2382⟩,⟨(R Z3234 u64 64),(R Z7545 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4731,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1731,(R (R Z5500 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z6400 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3519⟩,⟨⟨Z1004,(R (R Z5162 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1950,Z5652,Z1950,Z1950⟩,⟨(R u120 Z2764 120),(R Z6628 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4292,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5306,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5964 u68 68) u74 74),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z2998 u124 124),(R Z6958 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4527,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1531 93),Z5411,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6150,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u120 Z3310 120),Z7735,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z904,Z5074,Z904,Z904⟩,⟨Z1763,Z5533,Z1763,Z1763⟩,⟨(R u49 Z2578 49),(R Z6448 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3619⟩,⟨⟨(R u93 Z1070 93),Z5196,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2004 103),(R (R Z5695 u60 60) u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2805,Z6704,Z2805,Z2805⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4332,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1408 u92 92),Z5327,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6008 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u124 124),(R Z7106 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4588,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1568 29),Z5434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2481 80),(R Z6210 u74 74),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3352,(R Z7807 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z958,Z5102,Z958,Z958⟩,⟨Z1828,Z5571,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6546,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3674⟩,⟨⟨Z1140,Z5216,Z1140,Z1140⟩,⟨(R u103 Z2027 103),Z5724,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2830 103),(R Z6746 u68 68),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4384,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1476 29),Z5351,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z6048,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3180 u64 64),(R (R Z7350 u75 75) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,Z4667,Z671,Z671⟩,⟨(R (R Z1629 u16 16) u64 64),Z5462,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3456⟩,⟨⟨Z985,Z5136,Z985,Z985⟩,⟨(R Z1867 u68 68),Z5598,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2682 49),Z6586,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3765⟩,⟨⟨(R Z1195 u88 88),Z5246,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6817 u64 64) u68 68),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4250,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1287 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R (R Z5860 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2970 u60 60),(R Z6857 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z294 u72 72),Z4476,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1502 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),Z6114,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3258,(R Z7582 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5060,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1737,(R (R Z5507 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6414,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3555⟩,⟨⟨(R u24 Z1008 24),(R (R Z5175 u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1962,Z5658,Z1962,Z1962⟩,⟨(R u120 Z2771 120),Z6660,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4302 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1358 u74 74),Z5313,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5976 u68 68),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3016,Z6993,Z3016,Z3016⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4541 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1535 93),Z5418,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6160,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3319,Z7745,Z3319,Z3319⟩⟩,⟨⟨Z921,Z5083,Z921,Z921⟩,⟨Z1789,(R (R Z5539 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R Z6504 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩,⟨⟨(R u93 Z1083 93),Z5201,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2012 103),(R (R Z5706 u60 60) u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2815 120),(R (R Z6715 u68 68) u75 75),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4344,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1412 u75 75),Z5331,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2320 109),(R Z6016 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,(R Z7124 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R Z481 u12 12),Z4599,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1582 93),Z5441,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),(R Z6224 u74 74),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3413,(R Z7842 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z967,Z5108,Z967,Z967⟩,⟨Z1837,Z5576,Z1837,Z1837⟩,⟨(R (R Z2649 u56 56) u60 60),Z6554,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3710⟩,⟨⟨(R Z1145 u88 88),Z5223,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,Z5738,Z2041,Z2041⟩,⟨(R u120 Z2867 120),(R (R Z6771 u68 68) u75 75),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4400,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1486 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z6064,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3195,(R Z7490 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z696,Z4688,Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5471,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6366,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩,⟨⟨(R u24 Z990 24),Z5142,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z1905 109),Z5606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R Z6598 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3774⟩,⟨⟨(R Z1199 u88 88),Z5253,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,(R (R Z6833 u68 68) u92 92),Z2893,Z2893⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4256,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1304,(R (R Z5295 u60 60) u124 124),Z1304,Z1304⟩,⟨(R Z2211 u44 44),Z5868,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2989,(R (R Z6862 u64 64) u68 68),Z2989,Z2989⟩⟩,⟨⟨Z298,(R (R Z4502 u60 60) u124 124),Z298,Z298⟩,⟨(R u29 Z1506 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6130,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3263,(R (R Z7711 u64 64) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5064,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,Z5519,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6426,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3585⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5184 u60 60) u124 124),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1968,(R (R Z5669 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u120 Z2775 120),Z6674,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1369,Z5317,Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R (R Z5988 u68 68) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,(R Z7015 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u8 Z360 8),Z4546,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1554 29),Z5424,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2471 80),(R Z6178 u74 74),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3326,Z7761,Z3326,Z3326⟩⟩,⟨⟨Z925,Z5088,Z925,Z925⟩,⟨(R u103 Z1809 103),(R (R Z5548 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2602 113),(R Z6520 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩,⟨⟨(R u24 Z1107 24),Z5206,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2019 103),(R (R Z5714 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6722 u68 68),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4358 u60 60) u124 124),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1424,Z5338,Z1424,Z1424⟩,⟨(R u109 Z2324 109),(R Z6024 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7150,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4612 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1592 93),Z5452,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R Z6260 u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3424⟩,⟨⟨Z971,Z5113,Z971,Z971⟩,⟨(R u108 Z1846 108),(R (R Z5584 u60 60) u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6566 u64 64),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3735⟩,⟨⟨(R u24 Z1154 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2057 103),Z5745,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 Z2872 120),(R Z6800 u68 68),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4148⟩⟩,⟨⟨⟨(R u8 Z250 8),(R (R Z4412 u60 60) u124 124),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u93 Z1490 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6078,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3206,(R Z7516 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R Z748 u16 16),Z4703,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5479,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6378,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3493⟩,⟨⟨(R u24 Z996 24),Z5147,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1924,(R (R Z5622 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2742,Z6610,Z2742,Z2742⟩,Z3797⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),Z5261,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2136,(R (R Z5808 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z6840 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29347 ok29347)
