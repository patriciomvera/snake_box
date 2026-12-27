import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s19107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297915703657241051164) (lf 57349) (lf 57349)) (node (lf 1396146674501828646) (lf 8560172030501967134728) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 106994141370981130044981282) (lf 3424599)) (node (node (lf 13557137547) (lf 8264952085320225423400) (lf 13557137547) (lf 13557137547)) (node (lf 127008023060679) (lf 8560036937906308562980) (lf 127008023060679) (lf 127008023060679)) (lf 7449976939) (lf 1080953530968047640)) (node (node (lf 10268876937) (lf 963880277192015918) (lf 10268876937) (lf 10268876937)) (node (lf 8707854109071898132620) (lf 9076734934150581715000) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181) (lf 138546787147830)) (node (node (lf 11342766245) (lf 1135019264605519936) (lf 11342766245) (lf 11342766245)) (lf 14564384967) (lf 3211535) (lf 9297933715856727310360))) (node (node (node (lf 872488965) (lf 918820090991198236) (lf 872488965) (lf 872488965)) (node (lf 35737953542169) (lf 6789140486433576091660) (lf 35737953542169) (lf 35737953542169)) (lf 7047258181) (lf 3342697)) (node (node (lf 95118293049477) (lf 1008898683964227624) (lf 95118293049477) (lf 95118293049477)) (node (lf 48933166948361) (lf 8560172045895129923620) (lf 48933166948361) (lf 48933166948361)) (lf 139104127590573) (lf 963859940924637212)) (node (node (lf 14765236372) (lf 918833285130879028) (lf 14765236372) (lf 14765236372)) (node (lf 14027432137) (lf 8560181070686570725444) (lf 14027432137) (lf 14027432137)) (lf 7986913385) (lf 1135017065582231619)) (node (node (lf 24741897609229) (lf 8855446071655795523656) (lf 24741897609229) (lf 24741897609229)) (lf 123709622509769) (lf 3162407) (lf 8264952076524132401176))) (node (node (node (lf 11074183301) (lf 1008892084880850972) (lf 11074183301) (lf 11074183301)) (node (lf 417835) (lf 747687700647411726) (lf 417835) (lf 417835)) (lf 15369543845) (lf 3375485)) (node (node (lf 29139004497941) (lf 900814488306450476) (lf 29139004497941) (lf 29139004497941)) (node (lf 119311039013061) (lf 1153040262869221412) (lf 119311039013061) (lf 119311039013061)) (lf 62129856946281) (lf 1008898686447255592)) (node (node (lf 55528357437477) (lf 1008905281033994292) (lf 55528357437477) (lf 55528357437477)) (node (lf 7718232147) (lf 9076861061328427384936) (lf 7718232147) (lf 7718232147)) (lf 14020088513050675216444) (lf 123153758814275)) (node (node (lf 1974445) (lf 9298240000213807661152) (lf 1974445) (lf 1974445)) (lf 1810525) (lf 3424567) (lf 1080947480969347096))) (node (node (node (lf 13356032135) (lf 7896125283639350624284) (lf 13356032135) (lf 13356032135)) (node (lf 680003) (lf 7305649324896429572116) (lf 680003) (lf 680003)) (lf 16040911015) (lf 756694357796782104)) (node (node (lf 1253511) (lf 1080958477025542188) (lf 1253511) (lf 1253511)) (node (lf 59928820162629) (lf 8707908129171172032550) (lf 59928820162629) (lf 59928820162629)) (lf 132507057856721) (lf 8456265774)) (node (node (lf 92370185240710) (lf 1008923970718318646) (lf 92370185240710) (lf 92370185240710)) (lf 16443285653) (lf 3187075) (lf 9297861658262689251352)) (node (node (lf 64325255864341) (lf 6789140484234552836104) (lf 64325255864341) (lf 64325255864341)) (lf 16980353181) (lf 3227973) (lf 963853891597418520)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704901438930972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515577) (lf 1153035862943596552) (lf 1515577) (lf 1515577)) (lf 1876131) (lf 3318163)) (node (node (lf 9887797112474035109892) (lf 918826688061112360) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 44535120453701) (lf 7231952429390097743908) (lf 44535120453701) (lf 44535120453701)) (lf 62129722712141) (lf 83571339976728)) (node (node (lf 14563877001) (lf 963882476215304238) (lf 14563877001) (lf 14563877001)) (node (lf 13960298694) (lf 1153040264211398712) (lf 13960298694) (lf 13960298694)) (lf 1135041812513980596) (lf 112155286855744)) (node (node (lf 128105521160359) (lf 1135024762163740736) (lf 128105521160359) (lf 128105521160359)) (lf 1777753) (lf 3195157) (lf 83567179055128))) (node (node (node (lf 1409392645) (lf 85770363060252) (lf 1409392645) (lf 1409392645)) (node (lf 3825639449) (lf 7969732107153134878732) (lf 3825639449) (lf 3825639449)) (lf 7852564549) (lf 3408241)) (node (node (lf 148435076464646) (lf 94566456082476) (lf 148435076464646) (lf 148435076464646)) (node (lf 57729796874249) (lf 7969885242734605287460) (lf 57729796874249) (lf 57729796874249)) (lf 8855504637150434525356) (lf 1080953531236483100)) (node (node (lf 6509797401) (lf 1135006070465888308) (lf 6509797401) (lf 6509797401)) (node (lf 15101206729) (lf 8560226107782356140102) (lf 15101206729) (lf 15101206729)) (lf 7986683961) (lf 1080976071694614604)) (node (node (lf 11068532865973856059404) (lf 1135017065716875336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 123709622395033) (lf 3326247) (lf 83567179120664))) (node (node (node (lf 1105927) (lf 900805692213428252) (lf 1105927) (lf 1105927)) (node (lf 4362575901) (lf 936838887815544846) (lf 4362575901) (lf 4362575901)) (lf 7047274535) (lf 3473789)) (node (node (lf 99516339626131) (lf 94566456229932) (lf 99516339626131) (lf 99516339626131)) (node (lf 128106595131529) (lf 9076843009546522525732) (lf 128106595131529) (lf 128106595131529)) (lf 1657386792662171752) (lf 94568939175980)) (node (node (lf 88255274414891845003001860) (lf 117653516058678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564352197) (lf 9076897092324469669996) (lf 14564352197) (lf 14564352197)) (lf 140754468831452) (lf 138546921832515)) (node (node (lf 3691405331) (lf 828752499644497956) (lf 3691405331) (lf 3691405331)) (lf 8389369933) (lf 3440955) (lf 8265042148516679974936))) (node (node (node (lf 9740205152082650513412) (lf 8265105201110486532124) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1613893) (lf 8781388850795878055956) (lf 1613893) (lf 1613893)) (lf 7584161865) (lf 83567380381720)) (node (node (lf 1761415) (lf 98964502642734) (lf 1761415) (lf 1761415)) (node (lf 100344827885064449117683724) (lf 1153051258119880742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17248952553) (lf 963869287243235380)) (node (node (lf 126455045701766) (lf 123153758814262) (lf 126455045701766) (lf 126455045701766)) (lf 1098997070428668052) (lf 3350935) (lf 756688304577249304)) (node (node (lf 101716973625493) (lf 1153011673687425032) (lf 101716973625493) (lf 101716973625493)) (lf 1843297) (lf 3227975) (lf 9298239960631389061144)))) (node (node (node (node (lf 1138823) (lf 8264916049926136627228) (lf 1138823) (lf 1138823)) (node (lf 3825655861) (lf 1153051256106614792) (lf 3825655861) (lf 3825655861)) (lf 1892515) (lf 3490145)) (node (node (lf 13758472331) (lf 92367432974376) (lf 13758472331) (lf 13758472331)) (node (lf 57729796874311) (lf 8560118002699601379364) (lf 57729796874311) (lf 57729796874311)) (lf 62129722466349) (lf 85766403637276)) (node (node (lf 119309428007049) (lf 1080987063388209198) (lf 119309428007049) (lf 119309428007049)) (node (lf 1712209) (lf 8781713129760258621496) (lf 1712209) (lf 1712209)) (lf 7986667575) (lf 131952334995520)) (node (node (lf 15637749925) (lf 123153758814272) (lf 15637749925) (lf 15637749925)) (lf 5973401673) (lf 3473693) (lf 1008889885857529880))) (node (node (node (lf 4630814725) (lf 7896017197248293535772) (lf 4630814725) (lf 4630814725)) (node (lf 3825541145) (lf 9076536751577721241612) (lf 3825541145) (lf 3825541145)) (lf 16443580645) (lf 3195253)) (node (node (lf 1155209) (lf 8855247897879028072492) (lf 1155209) (lf 1155209)) (node (lf 119310502125765) (lf 8560226089090658467876) (lf 119310502125765) (lf 119310502125765)) (lf 69826572574767) (lf 85770363232284)) (node (node (lf 158336117375004) (lf 9298059832039456702516) (lf 158336117375004) (lf 158336117375004)) (node (lf 1843409) (lf 9076843033735778336848) (lf 1843409) (lf 1843409)) (lf 7047159865) (lf 112158642372675)) (node (node (lf 130303739076749) (lf 8855446073854818779212) (lf 130303739076749) (lf 130303739076749)) (lf 761883) (lf 3506477) (lf 1008889885857595416))) (node (node (node (lf 2617368583) (lf 1080949679992602652) (lf 2617368583) (lf 2617368583)) (node (lf 8389107765) (lf 1107975676205760526) (lf 8389107765) (lf 8389107765)) (lf 7986798631) (lf 3383707)) (node (node (lf 10537345173) (lf 8265060173910305767468) (lf 10537345173) (lf 10537345173)) (node (lf 8560226109437932765320) (lf 1153052357497307172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192107241) (lf 1008900880973979692)) (node (node (lf 8412490009117514285188) (lf 8456241206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14161584277) (lf 1720444884832141406) (lf 6641530511643681980440)) (node (node (lf 31339638579237) (lf 972886377069330459) (lf 31339638579237) (lf 31339638579237)) (lf 15101305037) (lf 3375425) (lf 7896125281440327368728))) (node (node (node (lf 110512261111943) (lf 8855446047466539712540) (lf 110512261111943) (lf 110512261111943)) (node (lf 13758963909) (lf 9076626827968315326484) (lf 13758963909) (lf 13758963909)) (lf 108807456308923179341512744) (lf 83567380529176)) (node (node (lf 3825410069) (lf 8456159278) (lf 3825410069) (lf 3825410069)) (node (lf 114912724082885) (lf 9076680890955053170744) (lf 114912724082885) (lf 114912724082885)) (lf 7986913395) (lf 10939269174)) (node (node (lf 57727112241189) (lf 963880277192015936) (lf 57727112241189) (lf 57727112241189)) (lf 65426915254343) (lf 3178761) (lf 6641602569237720039448)) (node (node (lf 101167217803412) (lf 8781397851398063046664) (lf 101167217803412) (lf 101167217803412)) (lf 141302345441489) (lf 3408201) (lf 756690502392545308)))) (node (node (node (node (lf 1335435) (lf 810733698323693596) (lf 1335435) (lf 1335435)) (node (lf 31339772715033) (lf 738667307118739468) (lf 31339772715033) (lf 31339772715033)) (lf 1990819) (lf 3195235)) (node (node (lf 13758472325) (lf 8265060171711282511912) (lf 13758472325) (lf 13758472325)) (node (lf 48933703852101) (lf 1153022670682914852) (lf 48933703852101) (lf 48933703852101)) (lf 132507057823949) (lf 85766202220572)) (node (node (lf 1946329101) (lf 900818886352879668) (lf 1946329101) (lf 1946329101)) (node (lf 62128917192777) (lf 1153052358839484472) (lf 62128917192777) (lf 62128917192777)) (lf 16577872086) (lf 8456265792)) (node (node (lf 15637749897) (lf 918844283602698312) (lf 15637749897) (lf 15637749897)) (lf 5973286937) (lf 3277089) (lf 810731500105793560))) (node (node (node (lf 13221568645) (lf 85766202376220) (lf 13221568645) (lf 13221568645)) (node (lf 12416614552) (lf 9076626823570268815372) (lf 12416614552) (lf 12416614552)) (lf 15906676933) (lf 3449251)) (node (node (lf 1204243) (lf 963864884029079596) (lf 1204243) (lf 1204243)) (node (lf 128107132035271) (lf 9076734923155465437220) (lf 128107132035271) (lf 128107132035271)) (lf 16175194347) (lf 92369915920424)) (node (node (lf 1351843) (lf 8265105214304626065460) (lf 1351843) (lf 1351843)) (node (lf 16174948557) (lf 9076861052532334362712) (lf 16174948557) (lf 16174948557)) (lf 1024123) (lf 117656200593475)) (node (node (lf 61026049777679) (lf 1135019264740130892) (lf 61026049777679) (lf 61026049777679)) (lf 1810643) (lf 3391797) (lf 900803493190172696))) (node (node (node (lf 11208302727) (lf 8265042150715703230492) (lf 11208302727) (lf 11208302727)) (node (lf 175926223011896) (lf 1108015258624950286) (lf 175926223011896) (lf 175926223011896)) (lf 15638257863) (lf 3506559)) (node (node (lf 10537312389) (lf 963864886713696300) (lf 10537312389) (lf 10537312389)) (node (lf 1679563) (lf 1153022670817132582) (lf 1679563) (lf 1679563)) (lf 16175194345) (lf 94566456254508)) (node (node (lf 56628540203047) (lf 109959619084342) (lf 56628540203047) (lf 56628540203047)) (lf 14564237461) (lf 17249042656) (lf 7526974227183351070744)) (node (node (lf 64324987412517) (lf 140753326931995) (lf 64324987412517) (lf 64324987412517)) (lf 2072797) (lf 3522881) (lf 918817895323631640))) (node (node (node (lf 13490266249) (lf 1134992876461064220) (lf 13490266249) (lf 13490266249)) (node (lf 12027736542807803314182) (lf 7231871364596804927524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1049465172316979368) (lf 963859940656201752)) (node (node (lf 3825410057) (lf 123151745286190) (lf 3825410057) (lf 3825410057)) (node (lf 121509793800333) (lf 7969930289725995352120) (lf 121509793800333) (lf 121509793800333)) (lf 2007157) (lf 123156241842230)) (node (node (lf 31338833158153) (lf 109959619084352) (lf 31338833158153) (lf 31338833158153)) (lf 12618104422856248672326) (lf 3326217) (lf 7527046284777389129752)) (node (node (lf 1098979476296204436) (lf 9076626821371245559816) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 140752589619408) (lf 3490125) (lf 7379454319987958022172))))) (node (node (node (node (node (lf 90117) (lf 756690507761254428) (lf 90117) (lf 90117)) (node (lf 11437512781245968695334) (lf 7674737322161552801800) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1892581) (lf 3490135)) (node (node (lf 1155085) (lf 900812289283113000) (lf 1155085) (lf 1155085)) (node (lf 14430036103) (lf 8707610890496253411364) (lf 14430036103) (lf 14430036103)) (lf 16040960235) (lf 1080947480969371672)) (node (node (lf 12416393365) (lf 1008916274136809518) (lf 12416393365) (lf 12416393365)) (node (lf 8707854109071898083468) (lf 1153035866164822072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980549861) (lf 10939777078)) (node (node (lf 12416524455) (lf 112158642372672) (lf 12416524455) (lf 12416524455)) (lf 16577667287) (lf 3244303) (lf 774702707247513624))) (node (node (node (lf 1409359877) (lf 963856087935991836) (lf 1409359877) (lf 1409359877)) (node (lf 4362543157) (lf 7231862344203410636812) (lf 4362543157) (lf 4362543157)) (lf 7047258149) (lf 3285391)) (node (node (lf 112711552966797) (lf 94562295332908) (lf 112711552966797) (lf 112711552966797)) (node (lf 57729259970569) (lf 9002893903664964468772) (lf 57729259970569) (lf 57729259970569)) (lf 139104127393965) (lf 963856087936163868)) (node (node (lf 14765236364) (lf 963869282075672628) (lf 14765236364) (lf 14765236364)) (node (lf 15101206733) (lf 8560226106682844512324) (lf 15101206733) (lf 15101206733)) (lf 7986913337) (lf 109959619084355)) (node (node (lf 59926403915789) (lf 9298167929425630068808) (lf 59926403915789) (lf 59926403915789)) (lf 123709622509721) (lf 3211559) (lf 8855247886883911794712))) (node (node (node (lf 13221666949) (lf 1080949679992520732) (lf 13221666949) (lf 13221666949)) (node (lf 11585104750432842235930) (lf 828752495148040206) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 1892455) (lf 3391869)) (node (node (lf 83417800140907063963435012) (lf 963864884029161516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 128107132035269) (lf 8707908128071660404772) (lf 128107132035269) (lf 128107132035269)) (lf 62129856946257) (lf 1080956280485314600)) (node (node (lf 55528894341157) (lf 1080962875072053300) (lf 55528894341157) (lf 55528894341157)) (node (lf 1761491) (lf 1153051262549065832) (lf 1761491) (lf 1761491)) (lf 14020088513050138345532) (lf 1135039058432458864)) (node (node (lf 1974441) (lf 1080987064327864416) (lf 1974441) (lf 1974441)) (lf 6510321741) (lf 3506487) (lf 1134990677303099416))) (node (node (node (lf 22541666164741) (lf 8265060165114212745244) (lf 22541666164741) (lf 22541666164741)) (node (lf 1614019) (lf 7674584206371291693076) (lf 1614019) (lf 1614019)) (lf 16577781959) (lf 774708756306296856)) (node (node (lf 1761433) (lf 1135001672554086444) (lf 1761433) (lf 1761433)) (node (lf 44535388872717) (lf 8781695105466144456742) (lf 44535388872717) (lf 44535388872717)) (lf 16175177961) (lf 98966985687092)) (node (node (lf 126455112851618) (lf 1080981565829988406) (lf 126455112851618) (lf 126455112851618)) (lf 1098999269854691524) (lf 3195139) (lf 702645113209454616)) (node (node (lf 93089501971846011145191444) (lf 7674584199774221926408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510338135) (lf 3342661) (lf 8855446045267516456984)))) (node (node (node (node (lf 1106053) (lf 774704902110019612) (lf 1106053) (lf 1106053)) (node (lf 35737953558581) (lf 1153040260990173192) (lf 35737953558581) (lf 35737953558581)) (lf 1925351) (lf 3375457)) (node (node (lf 9887797121270128132100) (lf 963862685005905960) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 57729259987013) (lf 7305739405685070168100) (lf 57729259987013) (lf 57729259987013)) (lf 62129722712109) (lf 756694358065217564)) (node (node (lf 14564139161) (lf 1008918473160097838) (lf 14564139161) (lf 14564139161)) (node (lf 15973613770) (lf 8707908139066776682552) (lf 15973613770) (lf 15973613770)) (lf 7986896951) (lf 117653516083264)) (node (node (lf 128104447402121) (lf 117656200593472) (lf 128104447402121) (lf 128104447402121)) (lf 53332287348809) (lf 3277077) (lf 900803493190025240))) (node (node (node (lf 4630618117) (lf 810733698457960476) (lf 4630618117) (lf 4630618117)) (node (lf 35737953443865) (lf 8560027917512914272268) (lf 35737953443865) (lf 35737953443865)) (lf 7852564517) (lf 3457393)) (node (node (lf 1215997189164187654) (lf 810742495222071340) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 57730333745161) (lf 8560181053094384680996) (lf 57730333745161) (lf 57730333745161)) (lf 9298240007368015970476) (lf 1134996726765027356)) (node (node (lf 6510092317) (lf 98964502741044) (lf 6510092317) (lf 6510092317)) (node (lf 16174948553) (lf 1153035867104346182) (lf 16174948553) (lf 16174948553)) (lf 7852597337) (lf 1080976068271767619)) (node (node (lf 11611185293) (lf 8265105227498765598796) (lf 11611185293) (lf 11611185293)) (lf 1008925627905540248) (lf 3375405) (lf 900803493190090776))) (node (node (node (lf 1006706695) (lf 918820090991345692) (lf 1006706695) (lf 1006706695)) (node (lf 8389140541) (lf 972867685371379726) (lf 8389140541) (lf 8389140541)) (lf 7449927751) (lf 3506557)) (node (node (lf 10537312403) (lf 8265042159511796252716) (lf 10537312403) (lf 10537312403)) (node (lf 128107668971721) (lf 1153049058962374692) (lf 128107668971721) (lf 128107668971721)) (lf 1657386792662171728) (lf 94568939257900)) (node (node (lf 99517413499013) (lf 123151745286198) (lf 99517413499013) (lf 99517413499013)) (node (lf 16443449555) (lf 1153056760375722092) (lf 16443449555) (lf 16443449555)) (lf 139104597410012) (lf 6198808653873847435288)) (node (node (lf 7717969971) (lf 891802890870751259) (lf 7717969971) (lf 7717969971)) (lf 6241755165) (lf 3473723) (lf 8855337958876459368472))) (node (node (node (lf 79791760605869319544422404) (lf 8855401011470265925660) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11953832472922519257092) (lf 9076536755975767752724) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584161833) (lf 810731500307120152)) (node (node (lf 117657945915526) (lf 4295409710) (lf 117657945915526) (lf 117657945915526)) (node (lf 100344827939109294114947084) (lf 9076870032243798425638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175145169) (lf 963869282075697204)) (node (node (lf 1384489) (lf 1135039055815114806) (lf 1384489) (lf 1384489)) (lf 1098999269854576788) (lf 3449251) (lf 7379454317788934766616)) (node (node (lf 134702591025317) (lf 6789149491433807593480) (lf 134702591025317) (lf 134702591025317)) (lf 6510288977) (lf 3293511) (lf 1080947481909264408)))) (node (node (node (node (lf 1204359) (lf 8855211860285916020764) (lf 1204359) (lf 1204359)) (node (lf 35737953558569) (lf 9076870015751124008968) (lf 35737953558569) (lf 35737953558569)) (lf 1990891) (lf 3514795)) (node (node (lf 95118293049483) (lf 7527172394363048755240) (lf 95118293049483) (lf 95118293049483)) (node (lf 44535120453641) (lf 8707691955289546227748) (lf 44535120453641) (lf 44535120453641)) (lf 59930162339885) (lf 810737553593761820)) (node (node (lf 972878684850651272) (lf 1135030259721961518) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 53331750395977) (lf 9076861034940148318264) (lf 53331750395977) (lf 53331750395977)) (lf 69826975031351) (lf 131948912074816)) (node (node (lf 128105521160357) (lf 131949851967552) (lf 128105521160357) (lf 128105521160357)) (lf 5973401625) (lf 3178785) (lf 1134990677302951960))) (node (node (node (lf 9463472261) (lf 8264952078723155656732) (lf 9463472261) (lf 9463472261)) (node (lf 101716973658265) (lf 8781397853597086302220) (lf 101716973658265) (lf 101716973658265)) (lf 15638241477) (lf 3252619)) (node (node (lf 1712269) (lf 9297969755648862617644) (lf 1712269) (lf 1712269)) (node (lf 128106595147973) (lf 8707800041680603316260) (lf 128106595147973) (lf 128106595147973)) (lf 69826438324271) (lf 774711505823563816)) (node (node (lf 303139) (lf 900818889976905780) (lf 303139) (lf 303139)) (node (lf 1974481) (lf 9076861048134287851600) (lf 1974481) (lf 1974481)) (lf 1693418338862694456) (lf 1008923970718318659)) (node (node (lf 129753983254668) (lf 9298167931624653324364) (lf 129753983254668) (lf 129753983254668)) (lf 778267) (lf 3359023) (lf 1080947480969265176))) (node (node (node (lf 4764852231) (lf 1134992876326354972) (lf 4764852231) (lf 4764852231)) (node (lf 4094009373) (lf 140748494503950) (lf 4094009373) (lf 4094009373)) (lf 6912794663) (lf 3408255)) (node (node (lf 99516071190661) (lf 9298077842039919706156) (lf 99516071190661) (lf 99516071190661)) (node (lf 8560262142083443769480) (lf 8560118003799113007142) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175194349) (lf 1080958479508570156)) (node (node (lf 8412526037914533249156) (lf 963880277192015926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16443482329) (lf 1720444884832075870) (lf 702645108377616408)) (node (node (lf 31339638579221) (lf 1062977062656868379) (lf 31339638579221) (lf 31339638579221)) (lf 16980386013) (lf 3408193) (lf 8265060162915189489688))) (node (node (node (lf 10268778629) (lf 9298167905236374257692) (lf 10268778629) (lf 10268778629)) (node (lf 15369609413) (lf 1153049057888632852) (lf 15369609413) (lf 15369609413)) (lf 1080992019110461640) (lf 900803493189935128)) (node (node (lf 5972893717) (lf 109955995140142) (lf 5972893717) (lf 5972893717)) (node (lf 112713566560397) (lf 1153029269094957112) (lf 112713566560397) (lf 112713566560397)) (lf 7986896947) (lf 4496818230)) (node (node (lf 31338833174537) (lf 1008916274136809536) (lf 31338833174537) (lf 31338833174537)) (lf 103367511432038939215151174) (lf 3211529) (lf 774702702415675416)) (node (node (lf 134152768102564) (lf 1153012773199069192) (lf 134152768102564) (lf 134152768102564)) (lf 123709823844560) (lf 3375437) (lf 6641584557038233780252)))) (node (node (node (node (lf 1335443) (lf 85765531222044) (lf 1335443) (lf 1335443)) (node (lf 3825655849) (lf 6051198665889813790732) (lf 3825655849) (lf 3825655849)) (lf 8929278100447367282850) (lf 3178857)) (node (node (lf 11611119757) (lf 8265105207707556298792) (lf 11611119757) (lf 11611119757)) (node (lf 57729796874309) (lf 7305793448880598712356) (lf 57729796874309) (lf 57729796874309)) (lf 139104396091597) (lf 89620667170844)) (node (node (lf 85837127663780156267462668) (lf 1008905279020384308) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1513262256791060552) (lf 1153055657374416952) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 135805928259798) (lf 918844280247222339)) (node (node (lf 128105521160329) (lf 8265105225299742343240) (lf 128105521160329) (lf 128105521160329)) (lf 15101272279) (lf 3178789) (lf 7379508360984463310872))) (node (node (node (lf 10000375941) (lf 900805692213346332) (lf 10000375941) (lf 10000375941)) (node (lf 12416516248) (lf 1153049057351761932) (lf 12416516248) (lf 12416516248)) (lf 15906676901) (lf 3506553)) (node (node (lf 10109185075051814354963) (lf 1008900880973873196) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 128107668906183) (lf 1153035864822644772) (lf 128107668906183) (lf 128107668906183)) (lf 16175194343) (lf 92369916002344)) (node (node (lf 1368227) (lf 8855401024664405458996) (lf 1368227) (lf 1368227)) (node (lf 15101206729) (lf 9076870059731589120088) (lf 15101206729) (lf 15101206729)) (lf 1040507) (lf 1080987066810892384)) (node (node (lf 1360147563759878182) (lf 8855446079352376918102) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 1810635) (lf 3424565) (lf 918817891968090136))) (node (node (node (lf 13355786375) (lf 8855337961075482624028) (lf 13355786375) (lf 13355786375)) (node (lf 565315) (lf 140753326931982) (lf 565315) (lf 565315)) (lf 15638257831) (lf 3539327)) (node (node (lf 12147990677) (lf 8855446056262632734764) (lf 12147990677) (lf 12147990677)) (node (lf 1925323) (lf 1153035864956862502) (lf 1925323) (lf 1925323)) (lf 17248952559) (lf 10939269166)) (node (node (lf 88859811084653856798556166) (lf 1008918473160097846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16443449493) (lf 141304157569248) (lf 7895909108658213191704)) (node (node (lf 64324987412501) (lf 140753327054956) (lf 64324987412501) (lf 64324987412501)) (lf 1810589) (lf 3547567) (lf 8265105198911463276568))) (node (node (node (lf 7379454317793297612932) (lf 8264916056523206393896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 98531217821732469624815622) (lf 7305658340891777351716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080992019110232232) (lf 963853888912908312)) (node (node (lf 5972893705) (lf 131948912050222) (lf 5972893705) (lf 5972893705)) (node (lf 130305886822541) (lf 8560226100085774745656) (lf 130305886822541) (lf 130305886822541)) (lf 8389566517) (lf 123151745310774)) (node (node (lf 57728185999397) (lf 963882476215304256) (lf 57728185999397) (lf 57728185999397)) (lf 119311441748167) (lf 3195149) (lf 7895981166252251250712)) (node (node (lf 31339772796967) (lf 1153022668803866632) (lf 31339772796967) (lf 31339772796967)) (lf 843877) (lf 3178833) (lf 7527028272577902870556))))) (node (node (node (node (node (lf 90119) (lf 774704900902060060) (lf 90119) (lf 90119)) (node (lf 1396180759429439538) (lf 8560181037701221892104) (lf 1396180759429439538) (lf 1396180759429439538)) (lf 1925349) (lf 3359067)) (node (node (lf 42334217805837) (lf 1008898681950617640) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486466154191170060422) (lf 8781397866791225835556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726091) (lf 1134990677303123992)) (node (node (lf 14563877013) (lf 1080973869248479278) (lf 14563877013) (lf 14563877013)) (node (lf 16040730823) (lf 8560262128882793775160) (lf 16040730823) (lf 16040730823)) (lf 139104664461493) (lf 8456265782)) (node (node (lf 11342766217) (lf 1008923970718318656) (lf 11342766217) (lf 11342766217)) (lf 16577650887) (lf 3326223) (lf 810731499300438040))) (node (node (node (lf 2483101701) (lf 1008892084880785436) (lf 2483101701) (lf 2483101701)) (node (lf 31339638497305) (lf 7305649320498383061004) (lf 31339638497305) (lf 31339638497305)) (lf 7852630117) (lf 3342703)) (node (node (lf 7527046286980775231620) (lf 900814488306303020) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57730333810761) (lf 9076680879959936892964) (lf 57730333810761) (lf 57730333810761)) (lf 9298240007368016167116) (lf 1008895937198424092)) (node (node (lf 120956816359564) (lf 1008905279020466228) (lf 120956816359564) (lf 120956816359564)) (node (lf 16174948557) (lf 9076861041537218084932) (lf 16174948557) (lf 16174948557)) (lf 7986815065) (lf 963882476215304259)) (node (node (lf 11068316684945203691532) (lf 1008916276150272072) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 15101272265) (lf 3227943) (lf 9297969744653746339864))) (node (node (node (lf 13221798021) (lf 1134992876326273052) (lf 13221798021) (lf 13221798021)) (node (lf 4362575925) (lf 882795691481792526) (lf 4362575925) (lf 4362575925)) (lf 7449944167) (lf 3416479)) (node (node (lf 10182836931263069331460) (lf 1008900880973955116) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 128107668906181) (lf 8781695104366632828964) (lf 128107668906181) (lf 128107668906181)) (lf 62129856913489) (lf 1134999476013858856)) (node (node (lf 88253503491431971867082756) (lf 109955995140150) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1990867) (lf 9076870070726705397868) (lf 1990867) (lf 1990867)) (lf 141304224719085) (lf 1135039055815114819)) (node (node (lf 16107536552) (lf 1135030259856408672) (lf 16107536552) (lf 16107536552)) (lf 8389402717) (lf 3359035) (lf 83571339952152))) (node (node (node (lf 9740061028098481635332) (lf 8855355975473992138780) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1630403) (lf 7969732111551181389844) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 774702703288090648)) (node (node (lf 14429659271) (lf 98960341893166) (lf 14429659271) (lf 14429659271)) (node (lf 100344827939109294114947140) (lf 1153049059096592422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17248952557) (lf 98966985769012)) (node (node (lf 1035920284480454790) (lf 1080987063388209206) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 990910679371776148) (lf 3219847) (lf 6641584554839210524696)) (node (node (lf 93091568025198314593337364) (lf 8560027915313891016712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8523620447) (lf 3162439) (lf 9298167903037351002136)))) (node (node (node (node (lf 1204357) (lf 7527046286976412385308) (lf 1204357) (lf 1204357)) (node (lf 31339772813353) (lf 1153049057083326472) (lf 31339772813353) (lf 31339772813353)) (lf 1990887) (lf 3408225)) (node (node (lf 10537246859) (lf 1008898681950699560) (lf 10537246859) (lf 10537246859)) (node (lf 40136939708425) (lf 7674674287159932289060) (lf 40136939708425) (lf 40136939708425)) (lf 68727060930637) (lf 774708756574732316)) (node (node (lf 119307280490633) (lf 1008923970718318638) (lf 119307280490633) (lf 119307280490633)) (node (lf 15973613766) (lf 8781695115361749106744) (lf 15973613766) (lf 15973613766)) (lf 8523800663) (lf 123156241842240)) (node (node (lf 12416524453) (lf 1080987063388209216) (lf 12416524453) (lf 12416524453)) (lf 6510288983) (lf 3375389) (lf 918817891967942680))) (node (node (node (lf 2483200005) (lf 810733699129049116) (lf 2483200005) (lf 2483200005)) (node (lf 4362543145) (lf 8707601870102859120652) (lf 4362543145) (lf 4362543145)) (lf 6778560549) (lf 3482023)) (node (node (lf 148437156880394) (lf 7379508371979579588652) (lf 148437156880394) (lf 148437156880394)) (node (lf 99135754527527676485877828) (lf 9002902910864219226148) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9298240007367613317292) (lf 1134992876326379548)) (node (node (lf 6510092313) (lf 7527172400960118521908) (lf 6510092313) (lf 6510092313)) (node (lf 1712329) (lf 9076861042636729712710) (lf 1712329) (lf 1712329)) (lf 7852597305) (lf 1135019267223158860)) (node (node (lf 15906218149) (lf 8855401037858544992332) (lf 15906218149) (lf 15906218149)) (lf 778333) (lf 3391789) (lf 918817891968008216))) (node (node (node (lf 2617319431) (lf 963856087936139292) (lf 2617319431) (lf 2617319431)) (node (lf 4094074925) (lf 1044925280483049486) (lf 4094074925) (lf 4094074925)) (lf 7449927719) (lf 3539325)) (node (node (lf 86321931657349) (lf 9298059827641410191404) (lf 86321931657349) (lf 86321931657349)) (node (lf 128107668906121) (lf 8781713118765142343716) (lf 128107668906121) (lf 128107668906121)) (lf 1657386792662138960) (lf 918828892922937388)) (node (node (lf 6641602578041397330052) (lf 131948912050230) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564352149) (lf 1153056760509939822) (lf 14564352149) (lf 14564352149)) (lf 14093884496544902529118) (lf 6346382606463792283672)) (node (node (lf 92487031301390908245950482) (lf 891802894427799588) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8389369885) (lf 3522875) (lf 9298059816646293913624))) (node (node (node (lf 9740205152083657170950) (lf 9298122869240100470812) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97926681079912863791333380) (lf 8781397857995132813332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129453998121) (lf 89620398653464)) (node (node (lf 1253401) (lf 117653515976750) (lf 1253401) (lf 1253401)) (node (lf 100344827939107644646129676) (lf 1153052357631524902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17248952529) (lf 1008905279020490804)) (node (node (lf 31338833174565) (lf 131949851967542) (lf 31338833174565) (lf 31338833174565)) (lf 1761367) (lf 3482023) (lf 8264898033328603856920)) (node (node (lf 134702591025301) (lf 8560036922513145774088) (lf 134702591025301) (lf 134702591025301)) (lf 12986944728738600517712) (lf 3342663) (lf 1134990677437808664)))) (node (node (node (node (lf 1335431) (lf 9297933718055750565916) (lf 1335431) (lf 1335431)) (node (lf 35737953558553) (lf 1153052355618258952) (lf 35737953558553) (lf 35737953558553)) (lf 1925315) (lf 3539297)) (node (node (lf 10537246853) (lf 8265042157312772997160) (lf 10537246853) (lf 10537246853)) (node (lf 48933166964745) (lf 8781478931584518651940) (lf 48933166964745) (lf 48933166964745)) (lf 68726792233005) (lf 89620667088924)) (node (node (lf 237595) (lf 123153758814254) (lf 237595) (lf 237595)) (node (lf 62127843418185) (lf 1153051259327840312) (lf 62127843418185) (lf 62127843418185)) (lf 135805928259798) (lf 138546787147840)) (node (node (lf 12416524425) (lf 138546921832512) (lf 12416524425) (lf 12416524425)) (lf 6510288969) (lf 3211553) (lf 83571339804696))) (node (node (node (lf 10000343173) (lf 8855247889082935050268) (lf 10000343173) (lf 10000343173)) (node (lf 101716906541208) (lf 1153012773467504652) (lf 101716906541208) (lf 101716906541208)) (lf 15638241445) (lf 3375481)) (node (node (lf 1712265) (lf 94562295398444) (lf 1712265) (lf 1712265)) (node (lf 110514274869385) (lf 8781587017975575740452) (lf 110514274869385) (lf 110514274869385)) (lf 69826438291503) (lf 92369915854888)) (node (node (lf 319523) (lf 8265060178308352278580) (lf 319523) (lf 319523)) (node (lf 132506252353741) (lf 9076870055333542608976) (lf 132506252353741) (lf 132506252353741)) (lf 1693418338057388088) (lf 1080981565829988419)) (node (node (lf 25841409253391) (lf 1008918475173527628) (lf 25841409253391) (lf 25841409253391)) (lf 1007691) (lf 3457327) (lf 1134990677303017496))) (node (node (node (lf 4765048839) (lf 85770363207708) (lf 4765048839) (lf 4765048839)) (node (lf 8389107757) (lf 1107986671322202126) (lf 8389107757) (lf 8389107757)) (lf 16040927463) (lf 3441023)) (node (node (lf 12147957909) (lf 918828890439909420) (lf 12147957909) (lf 12147957909)) (node (lf 8560262142083443753096) (lf 8707691956389057855526) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 141303419363561) (lf 1135001675037114412)) (node (node (lf 8412526040113556504708) (lf 1008916274136809526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14832836757) (lf 141304224686305) (lf 702645109048705048)) (node (node (lf 64325255864371) (lf 1108015258624950299) (lf 64325255864371) (lf 64325255864371)) (lf 15101304989) (lf 3440961) (lf 8855355973274968883224))) (node (node (node (lf 11342651529) (lf 1008892086894460956) (lf 11342651529) (lf 11342651529)) (node (lf 8412634141899923931268) (lf 9076861015148939018260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080992019110461608) (lf 900803493190197272)) (node (node (lf 31337759285257) (lf 112155286831150) (lf 31337759285257) (lf 31337759285257)) (node (lf 121510062301381) (lf 9076689898154307928120) (lf 121510062301381) (lf 121510062301381)) (lf 16577896691) (lf 112155286855734)) (node (node (lf 57728185999399) (lf 1080973869248479296) (lf 57728185999399) (lf 57728185999399)) (lf 12618104422856315822162) (lf 3227913) (lf 774702703086764056)) (node (node (lf 134152768102548) (lf 8560117987306438590472) (lf 134152768102548) (lf 134152768102548)) (lf 140752589652184) (lf 3391821) (lf 756690502929416220)))) (node (node (node (node (lf 7158066364012550996100) (lf 85766202310684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825655833) (lf 6789068428839538032652) (lf 3825655833) (lf 3825655833)) (lf 1876069) (lf 3211625)) (node (node (lf 13758603405) (lf 8855446054063609479208) (lf 13758603405) (lf 13758603405)) (node (lf 44535120437257) (lf 7674728330355460833316) (lf 44535120437257) (lf 44535120437257)) (lf 139104396091565) (lf 85766403784732)) (node (node (lf 10537304204) (lf 1080962874132054068) (lf 10537304204) (lf 10537304204)) (node (lf 1513271052884082760) (lf 1153056756886061112) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 16577773782) (lf 963880277192015939)) (node (node (lf 3154485291) (lf 8855401035659521736776) (lf 3154485291) (lf 3154485291)) (lf 14564384969) (lf 3195173) (lf 7527082313574408159256))) (node (node (node (lf 11074117765) (lf 918820090991263772) (lf 11074117765) (lf 11074117765)) (node (lf 101716906541208) (lf 9076861010750892507148) (lf 101716906541208) (lf 101716906541208)) (lf 16443547845) (lf 3187075)) (node (node (lf 1220755) (lf 1080958476085542956) (lf 1220755) (lf 1220755)) (node (lf 119310502125705) (lf 8560262117887677497380) (lf 119310502125705) (lf 119310502125705)) (lf 131957436268774) (lf 918826693899681832)) (node (node (lf 1351717) (lf 8855446060660679245876) (lf 1351717) (lf 1351717)) (node (lf 16174948553) (lf 1153056759033544792) (lf 16174948553) (lf 16174948553)) (lf 2072701) (lf 1135030259721961539)) (node (node (lf 1360147563759878158) (lf 9298167937122211463254) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 1728715) (lf 3359031) (lf 963853888912883736))) (node (node (node (lf 1368199) (lf 9298059818845317169180) (lf 1368199) (lf 1368199)) (node (lf 581699) (lf 6125057704176870785044) (lf 581699) (lf 581699)) (lf 16577847527) (lf 734172511369134104)) (node (node (lf 6641530511650192507012) (lf 9298167914032467279916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1663115) (lf 9076770953051996094502) (lf 1663115) (lf 1663115)) (lf 16175194321) (lf 123156241842222)) (node (node (lf 88859811120682653817520134) (lf 1080976068271767606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16443482309) (lf 17248944352) (lf 8264843990133075312664)) (node (node (lf 31339638464533) (lf 140746615275528) (lf 31339638464533) (lf 31339638464533)) (lf 16980353229) (lf 3178821) (lf 8855401009271242670104))) (node (node (node (lf 1006739467) (lf 1008898681950552104) (lf 1006739467) (lf 1006739467)) (node (lf 14430052551) (lf 7674593222366639472676) (lf 14430052551) (lf 14430052551)) (lf 1080992018976014504) (lf 1008895936929988632)) (node (node (lf 5973155865) (lf 138546787123246) (lf 5973155865) (lf 5973155865)) (node (lf 8707854109071898132676) (lf 8707800052675719594040) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13724936101522781798452) (lf 131952334995510)) (node (node (lf 57727112224777) (lf 1008918473160097856) (lf 57727112224777) (lf 57727112224777)) (lf 14564384979) (lf 3260685) (lf 8264916047727113371672)) (node (node (lf 65424767508519) (lf 7305793433487435923464) (lf 65424767508519) (lf 65424767508519)) (lf 827459) (lf 3244369) (lf 7895963154052764991516))))) (node (node (node (node (node (lf 155659) (lf 6641602571436743295004) (lf 155659) (lf 155659)) (node (lf 1396180759429439526) (lf 8560226073697495678984) (lf 1396180759429439526) (lf 1396180759429439526)) (lf 1990885) (lf 3490139)) (node (node (lf 9887652997285959254020) (lf 900812289283194920) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1646665) (lf 1153012775078117412) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 89620399243288)) (node (node (lf 12416393353) (lf 1135017065582231598) (lf 12416393353) (lf 12416393353)) (node (lf 130855844004038) (lf 9076770962947600744504) (lf 130855844004038) (lf 130855844004038)) (lf 16980549813) (lf 109955995164736)) (node (node (lf 15637749927) (lf 1080981565829988416) (lf 15637749927) (lf 15637749927)) (lf 1108004270019068102) (lf 3424531) (lf 83566507966488))) (node (node (node (lf 4630585349) (lf 1080949679992455196) (lf 4630585349) (lf 4630585349)) (node (lf 3825639465) (lf 7674584201973245181964) (lf 3825639465) (lf 3825639465)) (lf 7315693637) (lf 3375473)) (node (node (lf 1215997189164187654) (lf 1008900880973807660) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 48933703852041) (lf 7674737337554715590692) (lf 48933703852041) (lf 48933703852041)) (lf 9298240007368016167084) (lf 1008892084880957468)) (node (node (lf 4362313753) (lf 1080962874132135988) (lf 4362313753) (lf 4362313753)) (node (lf 1712333) (lf 1153051260133146692) (lf 1712333) (lf 1712333)) (lf 7986815033) (lf 1008918473160097859)) (node (node (lf 11068532865973856059428) (lf 1080973870188331080) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 15101272217) (lf 3309863) (lf 810731504266543128))) (node (node (node (lf 7231862348606289805445) (lf 85770363125788) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362575917) (lf 891802890870751246) (lf 4362575917) (lf 4362575917)) (lf 7047274567) (lf 3441021)) (node (node (lf 86321931657363) (lf 1080958476085624876) (lf 86321931657363) (lf 86321931657363)) (node (lf 119310502109321) (lf 9003056033251550101540) (lf 119310502109321) (lf 119310502109321)) (lf 62129722695761) (lf 92369916510248)) (node (node (lf 88255274378863047984037892) (lf 112155286831158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430134419) (lf 1153052362329145452) (lf 14430134419) (lf 14430134419)) (lf 140754468896988) (lf 131949851967555)) (node (node (lf 3691421747) (lf 1135039055949430896) (lf 3691421747) (lf 3691421747)) (lf 6510321693) (lf 3391803) (lf 7896107267041817853976))) (node (node (node (lf 9740205143286557491204) (lf 918820094346887196) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1663171) (lf 8560027921910960783380) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 89620398587928)) (node (node (lf 1761427) (lf 1008905279020367918) (lf 1761427) (lf 1761427)) (node (lf 100344237589254090412032012) (lf 9076861025044543668262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 141303419314385) (lf 98960543318068)) (node (node (lf 1035920284480454790) (lf 1135030259721961526) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1098999269854691476) (lf 3260675) (lf 756688303906160664)) (node (node (lf 93091568025198314593222676) (lf 8707601867903835865096) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8523604055) (lf 3211591) (lf 1008889887871205400)))) (node (node (node (node (lf 1335429) (lf 7895981168451274506268) (lf 1335429) (lf 1335429)) (node (lf 31339772813337) (lf 9076861008551869251592) (lf 31339772813337) (lf 31339772813337)) (lf 1892547) (lf 3473761)) (node (node (lf 11610988683) (lf 1134999473396121640) (lf 11610988683) (lf 11610988683)) (node (lf 48933703852103) (lf 7969822192339821985828) (lf 48933703852103) (lf 48933703852103)) (lf 68727060930605) (lf 89620667023388)) (node (node (lf 119309428007061) (lf 117656200593454) (lf 119309428007061) (lf 119309428007061)) (node (lf 15973564614) (lf 1153049060304551992) (lf 15973564614) (lf 15973564614)) (lf 8523800631) (lf 123151745310784)) (node (node (lf 11342749833) (lf 1135030259721961536) (lf 11342749833) (lf 11342749833)) (lf 53332287348761) (lf 3391773) (lf 963853888912736280))) (node (node (node (lf 4630683653) (lf 7527082315773431414812) (lf 4630683653) (lf 4630683653)) (node (lf 4362543129) (lf 8781388846397831544844) (lf 4362543129) (lf 4362543129)) (lf 15906709733) (lf 3539313)) (node (node (lf 148437156880390) (lf 8264952087519248678956) (lf 148437156880390) (lf 148437156880390)) (node (lf 114912455614661) (lf 7969930278730879074340) (lf 114912455614661) (lf 114912455614661)) (lf 1957999) (lf 89620667678748)) (node (node (lf 158336117080088) (lf 8265042163909842763828) (lf 158336117080088) (lf 158336117080088)) (node (lf 16175079633) (lf 1153051260267364422) (lf 16175079633) (lf 16175079633)) (lf 7852466233) (lf 1135019264605519939)) (node (node (lf 15906218125) (lf 963882478899740748) (lf 15906218125) (lf 15906218125)) (lf 761931) (lf 3457325) (lf 963853888912801816))) (node (node (node (lf 4764803079) (lf 1008892084880932892) (lf 4764803079) (lf 4764803079)) (node (lf 4094074909) (lf 1098968476816801806) (lf 4094074909) (lf 4094074909)) (lf 7986798663) (lf 3359103)) (node (node (lf 99516339658901) (lf 900814491930394668) (lf 99516339658901) (lf 99516339658901)) (node (lf 8560262142083443769540) (lf 9076861023945032040484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1657386792527921232) (lf 963864889196724268)) (node (node (lf 8412526040113757855906) (lf 138546787123254) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16443400389) (lf 1720444884832141422) (lf 702645107840745496)) (node (node (lf 1482805) (lf 891820483057057819) (lf 1482805) (lf 1482805)) (lf 1843421) (lf 3350935) (lf 900803496814116888))) (node (node (node (lf 9740205152083657170948) (lf 963856090620674076) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11953940559313576148996) (lf 1153012774004375572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7047028777) (lf 89620398735384)) (node (node (lf 1677893641) (lf 123151745204270) (lf 1677893641) (lf 1677893641)) (node (lf 100344827939109294114897932) (lf 7969876246530466807864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1990771) (lf 98964502765620)) (node (node (lf 22542605918217) (lf 918844280247222336) (lf 22542605918217) (lf 22542605918217)) (lf 48934106587207) (lf 3547567) (lf 774702701878804504)) (node (node (lf 134702322458773) (lf 8707610875103090622472) (lf 134702322458773) (lf 134702322458773)) (lf 141302345474265) (lf 3375433) (lf 6346436651858344083484)))) (node (node (node (node (lf 1204363) (lf 774704906270769180) (lf 1204363) (lf 1204363)) (node (lf 4362543159) (lf 1153056753664835592) (lf 4362543159) (lf 4362543159)) (lf 1925283) (lf 3162467)) (node (node (lf 11610988677) (lf 8855337967672552390696) (lf 11610988677) (lf 11610988677)) (node (lf 57729259986953) (lf 9076626836764408348708) (lf 57729259986953) (lf 57729259986953)) (lf 132507057873101) (lf 85766403702812)) (node (node (lf 1286173) (lf 98960341909556) (lf 1286173) (lf 1286173)) (node (lf 62128917192781) (lf 9076870042139403075640) (lf 62128917192781) (lf 62128917192781)) (lf 16577872102) (lf 10939777088)) (node (node (lf 15637881001) (lf 8265060189303468556360) (lf 15637881001) (lf 15637881001)) (lf 6510288921) (lf 3244321) (lf 810731499434704920))) (node (node (node (lf 11074084997) (lf 810733703289798684) (lf 11074084997) (lf 11074084997)) (node (lf 12416614568) (lf 8707691942095406694412) (lf 12416614568) (lf 12416614568)) (lf 16443613413) (lf 3424633)) (node (node (lf 13959790728) (lf 900814488306368556) (lf 13959790728) (lf 13959790728)) (node (lf 119311039013063) (lf 9002947946860493013028) (lf 119311039013063) (lf 119311039013063)) (lf 13503521126143666995246) (lf 810740302842593320)) (node (node (lf 417827) (lf 9298077846437966217268) (lf 417827) (lf 417827)) (node (lf 15101206733) (lf 1153056758496673872) (lf 15101206733) (lf 15101206733)) (lf 1693417238545760312) (lf 1135024762163740739)) (node (node (lf 61026049810471) (lf 1080976069211586636) (lf 61026049810471) (lf 61026049810471)) (lf 104576584825608356753915930) (lf 3195187) (lf 83571339870232))) (node (node (node (lf 1122439) (lf 7896107269240841109532) (lf 1122439) (lf 1122439)) (node (lf 8389107741) (lf 140753058463758) (lf 8389107741) (lf 8389107741)) (lf 16577798375) (lf 3473791)) (node (node (lf 99516339626117) (lf 8265105209906579554348) (lf 99516339626117) (lf 99516339626117)) (node (lf 1663051) (lf 9076626837863919976486) (lf 1663051) (lf 1663051)) (lf 132507192074449) (lf 1135001672419401772)) (node (node (lf 30239724216359) (lf 1080973869248479286) (lf 30239724216359) (lf 30239724216359)) (lf 16443449541) (lf 17249042672) (lf 7379400274593406222360)) (node (node (lf 29140480991253) (lf 1108015258960576620) (lf 29140480991253) (lf 29140480991253)) (lf 1810637) (lf 3473729) (lf 9298077831044803428376))) (node (node (node (lf 13490135177) (lf 1080949680932519964) (lf 13490135177) (lf 13490135177)) (node (lf 1630279) (lf 6789149506826970382372) (lf 1630279) (lf 1630279)) (lf 8855486620552901755048) (lf 918817891968114712)) (node (node (lf 48929945329673) (lf 117653516058670) (lf 48929945329673) (lf 48929945329673)) (node (lf 114912724033677) (lf 1153030368606601272) (lf 114912724033677) (lf 114912724033677)) (lf 16443662547) (lf 117658683621430)) (node (node (lf 57727112241161) (lf 1135017065582231616) (lf 57727112241161) (lf 57727112241161)) (lf 12618104422856315822150) (lf 3293449) (lf 7379472332187444281368)) (node (node (lf 134152566636692) (lf 8707691939896383438856) (lf 134152566636692) (lf 134152566636692)) (lf 140752589652176) (lf 3457357) (lf 756690503600504860)))) (node (node (node (node (lf 1089541) (lf 900805692213280796) (lf 1089541) (lf 1089541)) (node (lf 35737953542185) (lf 6125057699778824273932) (lf 35737953542185) (lf 35737953542185)) (lf 7852597349) (lf 3309929)) (node (node (lf 13758734477) (lf 9298167911833444024360) (lf 13758734477) (lf 13758734477)) (node (lf 57730333745221) (lf 7969876235535350530084) (lf 57730333745221) (lf 57730333745221)) (lf 139104127590605) (lf 900805692213452828)) (node (node (lf 120956816359564) (lf 900818886352961588) (lf 120956816359564) (lf 120956816359564)) (node (lf 1513271053890756680) (lf 7674737355146901635140) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 135805928259798) (lf 1008916274136809539)) (node (node (lf 1417261) (lf 9298122893429356281928) (lf 1417261) (lf 1417261)) (lf 14564384921) (lf 3326245) (lf 7896017195049270280216))) (node (node (node (lf 13221601413) (lf 963856087936057372) (lf 13221601413) (lf 13221601413)) (node (lf 499763) (lf 738671705165299726) (lf 499763) (lf 499763)) (lf 16443547813) (lf 3219847)) (node (node (lf 1220629) (lf 94566456148012) (lf 1220629) (lf 1220629)) (node (lf 128106595147913) (lf 9076770951952484466724) (lf 128106595147913) (lf 128106595147913)) (lf 1974385) (lf 963862690173468712)) (node (node (lf 29140078370853) (lf 9298167918430513791028) (lf 29140078370853) (lf 29140078370853)) (node (lf 16175079633) (lf 8781713156148537688168) (lf 16175079633) (lf 16175079633)) (lf 14020088513050675347516) (lf 123156242088032)) (node (node (lf 1417385) (lf 1008923972731666518) (lf 1417385) (lf 1417385)) (lf 14765670602) (lf 3408183) (lf 1008889885857677336))) (node (node (node (lf 1630343) (lf 900805695837372444) (lf 1630343) (lf 1630343)) (node (lf 614467) (lf 6789140490831622602772) (lf 614467) (lf 614467)) (lf 16040911047) (lf 702645109250031640)) (node (node (lf 1253523) (lf 1008900882987483180) (lf 1253523) (lf 1253523)) (node (lf 1679437) (lf 1153040263003439142) (lf 1679437) (lf 1679437)) (lf 141303419347177) (lf 138546787147822)) (node (node (lf 88859811120685952352403462) (lf 112158642372662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14832672917) (lf 141304157569248) (lf 8855139800492854706200)) (node (node (lf 64325255864357) (lf 6125057697579801018376) (lf 64325255864357) (lf 64325255864357)) (lf 14832738461) (lf 3195205) (lf 9298122867041077215256))) (node (node (node (lf 13624254603) (lf 810740296198815784) (lf 13624254603) (lf 13624254603)) (node (lf 15503794375) (lf 7969741127546529169444) (lf 15503794375) (lf 15503794375)) (lf 1925227) (lf 1008889885857701912)) (node (node (lf 48932092846089) (lf 8456241198) (lf 48932092846089) (lf 48932092846089)) (node (lf 8117504253868195217548) (lf 8781587028970692018232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980549875) (lf 138549404860470)) (node (node (lf 57728185999369) (lf 1080976068271767616) (lf 57728185999369) (lf 57728185999369)) (lf 135804250415303) (lf 3162383) (lf 8855211858086892765208)) (node (node (lf 65424633258023) (lf 7674728314962298044424) (lf 65424633258023) (lf 65424633258023)) (lf 827427) (lf 3342673) (lf 8264898035527627112476))))))
set_option maxRecDepth 524288 in
private def p19107 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac22b84f189c611d2031c06309e205ac60e8a9d004e2abc6128a7d009a305c2ef863f0ae603ec0334c2588b205ac0b3c13b02cd307622c82b3181b10cc23c44f180c605ac15d8407984e11ea031caa7009e2acc6068a8d172a29f4203845508ae2ad42408c1d00c613c407d8aae980f03b411d44f19566115455a848108ae2ae4229813504ba2edc2f3863f0c32177c2008c0709e20d5c55b4c1d9572114c09a804f04ba13bc557844f0bce179431f863d0c3215c4200806709e2009c0118ab7153a0d8453144ef809e3014277440782d62acc6128aaf01f605ac0278c2b172a29f42298135009e097461680670046298c60e827b0bce18fc30c84070a2d30b612e85730af218fc2e786190bda101c6014c2b9572113c2f2863d0ae2019c0138a9d086611d4613c4e9157530966028b9514fa013c6138433153a30a46124c27972a29f40278c271853177c31f8c00984f11e41628a9d180a309612e826e984707b4610c0ef14c530062f38bb689df2ff40334407880e13bc23a840109b23002606c16b02e629f40b2c13b08b605925ddca8d09c611642178c0c80df11445dd406d80da00040374c1f856611ca28dc573070a18fc2ef851a983b0db460dc1031709306626f8472981b065c23a4bff88ea137e26f8aba97272ac45ff8be3155e2e4c53e804d181a2a3460a85730c7e177c60c82b3182e2a7260cc459182e2a74219819708f1305e12d8c10982b1164132806d00d203dc00f802717de298c54e82b3086609d4142834306be304e17983be981b2f8c557804d01fe01b42b9863f0bbe14a455c83850a352e4e22c813b181a2e4c546451b88b20994142851b056613d454e8ab7004e2fca608c02704dd30365f18aaf181314bc55d8ab7086230325f1c45904ca0aec5f14bff95622a9c5ff8c091561303e6028bb2981b116c0c384e908e9302e09a845302b930260278c0500d215e42e785ed171a2edc53e4c0784de2a72602c0270046298c1ac8a9c97ff2a9c5578c05151a2ffc53e8b9588b62e525ffcaaf17fe2a9a602c04f01fe14a4297806d15722adc2bc845709ea173c2f6825d0a362f0c1b68ab5089609ea601c27b06da146a5ffc04f01f62ffa5facaa7155e013c55c844f0bca18f42b88bf497f317ac5fc815a9803120455a4bff80da2ff62bc85cf0bda2eda227c25d089e0dc413d4bfb8eca2ada5fcc6090b4d15862b085dc8827104c25e4bbd80ba29f402f8aa708a6015c4f18295009203ec5de437d86fa0efa5fbc027153a0b14557816b050e2fd607d806c97e7096c214826e97e314bc55b4bef804a00845134bed8c1215da5f5c10900ae01ea5f4c43108f10ebe09983ae814f029c5f3c5a517cb18cc2c14be387020a125f0c33107e52dc60308b7097bf03441ed836697bb0cbc1fb4bdb858610cc23948b3916624a412a88aa9167092c122824711652f6609c803d029912b616c830881bb02f406e44ab879e0e941f94405895a10142554bd7892a06a45eac6490b5f18b42d74bd3888205525e8c3db023d0d461a883be95ff120c25e4afd89ea10f42844afb8806101425e44c195f62bfc2608afc979f03f41f587a10f62082c3df451d8b9e188228cc519081a14725dfc0cb177d05a62328168979b0f3c1f94bcb87aa0fca2edc65b0b9b090c2ed85cc979308145e3c6550b8318e42e04bc58a2214343db4bc388ba145a5e0c3db06c204825dfc3db024118c62f3863f0c612ef613c8bb100d92ece0278bb2977707f40ae4bb98ae215862b085e504f12ede229827984ba09e25dacb590ae12ebe5d68baf00d117ee5ce85fa9767097413c8069176317945d7c63d0ae12eb612e81350b4217940ae851104f52eae22a8474975328e408c8a70974f08741178944974b0e942af4ba38c8e18de299856b8ad618da5d0c24b0a7d2e7e12d826c973b18f42f241478266051a29fc5390a7d0d2e1a583be9737096c210829b04d913de27b83be875f0774211802d02910bfe283854684e30f5c13882fe85df095424a854285d30ba41d782ee8c530f24246862897330f742a445658a8e152427a84370835158e00485650ac52e5e5aa860a972b04ec5c9c18902cd2e462118146856f099415b4b8f89d60ae423d437f86fe0a125c6c13b08b6061c0b24b8b89d210c423a4b8988c61d925c3c3d706012e1605e80ea97070d0c1df4b8187ae0efa2c4c63f0b112dfe220804504e9167631f859c8ecb13d428d459f84161d9215bc381056e0a122b4c5690b3d2df61e683c711b92dee232816696f30f540914b7781b2032c00e4b4f87b62d3a5bac13b08ce05a22c5c6230b152dce31f85de96e3119c0b345ad8c8a16b2301c6130c0518062b586008b87180c30985c281470f7c051464f87c2048a30ec5df0c7e1872315c4fb04a2150223ec62b099511ee23d840308f918ae32786510c4d15b62b6862a96cf094c5b34b6f96aa19025b6c24f0a720f3427d85408b1f19142c74b6b96c209625b4c24b048e23322dcc6450b712d9e1e6848f0a852d96125824910b92d8e29c822309f6096429f8b618c86174a5afc0cf02412d760e3820496b703540894b598c7a16825abc65b0bb309642b7c56f0bb1185e2b08617080116d631685b48b6719442d946298996150c31486438c8a190a5aac6510c9d2d4e32786510ba1028e051812296a30f845a7c0d10241) (ReplayFast.packedGroup 6 0x111c027827b0bce179431f863d0bbe15c42958ab70a46298c01983610b422a7217dc183144d09b60878aaf13c600cc292852b15722adc27a826d14fa112402687651786118c55a8aa715622922136c4650ec9057628e8aae821f05741c0810e82bb043c4f184b702ba013426f818314f905760ae810f00be12dc4f18b710afd0576087805f096e278c01985730af215dc2e2863f0b9e182453e86190bbe18842d381350892057460d8a630046189455c80330a16148455d8ab704da0d5c54e426d8066096c210826d080211c416f847f097e1224559843705f51896019846308ae1d941588ab7153a107c137c25b04dd17162b9863f0bbe043c13289e300660184233828505622a7412d85a18842304225bc4b7151915fe2e289e2896f043c01984b708c616821bfc13502b9043e4f18aa7009e15fc019844704ba2e2c1b6827b0bca18f42b8810f0706189455c8521156e308c11c410f81da043c1bf4b8b954e15fc08585191572278c0278033088e148455b8b8b14fa2eb431e85710c4a03bc1ad8a629717060c11d4b7198363082558c135031206e45fc462580da278a2e2cc0500d515fe54689e3009e15fc2e7857901f201b20b4c05d027605a22d0c0330a5a2fea2bfc5ed0066151622382788a3b14740194523804603dc035451d8a622a3226fc04d09be04ec53e44f184b6108413744df809a2dc453e407f80fe0efa25bc5271571101e24283be85f7151425242f98af21474238419b86ae148455b4033956200cc14382fb05f2278c0cd840685f30bec55882f90066017c5f18aaf054213c2240c05f17c50d361a683be88af099402f8c0287fb06641fe42fb85f62abc546848117e10bee55882f908ae016c17d8ab9151a2ee4240cab105f2115c22c8033050e06645f4445785f2017c54689e315620be40198457156e148c55c82fb155e0a8454e8c2701c9115e17c8033050e2ac422c8431184e11ca1fec4d908ed0da62d286330b0602ba17cc2f906d10dae31e857e85f32ac4019828705f10da6553803315622a341b48aaf052a278c0cc8b8a86d300cc1438ab106d60da44f1436b954e0dac53e8055151a00cc1438ab1051a30140b98a9d08660d6453180f514920ff42398457157201bc227c5a10c7a15c403243fd88a6015409a84bf09b2138c55a8ab3037212040ad84b70b52173c312436b956200cc1438187080d0c0e32885c5048501c61eb8302806700cc02f807081cb11641fe40718066015c558803301ca01c40cb823a81cb03b455389e300e2012408580e502062abc531802300ce15e42e785ed089e146455c407186d62a3426f8aaf06d201c45c544df859a0da21b5ca8d154e278c1b584df14fa05cc5de8aae89bf2a9c4f1836b155e3024546436b951a012402e8a7d180a03e40b984de80c70fec13c403380c6278c558836b0065289e09d8b708773040403d436b857e0da60cc840686a30da41dc836a80672a9c03189e315622e940cd8033172a29f41a882cd05922abc54e845300aa03b412e80f314c602f45fe827b0bce18fc2ef80b1144e00ac5f98ab703da08f21a8cb9514fa066c23d845317ea0d425fec36d01d500ce558806313c62a9c5d2803305922a740cd80b1144e00ac5ca8a7d08a62fd455a845509b211d42188ab717e629240298c288067066c083807b006a00cc5318a2702322fde5e8875697eb01540588a27149201f40dc827901562f942f44ba5951a06645d2840697df10c45ddc45708e92ee62918ab6975f177c31f805518012e961668aaf171714a42978ab915762adc28dc4571715062e22d818b05923032278ca9d032e307226fcbfd00d5109e16c830a80df04d4037435189b22ad217cc197080d0bce17c82f306a1109617c8c1287fb10cc60f437f80d6008c53142fb84ca115c15d837e8313112c13c40639562018c0c4816b083a0ff422c8c1d05f611d21fec4df157206241fe8a7d02e62a34026816b154e30b40b5842509c611ec1628a9d08522adc5d28aba884b2acc2128427156e2a741ab8c27157615742ab83d317c1137e0c48457182e2acc2128ab707ff13d428b43fd831205ac0b242fb953a109c26f8ab2831310741ff83fb03120bec1fe8aaf0a362ae42788a7d009a30542bb86090b4e05740fe8bba8a3710740c482fb07fa2abc2788a7d009a146c60a44f185f611640c4841d030e13c21fec4590576306217dc3fb154e0bec22b8c0f17e90bee55382fb175e2fd217dcaa7031210741fe8a9d09e2098c027841d177201a400f8bef05f62fdc13a4bb987f62ee21fec04f004e10a403483fd156d2ebe1fd8c0e83130ffc1fd8ab3084a109c55b8a9d175e30741ab8aaf184a2ae45ff804d031229f25ffcc150aee18242d3818914fa05740fe8bfe831306242948a8c984b116413182b318070e141424bff832e2a325d7c3fb154e013c5ff845b08ae29f455c8bf5180a2eba5ffc04f1566109c54e8425156e0d5c5578b930af2173c2f6844f15720ff627a83fc972703ec03643fd87fa0fec2bc85cf0bda300a031cab100c62e4a277c2b308ed018e031842f02d613bc22c8bfe89df018c60b8ab902d62a9c0278c2508b629f40b98a8d09de30b6557844f0bca18f42b88237047603b4033802301aa298a277c16b02e62a3460384ee985718fc30c8400974b15145d24c25885e05ac5ff4c17885e)) (q (ReplayFast.packedGroup 6 0x13645d5447f805e01f4171847e8c3b10bc23a45858c3a28941718051144a01f42c246458c8a2862315c51d1449181e058848914551776303876c88af02c41f58a79143e115c31545858152161418d45618ac228aa28ec07d0a3a18122b0c02b00fa0b8c2b085dc8cd702c41f58a21033618aa2eec5dd04d519a61638a9a8ca32a945c48aa28c8b2ebc302461b8c362e74231463f80f2002231ecaa914fe07e4514410f821e118a302c02b0c0917fe01c843304e916162c285fe8c731354239456186d602a2223c02b0c0a111c2b04633830a01640af462d85c618ae0158605063617862e285e08c531224514461d87d62aa2309c4e908f516061718b9e80c7014c50f8a7908ae01f4054858117ca2dcc2f48063173d134621784d108ed182602b80ea8a3b147405440098012003402b80eb00e6002222bca1f05c629e20fec61d0c45066e54482e3144102e65b9826e8013002402b80330172182422b807b17d6041c3038a8f15160fac147899b06e22a5c0cd81fd14ed115e0cc80b884db0e341cb87c68173002402b803308ae04245f580eb017202f4309826c8c4b129c2314623884211c2136c195030a02c40e18a431522297c53b8a21026a014403e80290c322a543108a8b04ba09b4231462188be0a1230cc4c503722412309c05708ae042407580bd17d600240198195030a02c40e18a431522297c53b8a2105220464545828508be2a545e884c50372209a253c5fb063d115e22b86070066129c26f800900ae184c03d80b1020e04045108a8f14be047c08c83eb10b1184e0198057032a2a3c1f5807501d6186405e80f314bd115e004805708ae184c083819500f50da61b4815a8c272a3c54b8525152118161718b9a8b9710e413a458b877a0c22293c08d003912de0dc80ab17ce056a253c61315520a4455e444385ba0c220fec4630bd2171418f84bf08f503f628a83f28013002402b80fd0c220c340afc46102cd03f602b8009016201ec0808beb006603f4186860709be047c0af83fd086610c41a8415f82be29945148a7f157a2aa408c817505221fe20afc3eb0c26225442c815f02ea299c08c8a2a82bf297408c8a1e81fb00cc13b828508ae1824221845f01fa14c453f81750b9503f65268a81145607f4562805100fa06e4053815e80df0f3c1fb400980ea015c07e80eb017a02e40b58033038606640c281bf0162129c18684af001201bc0788a5d147e298450d81f980a2118c061c07d021d01be33a86730f961e2c3bb87b9048e01bc5338a4d15022aac515805108c600a403e826c80df06743398675098e069c2d58b550b6606ec0de80510186118c2f684b700de153c3e740c394c2272c4e68a2506060464014807d03a6149a004c00901e2299c1488a60801307e45338a4d157a2a045558a2b026a014412e8289023200a403e80091542162c1ab80c303c22b1a0fcc20905220a6c5548a7b148e29845128a9b026a014408c802900fa0d5c0fc8aad03c219ac293c0c30b160022253c0eb017a02e40198277050a115c22184030816117c3108605094e03c42938a6a894f1f2c26384c5159a29a451784a70232193c3ab462194ce293454081fd14562b14078813500a20dfc014807d0372168c33485628c0b00cc14d830b05b209d42938aa48b97292c55e8a7f157e01442e5806e81fb03f401983eb00ae03ac0cc86050c330e2401986070c261f22302c0bd07120824019828508be0c2c1dd81f107e62f3a2e5c44900a2169c2e5860515520a4413c4613854a0a3c555461188ce0a12304c459050907f65408aab03fa115c564460789be0fca302c4570a4e2afa2fec18302cd17e629c862885ef112c558426384c60bda1fec45507f917de26d84bc826704cc5c842ef8a720bba0a2c1330289052609981488237045408d426b84b609aa2fac20b16b9057e09a815e84f7097413d415b826a056a2a7c53b0a9d154629d85508a9b14ec2a645eb8a722d9a2f2c5390c55150629c85408a8714e42a145538a76154a2dbc6130b6d177e30986108b9f184c2fc45858b9e16122bcc5cf0af1172e30485ea8b9318b42fb40bb8c7202ea2ddc6390b75159e32285668b8f19142fa43b78ca20eda2dec6510b79166631185988b8b18cc2fe45978c66165a0e6c63f039915ee31f857a876f18141db45b78c0e0eda121c5c90485161e2e582428acf171c12141cd8b6e073205dc587017500262b380088313014c0c445a987362f3202ac0551815168609c8bd288c701545db43af82f60eba15bc05f056d058e09d816282ab04e40aa41538272054a0a7c139029d054609c8150850b0994142414d8272053213ac26304e9066e02e819a88af118c22b458380ba2e522bfc06116e915de1318b7e85ef0bdc13a452181be007228ec36b0bb914561dd830a853f0a7c278450b89b60c3226fc3bb061112de2e785a8891301f4054410f8bd218cc2c180a88067043c0198107021e065411d447f82320222232c2d90601100622e8514870b00e41638bea82c301640aec13b02c100ce0ae8a8d0066149c55c83830a3109b62b185e6821f00cc4f1810f02ee29f409d816b00ba05820cdc13b16f5043e4f18033021e0a8c54e826305562abc14b8aa7050e0e0402f828508c6066c55c410f880209b40878aaf006614941c28ab8880309b41b6810f155e278c0198aa704ba) (ReplayFast.packedGroup 6 0x2b3a2b0cb450052283c297c0f10ac10a9623f80f1168a00a45078403086a2b3c01282a5165a14bc57385618a462962297c0610bf9148e226804d063b06e40348bb502b50a960788b450052283c2258bb281e32d140148a0f01e2002c18e8b410a460a9451e803d159e05bc0bc8ae7172a2c4a152c31d1682007c0058029141e2e34573816f159e010453a8525165a03bc15242cb859611ea292c0f70052283c026852500cd03de0148a0f01ee14a62408b388a4b15c41b58a590052283c026807d037202aa18ec00b02d600a4507817702ba2b9a05cc0b90ae503c65a28029141e0c7451e80f10a462d040bb817f052e2b9c58982fb1659148e0b5847f850e00a4507847b08fe13ac596829316651476596847f8052283c60e8b8f164a0a7459943bd8052283c149828d16662c942758bda81e303c41de8b4102cb05ac0148a0f02ca2b9c0b98c071625059602e8164877b00a4507816b02ee2b9c15fc05d02b903c60148a0f00420afc5968a590096019c2b9857b01e22d040bb817f15ce0bec58940f18052283c03e80f1159e05bc573835580c22e32078c4590052283c010816b086a05440cf808b05be0c7c59282e316660ae4078431f856609d215fc029141e296401082be854b112c0278021054a09e215fc04b057d0c760148a0f063a2b3c0b78ae702fa2d040bc858316250c760b58029141e0c745738177168206660d58198863b05ac166c1ab02a2100c0b142bf83120a965d880668533107c5928357169107e604f8070833310d40a8418b806210b413781dd0bc615a40a441858c3611c2086c4550c7100be2208152805302d4014402b971e2cb2014cb3300522b9c0158059005e2c9414d8522805f00bc59c802b050e00a4573818500b200e40c5807b16820a44596839f0c2100be015802915ce01641528522805700a45738633168a061402c8a59005e2cb40c485e70bd22dcc2e280b1147a02d45998b8d02ce2d0420184c50c0a0c7459282df007209d4163802b167103c62758476818711040a8402f80522b9c0c28a268053030c53a8a59021a00bc59c80f1016a02c45998a3d01e604641f5802903322cb415f81f90afa166409741f9818629d40588a3d0052296403e8119016a2ccc078810d08fe022459282df0aee17fc5678b4117a205c43fc419980fa118c2f386250af612fc043819f038903c60178355167100be08680c314ea03c416382bd059a2c945968b41005e108428d4133833e06ac5678171026503c608680b501622ccc51e80f1162606540888b4117d60e1401b8b2500e22b3c1718171112503c60618a75016228f408c810d01e2066403a8bf68333030c53a80f1021a04445a0817502121daa087c26f1649043608680b5166504361438311021a2ce4152829916822c9421985ff07fa109a086c287021a043c5a081118c262d2a087c28705220a6c5968b2500b600e41ab807b169204442968b12821b06640ca8b4116260a6c1de8b24818700d40878b39021a030c596805b057a01ec05a819916662d040fc829b051d07e60618b2d00b600d40878b39021a0af403d818515ce06645a080b51666070c52c8619168a0e0431040c3821e2ce452c8053016a02c45998a3d063e07e45738633018606245a241f9821e2ce405a8b33063e296405881f914790c7e144828f86b22c92087ca59006a040428e8b2d00ae02d40588b33147a0fac147810f15ce18cc5a281890bd2171418f84c50a472e345a0410f80fa0a3c029810e8a3b015c05a80b1166628f41f582bf06aa01ea15fcb33050e0ad415f8b250c5a2d021aac199032a0d545a0451b975e09ba22bc53116710ef61ab852d16910d562988b12869b11240bb815a828f15cc2b8859d16b205240a3815b06fe09340eb819d0ace0c6e2df820484d701340bb852284d300bc13541fd83fa18120cdc355069902be2d78586815b0ef41854005815e0014056415f84ee0c32031c40b094900260048059030a057c186800900b2119c0b3402b87d60c7a004c02b14820024143803300c6292c16682bd058e29345238a4501621912031c02b0c7e018c521810700c608ec52140638a6214bc2948a4d149e294428d8a52805700cc0048269057e066c53d82c914f20a1c0588a1f0056018a0cdc051001209a4166828708ae118c2f48be5033602c4314419b8bf60024143803308ae09a4164863f01620fac23185e90b8a0c6c18f84bf047614940cd82e305c21472292ca8907d614bc294831f15462a9425f8bee8a3b28b4294842f177628c222bc00904d20b2415f82cd050e00cc54d80b10b09111e2f0831c84d309a40048287006602c422b80530a3a14945408447143d14960048053050e118c2f385e916e62f9430384210152000c137451d8a3a29fc1638a788a3b014c13b80b1050e118c2f48be50c7a0b1c2448a2288af115c53d82bd14fd115e22b80510a3a0af43158aaa8a3b014455e851d1451115e22b82bd0cd1115e55482b5153d09a6004863f0bba14941348287006617ec2b084571501158602880b104d21584298823b0cd5177631f85fb0bba2a04298823b14ed177601980570162014c13b838900120a1c23185e917ca171430383eb063e11ac5c281f90bba03cc50d45fb80ee0022292c0090bf60ad455085250a5619422fdcaab0a622a2c083823a8637118c2fd831a8ce7))) (q (q (ReplayFast.packedGroup 6 0x14c401240498052283c53a802300062b9c00f8b1302e6296402580f500ca15c41b581ab091228f2012c2a71691007e53a801f1682000c5738025167200a450782ab04d62fb430f844902ee008c2b98b73053e2c940248471097e021c0018ae70052283c52c804b14ea007c5a0844902ee009459c82ab04d615cc2ce8209004627544eb80b7026601aa043c029141e29d4011801f1682000c573802516720aac135857314b2012c22481770af6082400089d513ae13740598a3d00fa0464043819f00d707140c68acf0846051a024c41d0846107c56781eb1691009652c801f168200a450780230096000c5738177004a01a42248049165a00042b98b7300be0e0431082b103f9007e0148a0f00d603dc596800315ce054c567816f000211540118a590096065c1de801f00d101ae0018ae70052283c0a98acf02de008c52c804b021e01ac0cb847e821f065c00fc00109b20d5400084d90ae62dcc0148a0f0046007c20e8433021d054e0008435032619ca07fc00b02a503c6218828708e502e6150826e814f11cc030c029141e012c159828704f100960148a0f052e0094596404f808210fc0f78152809b108405c404980462eca012c00100520124507400380021184001816b02c5007e5d580008007000423080031682061c0b14003800229640148a0f0006007c154829716660c14596401f8052283c025801f159e0094034401f800211840c08162800700042308029141e29640258571173a007c567818100050126154802b860a2cca00fc029141e296402580250ae6167400f8b1300562d241d78a7506b6115a00fc029141e15c45ce800108c2060c001c16700c22cb414b8544800300a45078b4501e2000451e800300922b9c52c8145003e15c45898b9d05f6013a024c029141e2d14078804d0006000407f8a3c803f007c5a08049159e108c0018001147a2d140788029141e012c0a280a70ae22ccc5ce8189165a14c423382b716710516010804b00d101260018029141e000451e8021003e2d04024857316e605140fec4f1164905165a2801f168207f42628b33028a2ce45a583f1058215dc17a82f106ae0df45a4852d0756042c58941fd828a2ce40248bed0c3e0a620a2c2a50091013e0c48b2c8093000c0008a3d168a007c5a0844501e200a450782af009201340278ae700da2cb415c8b33098a07f4592814507020ac430842b988ce00a450782b702890abe0018029141e000451e802101e201a2153c357167107ae02281ea854b0a9c1528b24854f15cc5b980030052283c0008a3d0042007c2788b40854b007c5a08441008a14c42958b13169207ae0c681eb02a50a660018b45003e2d0422280f108e2188c14c427984f22cb2053c021088a131417c80688007000451e801f168200a450782a916660a5c59682ab16722d1415b846715ce296402681b900fa029c00140ab86f60efa000c01f168200a4507800105520a5c15582a316662cb459c8b25054a100c15b4001803e2d040558acf08462d1422280f1058a00045f6861f08e213140598b3280030004078802900d2283a055c0ab14b10a3e1b08b48815700a4507804b000203c40348029141e012c01e801f16822d142b88b59051e2b9c001c1b90699000600f8b41168a00a45078001000600940138acf164a110452c81ab0ad2060457381b901562f9c1a642a5855e00fa147c1810599098e21982c3007f00fc13141e98052283c153829d051e2ce20ccc433063d03e60c9843503d2054a015c1df01f1007e0788b45058a007c51e802b030e2b9c2268a5900fa12da07fc0ff14b104462168b9e81ff1134010831c81f310ac0a4402b822200ac56780f901fe2cca07cc2870052283c00f8a3d00420b140788b4500d215cc5b9819901f22c920ccc42d0b0103fe1438198805711fc07f802a83330ae45968b45089600a4507801f147a00840788bb2805700ac21a81c108e903e61598b2d089603e207fc2c501e22d1422c845b165a2b9c17b8a5881f300845d9402b886a0544005802b171a2b9a015c43502a2010453a8045164a053c0148a0f003e28f40108b4500562c4c23f81eb0a4a2d2459684290a3500ae5a2844d14ea007c51e82c501e200a450780f5005603fc2b8402b8052283c0108064803f00a450780f90056007c0128199159d03fe5ac82a4805703fc07c82bb09d60b140788b450052283c52c835500d615c45ce818900550d56143847a858b00a4507804b14b10aee2758029141e0b2c0a2c0fb167103e60cb8b1301f22d140c38ae7089a00a4507804d03222b3c0788145054b056c0dc8a58828b00a45078025089d03fe0148a0f166603fc14982a70a522cb207fcb4501fe061c5738029141e064456780250a5d03e601480f9141d03fe59980f1168a00a45078145162614745738a59054a0aec59c80ff00da15c45ce818906aa2cb215dc029141e2964025845b01e22d141628b25004e01a42b88b9d03122cb415d8110858b10cc1628478854b00a41528a0e8a3b2c4c0788b450052283c026844d14b206e40ad85a50b4e2f945f680ab0006148c032829d054e03d45928b3906b229d2152c2930a3905160a2858315cd05160148a0f08fe0a940d58acf004a067c078804d00d200a450780250ae616740a281cf046d0a9615285690b06158457345698052283c00f802502a2) (ReplayFast.packedGroup 6 0x12de23484ce860327ac4ef817b13d90bf6192830b0976106c180843d05f9126631b85d4881b0f8416281ed0a9508c6206888d04621efa24bc093010109fe13f830c891314344b0428b8516280a23fc0d70142047223cc64116aa012a229c45313e511ce56c89f302f22a1a238c48d12f9119e22e82990a2d118610e87be88b7170410344599216055c4ad445787ce064a06dc3db01b505960b2857f0619114e4f481711419113e2898206885b10b44b3444b84961502224c3b30aa1111628788ba88830924123881084d3143c13441b7836e153a21dc487035110d61ec84348873126c5cc44358a0e152a216c89f02ae244a215c27d061910a610986f885d3173c17441ff83fe06ea211c0e10a410e7e247819d034d080e1cf834317bd06de12081b70405104e11684128843085c42040c98192035c00e441d845e085c3d84413842e2212206c22d045e1db21fdc48f11a10fd61e483cd10c506c60d881f6877b0f5c17e4017802e03aa092c2410375036e06d812486430c8413843af8b5e0b0a14ac48d05290aee25c84bb083509b61a182ba839b0e541364111826e0732018c0310221000e22c800280cb0f6c03243ab84962d8a061c04501850dee1f0854686eb01142d0404b87ce012a1b7c09b019d07fe5aa85530a9e0ecc0ff830286c70f7c091435f864a11921abc3d705b22e0a1aac057017a04040754351864212b20d8c03d036101060208350836310ec0d88150869b138c21784a8863f0f3412b8542863b16bc2eb4305885e12a4205847282ab01040aa42cb89c20b2a17fc3d905fd0c0624b849908350bee21c843706c50be6327803b058907be07380e9003905560f7815485ef1404282841a85eb0f8c1f2898a85770e7c15d42f3864a109a178cb23140e0a34594418d8a720632055c0ab06110bbe1f08548859b174c12c42c587c20482161c24704c5055621f815485830f845af40d181a22f42044c3c301120bba0c6c18d0a850aee068836485730cfc2ab42ab80ea0aaa15bc09d0c9d07ae1e981ea81730f5405c411f813a047a062c33501890ace14184ac85630c8c1f942af874e0fd2155c3a716b50a9e0ce8491010a06a2152c3d301c90a7e19885a8844f074418141e7849a04fc11381e6819f033c08e406b862e01aa14cc40d08250a561e48542851f0f545f04287833a009213dc53b0a1e071c2ed855084f312444cc426f860616ac0d3426b87aa0392015c3cf005509a6258854e829f053c21f843b0a95098e0ce81a884870f2417741fd85b20bf2089c0750466044a0f5c55517b907a616e808082a70f9c0a941e180520dd20e4c3ed0bbe18ea0dac4b10bf1067e1f280488323025c0c84197843e09620c9c4b10aa50646047801c831b16dc325418b8a2217d20c4cb6b0a81061e12c8b610a85060e2e18204804f009c1724181879e2f82087c1c704a2043a0b2c46102c5056e2aa833f07f1054e2868550828f0f5400f41458c821792099c15715c9043e0f285bb0c8e150207cc09b0c9d03de0ab820281eb026c08e40f1838e143c0ab82030b82195402440e586620fda062c3a707e502ee1e780b9874e2f82053c4b100d5022e198806e8113192c2ef83ec80d711f42a9406997aa069a033c6530c861792032c0db024101862878b4c80ab00a42a6404f8a6601362b586548097144c2a840498a1e1542015c39b07e900a63018658804f173c3254023887e053a010c56b0a6d007e04d8122800710cc27740018052283c0018ae7003e00040b7802300822b3a000c029141e000452c804b00422c9401380690ae62dcc5f98b4904de0084592801f085a10845678b410322013a000c0010052283c0108b25051a2cb414e802a8043007c021802300420d6459c4025860616ac0d44023803e000c5738029141e05bc0b98177159e2c4c07c8b408043008451e801f004a2d041318b3303d2008a012c029141e0aac011c02300522e4c5074023804a008c5a040258ae22e740108a3d003e010c0018ae70866098c59981e908c62cb4179831e8047007c295828e8043007c0108b4106c22d24011852b1671008e1ac801e804329640148a0f0042007c0018ae700960d6459c8023165a114c14a802500c217b45d9857902ca019a012c01f06b22ce40148a0f00462cb414a800315ce114c12e84330002115452c807d0042020c02180bf026a012c4ea89d704ea0d7c16f80250602135c23b816b028a15cc2b8857b0ac62d645ce808b0112056c02a827b04a606d40e4836f0176090a012c433003e010c16c8274804710cc00f8043063e0b6400f843300860d7c18f800101060c14180401f80062b9c0148a0f14b2012c0008a750046007c589817301ea01942b98b73004a0fec2298449165a2d042408b3900922c9426c80e48093008c05c402594b200a4507804b00062b9c53a8023003e2c4c0b980f500ca15cc2c48b73004a2d040268b2500d62ccc14e818b04de09a4567841d05c606440248a3d010f00f40a8406b8002136422a8029141e03d401180b3147a04640358b49086203c45d5819103162b3a035c1e10189013653a800315ce00a4507802314b2007c5898173009603d403280251682000426c8433000211542b88b9d014d009600f8b13009a0094592404d803e2c4c0148a0f14ea008c0018ae702e6296402580f500ca0a8c02640258a5a)) (q (ReplayFast.packedGroup 6 0x85c33642b98572112a316c33f0b5118ae1d38bcc8c530cc407e462589622c5a302c2490ae5112e312862b0896049c10b8629045a1bfc32986b90c860c7c0df81c30c0918ae10b87028c4b112c093862501761a1a312c44b024e1894314c411002a054c33c86f70a1e153c2578331061a03f41d482848c4b112c1248b5688971aac125844b0cba08bc35786250ae61a82312c625057316a415c802a8c4b186c225c6ab0d2a085c07186a10a2204e431186a5078a0e34211844b0d2613e406a81f68c470e9c1e782af05720fca30fc663024e1a32302c6050d91186e301865d025619f2299c3930a2214ca30cc3e50aa5109629d819d096207fa1a4c3490849181e30386d50da612343664611867612aa303c6070e8612443964607892a123c39446058dfe123c37e46038c0604b4094869a8c071a94093870c8bff1c5c09386ae8acb083410f86f089a315742a444a780be137a1a8c27d06a10046008800b081d02e625384d1129a02e409689648a4f0c9c23244d181a21eca253c0b912ca253437e812d0f660254046840e893f091424f40b992da0d8c4a680b90f66051c45e895d094e25ac202849500ca247411c855704422c52253c64f011a0be405c87b3129a08bc0a388bd048e1bf40f7857312c5058e1ee816307720d1416c830b095a129c19b834f0a95129e16c830b095a0cdc1de445d890e10d2211c4fb0446112a20dc6bf0d9e04fc374429188ba1524241829087a3115426843378906117c13a405587ce01541bc426587a20cdc1fb40c984ca0322207c26508450bf613282fc8577099415d41ef84ca07ba17bc26505ed0ad61328b76832309940c8429184ca159213ac26508350076132801c80a70a44253805282b700e402d82b5050a0d5c13a40998aaa17840ad409184ca024404c426784ca02542934197848a065a132c40f04ca099c18745fd8632170c0c945fb879e155c07245e987ca064a2f3c5c3033d178e229816f02fa2b9226eca0902de2b6a154c291055227f2219cb6f0485103e21984dd081d17861bd841586b60b12207c415081e12f22eec24b05290a5e14b89fe87bf0d8c07c83de8bb7085c12c45cf844606222e6c37b09ca152a06dc09d01b50f7e25482ee823f0f7c08f45c58436055c56b4189849606222e1cb9707d916ee1948bcc85630f44158428b85460a2a013c3cd004e0c7a219c26504ce0c22205c403081612a21fec255091e0f142a142c9859210cc1fe45b78b6e227423488948b6f11ac23789a08a8b144c000405380a615122d3cba70f56085c3dc447391da143447843b985b22e0202bc057006a0ee20b9c47302e605b44f444298d8210a438645a18d721aec10586b6880f194c321831e82f305e44f389f702da27ba0bcc40702f205cc5414407952605bc56a42fb85f6101c252459d838e14aa2ccc32907e5112e5d1844a8a07082c12c449f844615ca0b1c49f0a06152a0aec50d06ed03fe0b1815d080603fa1fac3c507e90abe1e782ae831b092c0c64591870216322c2c0d3029607c2273c3e90b09135627384d50619163602f82848b130f942a8458787c2152a2c2c5590b07139421a449d893a10d22c0c50f107d0e1e2b5853482d305a41c3403b807602921a9c39512e1026604c801c86970d4c1a5404781a6011a180c249048e092c40a417f8b0205fc2c1817102fa0c020bfc58102fe05d4180458393c205dc53b45818b02160c0b681790601160e569816f13e916065488a8102e627922bec3c5078626021b1c09d06c50c1e1428306802f004400b457b85b2027c1938b86896f0c5425b457396ae054a0eec1dd04c515c60ce81ba8ac72f6403841dd83ba16aa29fc19316de0a52298c3db003d14260e384f089eb13d428484030ec909b61ed826c88e32634238898e807b00f4442888104162232066c0a1019a0472296c53f0a6114a628984ef178e03da092c1570436049407b41458ac605120efcb5700950136026853481e3083407840af822a14b4057811a834309340d081df03a214a20f2c24503c91126473820b11dd06de5aa853b089206da2b4c24b0a85158e128854196aa15041d98048808b2c7458d83ff09ea0112278c19d049a159a23ec4b108fa09a20ecc5ad0ace07640d343fb87f626cc46e849113810fee278848d07f513c627888da8a5f158c29789248ac7088c108894a8ac313bc2898bc88913143c24444ef87ce13ba2a0c1c70a76143c0db453f844608a43df4537890e13e42a54531924a08bc3d0452f842e246a0eecb55032502be0ee81d3015e0692296c24d0a59075e0eb81a48a5b16342c883030b5e09040e881a48a57144c5e4804a8a531734326853e8a4b2db45b781528a47071c5e4404588061422017c045005d00f601e891b043e252a01ec20d0426249201dc03d007607c2290c51d091225a228ec50f0a2226fa28dc55d05fd141612381a68a03121418744618a322c7220ec41d0a0105460a8803703e1107620e84608a0310744a544f1892a26c221fcbd50a7d05460f8843f02a113be289854c86430b64190435f87ba126c1af44eb864a0c321b9c02906e50d1e1a383be89c307fc2e84087887e021c0f8443f83e210fc0fa432580be03aa17ec2d9064a0c2c25c82fc89af173c17544cf87b2126c2a541ff8b6607fa0dbcb550b7a06dc181403185c200c20dec4b10379) (q (ReplayFast.packedGroup 6 0xf9c33a80e30e39015636f86850962038c02a8736850b0cc4093825b04ba0f4c1f9838905fa0c54142846905590a161e5825b04be17bc2f88b550b8e0b9c04180b7021216a414242fd8c2219d41d180290e3907ee12d825f03f5009e12d825f062a009a02ac26104ba0f9c02a85530a26194c38086f50c86177217bc3a105c20fe415dc3d30aad0a461c982b480530f9c0a9802905210ad6130825d05690ae61b98152856b14340a983e706e50abe071870a85430f541fb429184c209742868378850b054c33d427584c20974289837884e301dc05b4267891a0c7a0fdc48d004d06c621a8507036107be10b821d04221e620dec3d30a950666063816e8323091c12c4067878a019c0cf41638906140200ec437090a0072007c00f02c50046007801082f3003c19b4173801e0a420b7c00f04cd024600780908193003c064413b801e103a09cc00f05f9041e00782ba8207003c0f74061801e0bda02bc00f056900c60078190803b003c13a401b801e007200cc4e909c60bba00ac19d0379003e0078031064e05ba007c0190062003c00a84170822102409d8139097a0f7c252801b0c0e026c0d9401b95d2296c5a38051089a06e41b44015803200c420b8411097a006c03081fa801f015c1938031002a027400740158822105c2fb8057064e0b6400a827106ae0c1a02bc03100ae105c208855b097a006a02bc0310206015c2c3855d082a0a3a02bc03100ae01840e2401b8662006a081c4170812015c25440198062040c0b58106801f105c208800f0032015c2fb84270149041e02b81c4820705ac0188411081204ec09c8173020e02c4081417382d600c42088409027604e405a832d08ee111a0b7c417082212f4213410782d600c420b8411097a18f2081c475088d04060b68ae481d72c3c56c8171153100c62b28333082204ec09c80310036136c26c80e507f2111c26f82bd0b21006e00a801b061a0ae4314838101d500c61a685590aca0ccc0e081c3082204ec0078419027200640b780e30a3e040405b8453088e136428a830d05e6066424080a50062040c09041018822005409c81070212040403b800903e20a14291841b15ee2c741b88b0882df0ccc0e180150036180c075816f016218ec26f812282df1594199813b0272111c26c830d070205bc0198173158105be09d84dd02e62b7c0b78a0a82e70fac33e86dd01f60ee2018c1390276111c26c84ed02f205cc54c8af316062c2415782a100610d360f58565066607040e1800f00320d34301840d09b60bcc052863c881b038c19981c1038610440078015003210e405280b70c7a01dc269828509be15221a6c1c1082e04ec09c864f06c602c41a68453081a05fa2b2c1c103861acc35d82470aca174431282588acb070c35a81c10d66067435d824706662d542d086c70d7207fc02584af0d7e0c2c07185650cc204b436045a183861aec35a81c10d660ccc26d82f30d7a16843628243092a19242d782c3010618f22d0c5550d8e1b040cf86b889db04ec09c8aed15a205bc50a406984aa090c24a806888a704ec09c84e509c6111e2f18453150e05dc56543b9827604e422989f313ba13640dc8a14855f04ec09c817f09d227ea061c3cf055e0e9c27683f28083030c02042e187420fca026c50d02a60e4c026403185c200c42618446868b0d141dc459d878a13ec5d185e48017003400580ea82bb0f9c0ae456587760392145c29b0515148e2b285a08a2f083c2ce41d98172210a0d1c24d03b106860d181a0815f094c05744e18422148a0ffc53b03fd0e7e12a839e88970b64193830a88530cfc03741fb8d761a2c09586c080c3105c208841903f617fc25e84290aba18bc28b863f02561b7437c84b100c110a60df81fb0bfe10a430d844a8853186c29d80ed024e187c3478429045e067412c84e10d29186e12382490d19112e30d844b0c8e187a225c53b0c8e112c333866d04b212c40ce84e08c8f105c20884bd0571186e20b8411097a0ae434045ff83f6191c2ff8417082212f434382b98822005431480e306620ea4142830c83f71b6c0df86cb033a1a6c129869b022a1b6c3888417082204ec00a801b08321c5c25e82b90a2e1bc429d82690a1e2bac3298b4d0ace15740fd81c7162e1b940ca823301d6284c33780fb07362cea301c61b0c0619ba31fc4190822145c20b84bd0852018434a43df882e10241ef440d881a2d3c11c41b78a1e06da0f2c20b038e07922e6c3e10b990d361a684e905dd15962b286e504261b8a0f6c1ed0471189610b86b885731c4436d84b10e2d015e20b84110bee04e40df80570366026c05880b30aba1044204813b02720ae436d86bb0e221bc438b815709622a144f8817d08ea2b8a15cc411081204ec20c813905720f4c1f984750a2e18e40bf86c30d6a1b1c35c82170a1e189231cc10b047510a634786a909621aba02bc1af090e06fc20b84110bee18e402b863d06220cc431f862f0852191e357812b0e7d18be354812b0e7510a625880a709960f9431786a5085215bc322c24904b118fe347812b0db918f62088015003602dc186863b01d601dc142463b801e0054071827d00f5015e09d869b0db61aec38886f10e2e12c40ab8a33023229b431d80b7061a015c13e83548c770c4419880a707ca1c3231cc417081203e405184a48c6f08b42b9444b845e) (ReplayFast.packedGroup 6 0x8fc2ec40d184960342050c0a1012a0622050c0d70142040a0b4c1690f8a04a402b885481af035c08e416982d20f1c1e1857d058f07ec425416987d205a42ac855d05da1ea41748389072a1ee413e8333058e135401c42ed825207ec176416985e21e243d482e907120e543dc834304fa0cb40b48b2b15b6118c0ab85ed0ed215e403c806d14110bc609482ed00af039c074816f03d2015a176c839072e0ba61f285e685cf143c3d442d791c2123447140a18142048a0bccafb02f10b4e01a810282d315fc0b442cf8b960d842a5410184fa137a075c0eb020205d40bd8a868203040456540638806018a049c3c507861f5a00dc01b0126020201cc2cf00720b4a163c32b04fa110c08141ef858e07bc11782230f2d0b1e0f787a90452245a14bc2f105160a5c58f40a187760202049c0930141049628781248573055c100418388fe060c08142b58a1e2f240cf42af84722c0209cc2d909ee04e20ebc5ad048a06740eb84f08143028400d42919316143c4a4427584ea2362142c45b0ca90a06258819d03fe190213ac50f117109b62c0886e84c320fc418820d0ff9097e487850f08e5007600e8c2a84bb007430b425b88d214d20d1c6430a7215a45d083b10345080e16b805f061d060e16e8496829b08a42ce40ff89f6173a07acad901fe2a6203fc085146d01062f58b61032100fe04282c280470534011804080530fa428d4027849617e200ec01d004e04ac09486710e3200a41574027804e1c3c00e803f004e1d0403f83e701c61cca06cc5d104b101fe01386fb004e1c3c3a082170a1e154432d856f004e1c3c322801c807f049c33f401d804e01fc3a0807f004e1a9c01f825d01ea03641f0837b05de0bfc5a784ff0dda19fc114839307321ccc38f8343077e0074140823915ed036603f80270d4e00fc06c8733072609d206cc07f004e03d4353803f0712060c3878b4f0cfe0e64117871f169e0d0c1ed806501b2080c1b2823915fa2c7207ac02700fe1a9c07a873d007e2d3c33f839303f61cca0c1c07f004e143c37d40f5804e14f42ac407f80fe03d401f838d01c61a8a07ac07f007e0e5c32f40c582de193a03fc03f169e0f6c1cb8121071a036433d405586860f6c091807f020500fe01f80c500aa060c136828505220364071825b01ea199212dc0d9023e038c33b83c507ca14ec12d826104ba097c121849501121904324831106260edc2e4867505da09f404189d1139e0b1c05b40d987b60364156c1890245080e1ed834304050a4609680650dce019c3794285969e0a4433d426d807e0a14136867b03060a46096870a84db0a140c1826d0e2a04b43424285818a00fc0718b510e6d060e062803f004e1ccc0c18275969e19fa0c1c0270e1e009c0fd873d030609d429886d084eb092c01382590ba6190c12183630e4d060e01382150df5015606280550e92060c136c1fb0189080e1ce836683f70f840cdc12305f206260468102830700fc39c405580aa0f143828719042e01940c486ee81a32dac12140c58d3a00fc35180270d4e04b4071865e807f031434b86b107ce098412e803e818b2d3c06282b50d110316062812d056a1c62062c0270d4e03143a0405780ae2f42062c02700ca1bb437d83e70a2609d410781c7030502660ab820680ab009c3a0403f8a260ae2013c055004e00fc385861105ce1c1a01fc39b051e00fa02ac0270e3100fe01f80270c5a1c4a01fc2b1004e184401f87070e122f8418a83d303f61c5201fc69d004f00fc02a8285004e1cc439582e70c5a1c9202ac285004e02641e9803f0e620b9c392839b17c100fe062803f05620e24068812700aa0e241d382ac81a31ac415a86a2818b0e6c1584099897e155c1328285004e1cc401582e70e4900fe013803f0e620a14173829f0e4900fe01f84bf0562099416c855703360b1201fc29107aa009c01f8747018a1cc201fc285013214f40138611074e0b9c5e582e9066a1c94101826d01a210f401f42e98aae0ba2148c285004e0a4433b86830d120cd42d482e70cf50a46013829106c61cc2148c29f004e0a441b1872485d300ac39a409981320ba415b874485d30a1419a82fd0aaa0ba43a442fd866a0a8204cc0270e56026439742858c22009c38d82b107121c8c15a828485d316a439b82e787220ad2013c18105d20bf435883a70d120194377822f004e1d1c04c82e70e91062627d818885fb0ba41d381270d110b9627d822305c90ba61cd802707120ad439a83a7055a049c11786a300ca0264375873705cf13ec172c3c903110ab615a867a850b0e6c38e4055874e1a22013c0270c22015434f83150d621a442588469099a189c5aa82690d2d015602a861104b6193c04182ad0e461b8418a8285028e1b62156c0550c9e0be416283d30c22096c12e8b5106622f8404680bd02060c9401483590e3a0c5458f42858922091c13182e90b6106360ff85aa80ab015401386ad050a06341d686110e420c5415681470dad0ab636f8491014e1d22142c0550be62d5436f874904d21c020c6c6110e420c5412d825f05ce020c5bc4055804e184412d825f091a0f2412582950c92172417282ed062a020c5bc869e804f049c30880270e461a2418a833101c607ec38287390e920f4c5f0810b0a32085c2888b00804f049c1e5811505be1844130825f050a0154246818d004e))))) (q (q (q (ReplayFast.packedGroup 6 0x864133407f892a01fc1214267867e16a42558bcd002e002c05281c3044f2fac05b4219867e0a841ea81230242025404680bd02060c942854205845a0962055c479048501fe1d78648806f089c320402180421eec3ea878d0fb201bc3d64021806e009c01081470eaa1f043e2878906621ea417382690ca6190c13387c307a60a945f0807f043202ac1c083830f720b6c186831508d212f422a8b3080ff0e243e087c50f121ea413486550c020b9c3de851902ba0e9413b807f0f71043612281c704b206dc2e8406f842e09a432d856f0caa17042878259047e081201bc027004200dc3f5833100de16a43ee406f8f66085c0a386050ebd00de0138331006e155c0374037804e0f4c5f08021054a0cc40a38611061209f40868249006e1e543c3878f0f16143c1c0838300ff0c54234807f061900de12c85d10bae2d542b682e101d2039c1c0837d00620c3416e80b7095e040c0df80370366121c25b84c908d61daa170c7e104d21eba086c75b0706043213ec3890662051c1b68519021a092413e846905c10c2610b822d037e1d9a170c57304b21edc2ea8511070d09f63e785a70ae504363a787570ea61d8c18a84690a1e12c459a807f821a2cc2010c027004214f42fd402180421fa43e083090fd60f4c3bf833117c20d9c3d98389037a085c28784f909320642010c0210f761de43c68247033a1f6425887ad03fe174410b8190804300843e1877509221f141e9877506620c245f0836705ce00041c1807e80430d34243827d09221dbc3c183d306620c245f082e10ee60e243bb8269042e06f4234865509f200821a6c34d0f021e4c3da87ed02d309a410b8168869b0f4c198830905c20d343bb87830ede1dcc18a847c869b0f4c198830917c20d9c1a687950f0e01fc287838300010d361e9833106122f841b383710b5201fe28c8017001600040528435069a07bc11c807e85c30b8400b800b014a071403c80b686e3091c3b187b7010a0da610b831d863a098a1b3c40b15fe0c2c18682dd0702163415e83658016029405b430987a62f8419881fb058a2e1402f8309061a0b6c57d84a906b6161a1b0c5d303210c7618e8190856b01943b04027804e07043be802704071f9c3c881c30f7e1db411881910ba216f43d8850f0131049632b85b50caa1704092402784061f4c3df87e30f221f9c01387e30fce1efc3ae8249056a10745ab4027896203e400f87e5049614fc01383e706220c543ed81010f91080e3df877d048e1f8c3e98791033a080c3f384b103fe1ec2101c7bf048e1f8c24885ab0c82098c1018083010a193c3ae43598f0e144c3c7434d8ea6144c3ad433b8676084c2cf433b8ece087c3cb43358ea6084c3a542f780ca1d8a175c5410ba10ae609f876884f7093c13d42b58f2209a43d8421986760bda103c4a10862152a101c7e30fca17743df40b98172012a0f0c05d03c204b44c141e183c2019401c805d025a25ec4908517128d078e288895e83c304b402e8129109506161998515061a005c090805f01910176096805c82bf2efc2754159848a04fc282824103c5055610c82b88173144c0f0405d878600e402e815501720bd44c58993071e0c5c1f6860d0c1e171c2b685311192124404482b5132a12bc32782c501062e1410182ea8173055402e83c300720f9405c831702b20e3c1f6860b16aa17a402588ea82b323dc18b85e90962195c2b682b50a62230a05cc0b9130e145c032892682ab0554094885482ab05541c783e300ba0f0c0948851062e0fb43058b55009620e20aac0390252213202ec03902b2057c19981c112a223fc0c28995058a2e141aa805f00ba070c2e6830d112208ec0aa84d902fd061619981c111920674121849504aa190432485b30b5e070c0d4889101060cd409184af0a29057e01c8159030a0e3c17a83330a32070c11d850d0aa21954300820706ee136c0af4207963a01940f7414d8a1a05320c2c98b11ee25241a68291043a19542e0820702ae070c445415980720bd40948855007204a442684bf103a0e3c1e181530caa19642e086010ad6177c1f683131072087406b844f02ba013420f815702b206121a6c19f12910d0e18c896e866f091c124880c866b055c2b8432b87ca170c2a6431f892a271a187c21901310b3e29d850884fb12342488780821b2bec0864039807209f4096812b00ae1d62163c2470496234a021c043059d00e616f803882f30a640bc41a18a72068206bc21d0a6500e613e812d0256035c18980390eae02840fd87ab0f361f3c03387cc8073035c1888313062e09f4095812d00721f2c18f875e84fb0b1c13e87bb130626044a3806702522484050884a84fb035c13e82c7062625dc4bc894500ce0cd4050891e84fb035c163831104fa04a4187831f10950c3e1888317061e0c7e0808123012a0ab2187c12910a200e61ce803884fb1eec3e1830f0f8a1ea40cf86530c8607041218774807309f418482dd0856040c26c8038858f0c7c3dd8129058d0c7e18f80d706220c4c0fd8335020210ac19584d30a910cd63dc812910910cae26d842a80c301842a3431f81ae0c3c09482c7062e07ec428430f8f760c5c3e04307891a15a217ec3c707862082178c21501a10bb63a681890ea50ad624884ca8313085c0cf816996a6064206bc05702d204b409587630ea6085c0cf82b50cb6) (ReplayFast.packedGroup 6 0x1e840eec127106506a60d487bf00aa252c4c888f90a1e213c08a81c7041e0b3c18d41a980aa003c036841d0406049c43a882502b30934175819080db1ec4093884080ab015445788bb038e10741f082f911be14ac15688d680ab003c327808d05f2107402a89251282091c2b981031271015632781c306c6008404182c5017e0be420e805500da252c4c88517130901b612683e104b201b42e9887d0b5a16e40ac418d84422202012c12710e9003e0078025131904de1ee8526804b009407681d6804b003c47c8025124a252c4c888c50352261405080e7031a25f41ee8136831b23144278253096206740c680d88353264447c84b109de194c2d6843500ca079c42780d912f90096007894b038e1efc10788c5049a264447c84b10ac22614012897d025f0f740d44025918a067429d849103f6231442782a5022a009206cc253054d02be107894a801f0364057800f1361036605780d911a20f7412d40d983ae04bc22081271082077410a80d884b713440f3c32703cd07b6193852703cf109c0bc84ac83bb21d441284251081075e002800f864e003a0dbcb55084a0eba0d4c2d9035106d61c8825a83530d1c09bc327089612b40bc8283026d05660ac853703cd0526111827c826f0244232412f815e04bc1b188d0825f0d8c123812f015e26d44ad821503221744212890a825f0d8c00240af85be0014076841d015e25942ae89c30a1e04bc08640af85be0014076841d015e22ec2ae88df0a1e0494097c37b03f60b1428c81ed163902be16f800501da107412380af024e09642e88b55108221d41348824815f157416f800505de0dec20583ff06f603b420e81fb058a0d6c0f68b1d16120e4c0574125824e2042086c12710e1031e123831c815f14744b0404f8a1a013c0a9402d804200b4053c8a701c623bc10b8915048e15cc486402d804202bc08680c7005a22ec12482170ae6029a016c021000a02bc08680c7024a04bc042819d04920f2c28781910ba2174c2de81b703fe163c2d68137039612d4259811b05860694249802d04ba166c04c8148824b0924092812f8386104a092c57306f1031e063810d024a091c210857305b50496160852f048e15cc0718938821b250446f82c110ea0214086896881ef159c2df80f701c61472086c217033a091c0c885d30b5a11740d440af815e237c45d820b021902be010819d024a0f2c04280af12d2082c002819d010a09140c885d30b5a069409f81c31141049617082450446127c0c885d10a820de2057c53b015e0d8412481150b1e075c08d40c790220b04457406d833a091411181910ba616b40d2813f070e2282002c021000a25f403689b30496031c4d883fb080a242c4da855b09622d1c14c895b01c626ac2008544819b092c10581a3059901b6002897d004201b407c88630492031e4da895b01c626ac0ef8213037e2262036c9b1136a2344123890b033a12c44ad81ff0ba2176a002c021052a0494002898d131e01b41c1853f11f101b6128825704aa2494427836f1189001614a8125004200144e0824b00da06fc44e839d06f901b64e083c907f615a43208b5512ca012c1b34005852a04940108005003606fc036824b0792123418381870c822d541d7821300960e8a036c873049200fe071836912ce077c4de401b803e033404d83bb023a031c070801a800b0a54092855b004210141fd81c502d601d45088005060201b41e483070c822d541d7804b05b6029c01f8376814f038c46b406d860221cc48988dd007e259a002c3fb080a008408b812f0b26165c1b5857500da0c54053824b036a001452d40a79226038c05383e71379049614a802103ba0dcc44688f9070626342588193024a252a1c1c3e701c626121b9c1dd00420a540df88f9131a231424884b116a2213c152825304c616ac5aa80e3129613bc4c241dd852a00840ee8373073e03e4438824907050ede06f80e1027600c40f443b18b7a12c40ab81ff048208021d1c0e311350e7e209837301f20e7c1d1824904b217445aa83af03be09a41bb43af91de115c1bc43a3904a2104258812504d10e7e3ff887d110a09241348b530bb50e1e2b9889a86e70dcc1c3439d842625921c3c8db048e0e0a1b9cb5108260dca0eec295004206fc5a8844103ba0e0e4b2821706fb15cc1b3c0e3137500fe258803e83bb11041b9842106ce085c0ee403f833a063401f41dd9176124404281dd07ce0de6071896086e7110412c83730ae60dde071890c86e7174c2d685d116aa12c422b854f05b6111401fc491007d0b6e0718868852b264416d829506e6271424689c286e7271412583c9030e25a410981bf11410dc61e48186852b0b6c010840507f627144e1855b11be276448a824b052a19242d786410a7206740688263073e0c0c041808503a221d4067894086d3259c109889e86cf085c477434d848a09642e98643052a2374284896685b7008416d80f910ea092448a8969042e176c2e885bd01c625a428e81bf0132228216dc2db13850c262dc836085cf16f42fa42e196a221d216dc02105b6092448a88df010a12441b4896885b721d448a88df07c2193c5af82470922020c4a082c30b5a174c111825884e30cb413842a5918a0214427427d845a22020a2c211028909de23d8b4284cf10cc0a94027894e145431084de804300840e08021004e)) (q (ReplayFast.packedGroup 6 0x12c2198770808f0d8c0968750807f00fc023812b00b200f417e88211036085c01e881b1052067c28786550ad6038c4118519071a0ba429a8311062e0c4c413881f00ee070c27387f101ee05dc50b40598256011c0f080650e9d011e01780db025604b43a7403f87d200fc01e80590aba04ac0238847042e038c4378519071a144459e810b1639011e02c803f01320edc017806300e6034c04b814b0216011c0fb81b3069e0d7428382fa813300fc01e805902560fa4071855d005e0bfc07a4059807e00f40958059108e038c4378511071a146410b81c310060ccc0ab80f680b304ac01e80e300b20704407880902a6143410b86550b82070c04c87ee80b3091c0c4883f0c6e016207ac51907d2156418080f5101e20242868637042e03c43f740f5831220fc41e82671089033e13a8511117d02be0f189ae80b3070c3fa403f87d200fc02c851a80c312c418b832a80b300fc24e805903c204ac17b805903c204ac01c803f05da0f840c284b90976139c03040918b060bfa02cc095007f02bc01f81e102560bdc09581e107ca0ad41258065012100fe0578059007d02be0e0803f807e00e40f0812b00ca1d643b087630e9a099c3ad403f81b604ac09687610ec600fc3a6409587ba04e426740918ebe14fc3ac406d8ea600143a540638b0a0eda017c0e301be0384017403f833a091c095812d06c60c9c21384af0ea607fc2e8864104b20ff419a81c30ebd00f60678095011a04ea017c327095a024421382710c41009628382ff099e1572002c21303bd000e0128005007e06fc446803d001e156c19384ad03ce07e42138a2708be000c0178afb02b6111a01fc025007a263449288c5001e00144c7825113220d8c42788f912960a042f54025807a0014012803f013e028c41981270f420c9c0f6827101c6009a01fc03d004a22bc002836311ce003c49f824b127a20cc2f58641024e1e840db8940804b088c0078025048a001403181bf014621cc01f81270fc9018e0028363048a003c012891304b2174c46e8873022a27141678966804b001401e802500b3027c1eb81ec804b00f400280590416259445d8363041609142248025022a210202cc363001e01644088b7d01fd0166122806300da096402c85d280db010441240638a720914488887104b2067408a85d10606071c4b24025833a123c29c802480b3123c0ce81a2804b00940e881a1050d00f6002803786720f5c1a282f309a6041c13981fc804b14e413781d5087e069a002c025007a003c0028037110206fc0368150806f003c01e855b000a009402c81bf021a0fec4ed89d900c60884462897d11f2263c0b3824d0486067401b4063801e0fec03188d1136625f4163890b04b206740d185d280c7003c03189c1131e0d344894063801e0fec12883c90a861904326856f04b2231447c898d132210944a5402582d600f40078005015e009449f8935124a092c1e48173030d00960b5803d000a02bc076800f0ab60714012813d035a0524238823501ea018c22c414982d60014057800f0ab6052458a4025807a05ac0e28005015e003c0128471048a09642e88063121626c44ad83b11369018e12282590ba2003c0b689c51382244c1d88966804b05ac00280af001e156c0a48b15029205ac00280ed001e018c012414982d605220b6c48d024e14c4438403d8382070c0b8800f007a05b20b8c1c1001e05c44578175118905c60e181c1001e05c401e815082e3003c0e08171043e093412c85d30c8605ec2e885bd038606344ad815702f90636126800f02e2087c12c85d30c8617442de824312ce10b40bec1c7040100fe007803f138905ee4898243121505d646e82e511a105c6462813f02cf23140b3897c82db227c43d888d01a22262075c0eb02e205ec0b68ae082e32b0c0ba8a8281d72c2c549817115a90166075805882e724fc246893c81d7227c44c848d113902be075818d111901b603680af1249059e47c898f033a01a20a8c93f115e24d4068892482930014076823c821b06fc0e1840481d70894115892480b3227c44688811132092c1108370804b121c2af80250a5a187454c8b0f01d605f40b3805913f5009644f888d07562202007c02505fe003c012849d0ab9037600580dc80db0854110891a804b01b40a88025124a23e44c6894b041e03b411c855d1322143c2588b1d16320f640b94025804a05440a481dc804b0094036c1c1001d00960a4815104420914076810d035209642e88b5500da09a40a8800f01f200920d4c1271049054600781c103ad04de04f84a3026d052607c800e805b01cc09d400f805a0bfc0078583005904960ab821b01ef059456b810b15b903c61198b1c814f070c11d4075845e15ca02ac07502a100b605388af00aa03b400788c5048a00b446f81c306ae21ec31b88d6805b231401688d0814f01545a880a71066094c007892501e225040e18357029215cc49c40f1924a0154076802d1269029e02a800f014e252c4c888f9070603c40e1888c814f01542978b51001e029c24d8339038608dc10183570a3203dc2448a97027e22140ac887c81ef093448a896910ea22840ce81c7022a04fc4e480f6814f03b40d4812502b2029a101c3750ac507ee1a38090814f029c47c41a9929600b44ad4125932200b44da405580aa06a446281250ef906a602a81a9124a) (q (ReplayFast.packedGroup 6 0x1e3c3bd813d0f5d01860b380610f1105ce3ba812b0e9905c63de812b0eb5056e027816701c200e40a8c3e902a105563ac812b0f7505462ae823903de2f1423041398f061dec092c77502921dca08dc74f02561e2207cc7810f6a1f0c123813880c700e40b387930ede0d64031824280bb00e40b3878f0f7a1dec3ef805d0f5e067424a80cc8123059c04887d90f9e1e0c08d87ec8123059c049806b07da0e2c3e687770f721eac12a813880db1d8c3ad806d0ea901560ab80f4809f013c02a832d00ef0edc04b802c80ab01dc0a88055025625e202ac15b00ee03e41f2807702a20f1c09588f30bd219642ef802f00aa038c04883ec81f30544095897480ef01dc0ad80f880ef056c0a883c70256264c012895100ee049207cc39507ca05441e3811701f204ac0aa894d0bfa23aa0adc1c1009d054602781c102a1055618983c3072a0ba20a8c04f004a006c07181bf02a2214440e8855107221343fb84b1038e05520a8c04f076e01cc04b80b7062209c40df80e300360094017815110ee21ac0a481d882a3013c0128245039e006c0ad83c302a221bc41f88230ffa09840b783b10ba105461f1817107160fb4305861516aa15bc0a8819703261fc20adc04f00360094430815b10ce012c41e41719076052442f411b87c6046a07ac51301e90566111815881730f9c05c416f848a140a02ec03900b9024e0498020811f023c0f4416781da078207cc167025600bc4c1804f004a038c4a381bf12f6071c07c888882cf0094017884b10ca20840ad85e910cd056e122865b0ade140c41e415190aa0914281884680ef0e5418c83e3039201da08dc3130716022207fc48f137102b605681790b1501de10885110369013e0718077009e25245a780e3009e01dc095883e809f01dc01780ff02a2056c01283c7128e0e3412781150a7622d44758153010a067432985670b1e046c0ed81d3009d056e0a88077169e20e20a8c0ff093e009207fc07712a204ac03b8b4f108d01de0718b4f00ee056c1f281510256009408a88c301fe23da0a8c1511099056e03b80e3131601dc095816680ef01dc01281c7042214aa03bc16f119205bc0b8836d0a3200bc1298025038e23fc1c6807702b505c65a7885482df05bc289804b0caa17042fa802482df04ac5a780e1106e205c111816d8a22064417385d082cf2d3c071886e82b70f1c08a898313260214248831701b20a1c2d883b509ad0556106852882a304ac0c4880e8293091409c413d833a09141058309032207942e984f90b5a10ec2c341398416077a092c0e31315041e2868511108d03fe0ce827a81f3083429540f7848e081207ac285009501ae305860d16aa190c025806a81c3073c012409985ae2352043c7f5042e1fda035c7ad0ee6090c3da406396de1622030c7bb00c21f1202ec1e10fa1015618b8342807f0c9c159402980aa2d6a012c03f00520174472803d103a23ac1e3802511fe0f940cf80e30cb223dc2ef838d07da01ac0e088fa804b23ac45188ff033e194c321802511fa090c031402591d600f440e83c711fe038c47b838d05d20c4428c8099033e194c2c7850f1146094c1f4802511ea021408d802d017e070c273808702162cf204cc8eb11fe067c3298643114600f440e83e911f615742f582ff11f901ae18b8063805e23d202ec03f00522394031878900ba23d2031c78901b604a440e402980c600a401f8927125617a41f286590bbe026403588ab003620b41e380e112420c5c07183b707da248c04b838b04e2247a070c02f013101ae035802f12410266014803f1256018c49385e90ca6190c3cc81e101c224a41fe88ab01460262070c029007e1e640f082b7013304a4416406380c600a401f892b01c6248c28681c3122e146443f8237057e171204ac609016d018e014803f0f3200dc0f0403b84820552014c03f005200f41f4803b10aa25441e380e3005e0bd428c898b13060e3428880770aba264c59e831702160fb4031860d119216b406c407792a2038c4c585110666070c0928890807700f41f483e500ee1574071802f0a32016406f80e10aa219642ef80d505fe15f404a831107d600b459e8031021607d401d82dd0695025659b83ed065a02461c6835280ef038c19981c3005a070402c851907d203540d880870ab218e459b83eb167901662868290805300fc014805900ca1d52030c77500d61f0202cc1e107d201840f080db10aa0f9442983c5072e00dc42885e90ca6196432185df07fa0fb44058319013e0c84424402980b20244014406187ba025412d4059807e01640f087c507ca00e43e187bb0f7a099c12b853f0eea07043e04059807e04a43e283e5078e1f0c193842704ae12bc2a986530c86150c243857b006e1dd41fe87c0808f12bc225403f807e011c02c812b169e206202cc047007e04b43c2404780b200fc023812b00ee038c07a8b4f078620dc41a8061106101de017804680c30e34286806080b300fc023812b0131011e01f812b008e00e40f0879d0f4e1d443cf805902a601dc32d80f90ade07bc0c8877081eb2d3c41740998132038c06f80e1038603140e087f3106e20c44158807048e001204cc0e30666037c070802d038607040b787f3116620dc4188005105500b605b81e9005901de49b805d0f4901ae1f284b1092201aa02cc3e5049614fc3d187970382) (ReplayFast.packedGroup 6 0x256403682b701b626a4499848f0199008e467895900da006c09c84bf0046035c42f80d90aae193c04180b881b309ac00d40d793322564036801b0272021405cc217018d01b600d8331097e25e409c84b101b21ee42d4894512e201b427783890caa18042b585170172019c0ae8341174e035c29e804d01ea107c231863109f9036600d8945027225e425880e312e213bc32985ad169e00940178849118203644b740a3842a049c41d408987f20aec1f9406d8662009c5f0401b803601b2035c48f04aa07da00dc00901c206c40cc812d02f6006c035819d091e033403f803d01b6057c1788088803700240708199025a05ec12581b1003e028c00d83c10112057c24681f7842a061a0ccc00901c2095c0d8819900d617ac3208425012106660bd8077024e057a0b6c01107aa06640914139897e03fc09c829f017600840fb890f024e05b441441f7827202ec010822f0c220a7c1988519024e07dc48089091046097c18a8065055d07de1178153009a196c234856f032207da0b6c22f028e019445488f102da23a20fbc81f028e229209cc61111e60a7c47b88ff01761e2423488eb043a013207fc1e701fd01d609c8075102904e640281f7102e202c09c8555102601bc404407583ee202c40b81390a7a092c2ab832f0c5616a43a68075101d07de045813881ff0c8c15882d9170e0d241de4099813207dc24880fe83ef0c7c4db41b981da0782069c24306ae05f203bc00306de07040df802f076e01dc15f80d30371075e10d81ac837300242af831101660cb423d81e5147629cc5728a570232075c09b80f90256045412581b90bf107d623a8bab04fd07b61258186801f1f2c2aa815e801300240074021801200820f4c0090549014e004805283cb00242db41e380120fea0f0c00908390776004823083b7002420941d7801210b20eac0090ef9074e00488a683a300243c841cf8012244a0e6c009138107260048872838f002447741b7801221020dac00912b506c60048954835b00244a541a98012259a0d3c00911ad068e004899a834300244d5419f801226120cbc0091375063600489bc82630024098418980121efa0c2c009131d05f6004897c82f700244b94179801226320bbc009127d05d600487da82e700243d8417180121f9a0b7c0090fc5059e004875c82cb00243f2415f80121f220adc0091175055600488dc82a30024468414f801223120a6c00911b50526004876c827f002443d413d8012223209cc009102104de004884e825f002443a412d80122162095c00910c504a600487fe824b002444c411f8012225208dc009121504560048824821b002447c4107801226c207cc00910e103ae004896481c300244d140cb8012264205fc0091385027600489b4812b00244e240938012237a048c00913490226004899680ff0024497406d8012240a035c009119501760048927127a017414f893a80bb002449e894302a602ec32d87a30ade08bc0938191106a14c4458404f8012263c035804f07362622027c00900ba263c1b6804f00cf0cc40138066809f013c3e188fd132a14340a986550b82253c18781c3111d01ae0048181131d019e2ab83f680bb0024308898e809f0024061898e807f002446b88a708ae237a01cc0bb000700240014025866201da011c279119d006629080098012009400c85d116aa011c30c4019803204ac011812d009e03843a8816f0ea50096012804f003204b4095806b0ec5009600c812d00710066012805d009e006401f812900ce1ea202ec04f007e04a43e24019807e04a40278019001100fe01f802301c220b442a8067107100fe011885300ba008c02780090eaa038441688390a2e00fc426405d932a017442a4019804a1f0c00c87bd007f00fc097406b80ae1f82031c10704d900fe1ee835f05b200fc0fd40618a1a14444a8403980120d8c027801901c21e64027801901c204ac3a84019839e00641b6804f02a100660128023003200e4094812d071e053442a405d856e002201cc019025a00e44ca8517129d00e600c8129025a002415b88550a2e20e2019c4db0895006600c802480470d8c00440198012006419c8009023e02741b6804f0196025200cc04f004601b400c812b0a4a1f12011c009009e0adc08d804f00120adc09b817307c6067400c811502561f1413d87a880331d5424f87628013009400c8009009e14c403081c502ce0fa405f805d00c6024c03580f90ab604340ce849501a201fc4ec81a100d100660128009038203840e18167009e006402e83e301f2024c01c838907d6008c048833d006601ac09f80890ed101ae09287828073013c0b381c101c2006402e809300c603e40e1823507b600e4035831102ca048c0418bd90272057c03f849509b2134c075876881271f643dd81490f59022619d80d080d70f8c0b3809307da0224035878280c7059c03187948033070c11a80390b9a006432782c517820d6c05980b103de146416a81cd160a2bbc57c8b0705362f143e340098012013c0b3803902b605c2004c04f02ce05540e081c3004a046c0b9819d027a04fc034800900d904f63a5812b0ed101b63b0812b0f8500261ec80e1009e00e40b38333002e04e4005814f049a029403680b702560ae400440f981f21fb2031c16700c61e3205fc04f0a62018401c81670c9e0b1404180bf02b6)))) (q (q (ReplayFast.packedGroup 6 0x1d5a029c12d0022216c19f80a30a7a2d9409685a903be215a027c1b112b2013c0088957067e054c2d48952809f251402781b10cb615bc31187ab0b4e049c0c8883b028e22da027c1b1002207ac4ab4019805600a429e85590076078400c8519014e2c72017c24b04aa053a014c009005205940158b4f03920614124809501c606340e181db0ae500a60048095035203b401d818d0a2e05dc0328028805700bc075802b02de02fc28b803b032d00be02e802b02de05e4093808a8057016405f803b032e03ac0bc8077029a02ac017802a808f08a402e4041800a071201fc8390a1e215201ec07f09f6038201dc003000a038c01e81d1007a00ec0508054807b00ec0508035007e049c0db80f9007a070c094403f806a038c0b9816f007e070c0a4403d801200f40e4403f80760284071821300120c04014803d024e07540108171033a112c257825903fe174201ec21300120c040978075033a064406885d10256011c0ff403b80ae0014086803502f20024027813704ae00dc0be814f03d206745eb80d2806b001401a814f000600ec01e813701b602840be819f035a02ac065403d806a00ec002814f04aa04342f58641019610940d64035807600fc020803d006a17ac093864116aa014c0ba845702e1014e01d8035091e0104125803d0bd619242d78263010609c40124035807600f408b803f000a002425f8035024e078c01781d4807b00ec25f80050006010401e8053036e05a4097405380ca000a01ec24b001201d40ad803d01b6014c0f18151042a0dc2029c05302cd010601d8003000a074c0208115007a036c0e8811b079201ac0e34041800a074c01d8041042e071a02ac127022900fe02a803b007e000c0508127036e01ac1ab83f480ab00ec01f848f0006038c050824b02ce0f340f08186807f038c00281d500060014050812700e900ee0048095001206140028155039e05a40d44035807e101c03a4031898200c458884c7161900c62608031098a2c2a018c4c30981009e00887ca803f033414b828b055100160df8005003e00c40a38035018a002c02a802101de06ac0588331057e00ec01383f70c2608ec0bf888902fe049c3fd403b800a0e94018403580620e6c0024031803e06fc15f8005011e03140e080090006156c01d838101d2039c0818031029606cc06481e702c6129401a8125085e111a01dc1bf018a077400f800500aa00ec0924055864e027c2568427016e016c15e86208077027408d81a100aa06d200fc071018a0b7c01081bf057e001404781c10476007c0a38331045e00ec0588097035606bc0818519024e018c58e823b07de155c04d817f086a1fcc3fe88030a2e1fd204dc613040e07d201dc01f037e031416f802100e208bc19881470476001405b83850736146405a812700c5007e06281bf047601c416f802103820024001855b01be00ec196809b003e02da038c0c505be0084002808f038206fc06b80d900160e6c03840d98476040c28c801b01b203be1d28331044d036600481dd0ab62c7206bc531037e001404780c50162025c0d5810301ae03241ad823b03e5035e11a80dd0a32006c0f789f901de29c2064c23b03e101c60478103037e0afc00280c50382002400181dd0ab604f40c1814b00e206cc05b82cb088d02d65808a3905c62bc2002c0d7016a2f3406b80b1016a023c06281c1037e00240018005003e07742ad80710077077401480d9024e092c07c8115025e06dc12c84b10ba216f401d81fe80e3058409b810d027a06b40658157146a03d408c819f05a629ba00fc08f003e0474064805b09bd001606281c1037e00840c481d1029203ec319807106a205d40048165049605cc002817080e300240a4816f004202c405a815f08da01c40b9855b026503ee225802080e30b6418582c907a201c206bc0c501ae0084193809f016d035e0c080d7018a07040df823b01f5037e23d81b901bd03ee23d81b90aba037e0f28b0e81b304f4093812881af0cb42dd80b7018a078400481c10abe06fc04f802104762c2407d89fa819b0a5c066829d05122812066ca0105262c82062c0c5074e01da062c0c5079e01da062cbe100ed02ee05a810907e502e6428806710d5022e03280f880db25fc015c1070172022c036802100560e6c4d640b9820e0a3c432808b80da049c010406d8176041a033c02b00da019c1b1802080db02ec5a780f880cf00ac3af406187520222029c0db004100ae015806103b2085402988770a5608fc2b94053842a03b41c9851106da14640328bbf00ba08e40c58b0714aa16f42f083f1064a18d45808af500a614d2030c557011600ae076836d01f200240dc855f00ca073402e81d9047213ec015405980120732015c511163a13d458d4029830a07240938164804b004425f80bb001201dc017855b03c61014001802501aa00a411981e504ed0096082810b021207c45088577164e0a8c1468b4309022cba00dc05900c2262a008c01b027201b4011802b0022019c0378953024e127c41d80651231004601580250046006c036801101be031401c80b912a620ec12485730c6e082415588828173006c036802300de04e2033c06f0f5500ae14f801a804b006c25f85570056019a011c06d0036008c0a3885f004a049c3e7402380da008c05c885f024e00bc3e740b98046006c09c88cf033a) (ReplayFast.packedGroup 5 0x6940a1848b0039005e001803b097e022407f8025008200a418685570702017c2408b85058a011400b80b7086a06540f78030804b00ec015401980060cc400c801b8b52000a00cc043006a009425f800301fe00640208017016e06540c7835503e2006c28c81ef175100d625f800301fe010403c8035016e00ac00bc0050017002c00b80a4808b12fc00180ff00820014202840b015a2bfc1e983bf061a03f416e8591070200ac03c83648087000c0178bcb05420f5425f80050aae0b1417c864f056e05b4058808d020600fe05e83250c22007e021835b003e0c140de403b8662000a00cc0030662000c25f8089002621540018839007e09a432a856b00322134071803b043a1d5200cc01304d219542b58003074e18443aa821d0072011429a400f801e006201dc389074200e429a403587420122017c00307aa02cc091402b800612fc030802480530cc428a80e4803300f429a40038006070c0154003800601940158053007612fc0028019097e00a401a802f07ea015c02c81ed092a04fc0498637034d01660cf81530195015e01786530cb6190c2b7824304b2053a029c03700550066071801880770014092817d066e08b404e85730076068201ac1db00a604f2015c0350055015612b825500e9014e0ed81d6809f1254248885300122142024c59906520402007c399001d01161c8800e807b11bc007403988d2003a004c1eb0011004e09c80348003101404c8000801b0034009807a804f0c54007402380ba03042d480b8803f0b4400f800f801e25e4007802312e2013c0bd805711e60cfc31587b9174e03d40ab81c3110d008e007817b0c5a015a008cb4f0431003e01e800f009e011402a82490022008c01381eb01c600e44ce83a701aa18dc0898896801f011402a8127007a00843e7801104ca003c013804e808b00f41ea811700222d3c135821900ce155c0cd899c807b00240278091004f00f401380450092014c02a814700b20564311877680b3188c3c54053879a14940a2878b01c62402024c6230f99011601e8027024e01540a38045120e056446640458a1e085c27d84e100920eb421180f3021d00f628782170ab2014c0af812700aa019411c803d0089014e01c85590a1e085c07180530a3203c408f4027842e01643118021006e009a02cc12700aa01940a38931115a03441b1892c8047024401180c3134d014e02c899f034600444ce86230f8e049c10c805280b308b402c80e1049615ca02cc1530cb615bc07b8623002201640a38b690c6d016602a81270eee07043e54057802225d202ac05310ba04b400881eb10b5014e424804f025a14f442f80530c46)) (q (ReplayFast.packedGroup 4 0x1822004c009038603fc0014009800609940198040800f000c002800700ea0044002800700ea003c0098008801f001c002836300e9001e0038037000603fc003c0130002000c0038009053e02e2004c003005e2f2c15083d5000a155c17c864f058a02c4046816d017a040c192801e800f000c00880070012070c00788010ff6021c068400f800e000c19f822d032217442e98b550c86003c1218867107a012c2d48860801f001c11681910baa15ac12380090026211443c81df0a1e21b400780e30041001e00384e509d2136c00481c30026001440e869910aa214c42587f7009e067429d8055048601a401e86410282274c59f8303026212cc25a8595003a072c41c40078852000a000c025097e000c07f8021007600640448389002e005400384af0002004c11781910bae17542b6856b0072133429a8027015d004e30880028003001c0018025002a12fc00b84670076022407f8021003200140678001024e0f4c03a8123024202c401f40078032004c0378005003212fc012800301fe0084003822f002a22e402686110071005601d801a800f000c25f802501fe008400c804102d6004c1178247033a12c429d81910ba2174c5aa85b3084a16b42a78193002a06ec22883b300a204d41bf85670b4616942798be50152001c03e8111018e) (q (ReplayFast.packedGroup 2 0x840058001001a01b4003811700060014009801101ba011c0118127143a02144634013801600340208195016d0046005800d008202dc0c7835503e1003e016800b8012001c08b8003000a18ac005400d8012001c08b8005001a002c0618002801b000c0e1800d016e02ec03983bb010204ea006c0b7001a) (ReplayFast.packedGroup 0 0xc14f80030c22000c1988009001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19107 : (runProg 6 (evenMask 217) (s19107,get4 s19107 0) p19107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6653 := (m.poolC false [51, 53] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h72 h79 h80 h88 h103 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u79 Z1582 79) 93) 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s19107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5086,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1381 u11 11) u31 31),Z6842,(R (R Z1381 u11 11) u31 31),(R (R Z1381 u11 11) u31 31)⟩,(R u49 Z2505 49),Z3719⟩,⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),Z5347,(R (R (R Z244 u71 71) u77 77) u85 85),(R (R (R Z244 u71 71) u77 77) u85 85)⟩,⟨Z1799,Z7495,Z1799,Z1799⟩,(R u49 Z2682 49),Z4106⟩,⟨⟨(R u75 Z593 75),(R Z5545 u87 87),(R u75 Z593 75),(R u75 Z593 75)⟩,⟨Z1974,Z7710,Z1974,Z1974⟩,Z2979,(R Z4507 u91 91)⟩,⟨⟨(R u88 Z1016 88),(R Z5723 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u75 Z2224 75),Z3384,Z4964⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5106 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1425,Z6948,Z1425,Z1425⟩,(R u49 Z2525 49),Z3800⟩,⟨⟨Z290,(R Z5411 u127 127),Z290,Z290⟩,⟨Z1833,Z7525,Z1833,Z1833⟩,Z2778,Z4166⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R Z5599 u96 96),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨(R u103 Z2057 103),Z7735,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u60 Z3054 60),Z4583⟩,⟨⟨Z1101,Z5779,Z1101,Z1101⟩,Z2273,Z3498,Z4986⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5133 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1477 29),(R Z7082 u71 71),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2558 113),Z3873⟩,⟨⟨Z471,(R Z5454 u96 96),Z471,Z471⟩,⟨Z1855,(R Z7551 u64 64),Z1855,Z1855⟩,Z2841,Z4294⟩,⟨⟨Z896,(R Z5646 u127 127),Z896,Z896⟩,⟨(R u45 Z2095 45),Z7835,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z3181 u64 64),(R Z4707 u127 127)⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5864,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,Z2329,Z3575,(R Z5008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5159,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7206,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2614 113),Z4058⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R Z5505 u127 127),(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,⟨Z1936,Z7618,Z1936,Z1936⟩,Z2878,(R (R Z4419 u87 87) u127 127)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5693 u91 91),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,(R u106 Z2182 106),Z3318,Z4919⟩,⟨⟨Z1323,Z6795,Z1323,Z1323⟩,(R u109 Z2365 109),Z3635,(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5090 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1413,(R Z6862 u64 64),Z1413,Z1413⟩,(R u113 Z2510 113),Z3756⟩,⟨⟨(R Z269 u8 8),(R Z5364 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1819,Z7512,Z1819,Z1819⟩,Z2737,(R Z4119 u127 127)⟩,⟨⟨(R u75 Z600 75),(R Z5553 u87 87),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u111 111),(R Z7717 u64 64),(R (R u103 (R Z2025 u71 71) 103) u111 111),(R (R u103 (R Z2025 u71 71) 103) u111 111)⟩,(R Z2994 u124 124),(R Z4519 u96 96)⟩,⟨⟨Z1024,(R Z5741 u96 96),Z1024,Z1024⟩,Z2242,Z3413,(R (R Z4968 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5114 u87 87) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u60 Z1429 60),Z6952,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u49 Z2530 49),Z3827⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z5430 u87 87) u127 127),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1837,Z7532,Z1837,Z1837⟩,Z2783,Z4174⟩,⟨⟨(R u16 Z790 16),(R Z5606 u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u103 Z2061 103),Z7770,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u60 Z3062 60),Z4606⟩,⟨⟨(R Z1119 u24 24),(R Z5788 u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2286,Z3506,(R (R Z4991 u91 91) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5138 u96 96),Z88,Z88⟩,⟨(R u29 Z1503 29),(R Z7087 u71 71),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2579 49),Z3877⟩,⟨⟨Z491,(R (R Z5463 u96 96) u127 127),Z491,Z491⟩,⟨Z1860,Z7555,Z1860,Z1860⟩,(R (R Z2862 u24 24) u64 64),(R Z4322 u91 91)⟩,⟨⟨Z907,(R (R Z5657 u91 91) u96 96),Z907,Z907⟩,⟨(R u106 Z2164 106),Z7846,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R Z3208 u94 94) u125 125),(R Z4731 u127 127)⟩,⟨⟨(R u29 Z1266 29),Z6359,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u45 Z2337 45),Z3593,Z5016⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5178,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1712,Z7211,Z1712,Z1712⟩,(R u60 Z2645 60),(R Z4067 u87 87)⟩,⟨⟨(R u79 (R u75 Z556 75) 79),(R (R Z5520 u87 87) u127 127),(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,⟨Z1947,(R Z7626 u64 64),Z1947,Z1947⟩,(R u88 Z2884 88),Z4446⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5701 u91 91) u127 127),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,(R u106 Z2186 106),Z3328,(R Z4941 u96 96)⟩,⟨⟨Z1347,(R Z6805 u64 64),Z1347,Z1347⟩,Z2435,Z3645,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5097,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u60 Z1417 60),(R Z6877 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2514 113),Z3762⟩,⟨⟨(R u72 Z277 72),(R (R Z5372 u96 96) u127 127),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1824,Z7516,Z1824,Z1824⟩,Z2750,(R Z4135 u87 87)⟩,⟨⟨Z611,(R Z5577 u87 87),Z611,Z611⟩,⟨Z2030,Z7723,Z2030,Z2030⟩,(R u60 Z3009 60),(R Z4538 u96 96)⟩,⟨⟨(R u88 Z1028 88),(R (R Z5746 u96 96) u127 127),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u60 Z2250 60),Z3455,(R Z4974 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5121,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u60 Z1433 60),Z6957,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2550 113),Z3843⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5439,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1846,Z7540,Z1846,Z1846⟩,Z2796,(R Z4187 u127 127)⟩,⟨⟨(R u16 (R (R Z801 u8 8) u15 15) 16),Z5615,(R u16 (R (R Z801 u8 8) u15 15) 16),(R u16 (R (R Z801 u8 8) u15 15) 16)⟩,⟨(R u103 (R u72 Z2065 72) 103),Z7806,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,(R u60 Z3072 60),(R Z4619 u127 127)⟩,⟨⟨Z1140,Z5807,Z1140,Z1140⟩,(R u45 Z2301 45),Z3533,(R Z4997 u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5144 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1507 29),(R Z7093 u71 71),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2590 49),Z3881⟩,⟨⟨(R u106 Z498 106),Z5476,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1867,(R Z7563 u64 64),Z1867,Z1867⟩,Z2867,Z4351⟩,⟨⟨Z932,(R (R (R Z5662 u91 91) u96 96) u127 127),Z932,Z932⟩,(R u106 Z2171 106),(R (R Z3234 u31 31) u64 64),Z4908⟩,⟨⟨Z1309,Z6573,Z1309,Z1309⟩,(R u109 Z2357 109),Z3614,Z5023⟩⟩,⟨⟨⟨Z177,Z5183,Z177,Z177⟩,⟨(R u106 Z1749 106),Z7246,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2651,(R Z4079 u96 96)⟩,⟨⟨(R u16 Z577 16),(R (R (R Z5531 u87 87) u91 91) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1951,Z7695,Z1951,Z1951⟩,(R u49 Z2895 49),(R (R Z4470 u91 91) u96 96)⟩,⟨⟨Z993,(R Z5711 u96 96),Z993,Z993⟩,Z2197,Z3351,Z4953⟩,⟨⟨(R (R Z1354 u89 89) u94 94),Z6814,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,Z2478,Z3653,(R Z5074 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5102 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1421,(R Z6887 u71 71),Z1421,Z1421⟩,(R u113 Z2519 113),Z3767⟩,⟨⟨(R u72 Z286 72),Z5385,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1829,(R Z7521 u64 64),Z1829,Z1829⟩,Z2772,(R Z4145 u96 96)⟩,⟨⟨(R u16 Z682 16),(R Z5588 u91 91),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z2047,(R Z7729 u64 64),Z2047,Z2047⟩,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z4551 u96 96) u127 127)⟩,⟨⟨(R u88 Z1034 88),(R Z5760 u127 127),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u60 Z2262 60),Z3472,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5127 u91 91) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),Z6990,(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,(R u113 Z2554 113),Z3861⟩,⟨⟨Z406,(R Z5448 u91 91),Z406,Z406⟩,⟨Z1850,Z7544,Z1850,Z1850⟩,(R u103 Z2816 103),(R Z4266 u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5638,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u72 Z2072 72),Z7825,(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4691 u127 127)⟩,⟨⟨Z1167,(R Z5816 u127 127),Z1167,Z1167⟩,(R u109 Z2314 109),Z3564,(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5152,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z7165 u71 71),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,(R u113 Z2604 113),Z3885⟩,⟨⟨(R u106 Z503 106),(R Z5498 u127 127),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7587 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u88 Z2873 88),(R Z4367 u127 127)⟩,⟨⟨Z954,(R (R Z5671 u91 91) u127 127),Z954,Z954⟩,(R u106 Z2177 106),(R (R (R Z3313 u96 96) u124 124) u127 127),Z4912⟩,⟨⟨Z1316,(R Z6685 u64 64),Z1316,Z1316⟩,(R u109 (R u106 Z2361 106) 109),Z3619,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5192 u127 127),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1788 u39 39),Z7491,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2678 u124 124),Z4098⟩,⟨⟨(R u16 Z582 16),(R (R Z5537 u87 87) u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1968,Z7705,Z1968,Z1968⟩,Z2946,(R Z4494 u91 91)⟩,⟨⟨Z1003,(R (R Z5716 u96 96) u127 127),Z1003,Z1003⟩,(R Z2215 u11 11),Z3359,Z4957⟩,⟨⟨(R Z1359 u94 94),Z6837,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R (R Z2486 u80 80) u111 111),Z3677,Z5078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5087 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1382 u31 31),Z6848,(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u113 Z2506 113),Z3722⟩,⟨⟨Z247,(R Z5353 u91 91),Z247,Z247⟩,⟨(R u103 Z1809 103),Z7496,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2708 113),Z4107⟩,⟨⟨(R u75 Z594 75),(R Z5546 u87 87),(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1976,(R Z7711 u64 64),Z1976,Z1976⟩,(R u106 Z2989 106),(R (R Z4510 u91 91) u127 127)⟩,⟨⟨(R u88 Z1020 88),(R (R Z5724 u96 96) u127 127),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u75 Z2225 75),Z3385,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5109 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u60 Z1426 60),Z6949,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2526 49),Z3823⟩,⟨⟨Z293,(R (R Z5420 u87 87) u96 96),Z293,Z293⟩,⟨Z1834,Z7528,Z1834,Z1834⟩,Z2780,Z4167⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R Z5602 u96 96),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨(R u103 Z2058 103),Z7742,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u60 Z3056 60),(R Z4587 u127 127)⟩,⟨⟨Z1114,Z5781,Z1114,Z1114⟩,Z2275,Z3500,Z4987⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5134 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u29 Z1483 29) u31 31),(R Z7084 u71 71),(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,Z2575,Z3874⟩,⟨⟨Z480,(R Z5458 u96 96),Z480,Z480⟩,⟨Z1856,Z7552,Z1856,Z1856⟩,Z2843,Z4298⟩,⟨⟨Z901,(R Z5649 u127 127),Z901,Z901⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7836 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3182 u64 64),Z4714⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z5865 u127 127),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,(R u45 Z2331 45),Z3578,(R Z5010 u96 96)⟩⟩,⟨⟨⟨Z155,Z5160,Z155,Z155⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7207,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2615 113),Z4062⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R Z5508 u127 127),(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨Z1937,Z7619,Z1937,Z1937⟩,(R u88 Z2879 88),(R Z4422 u91 91)⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z5694 u91 91),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,(R u106 Z2183 106),Z3319,(R Z4920 u127 127)⟩,⟨⟨Z1328,Z6798,Z1328,Z1328⟩,(R u45 Z2383 45),Z3641,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5091 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1414,(R Z6868 u64 64),Z1414,Z1414⟩,(R u113 Z2511 113),Z3758⟩,⟨⟨(R Z270 u8 8),(R Z5367 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1821,Z7513,Z1821,Z1821⟩,Z2738,Z4126⟩,⟨⟨(R u75 Z601 75),(R Z5554 u87 87),(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u111 111),Z7718,(R (R u103 (R Z2027 u71 71) 103) u111 111),(R (R u103 (R Z2027 u71 71) 103) u111 111)⟩,(R u60 Z3003 60),(R Z4531 u96 96)⟩,⟨⟨Z1025,(R (R Z5742 u96 96) u127 127),Z1025,Z1025⟩,Z2247,Z3417,(R Z4969 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5115 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1430,Z6953,Z1430,Z1430⟩,(R u49 Z2531 49),Z3829⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5432 u96 96),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1838,Z7533,Z1838,Z1838⟩,Z2784,Z4182⟩,⟨⟨(R u16 Z793 16),(R (R Z5607 u96 96) u127 127),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u103 Z2062 103),(R Z7775 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u60 Z3066 60),Z4607⟩,⟨⟨(R u88 Z1133 88),Z5802,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R Z2293 u124 124),Z3527,(R Z4992 u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5139 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1504 29),(R Z7088 u71 71),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2587 49),Z3878⟩,⟨⟨(R u106 Z492 106),Z5468,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1861,(R Z7556 u64 64),Z1861,Z1861⟩,(R (R Z2864 u24 24) u64 64),(R Z4326 u96 96)⟩,⟨⟨Z926,(R (R Z5658 u91 91) u96 96),Z926,Z926⟩,⟨(R u106 Z2165 106),(R Z7848 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R Z3209 u94 94) u125 125),Z4905⟩,⟨⟨(R u29 Z1267 29),Z6365,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 Z2338 45),Z3594,Z5017⟩⟩,⟨⟨⟨Z165,Z5179,Z165,Z165⟩,⟨(R Z1734 u42 42),Z7213,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u60 Z2646 60),Z4071⟩,⟨⟨(R (R u75 Z562 75) u91 91),(R (R (R Z5521 u87 87) u91 91) u96 96),(R (R u75 Z562 75) u91 91),(R (R u75 Z562 75) u91 91)⟩,⟨Z1948,Z7628,Z1948,Z1948⟩,(R u88 Z2885 88),Z4447⟩,⟨⟨Z989,(R Z5703 u91 91),Z989,Z989⟩,(R u106 Z2188 106),Z3333,Z4942⟩,⟨⟨Z1348,Z6807,Z1348,Z1348⟩,(R u16 Z2453 16),Z3649,(R Z5053 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1418,Z6879,Z1418,Z1418⟩,(R u113 Z2515 113),Z3763⟩,⟨⟨Z281,Z5373,Z281,Z281⟩,⟨Z1825,Z7517,Z1825,Z1825⟩,Z2753,Z4138⟩,⟨⟨(R Z617 u80 80),(R Z5579 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z2041,Z7725,Z2041,Z2041⟩,Z3018,(R Z4539 u96 96)⟩,⟨⟨Z1030,(R (R Z5749 u96 96) u127 127),Z1030,Z1030⟩,(R u60 Z2252 60),Z3469,(R Z4977 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5122,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1453,Z6967,Z1453,Z1453⟩,(R u113 Z2551 113),Z3854⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5441,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1847,Z7541,Z1847,Z1847⟩,Z2802,Z4254⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5616 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 (R u72 Z2066 72) 103),Z7810,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,(R (R u60 Z3075 60) u64 64),Z4675⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z5809,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,(R u45 Z2305 45),Z3536,(R Z4998 u91 91)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5146 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1508 29),(R (R Z7094 u64 64) u71 71),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2591 49),Z3882⟩,⟨⟨Z499,Z5479,Z499,Z499⟩,⟨Z1869,Z7582,Z1869,Z1869⟩,(R u88 Z2870 88),Z4354⟩,⟨⟨Z933,(R Z5666 u91 91),Z933,Z933⟩,(R u106 Z2174 106),(R (R Z3235 u31 31) u64 64),(R Z4909 u91 91)⟩,⟨⟨Z1310,Z6653,Z1310,Z1310⟩,(R u109 Z2358 109),Z3615,Z5024⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5185,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u106 Z1755 106),(R Z7282 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z2675 u124 124),Z4081⟩,⟨⟨(R u16 Z578 16),(R (R Z5532 u87 87) u96 96),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1957,(R Z7696 u64 64),Z1957,Z1957⟩,(R u49 Z2908 49),(R (R Z4471 u91 91) u96 96)⟩,⟨⟨Z997,(R Z5712 u96 96),Z997,Z997⟩,Z2210,Z3352,(R Z4954 u91 91)⟩,⟨⟨(R (R Z1355 u89 89) u94 94),(R Z6817 u64 64),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R (R Z2483 u80 80) u111 111),Z3671,Z5075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5103 u87 87) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u60 Z1422 60),Z6903,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2521 113),Z3793⟩,⟨⟨(R u72 Z287 72),Z5403,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1830,Z7522,Z1830,Z1830⟩,Z2774,(R Z4146 u96 96)⟩,⟨⟨Z696,(R Z5593 u91 91),Z696,Z696⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7731 u64 64),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R (R Z3049 u91 91) u124 124),Z4555⟩,⟨⟨Z1035,Z5774,Z1035,Z1035⟩,(R u106 Z2269 106),Z3488,Z4981⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5128 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),(R Z7026 u64 64),(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,(R u113 Z2555 113),Z3863⟩,⟨⟨(R Z429 u11 11),(R Z5449 u91 91),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨Z1852,(R Z7545 u64 64),Z1852,Z1852⟩,(R u103 Z2819 103),(R Z4270 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5639,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u72 Z2074 72),Z7828,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u45 (R u29 Z3121 29) 45),Z4694⟩,⟨⟨(R (R Z1170 u24 24) u31 31),Z5853,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u109 Z2315 109),Z3566,(R Z5003 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5153,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7166 u64 64) u71 71),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2605 113),Z3886⟩,⟨⟨(R u106 Z504 106),Z5499,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7611 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u88 Z2875 88),(R (R Z4378 u87 87) u96 96)⟩,⟨⟨Z959,(R Z5675 u91 91),Z959,Z959⟩,(R u106 Z2178 106),(R (R Z3314 u96 96) u127 127),Z4915⟩,⟨⟨Z1317,(R Z6687 u64 64),Z1317,Z1317⟩,(R u109 (R u106 Z2362 106) 109),Z3620,Z5042⟩⟩,⟨⟨⟨Z191,Z5322,Z191,Z191⟩,⟨Z1789,Z7492,Z1789,Z1789⟩,(R Z2679 u124 124),Z4099⟩,⟨⟨(R u16 Z583 16),(R (R Z5538 u87 87) u96 96),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1969,Z7706,Z1969,Z1969⟩,(R u60 Z2959 60),(R Z4495 u91 91)⟩,⟨⟨Z1004,(R Z5719 u96 96),Z1004,Z1004⟩,Z2217,Z3373,Z4960⟩,⟨⟨Z1362,(R Z6838 u64 64),Z1362,Z1362⟩,(R u49 Z2490 49),Z3689,Z5079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5088 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1383 u11 11) u31 31),Z6850,(R (R Z1383 u11 11) u31 31),(R (R Z1383 u11 11) u31 31)⟩,(R u113 Z2507 113),Z3733⟩,⟨⟨Z267,(R Z5358 u91 91),Z267,Z267⟩,⟨Z1815,Z7497,Z1815,Z1815⟩,(R u113 Z2713 113),Z4115⟩,⟨⟨(R u75 Z595 75),(R Z5547 u87 87),(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u103 Z2009 103),Z7712,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2990,(R (R Z4511 u91 91) u127 127)⟩,⟨⟨(R u88 Z1021 88),(R Z5738 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u75 Z2235 75),Z3390,(R Z4966 u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5110 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1427,Z6950,Z1427,Z1427⟩,(R u49 Z2527 49),Z3825⟩,⟨⟨Z298,(R Z5421 u87 87),Z298,Z298⟩,⟨Z1835,Z7529,Z1835,Z1835⟩,Z2781,Z4170⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z5603 u96 96),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u103 Z2059 103),Z7761,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u60 Z3060 60),Z4599⟩,⟨⟨(R Z1116 u24 24),(R Z5782 u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u106 Z2279 106),Z3501,Z4989⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5136 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1501 29),(R Z7085 u71 71),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2576 49),Z3875⟩,⟨⟨(R Z485 u42 42),(R Z5459 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1858,Z7553,Z1858,Z1858⟩,Z2846,Z4306⟩,⟨⟨Z904,(R (R Z5653 u91 91) u96 96),Z904,Z904⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7844,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3195,Z4715⟩,⟨⟨(R (R u88 (R Z1249 u87 87) 88) u96 96),(R Z5868 u127 127),(R (R u88 (R Z1249 u87 87) 88) u96 96),(R (R u88 (R Z1249 u87 87) 88) u96 96)⟩,(R u45 Z2332 45),Z3589,(R (R Z5011 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5161,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7208,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2616 113),Z4063⟩,⟨⟨(R u75 Z547 75),(R (R Z5510 u87 87) u96 96),(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1945,(R Z7622 u64 64),Z1945,Z1945⟩,(R u88 Z2881 88),(R Z4426 u96 96)⟩,⟨⟨(R Z985 u87 87),(R Z5698 u91 91),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u106 Z2184 106),Z3320,Z4939⟩,⟨⟨Z1330,Z6800,Z1330,Z1330⟩,(R u45 Z2385 45),Z3642,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5093,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1415,(R Z6873 u64 64),Z1415,Z1415⟩,(R u113 Z2512 113),Z3759⟩,⟨⟨(R u72 Z275 72),(R Z5368 u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1822,Z7514,Z1822,Z1822⟩,Z2748,Z4130⟩,⟨⟨Z606,(R Z5572 u87 87),Z606,Z606⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u111 111),Z7719,(R (R u103 (R Z2028 u71 71) 103) u111 111),(R (R u103 (R Z2028 u71 71) 103) u111 111)⟩,(R u60 Z3005 60),(R Z4534 u96 96)⟩,⟨⟨(R u88 Z1026 88),(R Z5743 u96 96),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u60 Z2248 60),Z3451,(R Z4970 u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5116 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u60 Z1431 60),Z6954,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2532 49),Z3830⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z5433,(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1839,Z7536,Z1839,Z1839⟩,Z2786,Z4183⟩,⟨⟨(R u16 Z796 16),Z5608,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u103 (R u72 Z2063 72) 103),Z7789,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,(R u60 Z3067 60),Z4614⟩,⟨⟨(R u88 Z1134 88),Z5803,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u45 Z2297 45),Z3528,(R Z4993 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5142 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1505 29),(R Z7089 u71 71),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2588 49),Z3879⟩,⟨⟨Z496,Z5471,Z496,Z496⟩,⟨Z1864,Z7557,Z1864,Z1864⟩,(R (R Z2865 u24 24) u64 64),Z4334⟩,⟨⟨Z930,(R (R Z5659 u91 91) u96 96),Z930,Z930⟩,⟨(R u106 Z2166 106),(R Z7851 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3232 u64 64),Z4906⟩,⟨⟨Z1278,Z6367,Z1278,Z1278⟩,(R u45 Z2339 45),Z3596,Z5019⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5181,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1735,Z7223,Z1735,Z1735⟩,Z2647,(R Z4074 u91 91)⟩,⟨⟨Z565,(R (R Z5526 u87 87) u91 91),Z565,Z565⟩,⟨Z1949,(R Z7629 u64 64),Z1949,Z1949⟩,(R u88 Z2886 88),Z4451⟩,⟨⟨Z991,(R (R Z5704 u91 91) u127 127),Z991,Z991⟩,Z2189,Z3335,Z4947⟩,⟨⟨Z1349,Z6812,Z1349,Z1349⟩,(R Z2456 u64 64),Z3651,(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1419,(R Z6880 u64 64),Z1419,Z1419⟩,(R u113 Z2516 113),Z3764⟩,⟨⟨(R u72 Z284 72),Z5377,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1827,Z7518,Z1827,Z1827⟩,Z2754,(R Z4142 u91 91)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5580 u87 87) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z2042,(R Z7726 u64 64),Z2042,Z2042⟩,(R (R Z3046 u124 124) u127 127),(R Z4547 u96 96)⟩,⟨⟨(R u88 Z1032 88),(R (R Z5752 u96 96) u127 127),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u60 Z2259 60),Z3470,(R (R Z4978 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5123,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z6970 u64 64),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,(R u113 Z2552 113),Z3858⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5443 u91 91) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1848,Z7542,Z1848,Z1848⟩,Z2805,(R Z4258 u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5620,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2070,Z7813,Z2070,Z2070⟩,(R (R u60 Z3077 60) u64 64),Z4679⟩,⟨⟨Z1160,(R Z5810 u127 127),Z1160,Z1160⟩,(R u45 Z2309 45),Z3540,(R Z5000 u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5147 u96 96) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1509 29),(R Z7126 u71 71),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2602 113),Z3883⟩,⟨⟨(R u106 Z501 106),(R Z5480 u127 127),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1870,Z7583,Z1870,Z1870⟩,Z2871,Z4362⟩,⟨⟨Z934,(R Z5667 u91 91),Z934,Z934⟩,(R u106 Z2175 106),Z3304,(R Z4910 u96 96)⟩,⟨⟨Z1311,Z6681,Z1311,Z1311⟩,(R u109 Z2359 109),Z3616,Z5025⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5186 u127 127),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1761,Z7285,Z1761,Z1761⟩,(R Z2676 u124 124),Z4083⟩,⟨⟨Z579,(R (R Z5533 u87 87) u96 96),Z579,Z579⟩,⟨Z1961,Z7703,Z1961,Z1961⟩,(R u113 Z2921 113),(R Z4479 u91 91)⟩,⟨⟨Z998,(R Z5713 u96 96),Z998,Z998⟩,(R Z2212 u11 11),Z3353,(R Z4955 u96 96)⟩,⟨⟨(R (R Z1356 u89 89) u94 94),Z6833,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R (R Z2484 u80 80) u111 111),Z3672,(R Z5076 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5104 u87 87) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u60 Z1423 60),Z6906,(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2522,Z3794⟩,⟨⟨(R u72 Z288 72),Z5408,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1831,Z7523,Z1831,Z1831⟩,Z2775,(R Z4147 u96 96)⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R Z5594 u91 91),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z7732 u64 64),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),Z4567⟩,⟨⟨(R u29 Z1044 29),Z5775,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u106 Z2270 106),Z3489,Z4982⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5129 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1465 u96 96) u124 124),Z7029,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u113 Z2556 113),Z3866⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z5450 u91 91),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1853,Z7546,Z1853,Z1853⟩,(R (R Z2835 u87 87) u127 127),Z4278⟩,⟨⟨Z883,Z5643,Z883,Z883⟩,⟨(R u72 Z2075 72),(R Z7832 u64 64),(R u72 Z2075 72),(R u72 Z2075 72)⟩,Z3158,Z4703⟩,⟨⟨(R (R Z1172 u24 24) u31 31),Z5855,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u109 Z2322 109),Z3572,(R Z5006 u96 96)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5155,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7202,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2612 113),Z4050⟩,⟨⟨Z506,Z5501,Z506,Z506⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7616,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u88 Z2876 88),(R Z4402 u87 87)⟩,⟨⟨Z960,(R Z5676 u91 91),Z960,Z960⟩,(R u106 Z2179 106),(R (R (R Z3315 u96 96) u124 124) u127 127),Z4916⟩,⟨⟨Z1321,(R (R Z6747 u64 64) u71 71),Z1321,Z1321⟩,(R u109 Z2363 109),Z3632,Z5043⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5335 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u103 Z1796 103),Z7493,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2680 u124 124),Z4102⟩,⟨⟨(R u16 Z584 16),(R (R Z5540 u87 87) u96 96),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1971,Z7707,Z1971,Z1971⟩,(R Z2971 u42 42),(R Z4498 u91 91)⟩,⟨⟨Z1005,(R Z5720 u96 96),Z1005,Z1005⟩,(R u75 Z2219 75),Z3376,Z4961⟩,⟨⟨Z1369,Z6839,Z1369,Z1369⟩,(R u49 Z2493 49),Z3691,Z5082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5089,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1385 u11 11) u31 31),Z6857,(R (R Z1385 u11 11) u31 31),(R (R Z1385 u11 11) u31 31)⟩,(R u113 Z2508 113),Z3739⟩,⟨⟨(R Z268 u8 8),(R Z5363 u96 96),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1818,(R Z7500 u64 64),Z1818,Z1818⟩,Z2734,(R Z4118 u127 127)⟩,⟨⟨(R u75 Z599 75),(R Z5549 u87 87),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R (R u103 Z2024 103) u111 111),Z7716,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u106 Z2991 106),(R Z4515 u96 96)⟩,⟨⟨(R u88 Z1022 88),(R Z5739 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R Z2236 u111 111),Z3405,(R (R Z4967 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5111 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u60 Z1428 60),Z6951,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u49 Z2528 49),Z3826⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z5426 u87 87),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1836,Z7531,Z1836,Z1836⟩,Z2782,Z4171⟩,⟨⟨(R u16 Z789 16),(R Z5604 u96 96),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u103 (R u72 Z2060 72) 103),(R Z7762 u64 64),(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,(R u60 Z3061 60),Z4603⟩,⟨⟨(R Z1117 u24 24),(R Z5785 u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u106 Z2281 106),Z3505,(R Z4990 u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5137 u91 91) u127 127),Z87,Z87⟩,⟨(R u29 Z1502 29),(R Z7086 u71 71),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2578 49),Z3876⟩,⟨⟨Z486,(R Z5460 u96 96),Z486,Z486⟩,⟨Z1859,Z7554,Z1859,Z1859⟩,Z2852,(R Z4310 u127 127)⟩,⟨⟨Z906,(R (R Z5654 u91 91) u96 96),Z906,Z906⟩,⟨(R u109 Z2122 109),(R Z7845 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3207 u94 94) u125 125),(R Z4719 u127 127)⟩,⟨⟨(R u29 Z1255 29),(R Z5871 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2333 45),Z3591,Z5015⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5164 u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7209,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2617 113),(R Z4066 u87 87)⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z5516 u87 87),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1946,Z7625,Z1946,Z1946⟩,Z2883,(R Z4427 u96 96)⟩,⟨⟨(R Z986 u91 91),(R Z5700 u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u106 Z2185 106),Z3323,(R Z4940 u91 91)⟩,⟨⟨Z1333,Z6801,Z1333,Z1333⟩,(R u45 Z2394 45),Z3644,(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5096,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1416,Z6876,Z1416,Z1416⟩,(R u113 Z2513 113),Z3761⟩,⟨⟨(R u72 Z276 72),(R Z5371 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1823,Z7515,Z1823,Z1823⟩,Z2749,(R Z4134 u87 87)⟩,⟨⟨Z607,(R (R Z5576 u87 87) u127 127),Z607,Z607⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u111 111),(R Z7722 u64 64),(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R u103 (R Z2029 u71 71) 103) u111 111)⟩,(R u60 Z3006 60),(R Z4535 u96 96)⟩,⟨⟨(R u88 Z1027 88),(R Z5745 u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z2249,Z3452,(R Z4973 u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5118,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u60 Z1432 60),Z6955,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2549 113),Z3832⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z5438,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1845,Z7539,Z1845,Z1845⟩,Z2787,(R Z4186 u127 127)⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z5612,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u103 Z2064 103),(R Z7790 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u60 Z3068 60),Z4615⟩,⟨⟨(R u88 Z1137 88),(R Z5806 u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u45 Z2299 45),Z3531,(R Z4996 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5143 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1506 29),(R Z7092 u71 71),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2589 49),Z3880⟩,⟨⟨Z497,(R Z5472 u127 127),Z497,Z497⟩,⟨Z1865,Z7559,Z1865,Z1865⟩,(R (R Z2866 u24 24) u64 64),Z4346⟩,⟨⟨Z931,(R (R Z5661 u91 91) u96 96),Z931,Z931⟩,(R u106 Z2170 106),(R (R Z3233 u31 31) u64 64),(R Z4907 u87 87)⟩,⟨⟨Z1307,Z6533,Z1307,Z1307⟩,(R u109 (R u106 Z2356 106) 109),Z3613,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5182 u127 127),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1736 u42 42),(R Z7226 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u60 Z2648 60),(R Z4078 u96 96)⟩,⟨⟨(R u16 Z576 16),(R (R Z5527 u87 87) u91 91),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1950,Z7690,Z1950,Z1950⟩,Z2893,(R Z4467 u127 127)⟩,⟨⟨Z992,(R Z5708 u96 96),Z992,Z992⟩,Z2191,Z3339,(R Z4952 u87 87)⟩,⟨⟨Z1353,Z6813,Z1353,Z1353⟩,Z2473,Z3652,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5101 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u60 Z1420 60),(R Z6883 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2517 113),Z3765⟩,⟨⟨(R u72 Z285 72),Z5378,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1828,Z7520,Z1828,Z1828⟩,Z2763,(R Z4143 u91 91)⟩,⟨⟨Z671,(R (R Z5587 u91 91) u96 96),Z671,Z671⟩,⟨Z2044,Z7728,Z2044,Z2044⟩,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z4550 u96 96) u127 127)⟩,⟨⟨(R u88 Z1033 88),Z5756,(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R u60 Z2261 60),Z3471,(R Z4979 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5126 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),Z6987,(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,(R u113 Z2553 113),Z3860⟩,⟨⟨(R (R u72 (R Z401 u71 71) 72) u80 80),(R Z5444 u91 91),(R (R u72 (R Z401 u71 71) 72) u80 80),(R (R u72 (R Z401 u71 71) 72) u80 80)⟩,⟨Z1849,Z7543,Z1849,Z1849⟩,(R Z2810 u39 39),Z4262⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5623,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u72 Z2071 72),(R Z7817 u64 64),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R (R u60 Z3078 60) u64 64),Z4687⟩,⟨⟨Z1161,(R Z5813 u127 127),Z1161,Z1161⟩,(R u45 Z2312 45),Z3555,(R (R Z5001 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5151,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u29 Z1510 29),(R (R Z7162 u64 64) u71 71),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2603 113),Z3884⟩,⟨⟨Z502,Z5494,Z502,Z502⟩,⟨Z1871,Z7586,Z1871,Z1871⟩,Z2872,Z4363⟩,⟨⟨Z941,(R Z5668 u91 91),Z941,Z941⟩,(R u106 Z2176 106),(R (R (R Z3312 u96 96) u124 124) u127 127),Z4911⟩,⟨⟨Z1315,Z6683,Z1315,Z1315⟩,(R u109 (R u106 Z2360 106) 109),Z3617,Z5027⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5189 u127 127),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1765,Z7490,Z1765,Z1765⟩,Z2677,Z4087⟩,⟨⟨Z580,(R (R Z5536 u87 87) u96 96),Z580,Z580⟩,⟨Z1963,(R Z7704 u64 64),Z1963,Z1963⟩,(R u113 Z2927 113),(R Z4490 u91 91)⟩,⟨⟨Z999,(R Z5715 u96 96),Z999,Z999⟩,(R Z2214 u11 11),Z3357,Z4956⟩,⟨⟨(R (R Z1358 u89 89) u94 94),Z6834,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R (R Z2485 u80 80) u111 111),Z3675,(R Z5077 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5105 u87 87),Z35,Z35⟩,⟨Z1424,Z6946,Z1424,Z1424⟩,(R u49 Z2524 49),Z3799⟩,⟨⟨(R u72 Z289 72),Z5410,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1832,Z7524,Z1832,Z1832⟩,Z2777,Z4151⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5598 u96 96),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z2055 u8 8) u39 39),Z7733,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R (R Z3051 u91 91) u127 127),Z4571⟩,⟨⟨Z1095,Z5777,Z1095,Z1095⟩,(R u106 Z2272 106),Z3496,Z4985⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5132 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1469 29),(R Z7039 u71 71),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2557 113),Z3868⟩,⟨⟨Z459,(R (R Z5453 u91 91) u127 127),Z459,Z459⟩,⟨Z1854,Z7550,Z1854,Z1854⟩,Z2840,Z4290⟩,⟨⟨Z894,Z5645,Z894,Z894⟩,⟨(R u72 Z2076 72),Z7833,(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R Z3180 u64 64),(R Z4706 u127 127)⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5856 u127 127),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3574,(R Z5007 u96 96)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z5156 u127 127),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7204,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2613 113),Z4051⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z5502 u127 127),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨Z1924,(R Z7617 u64 64),Z1924,Z1924⟩,Z2877,(R Z4415 u87 87)⟩,⟨⟨Z962,(R (R Z5679 u91 91) u127 127),Z962,Z962⟩,(R u106 Z2180 106),(R (R Z3316 u96 96) u124 124),Z4917⟩,⟨⟨Z1322,Z6793,Z1322,Z1322⟩,(R u109 Z2364 109),Z3633,Z5045⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5341 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u103 Z1797 103),Z7494,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2681,Z4103⟩,⟨⟨Z585,(R (R (R Z5541 u87 87) u96 96) u127 127),Z585,Z585⟩,⟨Z1972,Z7708,Z1972,Z1972⟩,(R u106 Z2978 106),(R Z4506 u91 91)⟩,⟨⟨Z1009,(R Z5721 u96 96),Z1009,Z1009⟩,Z2223,Z3382,Z4962⟩,⟨⟨Z1375,Z6840,Z1375,Z1375⟩,(R u49 Z2494 49),Z3696,Z5083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19107 ok19107)
