import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s17938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783713199668428830) (lf 57349) (lf 57349)) (lf 101716168335525) (lf 53332287348761) (lf 3482023)) (node (node (lf 40133315338247) (lf 5100699692) (lf 40133315338247) (lf 40133315338247)) (lf 31339638579237) (lf 7047274535) (lf 10939367468)) (node (node (lf 44531361898505) (lf 78074720927756) (lf 44531361898505) (lf 44531361898505)) (lf 1728707) (lf 1720445433782452286) (lf 79169132527632)) (node (node (lf 31337759285257) (lf 13959594064) (lf 31337759285257) (lf 31337759285257)) (lf 100344237589254090412032012) (lf 3178801) (lf 1008889885857579032))) (node (node (node (lf 1204363) (lf 1008893184392462366) (lf 1204363) (lf 1204363)) (lf 128105521225897) (lf 15101272217) (lf 92369916657680)) (node (node (lf 110512261243017) (lf 1008901980485484590) (lf 110512261243017) (lf 110512261243017)) (lf 65424633159703) (lf 197919140266084) (lf 5100822592)) (node (node (lf 114908697043081) (lf 91268994875406) (lf 114908697043081) (lf 114908697043081)) (lf 44535120453701) (lf 3260681) (lf 7896026197850478526480)) (node (node (lf 972878684850667668) (lf 8560181064089500958776) (lf 972878684850667668) (lf 972878684850667668)) (lf 1071978771065159822) (lf 3522875) (lf 86865713807388))) (node (node (node (lf 10000343173) (lf 109962437656620) (lf 10000343173) (lf 10000343173)) (lf 1351106279510458404) (lf 778327) (lf 11274838044)) (node (node (lf 42334217707533) (lf 109956263641140) (lf 42334217707533) (lf 42334217707533)) (lf 35737953542169) (lf 1958121) (lf 684626313297985552)) (node (node (lf 10268876947) (lf 101165136543766) (lf 10268876947) (lf 10268876947)) (lf 48933703852041) (lf 3408153) (lf 83567178907672)) (node (lf 122606218043535) (lf 1728659) (lf 3227975) (lf 109955994976284))) (node (node (node (lf 4764852231) (lf 11274911808) (lf 4764852231) (lf 4764852231)) (lf 130853696299150) (lf 15101313232) (lf 89620801290270)) (node (node (lf 9731956875) (lf 8265105225299742343240) (lf 9731956875) (lf 9731956875)) (lf 4228309023) (lf 13798700558169410289718) (lf 6420178585559972954128)) (node (node (lf 118209782161559) (lf 108863462883376) (lf 118209782161559) (lf 118209782161559)) (lf 128107668906181) (lf 3260709) (lf 963862689435271192)) (node (lf 10773348927598900822020) (lf 103366625961301253300994070) (lf 3490139) (lf 100060658843676)))) (node (node (node (node (lf 155655) (lf 900806791724892190) (lf 155655) (lf 155655)) (lf 97318121824393) (lf 12691792317210438467608) (lf 3449251)) (node (node (lf 9740205138888510980100) (lf 100060658843692) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 31339638464533) (lf 6912794663) (lf 819750800632234030)) (node (node (lf 44533509398541) (lf 96766418878476) (lf 44533509398541) (lf 44533509398541)) (lf 11953940559313576148996) (lf 3195139) (lf 1008885487811002384)) (node (node (lf 10330428896601853558792) (lf 135254426697816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12249052440094493409292) (lf 3424565) (lf 900803493190172696))) (node (node (node (lf 7158066364012550996100) (lf 900806791725056030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8560081976655523119240) (lf 614427) (lf 79169334018064)) (node (node (lf 7379454317793297612932) (lf 900815587818078254) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 101717107859607) (lf 197919140249672) (lf 1008916274136809539)) (node (node (lf 936845489248256140) (lf 114358739402766) (lf 936845489248256140) (lf 936845489248256140)) (lf 57729796874311) (lf 3244301) (lf 963849490866372624)) (node (lf 237595) (lf 44535388905489) (lf 3440961) (lf 1008893184392282140))) (node (node (node (lf 11074117765) (lf 95668786331694) (lf 11074117765) (lf 11074117765)) (lf 61026184060967) (lf 15101321375) (lf 4496719900)) (node (node (lf 79174300680324) (lf 1008923970718318644) (lf 79174300680324) (lf 79174300680324)) (lf 12416639145) (lf 16040927409) (lf 92368640638992)) (node (node (lf 30238650343447) (lf 127553416003606) (lf 30238650343447) (lf 30238650343447)) (lf 119310502125765) (lf 3440925) (lf 756691609017630744)) (node (lf 14899470478) (lf 14564237461) (lf 3457357) (lf 95661001654300))) (node (node (node (lf 9597689991) (lf 963880282695057480) (lf 9597689991) (lf 9597689991)) (lf 26941189365777) (lf 827459) (lf 11275624492)) (node (node (lf 96217938911371) (lf 16509747227) (lf 96217938911371) (lf 96217938911371)) (lf 516127) (lf 16577781943) (lf 711647911062257680)) (node (node (lf 6715326495144419672198) (lf 11812208688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 119311039013001) (lf 3211559) (lf 83567179038744)) (node (lf 10846928735012479320070) (lf 135804250415303) (lf 3408225) (lf 117653516058652)))) (node (node (node (node (lf 1106053) (lf 6715398556030482104350) (lf 1106053) (lf 1106053)) (lf 128104447402121) (lf 14564384921) (lf 3359103)) (node (node (lf 92919001325703) (lf 123151745286188) (lf 92919001325703) (lf 92919001325703)) (lf 11363446580124630417428) (lf 16577847527) (lf 1008901980485607470)) (node (node (lf 10035389090457605750796) (lf 118756651761676) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12027664485213765386246) (lf 3350935) (lf 8264925050528321617936)) (node (node (lf 84122774184073) (lf 135255903092846) (lf 84122774184073) (lf 84122774184073)) (lf 16040730767) (lf 3506487) (lf 963853888912982040))) (node (node (node (lf 4630585349) (lf 900806791993557022) (lf 4630585349) (lf 4630585349)) (lf 3154485291) (lf 1728715) (lf 83567380234264)) (node (node (lf 1006739467) (lf 900815588086579246) (lf 1006739467) (lf 1006739467)) (lf 135252279746726) (lf 15638012073) (lf 684626310076760080)) (node (node (lf 10134659219) (lf 9530507278) (lf 10134659219) (lf 10134659219)) (lf 57729259986953) (lf 3326223) (lf 1008885487811264528)) (node (lf 1279072873654468620) (lf 1513262256791027728) (lf 3547567) (lf 11274813468))) (node (node (node (lf 13221798021) (lf 109962437656628) (lf 13221798021) (lf 13221798021)) (lf 91276186993368266130636814) (lf 70925010313305) (lf 109955995164700)) (node (node (lf 9664831620) (lf 8265042165009354391606) (lf 9664831620) (lf 9664831620)) (lf 516123) (lf 15638077617) (lf 819734300642738192)) (node (node (lf 47832447049751) (lf 114360215797796) (lf 47832447049751) (lf 47832447049751)) (lf 128107132035271) (lf 3408159) (lf 711652308303462424)) (node (lf 352291) (lf 14497120404) (lf 3244369) (lf 95662612267036))) (node (node (node (lf 10134610055) (lf 95661001654316) (lf 10134610055) (lf 10134610055)) (lf 1369129474381430800) (lf 7047258181) (lf 11275624512)) (node (node (lf 11745222791) (lf 76974940848136) (lf 11745222791) (lf 11745222791)) (lf 1441222253865320504) (lf 15638143161) (lf 783718703803252752)) (node (node (lf 7896026205551489900678) (lf 12348981304) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8560226109437932765320) (lf 3326247) (lf 783709901536215064)) (node (lf 96218610196615) (lf 135804116066455) (lf 3539297) (lf 117653516156956)))) (node (node (node (node (lf 1597573) (lf 7895990176750040891422) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 1843417) (lf 3506559)) (node (node (lf 110511187370117) (lf 123151745384492) (lf 110511187370117) (lf 110511187370117)) (lf 31339772698647) (lf 16577781927) (lf 100066497396790)) (node (node (lf 97316511015049) (lf 135249326424076) (lf 97316511015049) (lf 97316511015049)) (lf 13490512007) (lf 3547567) (lf 963849490866274320)) (node (node (lf 119307280490633) (lf 792724802472640550) (lf 119307280490633) (lf 119307280490633)) (lf 16040648847) (lf 3359035) (lf 86864371630108))) (node (node (node (lf 2483200005) (lf 8265105202209998159902) (lf 2483200005) (lf 2483200005)) (lf 26941055131661) (lf 6241755165) (lf 1008895936929988632)) (node (node (lf 1155085) (lf 1008906378532012084) (lf 1155085) (lf 1155085)) (lf 1515577) (lf 1958119) (lf 684626311687372816)) (node (node (lf 29139004465171) (lf 96766955749396) (lf 29139004465171) (lf 29139004465171)) (lf 57730333745221) (lf 3277077) (lf 83565836730392)) (node (lf 10551960965571011592206) (lf 1712273) (lf 3293509) (lf 95660598984732))) (node (node (node (lf 2617319431) (lf 900819992307105846) (lf 2617319431) (lf 2617319431)) (lf 131403519221927) (lf 12987084341976450695248) (lf 123156241842204)) (node (node (lf 25840603750407) (lf 963880277192015936) (lf 25840603750407) (lf 25840603750407)) (lf 4362592303) (lf 204517015437364) (lf 963849490866077712)) (node (node (lf 118207768879251) (lf 114360350015526) (lf 118207768879251) (lf 118207768879251)) (lf 128106595147913) (lf 3522847) (lf 783718704340123672)) (node (lf 1351717) (lf 65426915254343) (lf 3211609) (lf 5100699676))) (node (node (node (lf 13355901063) (lf 95662612267052) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 6778560549) (lf 95668450738220)) (node (node (lf 9346855575561) (lf 9127854088) (lf 9346855575561) (lf 9346855575561)) (lf 614467) (lf 135255501242552) (lf 92368641032208)) (node (node (lf 31337759301653) (lf 114362497499206) (lf 31337759301653) (lf 31337759301653)) (lf 1663115) (lf 3506477) (lf 7895990173451506008088)) (node (lf 8486285992611741450374) (lf 9076770979996205891734) (lf 3309929) (lf 783718704742776862))))) (node (node (node (node (node (lf 90117) (lf 86864908615710) (lf 90117) (lf 90117)) (lf 92919941079177) (lf 48934106505241) (lf 3195253)) (node (node (lf 40133852274697) (lf 117653515960364) (lf 40133852274697) (lf 40133852274697)) (lf 31339638579221) (lf 7986864231) (lf 123156241842220)) (node (node (lf 44533509398543) (lf 81373255860236) (lf 44533509398543) (lf 44533509398543)) (lf 1613893) (lf 1720439936224313406) (lf 900799095143497744)) (node (node (lf 48929945329673) (lf 135253889826896) (lf 48929945329673) (lf 48929945329673)) (lf 12248998395249496195084) (lf 3211569) (lf 819738699360550936))) (node (node (node (lf 1335435) (lf 819741997895434270) (lf 1335435) (lf 1335435)) (lf 128104984289417) (lf 14564270233) (lf 89619861700624)) (node (node (lf 6198790635083801870468) (lf 819750793988456494) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 93694038668630720082395158) (lf 1621353597059760200) (lf 117653516083264)) (node (node (lf 114910844559497) (lf 96766553096206) (lf 114910844559497) (lf 114910844559497)) (lf 48933166964805) (lf 3293449) (lf 8264961079325340647440)) (node (lf 7969822186296669536392) (lf 1071978771065127054) (lf 3350935) (lf 900806791724777500))) (node (node (node (lf 11074084997) (lf 11274911788) (lf 11074084997) (lf 11074084997)) (lf 1351106279510458380) (lf 6376054815) (lf 10939105308)) (node (node (lf 42334217805837) (lf 963880277192015924) (lf 42334217805837) (lf 42334217805837)) (lf 1405154423445291032) (lf 1958097) (lf 7895891089861657165840)) (node (node (lf 10268876933) (lf 108861718052886) (lf 10268876933) (lf 10268876933)) (lf 57729796874249) (lf 3490073) (lf 83567984214040)) (node (lf 10671538318) (lf 14430134419) (lf 3293511) (lf 5100634140))) (node (node (node (lf 2617434119) (lf 117659019165760) (lf 2617434119) (lf 2617434119)) (lf 1071953480082833550) (lf 15101264080) (lf 89620801388574)) (node (node (lf 96217938927759) (lf 1008923970718318668) (lf 96217938927759) (lf 96217938927759)) (lf 516151) (lf 16577880279) (lf 711647909451644944)) (node (node (lf 100615985488019) (lf 114361021104176) (lf 100615985488019) (lf 100615985488019)) (lf 119310502109321) (lf 3309861) (lf 1008898685709058072)) (node (lf 92370051022980) (lf 103367511432038939215052822) (lf 3539291) (lf 1008906378532012060)))) (node (node (node (node (lf 286727) (lf 86866519228446) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 1549291054346862616) (lf 3187075)) (node (node (lf 9740205143286557491204) (lf 1008906378532012076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 64325255864357) (lf 16040927463) (lf 95668450885678)) (node (node (lf 44533509398537) (lf 101164465455116) (lf 44533509398537) (lf 44533509398537)) (lf 13490495621) (lf 3219847) (lf 783705503489703952)) (node (node (lf 10330573028832560988180) (lf 130857453863016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 14027415751) (lf 3359031) (lf 83567984508952))) (node (node (node (lf 872488965) (lf 86866519392286) (lf 872488965) (lf 872488965)) (lf 8560118005452542083208) (lf 12765570287955020955674) (lf 89619861962768)) (node (node (lf 7379454317793767399558) (lf 95662612414510) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 135802102669479) (lf 1908967) (lf 123156241842252)) (node (node (lf 936845489248256136) (lf 127552879132686) (lf 936845489248256136) (lf 936845489248256136)) (lf 44535120453641) (lf 3162383) (lf 1008885487811166224)) (node (lf 253979) (lf 53331750395921) (lf 3473729) (lf 11274649628))) (node (node (node (lf 13221601413) (lf 95668786429998) (lf 13221601413) (lf 13221601413)) (lf 61026184060943) (lf 1827031) (lf 100060054863900)) (node (node (lf 79174300680324) (lf 100060658925622) (lf 79174300680324) (lf 79174300680324)) (lf 12416639129) (lf 1908945) (lf 79167790219280)) (node (node (lf 47830836387863) (lf 10067279894) (lf 47830836387863) (lf 47830836387863)) (lf 128106595147973) (lf 3473693) (lf 711652306961285144)) (node (lf 122056462221454) (lf 14497235140) (lf 3490125) (lf 819750793317302300))) (node (node (node (lf 10134560903) (lf 117659019165772) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 843843) (lf 95668787241006)) (node (node (lf 10671480971) (lf 936857579513495579) (lf 10671480971) (lf 10671480971)) (lf 70922862534705) (lf 16577650871) (lf 7895918111459421437968)) (node (node (lf 7895918115861830975622) (lf 108863999754296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 128107132035209) (lf 3227943) (lf 83567984345112)) (node (lf 10847144907794593103878) (lf 119311441649815) (lf 3440993) (lf 123151745286172)))) (node (node (node (node (lf 1138821) (lf 783713200876404766) (lf 1138821) (lf 1138821)) (lf 101716705222821) (lf 14564384969) (lf 3383707)) (node (node (lf 110511187370119) (lf 109956263641132) (lf 110511187370119) (lf 110511187370119)) (lf 11363716797751741530132) (lf 16040911047) (lf 10939269172)) (node (node (lf 79724190736521) (lf 127552744914956) (lf 79724190736521) (lf 79724190736521)) (lf 12027736542807803314182) (lf 3449251) (lf 819734300642934800)) (node (node (lf 101715094462601) (lf 16509747316) (lf 101715094462601) (lf 101715094462601)) (lf 16040681671) (lf 3178809) (lf 1008889885857775640))) (node (node (node (lf 1409392645) (lf 8265042151815214858270) (lf 1409392645) (lf 1409392645)) (lf 3020251147) (lf 14899888330) (lf 92369916723224)) (node (node (lf 9597722763) (lf 963865983540887598) (lf 9597722763) (lf 9597722763)) (lf 135252279746710) (lf 15638012073) (lf 756688309945827344)) (node (node (lf 14161191059) (lf 747675612059320334) (lf 14161191059) (lf 14161191059)) (lf 48933703852101) (lf 3375377) (lf 8265105194513416765456)) (node (lf 10478164980977407000588) (lf 1712329) (lf 3178821) (lf 109962437656604))) (node (node (node (lf 1105927) (lf 11274911796) (lf 1105927) (lf 1105927)) (lf 91277957943850287122169894) (lf 70925010280529) (lf 10939367452)) (node (node (lf 1171471) (lf 1008906378532192310) (lf 1171471) (lf 1171471)) (lf 417835) (lf 130857454665904) (lf 79169132396560)) (node (node (lf 84022336846697872777953286) (lf 135250937036836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 114912455614601) (lf 3440927) (lf 711652309108768792)) (node (lf 417827) (lf 1761367) (lf 3408215) (lf 1008901980485435420))) (node (node (node (lf 11208351879) (lf 819750793317302316) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 7047258149) (lf 109962438402120)) (node (node (lf 11745353871) (lf 78074452492296) (lf 11745353871) (lf 11745353871)) (lf 1441222253865320496) (lf 16510681304) (lf 92368640835600)) (node (node (lf 7896026205551422750854) (lf 135252279214136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8560262142083443769480) (lf 3375405) (lf 6715398552731947221016)) (node (lf 127005338443943) (lf 9076798002144061571270) (lf 3178857) (lf 123151745384476)))) (node (node (node (node (lf 1138823) (lf 8264925058224903012382) (lf 1138823) (lf 1138823)) (lf 128105521160357) (lf 1777865) (lf 3539327)) (node (node (lf 92919001391241) (lf 1008923970718318636) (lf 92919001391241) (lf 92919001391241)) (lf 65424767508503) (lf 15503777959) (lf 1008906383028650038)) (node (node (lf 114908697059465) (lf 9396289548) (lf 114908697059465) (lf 114908697059465)) (lf 15503909063) (lf 3178761) (lf 1008885487811067920)) (node (node (lf 119309428007049) (lf 1071953476928258096) (lf 119309428007049) (lf 119309428007049)) (lf 1071978771065159878) (lf 3391803) (lf 783713199668314140))) (node (node (node (lf 4630683653) (lf 95668786282540) (lf 4630683653) (lf 4630683653)) (lf 24741897609229) (lf 6510338135) (lf 1008889885857701912)) (node (node (lf 24740957888523) (lf 5100798004) (lf 24740957888523) (lf 24740957888523)) (lf 35737953558581) (lf 16040911023) (lf 6715299469142098378768)) (node (node (lf 29139004497941) (lf 135249863294996) (lf 29139004497941) (lf 29139004497941)) (lf 48933166948361) (lf 3162391) (lf 783709901133414424)) (node (lf 10551960982613777399830) (lf 14027399313) (lf 3342661) (lf 3490021404))) (node (node (node (lf 4764803079) (lf 100066833039414) (lf 4764803079) (lf 4764803079)) (lf 131403384938639) (lf 12987084341976450662480) (lf 123151745310748)) (node (node (lf 9961448974183116652550) (lf 117653516156992) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 4362592287) (lf 204517015322676) (lf 1008885487810871312)) (node (node (lf 100615985504407) (lf 118758396592166) (lf 100615985504407) (lf 100615985504407)) (lf 119311039013061) (lf 3178789) (lf 92369177804824)) (node (lf 55528894341157) (lf 48934106488855) (lf 3277145) (lf 117653515960348))) (node (node (node (lf 13356032135) (lf 963865983540641836) (lf 13356032135) (lf 13356032135)) (lf 3691421747) (lf 1892455) (lf 10939170860)) (node (node (lf 26939175854093) (lf 7231952413996934955016) (lf 26939175854093) (lf 26939175854093)) (lf 680003) (lf 15571026104) (lf 1008898685172187152)) (node (node (lf 48929945346069) (lf 135253218738246) (lf 48929945346069) (lf 48929945346069)) (lf 44535388921869) (lf 3359023) (lf 8264925054926368129048)) (node (lf 8486322021408760414342) (lf 9076798002144061472918) (lf 3342697) (lf 92369580458014))))) (node (node (node (node (node (lf 548869) (lf 819741997224263710) (lf 548869) (lf 548869)) (lf 128104447402149) (lf 53332287234073) (lf 3252619)) (node (node (lf 9739988966106397196292) (lf 123151745187884) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 29140480991253) (lf 7449927751) (lf 123151745310764)) (node (node (lf 26939175837705) (lf 90169349013516) (lf 26939175837705) (lf 26939175837705)) (lf 11953832472922519257092) (lf 8657838145) (lf 79169937834000)) (node (node (lf 48932092846101) (lf 13959692368) (lf 48932092846101) (lf 48932092846101)) (lf 12249052440094493458444) (lf 3244337) (lf 819738700165857304))) (node (node (node (lf 1335443) (lf 819741998700740638) (lf 1335443) (lf 1335443)) (lf 128105521160329) (lf 778333) (lf 783715955024183312)) (node (node (lf 7379382255801213173892) (lf 819750794793762862) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 93696104730989123407855654) (lf 1621353597059760200) (lf 123156241842240)) (node (node (lf 936828446616682632) (lf 107761669537806) (lf 936828446616682632) (lf 936828446616682632)) (lf 57729259987013) (lf 3326217) (lf 900799095143661584)) (node (lf 972878684850667656) (lf 1712209) (lf 3375425) (lf 86866519113756))) (node (node (node (lf 13221568645) (lf 117659019165740) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 778271) (lf 95668450738204)) (node (node (lf 80999653353768227677749252) (lf 117653516156980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1405158271937314840) (lf 1958065) (lf 8264825971336519286800)) (node (node (lf 83572884127876) (lf 114359276273686) (lf 83572884127876) (lf 83572884127876)) (lf 57730333745161) (lf 3375389) (lf 963853888912588824)) (node (lf 122056462221454) (lf 14564352197) (lf 3342663) (lf 117653515894812))) (node (node (node (lf 4764917767) (lf 123156577386560) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 843877) (lf 86865915412510)) (node (node (lf 10671497359) (lf 9395462156) (lf 10671497359) (lf 10671497359)) (lf 4228243487) (lf 16577880247) (lf 6715326490739862650896)) (node (node (lf 100615985488007) (lf 118759067680816) (lf 100615985488007) (lf 100615985488007)) (lf 128106595131529) (lf 3326245) (lf 83566373732376)) (node (lf 11074289796) (lf 119311441748167) (lf 3318163) (lf 109955995140124)))) (node (node (node (node (lf 548871) (lf 1008893184392396830) (lf 548871) (lf 548871)) (lf 101716168335497) (lf 14564384969) (lf 3219847)) (node (node (lf 9740205143287027277830) (lf 5100797996) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 64325255864341) (lf 15638257863) (lf 95668450983982)) (node (node (lf 10035244958226898321416) (lf 108861046964236) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 109964384813188) (lf 3227907) (lf 783705504295010320)) (node (node (lf 10330573028832560988168) (lf 135255500439656) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16040730823) (lf 3408183) (lf 963853888912883736))) (node (node (node (lf 1409359877) (lf 963857187447767070) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123400) (lf 1827027) (lf 1008895936393117712)) (node (node (lf 7379454317793767399556) (lf 963865983540789294) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 135801968320663) (lf 1908937) (lf 123151745384515)) (node (node (lf 936845489248239752) (lf 130851414065166) (lf 936845489248239752) (lf 936845489248239752)) (lf 57730333745223) (lf 3211535) (lf 900799095412162576)) (node (lf 1279038238836817932) (lf 53331750363153) (lf 3506497) (lf 95668786282524))) (node (node (node (lf 11074183301) (lf 1008901985317683246) (lf 11074183301) (lf 11074183301)) (lf 61026049810447) (lf 14967038111) (lf 10939269148)) (node (node (lf 9664831626) (lf 963870381587300406) (lf 9664831626) (lf 9664831626)) (lf 12416524441) (lf 1908913) (lf 783705503086903312)) (node (node (lf 47832447000599) (lf 135249997512726) (lf 47832447000599) (lf 47832447000599)) (lf 110514274869385) (lf 3490077) (lf 711652307498156056)) (node (lf 303139) (lf 14497235092) (lf 3178833) (lf 95661806960668))) (node (node (node (lf 11208302727) (lf 123156577386572) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 133056343589026) (lf 11275624500)) (node (node (lf 11745222795) (lf 108860241657883) (lf 11745222795) (lf 11745222795)) (lf 1441187619047669808) (lf 1112522164304265398) (lf 8264852992934283558928)) (node (node (lf 7896026205551489900690) (lf 114361557975096) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 128107668906121) (lf 3260711) (lf 963853888912719896)) (node (lf 10847144912192639614982) (lf 135804116164807) (lf 3490145) (lf 109956263641116)))) (node (node (node (node (lf 1204357) (lf 7379481342685233922078) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 119311441666201) (lf 3408255)) (node (node (lf 84122371432581) (lf 1008916274136809516) (lf 84122371432581) (lf 84122371432581)) (lf 1499191) (lf 16040911015) (lf 123156241842228)) (node (node (lf 97316511015053) (lf 130851279847436) (lf 97316511015053) (lf 97316511015053)) (lf 98531217821732469624815622) (lf 3482023) (lf 79169132593168)) (node (node (lf 119307280507017) (lf 16509829238) (lf 119307280507017) (lf 119307280507017)) (lf 13624729743) (lf 3211577) (lf 8265105198911463276568))) (node (node (node (lf 2483134469) (lf 963857187447865374) (lf 2483134469) (lf 2483134469)) (lf 7181017131) (lf 6510321741) (lf 89620398571544)) (node (node (lf 13624270987) (lf 1008901980485681198) (lf 13624270987) (lf 13624270987)) (lf 1107986675685179542) (lf 1957999) (lf 684626311150501904)) (node (node (lf 115458788458643) (lf 792711608333107214) (lf 115458788458643) (lf 115458788458643)) (lf 57729796874309) (lf 3408145) (lf 711652306021744664)) (node (lf 1302559) (lf 14027399313) (lf 3195205) (lf 11274911772))) (node (node (node (lf 1006706695) (lf 123156577386548) (lf 1006706695) (lf 1006706695)) (lf 91277957943850287122169870) (lf 12986944728738600517712) (lf 5100822556)) (node (node (lf 25840603766799) (lf 8265105215404137693238) (lf 25840603766799) (lf 25840603766799)) (lf 1414164371210584090) (lf 16577880275) (lf 900799095143366672)) (node (node (lf 84023517546404981246148614) (lf 11006902308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 128107668906183) (lf 3473695) (lf 8264852997332330070040)) (node (lf 1351843) (lf 65426915254355) (lf 3424599) (lf 100059182432284))) (node (node (node (lf 13355835527) (lf 95661806960684) (lf 13355835527) (lf 13355835527)) (lf 11879702697) (lf 7852564549) (lf 109962437656643)) (node (node (lf 6420178585566483398790) (lf 114358336749576) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 565315) (lf 16510681272) (lf 92368640933904)) (node (node (lf 1253401) (lf 135253084520516) (lf 1253401) (lf 1253401)) (lf 8560262142083443753096) (lf 3391789) (lf 783709902341521432)) (node (lf 127005875364007) (lf 8191327264458147414166) (lf 3211625) (lf 1008923970718318620)))) (node (node (node (node (lf 1204359) (lf 86865713987614) (lf 1204359) (lf 1204359)) (lf 128104447385737) (lf 14564270233) (lf 89619861569552)) (node (node (lf 110511187435657) (lf 95661807009838) (lf 110511187435657) (lf 110511187435657)) (lf 30239992635415) (lf 1908841) (lf 1008906378532118582)) (node (node (lf 114910844559503) (lf 82472901722126) (lf 114910844559503) (lf 114910844559503)) (lf 8486466154191170060422) (lf 3211529) (lf 819734301314039824)) (node (node (lf 828746454143238280) (lf 7305793459875714990136) (lf 828746454143238280) (lf 828746454143238280)) (lf 999913480043151502) (lf 3473723) (lf 86864908501020))) (node (node (node (lf 4630814725) (lf 11274715180) (lf 4630814725) (lf 4630814725)) (lf 26941055082509) (lf 794719) (lf 86865915133980)) (node (node (lf 24740957921293) (lf 117653516058676) (lf 24740957921293) (lf 24740957921293)) (lf 31339772813337) (lf 1958063) (lf 684626312492679184)) (node (node (lf 29139004465157) (lf 9933160468) (lf 29139004465157) (lf 29139004465157)) (lf 57729259970569) (lf 3277079) (lf 83566373601304)) (node (lf 10551960982613777399822) (lf 1761491) (lf 3162439) (lf 100059182366748))) (node (node (node (lf 1543626759) (lf 1008906383364194358) (lf 1543626759) (lf 1543626759)) (lf 96768768655502) (lf 12987084341976316444752) (lf 92369916772382)) (node (node (lf 87420906365067) (lf 123151745384512) (lf 87420906365067) (lf 87420906365067)) (lf 532543) (lf 2023543) (lf 756691608480759824)) (node (node (lf 118208171548823) (lf 135251071254566) (lf 118208171548823) (lf 118208171548823)) (lf 128107132035269) (lf 3195173) (lf 900812294651969560)) (node (lf 10773132750418740527108) (lf 65426915254295) (lf 3359067) (lf 123151745187868))) (node (node (node (lf 1122313) (lf 1008901980485435436) (lf 1122313) (lf 1122313)) (lf 3557187603) (lf 7449944167) (lf 10939269164)) (node (node (lf 44531361898509) (lf 7305739390291907379208) (lf 44531361898509) (lf 44531361898509)) (lf 1614019) (lf 8658018415) (lf 79168327221264)) (node (node (lf 31337759301641) (lf 127557308317776) (lf 31337759301641) (lf 31337759301641)) (lf 51132727140421) (lf 3457327) (lf 83567179104280)) (node (lf 8486322024707295297670) (lf 1777753) (lf 3285391) (lf 92369580556318))))) (node (node (node (node (node (lf 90119) (lf 86865713922078) (lf 90119) (lf 90119)) (lf 101716705222823) (lf 1549287205854838808) (lf 3342711)) (node (node (lf 79791760533807327459983364) (lf 100059853537324) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 64324987412517) (lf 7449927719) (lf 95668450787374)) (node (node (lf 44531361882121) (lf 91268860657676) (lf 44531361882121) (lf 44531361882121)) (lf 97926681079912863791333380) (lf 3187075) (lf 963849490866208784)) (node (node (lf 48932092846089) (lf 130856380121176) (lf 48932092846089) (lf 48932092846089)) (lf 12249052438445024641036) (lf 3391797) (lf 8264961083723387158552))) (node (node (node (lf 1597587) (lf 8264961087021922041886) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 761931) (lf 89619861864464)) (node (node (lf 7379454313395251101828) (lf 8264961095818015064110) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 93696104730989123407855638) (lf 197919140266056) (lf 123151745310784)) (node (node (lf 7674638247921714299016) (lf 108861181181966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 40136939708425) (lf 3195149) (lf 79169937997840)) (node (lf 972878684850651272) (lf 53331750395977) (lf 3408193) (lf 963857187447488540))) (node (node (node (lf 10000375941) (lf 123156577386540) (lf 10000375941) (lf 10000375941)) (lf 26941189316623) (lf 1843423) (lf 95662008287260)) (node (node (lf 81000834017446539126980612) (lf 123151745384500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 101717107875993) (lf 16040927441) (lf 711647907975233552)) (node (node (lf 1237015) (lf 118757322850326) (lf 1237015) (lf 1237015)) (lf 114912455614661) (lf 3391773) (lf 1008889885857382424)) (node (lf 14899470486) (lf 14161584277) (lf 3375437) (lf 123151745122332))) (node (node (node (lf 4765048839) (lf 109962437689416) (lf 4765048839) (lf 4765048839)) (lf 35737416622125) (lf 942181) (lf 1008893184392585246)) (node (node (lf 11745239183) (lf 10066550806) (lf 11745239183) (lf 11745239183)) (lf 516143) (lf 16577781975) (lf 711647910256951312)) (node (node (lf 118209782210711) (lf 135251742343216) (lf 118209782210711) (lf 118209782210711)) (lf 128107668971721) (lf 3162407) (lf 819738698689380376)) (node (lf 1368103) (lf 122610110881991) (lf 3375457) (lf 5100797980)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783713200071098398) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 128105521160359) (lf 1777879) (lf 3416479)) (node (node (lf 9740205143287027277828) (lf 117653516058668) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 64324987297813) (lf 15638257831) (lf 1008901984982138926)) (node (node (lf 10035389073414974177288) (lf 114358605185036) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1630279) (lf 3260675) (lf 783705505100316688)) (node (node (lf 10330573028832560971784) (lf 15570305128) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 14027382927) (lf 3424567) (lf 1008889885857677336))) (node (node (node (lf 2483101701) (lf 1008893184392560670) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 1827019) (lf 1008885487811190800)) (node (node (lf 1138699) (lf 1008901980485582894) (lf 1138699) (lf 1138699)) (lf 101167352037526) (lf 1908905) (lf 1008923970718318659)) (node (node (lf 1543675923) (lf 135249460641806) (lf 1543675923) (lf 1543675923)) (lf 48933166964745) (lf 3244303) (lf 963849490866470928)) (node (lf 1279072873654468628) (lf 1513254010118275088) (lf 3522881) (lf 11274715164))) (node (node (node (lf 13221666949) (lf 11274813492) (lf 13221666949) (lf 13221666949)) (lf 61026049777679) (lf 1826975) (lf 4496818204)) (node (node (lf 9463480452) (lf 1008906378532094006) (lf 9463480452) (lf 9463480452)) (lf 101717040758936) (lf 1712305) (lf 79168327090192)) (node (node (lf 30238650327059) (lf 101166076067876) (lf 30238650327059) (lf 30238650327059)) (lf 119311039013063) (lf 3359007) (lf 6715326495137909162008)) (node (lf 319523) (lf 14094467220) (lf 3211601) (lf 900815587817930780))) (node (node (node (lf 13355786375) (lf 1008923975550238806) (lf 13355786375) (lf 13355786375)) (lf 1369121227842879504) (lf 7852597349) (lf 100066833752118)) (node (node (lf 10671480967) (lf 114357799878683) (lf 10671480967) (lf 10671480967)) (lf 11806492703664705568816) (lf 16577798361) (lf 92368640770064)) (node (node (lf 7896026202252887867526) (lf 127555697705016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7969930299079227113608) (lf 3309863) (lf 1008889885857513496)) (node (lf 100617059377319) (lf 135804653068487) (lf 3514795) (lf 1008916274136809500)))) (node (node (node (node (lf 1335429) (lf 783713201681711134) (lf 1335429) (lf 1335429)) (lf 128104984289445) (lf 14564384921) (lf 3441023)) (node (node (lf 92919001325701) (lf 117653516156972) (lf 92919001325701) (lf 92919001325701)) (lf 31339772796967) (lf 16577781959) (lf 123151745310772)) (node (node (lf 114908697059469) (lf 9396191244) (lf 114908697059469) (lf 114908697059469)) (lf 14430052551) (lf 3514795) (lf 79169937899536)) (node (node (lf 101715094446217) (lf 90168544362532) (lf 101715094446217) (lf 101715094446217)) (lf 14966907023) (lf 3277113) (lf 92369580179484))) (node (node (node (lf 4630618117) (lf 1008893184392658974) (lf 4630618117) (lf 4630618117)) (lf 26941055131685) (lf 6510321693) (lf 89620398735384)) (node (node (lf 111060205011083) (lf 8265105211006091182126) (lf 111060205011083) (lf 111060205011083)) (lf 135252212498582) (lf 1648378493627318318) (lf 6420151563962208682000)) (node (node (lf 1220629) (lf 90169885884436) (lf 1220629) (lf 1220629)) (lf 44535120437257) (lf 3457297) (lf 92369177509912)) (node (lf 10551816850382935736334) (lf 1843409) (lf 3260741) (lf 123156577386524))) (node (node (node (lf 1543577607) (lf 100066832941110) (lf 1543577607) (lf 1543577607)) (lf 97318524477583) (lf 12987084341976450695256) (lf 117653516083228)) (node (node (lf 25840603750411) (lf 109956263641152) (lf 25840603750411) (lf 25840603750411)) (lf 4362592311) (lf 16510771410) (lf 79169937702928)) (node (node (lf 100615582834835) (lf 101166210285606) (lf 100615582834835) (lf 100615582834835)) (lf 119310502125705) (lf 3490079) (lf 92369177640984)) (node (lf 1368227) (lf 48934106587159) (lf 3490135) (lf 4295393308))) (node (node (node (lf 11208417415) (lf 900815587817930796) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 7852564517) (lf 123156577935456)) (node (node (lf 1187857) (lf 135249057988616) (lf 1187857) (lf 1187857)) (lf 581699) (lf 16510550200) (lf 900812294115098640)) (node (node (lf 13745439023113) (lf 13154385988) (lf 13745439023113) (lf 13745439023113)) (lf 1663051) (lf 3457325) (lf 783709903146827800)) (node (lf 6715398561535624495238) (lf 9076798002144061571222) (lf 3228009) (lf 92369580294174)))) (node (node (node (node (lf 1335431) (lf 86866519293982) (lf 1335431) (lf 1335431)) (lf 101716705222793) (lf 1777817) (lf 79169333723152)) (node (node (lf 110512261177481) (lf 95662612316206) (lf 110512261177481) (lf 110512261177481)) (lf 65424633258007) (lf 1621353597059760200) (lf 10939367488)) (node (node (lf 97316510998665) (lf 90169483231246) (lf 97316510998665) (lf 97316510998665)) (lf 1646665) (lf 3227913) (lf 819734302119346192)) (node (node (lf 972861642219094152) (lf 8560172056890246201400) (lf 972861642219094152) (lf 972861642219094152)) (lf 1071971074081079438) (lf 3506491) (lf 819741997224149020))) (node (node (node (lf 9463472261) (lf 11274813484) (lf 9463472261) (lf 9463472261)) (lf 11068262641749675245580) (lf 6510338079) (lf 11275624476)) (node (node (lf 42333143965709) (lf 123151745286196) (lf 42333143965709) (lf 42333143965709)) (lf 35737953558553) (lf 16040911023) (lf 7379382255796850196496)) (node (node (lf 10182836929063844724740) (lf 96767089967126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 57730333810761) (lf 3326231) (lf 819738698689249304)) (node (lf 86441664369572064459407374) (lf 1990867) (lf 3211591) (lf 4295327772))) (node (node (node (lf 2617368583) (lf 109962437656640) (lf 2617368583) (lf 2617368583)) (lf 130853696299174) (lf 15101313240) (lf 89620801224734)) (node (node (lf 96216999387275) (lf 1008923970718318656) (lf 96216999387275) (lf 96216999387275)) (lf 4228309039) (lf 7986667575) (lf 711647908914774032)) (node (node (lf 118207768879239) (lf 11141120038) (lf 118207768879239) (lf 118207768879239)) (lf 114912455598217) (lf 3227941) (lf 92369177903128)) (node (lf 10773348923200854310916) (lf 103367511432038939215151174) (lf 3391835) (lf 100059853537308))) (node (node (node (lf 13745036271623) (lf 4295393324) (lf 13745036271623) (lf 13745036271623)) (lf 7717953587) (lf 7047274567) (lf 4496818220)) (node (node (lf 26939175854089) (lf 8560117987306438590472) (lf 26939175854089) (lf 26939175854089)) (lf 1630403) (lf 1720445434319323198) (lf 819734300642869264)) (node (node (lf 48929945346057) (lf 130855843250256) (lf 48929945346057) (lf 48929945346057)) (lf 44535388872717) (lf 3506479) (lf 83567984410648)) (node (lf 97318121824421) (lf 53332287348809) (lf 3342703) (lf 1008898686111711262))))))
set_option maxRecDepth 524288 in
private def p17938 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298e10f811901450c2619c830893d300ec18445bd828a0084064456788fe159c4f489f88a9b153416a85ef0b3d15c62d185708acf073c17b85670b7a07b418a829507a605ba4bfc1cf049225fa29fc04506c62822270c03b01a2271418441fb89c207ec29f4a6192fa1292155c1d705550c2617a84710611297e103844694bb01642528a4b14a5296e4e182ec94a30bdc5284a5985ea0c2252bc1cf03d927be23f89ee94ab11fc189444783ae111a529c02d0306022a528c3db0629284e0e78a12888f0aa42234a4f89022872526c47108fa128a155c499055527ce29289f30945292e4f98524949304bc0bd8154948b065c52243ef93ae02121f6c3ef07d9280e03c8a02872f0e5c219492585fe01e41f8831c8adb018c2b643a3887a24921cfc39f085e0e8a305c045083e02a2295c60b0a5516060e78580948f0664522c0410151290e05780da9483039c05545998c26166416a4a1d839e287251fca3b010d285e1ed8a16947b11941894a3b8a4a168c2e2831185ee0c4250bc2f70912285c51cc299143d28de0cc8041014928d60eb84469467105c0d04a31832202a250bca17062928be18985c181b614bc2e04a2d886210bc1f9458183d609c42c08566945700ec097830902aa16cc29dc60b0a7528a617e804b0619286e50d808a944f04bc0aa4a03891a0bfc1aa8a0293db095c4f64a17942e170a1f6c3ed0865181e242831283f7168c303408f83ae07ea046c08d0002023a155c2ab03f5289617a80310611288e24489789303151c2a845b5930216d2510c03107f5287e0e7848903d90ab624782ac93b7073c0be829913b6023250ec24703d5286e29285a30b8a27aa2fec19b043e02aa2fdc5fb0ae1033614c828d019a17f250cc9cf0b7d285e2f2856e942b25842f94a13849207aa1fdc2f508ea0c221fcc3f9085a0fea508c411141f0ef41fb42a1854217f22fdc5a30bf61282506c9f900b617e4505c08b0a4717942914a09832a01ac0544a07892e01bc18e4a05807e044c30d4593839a164a2fec1cf0bf915ae2b5852f8c0a14ba501c3eb0639280600a801102d117f6240806303d915b60e7812f02f20a640f681550ada14f62fe853c93ff08941b680aa939b06ac21e82e909fe26bc0dd446188960c5c1f9444780f627321dbc3b7088e11820b8c03f0146006c065416d82e200740b649fd85b610fc1c449fb826205122bbc6010aed27e623f84a4878f0f1c21949f781d600a24fac13102d527ce2d185fa8a0f129428385f28c3702cc06545a18c360b542d885a093e30a9c30b858f8c12163a26bc3bf09ad180e2fa860d0c0525e602d897893df146c283c5070b7a0c4a4f5c48906270bdc18949e785ee019c18a49e583ae125423649db83da275e4dd851a93ab02242aec55d1303183428e45858c0a16124bfc4a303d625f64dd85f28b03182c2c0497985ee0c4c4b6c08912c716f4305851a89ab11b426a843285df0b64177430785ea0c1a4b0c60b0b79077e0e681de92b301ac052495185ea11c419a83068a5314a42af4593851211cc01c81e081a311c419c84a4819b0b0c2b3860b0b25004e066801301a125161d5811087130e2422b450b83560b840a481ba884f11641c4c2f3070717b42f785ac815b0e0c2138388815702b400880aa8a13003c2858508924b116448ec50109f318442f342ad83ae0aa410781fa8017016c0838105001625e42678960810311cc0ef400b820e015c02a800b128a0e3c48e400b820e016c02a800b010224a44eb897e8103002c02a838f071a24b2005c105020e020402c805500a6002c00082ad12c624a44ac825703ae126c4f689d103f225f415481ff08fa25b44a88473094a17d4285855d03c20a2c4c042ad80fe020402c805500a6275415689e509f227b41c7892a89f3075c24d825712560d4410589db13d50ab6040805900aa279c4f2849d05fe014c24d89d105520ab41c78925063a0fac27c49e793aa020402c805513ca014c0eb849b13ce081c15481fa93cf095c24d849d05fe014c492831d07d60fc427c49db93ce07ea492c34713b624924f6c1d7091e082c0fc49eb85fe0d44246831c8b2b15942ca49e98c1617ca4f3c1610eb9165e2fe859693cb0e3c49049d5820a041c02d805513a9278e25289e18aca17d24efc05106191596306855c8a2314442b249db801a0004238847d094a271418445db8bfa176a28cc55908b214642f8454f93b6153a0fec1d703f92776098816893b7184c2f349d98282050c01449d787220e644bc49d592c6248c1c7896093a7113c07981c893a3075c24d81fc8a531814294445d8846117229cc5fd0a71273e30685b4939b126c0fd45d78a8e17a22bac60f0ae917562f785d68a27144c2ea45b98b7217942b149cb89660dd22ecc5b50c1a17624e4c5890c1215224e3c4a5138b16d430685f493830b5c4e045158a2a14dc08849c38b4e151e30785468b0f183c2c349c184f60a9a4dfc15b038d26f62ad89bb8c16159a4dcc61b05de16be28c85ae8afb18042be457b8c2615ea4dbc131005126d61de83cc936716944d8c6130a9d26be30c85578bde155a308c6130c2126b630886130b4926ae16c81a904ce0bcc05e85ad0362145e28b854c935306a405e81b1134f04442a3860f0a6926960d48437035d268e0d5843f05b606ea22ec0a1034d116e22e842508b5) (ReplayFast.packedGroup 6 0x2125a8c05702ee02122c1c5650b052d3e21f8b2c944f0f4c14a805702ee289a5a6c24b01f609ba5a5c48f03f10fa61f482b296930b6c17844a18aca17d42504b47818606c25a2c1ef058e08b25a1c099012e1bda5a0c44d09d6059c1fb45a98b1e16a259fc437160d2cf621e81a9086e167259dc44d02ce071a59cc15b03850716226815d03892cde226815d038d2cd621b8b2a966710dc59585d708ad2cc621b8b2b165f175c22c442f886210bc1fb4b2d837a27362a78456881b0ef42258317081a11841fa84dd028e2732595c0bd03612c6e04d827916352c9e1338b269653039c25e827704c12c9e1188242856b07bc15a4b2583de097a1e1c61709fd04d61e18134964728d41cf4b2185d22c7e2228500816f0de405b4b1d846e0a4258dc2cd095e08ba58cc2dd09fd2c5e1bb85dc962b13740a382b49627163c2a94b11897a097a1e0c3c102692c3e1de83f4961b0c6c2364afd84322bf22d0c4df04f61682585c2e909fe2c264d781bc960f04ec0d7459f8b3e18622d0c5a10a052c1626f84fe95ff09ec2cc438195fe0e02581c41908bd2c06071826095ff17242a54afd808602a257dc5d50c312be626e84fe95ef151c2a04af5879a0f2c027830c95e7051c26e82b295e307bc12e49458182035413481bd128a2bbe29b855492c7016419784890116258c18a4aed88f22aba575ca7106b205840544a7186b229c2574c85105160b0a573c05501fe0212572c181155a157404649b780e226da4eac48903d5166e557810513a915f6291808c84ab11cc017851d0a3615944dd808103c2299c11882548017022c005808c84ab120402c8a6714ae09ec16f82550afa166a571c481151d0c260168a530b6a0c22570c0f712f1096e039825a95bf12042524add890203420e7c5990ae6090a0a9c02d0676296206bc51b0a7626ec28e81cf15520a64097846b03d2035c0a94adb8512077256cc477051e021456bc55d03c1086e026821a95ab11e454642c585d60b12569c05103c5174e2e983de95a303fc4bc4acf805a06043054acd88e62aba53cc52314f12b2e018808a959311cc23e89e3155d111e1008446958f0fac1a4860e958b00ac23e8107086727cc04443e787ce0f94219413f827e0782561c1870119141e23e850695830d745144abf80a22af610281e2872f0e541cb4a13890e284a10dc21b03c52146145885094db11e4183485188ee07822cac28910a114e623c8a6c85871654161413f8a7204fa55dc48703d52ae653f851a90b30ad414c8858956f0d2c1864ab5893607e2559c06d01512ac619484a292b306544ac49c7938e0c1a553c05f154d2abe01a823d03bd2ab601d8aab85120782554c0630532295a553c0b101f615aa2b0c5610be92a96035819301512a8e10e8a96954300f423c8a5905122a7e2dd851103c12a7653f855a95370ce423c81df0b72296254cc06b0326028a54bc04303c52a562408a938b2611cc4f145618aca078229cc5390ac12a460228365014d2a3e23984a4951b00f452c497d890225f2545c2a913a22a2c51a49f580b2294a2b8c48900ce09242b8461380760c1206ec13101ba27d212dc25b0c252a2e0f780f302d9054e097817902a529460328a508b9b00dc1bf85cc951315dc2cd4a3d88ae16742f445cd875e173c2e689cf12c228f2543c42d08620e82542c961150717cc24f497d92fa293a540c5f314ff25844f54a7d863e129a53dc47f062625842f98a6293f327ac23889610be627e253cc5f9094d29de23784a492a300dc4a8450d8a1a036a53ac5fb03d515ae123856a8a1b14bc28644a9841201b44bf44a7895211942534a73808a0c32538c06f0c1929be22781c494db0dfc1834a3d947a0c1a4bec97d14c529ae5318471007629a62fa89cf14b1293e02f8a4e94cf12040f54a6388e2128a51cc23914570a0c287495186fe25424e0c061138115c62b889ea942f04c40b54a0d885a10c41ce49e986fe00dc23889c712a115ae06d856b03d527064f58489048e15c62e2857103d525fe12c8613892a07e20b5c16b089e0722307c49b06391836246831c81af035c284417b82f628aa305c33114191826240897e8c0b1204253460186c2182a2f7c067142d17b60348a628bcb016450e45e3822a186a2f0c067147102060e68080835f06a40d741b7835606da0dec1ab037907760e681dc83c307340f041b1835206c20d9c1a9036506b60d481ac860b0bd418245df857627020dfc1ab037d06ee0d581ba837306ac0dc41e9839e07a218ac2f7062907ae0e781ea8b630ce44f445598b6215622cfc5ef0b3d172e2f785ec8b4717bc2e545438bde150a298c5a30a6114962d185248b8717942e145c98c02172229bc6010a6d162630485888b3b183c2ce450f8c1e143a2eec6130bb9162e309858a8ba318142e845278c1a149a215c5e3085517762ee842a8b3f1784215459d8bbe10aa16ac59f05a9166e2ce82d48a1f166c16a400f8a1e003a286c50d001d181e030860693ff066c4ff4a1f80ce287a503c2ff140d27ae03389ea83f3075c0fc41e583aa07920fbc1d703ed0c7617f831c83c707540f1430d85fa0c32492c49712490ab603b82ac93db01cc4f649d180f627424efc2fd13bd037606e802889c30ce42704a65841a111a0f6c481039e29840f645d980da075c104825703f1102e1fd85d90815)) (q (ReplayFast.packedGroup 6 0x7d60fa84bf04c516a613d8c24829305245e241698062282a00ec01d02d105260a48bc681eb217442a82bb10c9008616b85a8803b008400e80f4974f09ec26dc2e109b526e60d481ab0f51055e0ab8ba685a726e458241c7889e071a11fc1a905a608fc0d94999896a0596171816489ab093c4cc4497892e1352612c2310a1d308e1648ba697bb07bc1748445174e2f7415842878aea143c1438240848709ec1214c2185920ac22d4c2bb0b51307e16684af0459307609d814512712bfe011801f01e90a9e15e82a685bf0b7c57f4c1b85c6059426f814d13e1306615e829082cb11040b24c1785822bdc5834c1583aa075c1134c11829a3042544c5510a8e06b20d0c41f034127264e481ac847f0a241418a89047d153613d854d168d0a16142823e8b7b011c2de4c13883e13ea2bbc2d717490b4e2a2854b0b3215dc140c2d3050208fa608c2e309be27c45824c0f846e0b52606c98116c5302e0b08a11889628422d4c5df0b520bb2604c2d705e113a617084e89627107c27b44db82a2110c1538b130375136618082fd0795119e26d846709b1301e00d801101952e8e1718ba30a89301622282e90375300e1748ba2980300fc5c94b6385d22d8a5fdc42306e92fe64d98be6941b112c50640f381e62fe20a4c14d029220e25dcc4b501a6098a591cb2304c52c360eb825e96132c84174844516112bee0f9826282cb137c281416382ca058c0144af395e601dc12e429f85c611145d4829f03752bce5fd826095df12c45dc425195f60f7a0dbc9b10af606dc128814703ce0aba43ecb0d073d168e22282e913621844579457990fa3004457442995de0432121c243039e15e421485a307093006135826911212f465e8824282d301c40b449b5881e26d25ffc423095a13ea5fecbd1047d0dce1d98372977b0b9c4d88bbc95ef270c178418f95ee063a5fdc4bf011e09725eec4dd028e2f725fcc4bd04c526be1748445135e2c825fbc41707f12fd64fb81c297e70c5c225839a97e300fc0524bef88860ba45828151135d2fb62c5854497d713742814be980da023a129c57b0b16094c27e82a4838f051c0e34be7888a142a506ca0d07e92f9652d81ac97c7112c3074491892213b2259c42309650dce256837297c32f345ca4bbf977e126412f4bdf81a60942259c4b309f52f765d489af935e06ea579cba915e606ea5edc54704da2f662d382f297af05740e54bbd888a2ef22aac069014d145628a855493ef03bc4fb4bd585ca06f25e9cb2717a315dc2a54bcf80ee07e25e6c9c305e52f2e0ad81ca977712c413a8bba979326cc0de4bc78f2a05443aa4bc58f0e23540a58826978709b44234bbf84be2efc1304bc185b60b5c413487d84d609b443e4bbf80e6023a5dec0d503792eee0f780a1045913a60a884430375139627284e908d912e625c846c97730ecc2694bb788960e8206bc06301ad2516172894495b300e456c4b878402078a5b5c329170d2da602c8b6a96ab01645aa4b57865e2d5a184c33906112a6e01e8a9a8a0f0ca42834ab188fe2ac24bec33512f929ee1928a7a93b701644ed41e188ee07825aec02f16b92d0e02d8b68812b02545a14b51805a2d42585c4451615002e015800a93eb0d144fa4adb80722b6a29cc0350a71296601d8a58976b012c0654a1d80be2872066c17901992ea62228ba8960b0b8c5824b8d80de2e32536c03d14d9275603389d494430cec5104bb380760fea109c21303c52b1e03c8ac69763011c2f141cb889e072a539c36514e5183e03d860e83cb01440f24baf85d226c43088445175206ec26e814707ed2d1e21c8b46975b10e452d8b46975710e417889c3168d2ea617484fe974f07bc1574b0588822c125d2c26d05d92e8e22289b10c2206ec14d84fe972b10e45ca41cb81e6072a5d0c505087a115a5cfc43b086e115a0b3c16703852e76221814b03752e6e200845a8393113c07281c89733115c27cc4f909fd2e5e0ad82ae972b02fc0d8429785ae099c11882ed05aa0a5c1284b9380da08240534b91808608540f14b8f80920792533c05914cd2e361a98b669717273c56a460180da08443004b8986b229ca147c06b026206440b741e1851e07825c3c0670a0d2e1653081ea970711c419c8608953f11e401e8a9e97030294053819b044d2a7e1fd828f153d2dfe01e847903bd2b462428ad094172ab40c08a0b0ac52b9623c8ae4955b11e45564b7d8ab614ec0aa4b7b81fe02222f2c4890bc92de61a389de96ef01240f14b75809a078a092c04702492dce0b081a096e306440514b6f8b6a294a5b6c1830c1504fe23b828f027d2dae123817d05322b9c4eb81e896d30c9c1894b67824200fc0534b65890e27a619a89e896c711140de4b6193660bc255ac07b15692b162d382ec8b570d0c2398ac48b0715dc2d5426f959a160c1374b53865e17ba2e7c17f07b6258a183c03d08f20c1c576456b80be15aa2e6c04506be0c322dcc32508fe298a183c5b9060d001e1bf8006875f2a0457140c796a62b6a003c321006e0ebc2e685cf000e149c0634305939e0c125aec33716ba2bb25afc0e70ded0fbe02c83ef14252d762dc853892db12144bc45298a52031a18ac96d06292d6e0338608945f018451749fb809e27ea18ac05b06292d662fa84a685570b34155435b86b60c325abc05b16ab061c0454b538aba) (ReplayFast.packedGroup 6 0xb2c051863311e2020c03f867303da12b448948f381ee197e00b8023019112c665586690592075c32f895703aa253c334829505620abc479855b0aca26ec2fa8a1f12d6249418f84b115c625ba479c03503be11dc4b8465f857232ac334865f03ae09d460a84c104bd197e65582b903ae23cc32f8b97123d23ce65588f3123f18d433e82c10cf523ce655867901aa03dc0da8aff0cd20ae405c8cad09d619f40ea891f03ae248407b8c3b1246133c26284cd125223cc496892b0142281c2398b6b124d32b60eb82b0995702f4654c0c10ca50a9e13d82a6994f0aec5d349e584c2279412e4b6196c206ea652c2d904ce12fa537c4350756318a4e6c14b08022732506c0e514dd070e07181c2935f28341cf8147096a26ba177c26705dd31f62008456989b10045cf4bd1817a2f4459a4bdb817a2f6c0d84b9985ba0bca4fdc5051335270e2828b988a630c5c62644b78a6212da1e6c9c318f90f2e1e689fb07952e6616e8b9899470cdc64a4315805e042c195831481270264049802897ef13ac0b08bf6994302cc023801895870cec5614b7b80be284a546c05516f516d623c8c990b6a2a3207cc055005603e25fac983125e040447b49b7895e134a2a7c43f0a9e115200cc019136d058e00c816290fb006443e44b9803212e24fbc01917e927ce00c89f693cb00644f244e5803213924ecc01913b1037600c80dc88db00642364029803200a22b0c48100b211cc0178ca114ae27cc04582bd0ac22b7a4f9c47313e532862408a6188e6298212ac05904aa31722aac11b0aa9327e022834d061925e60808978993b013455e4c7583fe2b4a55cc10b15712dbe10a8c7482a72dbc0a94c9b80da08245234c99805e015c04549e193c2164a30dc0470c35302615d8c08992f01b41088a46992b14e42da8c66956708245594c5d80b231725c2c24f00be2e125b8c20d16e1324e23f8a8e9923087c6364bf182422fc2517c0fb04dd268616d84370362151c4d08bd893670b044d9426f847a09ba092c1250289000e517800312f1323e13682f2991b12bc27a4c8b886e0e0e5d0838318f9266e16082f0926b2cb44fe824b1239135649a84d5133532264ae8991049e24ba640c3bb1901321e21e8c64990b151c2f48c2c973b0ba45ce4c8381ce098a640c4ad09a50e8e28283a29613034c5844c5185b20bca013c437004d26ce62889b31691267e16482b4933b10dc63148ff817e244226cc38305e10f3e061891a8603030448d42fd886e26a2013c4550bae2cfa00cc019004e136417e8301028a0f3a47dc8fb133e23fa47dc8fb06620cf44ce44d9883e13624e1c9c3035d31961d584588bff10f463245318bfe14c406d4c7f83a2074c2874381817e0e0263ec2dd05e131ee0368a4481f303e40424c7980aa04041a180889287015c017817d01150f6e224845e860f0dfc18343d987b2250c1ee897a87b30f6c1ec894c93b7126c1cf460389120cac08589da88cf180c2334a4b8902042c5254b71833602a2035c06b16e131de02c8b84938b092453340d187f627140684c7586a6048c6174c7380c22952147c29507a60a3a638c47f168531be02d802d0302022a636c123015531ae2fd8a4e87d328d41f4860e98d3015c0be8aca957329e40464a2588e20cf45124a4b8946292c61544979572294a17fc2ff092d319e015810701112b2e19e8aca96ff139c1f949bd891228744de8b7e98cb141458c448b891612541144b8589022e12092c0410249310604d8c4098c70b6c21f8426946301ac0208a3098c319bc33882bb0cd9317e10b8b7698bb00bc0444c2b80b202224f3c48913cd2f365e689a4982330ac58c44f985c610f427c4981960e26045ce4c0184f630425ddc073169523f647e839e89670b3425942c7858e2eea5abc02f16ad06fe17081be82af0b1c0ab457f823e30020f0c03903c102de07680b6852f15fc14b456780ce159a2d0c2e30b41037603880dc82f70bd40bd4c5b85c6228a48ec43d123a115a62cc3eb00f1315e42f83ff10c50c7621184170639315600d8011019d314e5a3888695ef2bdc0d84c5185b62e72627c60f073d2f5606a8bd4989b112c1fa407980f20c72625c88717de223a4d0c43f0a8a151c4d885e9037a040c22c48fd976e0c7247dc8fb064a23f24cfc99f064e2682624c43d084d30ae615861889f313e422c43a385ba0e8a3f6c3ab075a1fb2623c437086a1b5a616c43d08b11fee3fd8c2d0db929ee02d8a7a988b31143df826b0f71311613682690f99310e334826d0ce12e6621e8b98988309e40954c3f8dbe1b1c5a386e8987b02fc3cc4c3b987218941338622987309b41358678986f20ac61ac807168e1e8246bc3ab11ad30ce5e287fa91eb03fc07d88f091e723cc618890f01f223d2618c0fd020223c2617c06f0086029a2a7c54f037523ce4948901020e23ca4e6c43f139a06ea5e3c0c1017a1e92370c6e1178d30b613687f68e1f1c3c13387048deb09a445646f18de21bd2615c5cb08b12f1e403881304d21b9a37ac84b0dea20fa378cbc70de11b86370880104d61b7a370c26704da1b82614c43f05b6309e22c854f03790a9616b82a48adb121c2b646f584d21bd25e2c7f904ce1fda596c43f05b62cb2378cbc50de12f1e136826b10750f7e21d83de978b099c3774a0b81ca07120dfc44302a206fa25fcbcd168d))) (q (q (ReplayFast.packedGroup 6 0x25d42b4833713060e3c33d892e8ad315a44c6806712ea00d44bd867b125e0e3c4c18681010119ee07f867a8ad3019c4ba8479005e016401a897b067a182452583ef87de2642033c059006a25ec033898d090215a45098a4f13221a661cc892e8ad315a44dd85650d322b3418f848d94522462033c02f00b200d44bd834b00ce12344978247151a147428d8565137607ac2328a29155e2462246c03512f60e3c1cc89830d022642033c03512f60d2c246805900ce24bc1c78399130626440858341142626242b783c918b2148c49d8b511299019e35289890682019c4c146a5806a25ec1a5848d005e31644a68b690d3f13c44b9467b848e1a7c4c684c1099626444c183370cf51a7e240833d14c2299a2b8c33b098f13c44c443ef871a260a033c03512f60e3c4978ac11232019c1d7c38d1321019e2438aa6806b0ebc2b8803511ee00bc1958327065e260c4ba898915820f2448c893b020a13c447b89730302131c1f78990806b15c41d7848900ce1a7c4ba803d06420c8c4c18989006a27fc4b986a50ad21ed62b286ab90a2264a352ca13143a26441c8892e82f304bc0bc813e8d3f29cc1d7469b8216288a1d7c98d075e2634244826503b2079c18f833106520c9419688f7130625d44c480350d3601145c08acd00d2156c49789bb14391a6e4c6826503b2079c48c83af063e0cc419688f7131200d401f8c0717011a662398a828d1f293c49745718ae20ebc4c6468d95022ac2345ca05123115c62b880818982264201ac4890242046c48c892f047a00d450e89bd0ad225d42b28a7301022632147c48900ce2e2c2b485bf14ae0a3c4f3468987f20f64434468780de09940ec81e717120d344c680a7014a11cc30482270326018c4a64681821619ee62e89d70c7d19be08b80128cdb11f40eb810b068625b421984a312f6015c2fc894d0a463284046893b02ea060c54583eb131105be10a820312ce25745028b7b125d000623e833514c617d44e7847102de29b4000803112a623dc10a820312ce18244ae466380862e1a330c1190cc211fc2dc84e10be624ec4b0806b14a22532330c2150412254c4ae8add0ca72e2c2fa4169992a05a448c84c3994224ea255c4f30956135c2364009806200245c5851d01150f4628286530ebe130c42d82cb07a218442ff84dd16250f4628286530ebe214c3da841f0a8a16945a489a5026e0a2414683d115a6265a32fc4eb1815130e28284c317de21ac3da89b5026e214c15d83cc8ca7130c16d843f0ca6115c2f885af1336214a329c40510ce0b6c26189cd081a21aa322c2bd1801190e21f89448c7f0164509406b808201aa31ac36d192d16861068c7a8b370ca4639425385c6094a182c03b060914a622085a089b300d42cd44c3886a10dc3da42a185b6323a14ec4d908ad093e1278668852f075c12f825d096a2c22127c265014508de5b1824b164104760eb895f03aa2554124824f12d224c408c8115023a23e448d898500b216ac266898e83bf00d429481de83db19343498017004a307431b41db80c6284c4c882a1131506e621c8af681930b6c21f899d05e603f45e4407f876e03dc00b802303b6032414b81ed00fe242413a863480ff075407b8017004603240f6890511ca075c483807f0c7e09b411b869f0d3219345ca83ab087a0b8c2a2890f1362166426189d3053a034c0dc86628c7f190c340867d08720eac5ca8505190918d60ea80f7002e008c064890500fe19c431f86690cde19b4630843705ae09ec31a8576852f03dc00b802301921a9432c868304da02f448482750ced076e07b865f076e0a5c03f80f703ae07b4329890703b6191435286590d061a6c16e869505762eb2322c0f703ae241c0ed89090756133c487429780fe0edc0f686610ca60a5c347868b0c8a1a2461c82d70cf3141425f46538ca61aaa14bc26911ca0a5c32c864d075610d428a429784d210e45a389a90a8e145c1d585a70d4a0a5c34d466183da1a0c33c86430d0219f41d5826b134e2e5206ac0bf01a9145616e85148ca71a0434f86530d1a141421b89aa8a2b141462441ed8cc207b2261c4c3099e098a06ac4d501aa1452339c3ff173d198605e80bf0d0118d60d485a50b4e16642a3823b0361028e05181b7859a06da051c017004a0754011814512aa25a449e80a3047a033c48d4633847a2a6a285c43f0a1515365b18bb916410ac60eb82b08a6b10f428045338a2e303a26ac43f17a912c625a84d504960924499442984621532161c4570bae06c2158c0e304b905be19a89c6803f075c00f8025056205ba157c4df09b508ae26f82a683db32a432141b7895e3052086c50f158901fe0eb81ed055e0b0c115807d00fe12c433d81b716762e5c21485330d0e09a408685350aea2c9c349453380fe07b416184b1045601f433d89d3036d10a600f802501a605aa0dbc1d70cc206dc299842901a609d412e442988522d8a299c1d704ca2c420dbc6610d0e18cc11882e504d204340db8532858703dc0ea84b103da18d432f89050516242a115c1ed00fe07540eb84af045506161448593030a0b0a31ac0f7002e008c25880c9122d18ce33080d50d0d07b6164807e83b730ec123868a814719ec31a813b0c8501fe33484b100fe23cc48581d5120a19b4145891680ff075c25888f3120e075448280f7002e007c14a866d03b6) (ReplayFast.packedGroup 6 0x29f44ef408f80962634008895300a224ec047898316f2277c1ad897b063e262402d8a52811f00b41a1810b12da2d44046897b129a060422389728023000c497804b1276004404780c70be9023e47b898d011e036c4bd408f91ee263407c8399011d03e61a1838f1305036e1988c928023263400885650bea11cc2e689831562327c4bd4011959a1a2a001c04b131a000c4a984730022036c47b834d06be25ec4c1859b142a2ac206dc011063e000c4a9893b00722a3428e80c78aca03160f08992811f264423e8a8e8023000c4a9803512ba012c4c6893b07ca092c4c88495048a0994514891901f62b342b18523061a004402281f903fa23dc1178b5105522532042c38d12f5000e025898d1276000c019802d123223dc039895d149e15bc2e18c9f12f6166c4c1835f145101ce1018b768007014400188f700e6080c0f14073800623dc025898d12ba293c2b785c3193e25ec2cd80538b9a260a001c0510096263449d80ff00a606040bb8973129a000c4ae8a4f0ade148c615831f0619000e1548201088e01dc0fb808f12f6091423d83310005014e4ef831f00a625ec1a38ab91305014e4ef831f15ce146c4b0805514a9012e49d8053125e13344b3807312f6012c4ae803500eb0d2c4a9404b971223dc07f802d00aa2adc1a5804b12a6246411e80b100ea036c1228ab5041e25cc0c98adb0aba2b9a03ac0b1005a14b429785270aca147c06281dd027603e2039c4cd12ce24ec039898315820d7448c807512ba29cc18689df11ee00444a980c704de262203ac35d006a277c4a9407394e624ec266896700a624bc030810300ea0e9447b812b005a0cac511895d010a13c44b9819318de01a435f851d08ca06742b28072810b014c26683a5025623dc4b3893b0682262203ac30f063e0d941b088f7131200b4511818312ba021c28e851b0aca2584189831108ca0f64039c2ad157e25cc555895280d30cac4bc405392760414038806900ea01cc4a688f712f62574083895300a6259c008821703c5014e01680530b9e26244c9869f005a0a3430180851305041612a8953051226241b089de810b064c5608919020a02142908597058a2652144c25512a60d2c144897a8697014455b428984aa254c55188f7157e257449d8183005a01641978a1a84ab24ec110895d13da259c12a898315820e3c1ae891912f6031c4c4826f11ee0844022855484df041423140c7847a00e430088f7020a016c1a5820f12e6064c0634255927608844ae89ed12ce00e412a826f1312180447b810b0696083c4b98193127625cc14488f713262b6435c805b033a280c4bd434b8c0223dc247808f09e20a544c9897303262ba2137c93b0442257412a89ed12ce09bc1a088f704220114053434187fa01f4085834103061bdc35f820f034d09be49d89ed12ce00e418f8365069623dc4bd810b010325b4040425593da03dc137898904aa0d941a588f712f6118e0c1805b15b2264a12ac9ed04aa23dc10880e7177509561d2807d04a909be1d283610c020956514812c844300d409fc4cd12cd0456263897280cf122401a8967022a23dc033832b15c1041e01a8967022a23dc017807100ea25344bd85cf13120f2449d899302ee04bc09f4067806a259c033898d022a23dc083822112e6095418f832b068225ec4c4860d07320f241f583d3132224ec2b6894c84ab019c4c6803512ce045447b8107044225cc0c9802f00b2022c123c7b50a39089653f897a8327061c0c08989079224ea083c03512ce019c4c6811511ee041c1a5897b06c2064c112893b00b2091c28d8c6717622462123c03512ce019c4c6811511ee041c1a5897b032629fa112c03512ce019c4c6811511ee262402c8496820f019c4c6803512ce045447b81930dee041c2464193863e0cac1a0897b13120e643068a03079213c44c883d3129a24ec2b68972822b01a408c82231521019e0338919006a259c08a80b31769019e069803511d2019c47b80590686041c2d5825480cf1204239803512ce01a408c8045193e25ec194822506c6262403385ed12e617bc549894d127604c42b34067931225ec19483a50142019c4b9819307f20f644ca846308a621ba112c045006a259c05380a5043e25cc033898912b228dc4c9894d019a24ea033c4810bde2a4c03340cb832224ea033c93b0322253201ac03512f6019c47b80cb12ea2e244c68247125e0e644c88249044a03dc089826f12310896065897500ce23dc01a897b048e24bc1cc8991044a260c5c4898d008a0d34037826503b2079c5c08687067e2622123c06711ee00d44bd80cb12ea2e244c6834d048e0f96517848c844b019c47b803512f6032c4ba8b89131a1204239822518d624ba065c0cb090e260a065c0cb125e019c47b83e5060e1a2a1f2c0cb125e00d44bd806711ee0cd4199898d131229c41f283968ad30e644c84487819624bc112c035071e25ea065c03512f6019c47b806f04ca07640f3805f0ad2246401f80cb01ee040c4c18353071a2644265898d17022e0c4c440cb8196260c4be898d0982019c47b805f048e034c13281e71322098c2438581076e2654175850512e6089442640cb80ce23dc2b48919007e00d44bd838d0242264424380cb015e15aa2b4c05f08f200d44bd823d15da03ec058855b03be26ec1bf8a1307dd019e01a897b00ce)) (q (ReplayFast.packedGroup 6 0x13e004821b12a6260c015c00312ea0cdc01e82ad129a13c44ca898908a6264c0bf840a8013123c001897512e600ac47b8009009e24bc265898317ea0cdc02986f704ee04aa029c00312ea0cdc02a8031156a2f3c4bd894d02fa28fa028c4d112cd013e004802b11ee27b45dd8967005e012e2658982805f000c4ba833702162d7a004c02b11ee25cc0eb800312ea0c7c017897b06aa0d4451a89891306327414a818712a6012c4f68967060e042c48c8ac31942146c4a6853b00ae00240aa404b800625d447b818713062fd456185210bb626542298408805f00ac47b805b063e000c4ba802f13da096c64e89671322254c2428479062a13644c18919022e186a017c02b063e00bc01588f700b60c7c001897506ce262418885bf139e01165108992805f23dc02d800312ea00c45fa8a3b011100ae0eb806d00822d2c122802b146204c4035831f06b200a407b80df12f602bc49780610b820c42015c48f05662fa2008c3071231000e00188f7002229cc4c6400b844608744b3803512a5000e008898d005e254c001834b12f5000e0018011131a00bc4a9821b12e6013c022894d157a257409883c91312061c0ea832f009624bc0388ca10032246405a802b0016258c28d83d31376287c14a817303820f1a025c02f12a600444c68003009e2af44ae848907922624197821b12e6061c025896718be134448c8983005601a2025c5e501fe15f42b74045800600444c683c9131200bc4a9821b12e6061c03e8147034a01144bd83f907b22d4c4ae82050ec10116008898d00ea00be0178003002226341e48989009e2adc186897b06ba260c022895d0b9e12244a68069125e01c40334045800600444c683c91312013c55b897b132601144b9830d063e0ab44a683d902fe016c51d8c98808b11dc0178b5705162b5a016c607125d004624e84f30792000e03d897b002201444a6806501b600b44b9800312ce012c4c6893b13262b3c06688f712ba01142548b931322048c2838982802301ec4bd802d12e60044025898d12760c7c1b188f700b6014a028c0db132600b44b9804b131a24ec04789530b2615942fa807b12f60144008800312ce2b3c53b88f7065201144ac81231305023e03d897b005a25cc008800312ce012c4c6893b159e23dc10a853e80f7014401689730022000c4b3804b131a24ec1a4807b12a631d44ae83c5132611bc066894d18b2124c1cb8c89125e017c53a407b80a200b44b9804b131a24ec23984a10b25014601689730022000c4b3804b131a24ec23f848108fa25ec4ae8991069231d4563860f095209644a9894d07a623dc4e8859300ae05dc097829516f900b6001896700962634016803988fe01ec4bd402d8006259c01c802d12a500e64c9800312ce00e44ae82070022012c4c6893b03c2156c29d808f018a23dc0228050818b0c7c103833112f6297c51a860f144e2532047c93b03c215942fa804b151e263201cc03912a6012c4c6808f08e624ec4c989e303c1023e01c89530022000c4b3804b131a023c47b8045043e0142047c04b131a079c02c8331068625ec4c1838d018a156c4dd808f03d50316062893a811f0e3c6444051863e066c0548c6d00de260c194897a8073000c4b3802d80a2084a008c00312ce012c4c6893b1312004447b8345007225ec047897300f600b44a98c75132625742378a5c805b012c4c6800312ce00e44bd808f12e601ec4c4801111ee0d1449d8473005a29744ae402d8096263400888f708e6000c4b3803912f6023c4b9807b127626240c18345005a297c103894d033e1d7455a8057068e095c5fa843280f7120423e895d132201ec103897e811f00e44bd804b131a262400888f7068a000c4b3893b011e254c2b08a93030a257423e8295132209644e8408f809626344c4801111ee0d140018967127631d4063895c80a727bc63740398096263449d8989002223dc0c1802d132611bc3054011931200444a9803912f6012c4c6847f00a611cc00189671276023c5498973150a012c4c6847f008a000c4b38a51129a2a9454c835f0232260c2cd892e811f087c0474039931200444a980530006259c025898d127600e4104821f12ba2a544b94039931200444a9893b009626340018967008a014c1a68039014f16544b9403980de029c08f8919023224bc05880a908e600e40e68aa5129a04bc02e86750596142451a85f515be2572047ca9312e5014e025898d067e014a008c0031722259a001c0f912f6023c008895300a2000c497804b131a24ec0838363132606744c18329020906762aa811b0432080c4ac897312ba03344a64105809626344c9846f01f225ec23f84a30022254c02885f303c6023c008895301f204144bd41078096023c07c897b0022254c0288106832727ac4ae4107931a262419684a70be6078c082c20314fe257207cc08f0022254c1a689de811f000c497804b131a24ec47b802d011e03e44bd8105068a26241e28396820b0e3c47b895d00b226344c1810b0112146c4dd89c50ad103e647b808f12ba012c4c6893b005a0cc407c869b130503e6008895301b624ec0168051009626341ad8b6d1311036e025898d08de264a063c9f50a4617e4302408f8022254c001892f0096263449d808f1322096c100897303020e444c183431571023e025898d0022254c04785230bf2) (ReplayFast.packedGroup 6 0x4600489531722259c0218007131a12040018975005624bc00e80110aaa24644f489828057000c4ba8007131a11c44be805f130618241d7401d80de00244a98b9112ce010c003898d0902000c4ba8471073226443048a4d00c617d42f9894d139e26ec0b7891913d2260c08d8a5901960292008c007131a000c4ba8c2f171a047c089898312ce25f4497400b800625d400389f91319002601a8967000e2634001897508e21314267899113062d945c28919140a24ba003c00312ea001c4ae801111ee002c00e802b12a600d44b38009127600bc0cb803b148a02ac636806f023e260c4bd891913d6286429c403b800e25740158953006a259c00888f7001224ec0178197003a002c001897506d60d644c1897b13d616fc4e785391232047c0b8402f801224ec0158953003a004447b800712ba000c4ba897300762624017835912f617bc147894c805f001c4ae8973001224ec00e800b002223dc518802e8077001c4ae8973002223dc004893b00820074005836d141200be42c894c801300740158953000600244ba401d8016004447b800312ea0c7c00e898906660c8c4c1897b005e254c1dc8c2e805f002c0018975003a26241998983000e257401a80508017004447b80070016257200ec01d12a600ae0088aa311ed00762788973063e004447b800712ba000c4ba803512ce00744bd83211306107c636401d800625d401e801111ee01bc5018a47129a24ec0bc89928023000c4ba801112e615c400e801112e6001c4ae8059000625d40158953043624ec0a98475132500ae003822112b9007608a8011800e257402c800312ea00c400e80110ade148c2e18b55011626240be894d1406013a00ec00312ea00c4003895d064e0cec19b897b1312260c501838f09a200744a64011800e257402c800312ea00c400885b30b7614945aa808b131205f44a68a03044900764b38b69125d004600e897b0022254c003895d00b2000c4ba803100fa00ac497803b071a2fd4044802f129a2da406b89671276085c5ba402f800625d400e897b14060112015c01d12f600444a9800712ba000c4ba838f0732260c4c8863f12ce085c62f891906fe184c5ba893a803b00444a981d5000e257402c800312ea00c42f089d5143e25341228295005e1714292802b0116022449d817501ee0134098804913e60072024c00712ba0164497803b01fe13244b3402f800e064a008c011005e14744e78048809f27ac4bd404980062b544ba403b92ba26446448aba805f001c4ae800312ea00440188b55128626244a68a0312f6001c4ae8a9d0d550046003895d00b2000c4ba8031064e0cec19b897b1312260c501838f129a0a644c988510ab626ec0f4838d1911001e0018975000e0844102820b041e23dc4a9896712e600c4008832706760cdc4bd89891306280c1c7894d125e05f41238ae68023000c4ba8007042223dc018801112f600bc0308080805f000c4ba8007040a254c23c820b12ce084447b801112f6016c26c891900621304337899115a224ba008c007041e25cc10589670022147428f85650b0a13044ca899105d6132c003820b12ce08144a9800312ea2bb448c802f127608440308065049609c2008c02f1276000c4ba8007042223dc018820f12e6082c4b3820512a6075c5468943125e25341c78ca10022260a017c00312ea001c10888f70062083c4b9820b12ce08144a98181155a158c2918ae7125e00ac4bd838f1306018419b8ae480570c9c6374009953e264a003c4cb0056001c47b800312ea002449d803b13060cdc030804f12e62b944a9806712ce01a412d8bbb157a2644017804912da04b44bd86b306aa069a034c983000e018402788f700ce00240018975066e00ac09586f70d66108c0d34067801224ec0018975000e23dc4c1833700c2013c4b98ae512a600ac01d89ed18be24bc48c805506fe021c182851c80c3260c47b810b17ea27b44b3404f800e23dc156894d00ae000c4ba83370056002449d803b010e1474025c9cf1766264a015c00711ee002449d818102ee25cc156894c800f2a8c4a9802b000e132c09f892f1232260c07e800312ea0dfc0588479047a077a003c02b12322a8c4a9806d1696123c5f489ed12ce012c11e800312ea0424003897b14e20d646058a40805701b4015836b16cd00ae01f806d091e2fa40048983009e00ac4bd8a7106b202a41658a3280572a8c4a98009127600ac4c9404f807e000c4ba8aa312a6123c5f4806d001224ec156897315d625ec1908003154225d2015c00312ea0c8454f400983ae00241e984cb005623dc31a804114e226241ec8131032201ac06e81248057013c030894d0996260c033802b12e5019e0018975066e05f42da4065808e24bc05980ce80c3132c4c1848f03ae000c4ba8131055a01dc5e78973193a09144a9806112f6280c4c4818700ca24bc4f68ca112ce2d7448c4065800625d419b803100aa0404651808b1232146c023852b148600a2030cc9d12a60ab44b9800312ea132c4c18337006201f40eb805b02d22fd40448b8b0a39013e64e895280130024027806111ee0dac2d04061800625d4156894d00c216dc2ed84f113120cec0bf840680c3000c4ba84f1008b01144c4404f800625d4004821b12a600f4156894d009e23dc2d0831f06b225ec03283110b7e273c029c3fb1325)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7a00ec6111362111400e81ba803f02f448d401180fe099400882750c4601fc313862505b218741db862d0cf218aa00ecb151751004603f86208017002c266840f0022002c13b8265003a12aa008c011001609dc132840f097a138c00f801d10f9007e267800a8023002c13b8011099a103c132801d80fe13ec313861d0c56188c15c801585ba2eb2008c40f002a0044225801d141e138c236401d881e0fc42554019868a31da00ac0f101da103c4e983bd08960fcc58784eb136a27644ee400b897a002c1304011877a103c225831b16fd002e07880ed001600444ec89b48023103c00884eb001612aa008c9d308960ef420780151402004200ac0ed0016103c00a8019136900561de844b0023283c1fa839507d9002e25e8b0c801303a40b18c22800f12bc13a822d0086089a001c05d01621432000c007131a000c4ba8001066a260c192897b007211c42fd8007131a000c4ba8001067a23dc19a8983064a25ec004895316de259c1c683391312002c1f5894d03b625741018a968017001c4c6800312ea000419a8983064a25ec18f860f12ba0e3c3474009801625cc000831f000625d4003898d066a260c192897b00720ce44c4833d11ee00240ca8199129a24ec2c9855b13762aa44ae860f07160f9a004c00b12e6000418f800312ea001c4c6833513060c944bd8039067a23dc037833913122fc448c800912ce0044091895d146e029449d80150b26156c4dd8aa9129a0fac1c7816a8013001c4c6800312ea000419a8983064a25ec1c6899108e20022005c007131a000c4ba8001067a23dc19a8983064a25ec1c6899100de0ce44c4831f08e2066c6488bf112ce246457e895300132abc11e855f0b0a2d3401d4001800e263453c801d12e6001c001802d001200bc1b889830016259c4ba88f7006226342388c7918d224bc4a6801f00b225740eb849b04ae2f3c01a81ff1322254c23e800106fe128c48c85f5194215942c9893a803f001c0048003005a00bc1b8837511ee00744b98975131a31a44a683eb0062260c63c892f0116319c0ba81811232007c261401d800e0024001802d005e0dc44c1800b12ce25d447b8031131a007401580370bea17e44e7852312a2022448c804717e900de00380030016259c00e897514c62632017c02d11ee000c4ba8007131a11c4017851b0a4625842fc8c71008100be01688f70012001c4c6800312ea00bc1a7838f062e0c644c4892f00aa0c24565893b02ea05fc50b894c805f000c4ba802d11ee001c024898c8017000c4ba802d11ee00c4003898d005e17cc2fc89610a462a34497800b07220e3c4c8897b08fa2d0a005c02d11ee000c4ba8031005e17e42918a8d125e17d44e7800b12ba075c0048007131a11c44c18371021625441cc8089011a24644c880570cda25344b98ca1008900d602a86988017000c4ba802d11ee00c4003898d08e201645258609130626440058084805b0024003898d000625d401b895d005a260c1b4898915ba0024016898306a625ec01b8a8112b900b60168967006e257401a8953000e2634240800312ea27a45c78918806f001c4c68009006e11fc4bd83531306000c4ba84a70bea273c4a8891900e6254c01e8052806f000c4ba8007131a00dc2388a69094500de0018975006e00f448c807312a500b601684c5132100b600189751722254c01e8009000e2634238847d094617cc4b0802d130627a448c8a05125e181c4bd8357131203444c9402d8012001c4c6800312ea0da41a9898912f619840164009800e263400484a6808f000c4ba8007131a178c0238a6b1275002600488f7000e263400189750bea273c512404994f625ea022c18112750106252803912f500ee1c7892e8073001c4c6847d075d00ae02c805712ba297c4a6401d800e00e44c64009805600244ae806d0076291c49d801d12f6001c4c6800312ea16e402585f48077001c4c6801d12f600244ae8003007625d2015c007131a00744bd800912ba000c4ba802b0077080c4a986530b7100ae4c48007131a00744bd847f000625d43448a3109c224ea00ec041003a2a5c4a9401d805600244ae806d0082291c49d801d12ce00ec48c803f16e2029a020c02b07fa00744b3800912ba183c1018953007624640208983008a26441c983e6808b001c4c6800312ea29340008a050bee0df449785850ba2040c125827113860ec2020c01d12ce00244ae820312a600ec48c820d12e600ac0368007131a000c4ba838d0242264451b8a4d13c224ea01dc007131a000c4ba8ac9060e0fba015c00312ea00ac004895d0406254c003898d17162d62017c007094e2632015c01d12ce2624015800912ba183c0368a35181602a2015c007131a000c4ba803f008624643198952803b00244ae860f07a6126c5f1806d03ae000c4ba8007131a11c4104857f0bb228d455a892f052a02dc0088989003a24ec2d885bb0a2200ac02189530b2625cc532894d00ba05ea015c06d03ae2acc0148161026900760208a31005204cc1fb401184122ad4122849b0bb224bc3078c9b07d624ec4a6812f00ba0fa42bf89190162000c4ba803705ea198c2fe895301ee073428640098012254c5c88967002225ec00e89c1125d0076003898d000625d4238800912a62e444b3801112f62d6c4c8801d0722260a00ec007131a000c4ba84710d19) (ReplayFast.packedGroup 6 0x309a044c2dd0bce17c460185af00cd021e16e89fa810b0b741738c5a81030eb446b407b875630a200bc15f02b2005a02dc43f0a321352002c3b70009014e160813b17c9001600288e30022237c3fa80bf00a620e402d88b71136004c136890904ea21ba02dcb95177a1512029c0050fea004446f807b172a151c2d388c905ba152c29b8439017e09ac02d82ed0f2a0ae415d88d51672034c08883a917fe2382002c0050a0a01d400888db0fd20eac05f8053105a10fc009888f121e2cd42a385e90766115446c83fd080a1e34039886280a700443f489d3111e22b4029807f84622f42002c0110026001448d407b93a622da03bc57505b208c41428c24801f14f40074075886e10d43f84073895e0b3427d406f893213b2029c05300dd01c60f88091183d01be43d826b111d01b61d580d4800b001406080bf0f89001644b80bd0fe1000e0028002801f0014007406b886a01a6136851480cb268406480fb021230a2029c26d0de900461db873300221414394401180a61bac032843d0e661b6439482dd084a004460b871880cb01941db87328023004436140658e521c1c62386d905ba1cbc5d58b47057215142a386110bd22c6422b84dd07fa13da031c2e9035626c4308829f0b31017e1648bdc80a71b6439487070e5e0ba45d58b470186014c15c85450b461c82029c43905d206e45d181b080830ff4035400580ca017c020843d00a6001421b82fb05f22cf42f48459074a06a451e83fd0aa218543328b2100c62d8c6028ba9096a1a8c069814709ba01aa032c1c9008210f40298005086e0bec17c8b3d0bd21164034805f808210f40298005086e0bec17c8b3d035228f41fe861500b3015c2ff405380a60014020843703520bec17c843d0bba151400286a1168e19fa02ac4d70045014e282804080a300dc027c4e709c6008a020c3b70d5a001421c83b705ea0be4020854b0b92013c3424041800a10e41db80410c762c1c34b404180820edc00281a905f60be435684390bba171c1db8685000a10e417a82f9009f030c1c34041876e001435382dd088a110433386af14162f5c317869104d61a5c3568b9500b2151c35485a7062e0bb45fb82bb0d3900ee0a8844316c1003616c8050800b0edc002865a8017025c0ab8091002d0016036806f009e017c1fe80050ca20ffc32b844b077a10f4005861f141618f45d785e70caa0e9c22c400b80be001432883ff0cae002c32382e7087a0eb401d864e800b0ecc002800d0caa0eac477400d835618f41d9804f0c3e03946208640800b0104256805300ca0c7c0278175001a001402a808711f1015623584690a4617e424f898e8083010432b865508760154632406585ea0d344bb405380be010432b843b0766013c1fe82f706e6027430f8655075623ac02a845880830ecc027805f07fa0bdc18b8bf70c9610f417180530c2a23b4020405580ca179a027c63100de10f402f84010cae0ef4202865107fa015431e844d1682192c171804f08c22c3c26e814709fe185c2c782a70c9101be282864e80ab017c2008657080a1944174843d07fa112c18b840d161e11440a3805480d710bc5db406385f60be40d5859f05d2018a029c4ff0a02137425a805280d318a41d586a080bf017c32783b70a0a196a02fc3b70cb601b432783b70cb610f4034863d00be195c17d82f9138628f4037806b0c6201c4324406b889a05744df88e70536192a02fc64f00ee0edc32d843b00be01a6282807280bf01dc1db865b00be16b42e58ba080bf18f403b83b70cb601ac28282dd00be01d426e864b02b601a430f82f304d619044cf864680d318f4325815b01ee01a203bc3b700da196a03ac44105f60bdc26f8251160901ae035863080e70bec17c81ab1479017e21d82fb05ee0f7c02f851305a20f0a035c06b0296071c31e4071858201be17d82f9053a0b4451e406b80d60bdc17d843b07c2144c2f5864f174201b621a865480d70edc32d40698c7a283430f40678a0a0bc2032c2fb05f211042ee405f85f60bdc02f406380aa01861ee8ba880bf01042e940598752016202dc2c114b62c1a010c14d0041016617a82f9172a10e41c0405789ba00da02ac1ab05f60be421585590375014e18b8a2d17e501461358be0809f0c5c32b404d862e26ba025c2dd04620432024c9b10c2208da023c039008b175c5ca4043960e2fb4153404185f20bec2ce403d8a0a21d201dc26b084d00e621a8c86802310841ed40098022002201bc011095500d600880928063004417f402f802212e2015c01113ed00a600884e4804b00444ec4023802211b200bc029002300ac1db8031002e196428280110145005e0158011014600c401783b7002e00940a28023006a04ec2828638806b141434a40238022075449c89370046240c11e85050d05008e00b8023019d00c60178011002e00940ea80230c9a18dc33e81ed028a1a4c09d8937047a033c481402f805600440db402b802200ac018802f12d100ae338865d002200ac01a824f04ce0a5c33540358cba111401582db0022075c17985a5136218445b1854d0a02034c258866a80570edc01540318cd219c40088c4304ce1884158866a8057141433b40118056004413c802f876e19dc2828670805b030c5e98b46805700ac0e480108057004413c865d0ce209dc33582d904ca047417985a50c22)) (q (ReplayFast.packedGroup 6 0x226a08ec0b505b2028c1338231023a08c41338129025a1f8c13d82bb0246094c2b9824103b22c6c3db412d8462099c16c87e30f520aec09182ef023216943fa857b17be0712094c1ab00961f8a05ac0a3025204b4442823104ce02d40ec8b1b10a904b6096809f108d04b616c80af84ce02ba095c2cb00522c4a094c09f0f6d049647d87ee8247079c3db812184f2026c60f411f8fba04765d680b503b22c6c07a411b876a04aa08cc2dd05a5044e21c80c3036215242c48517057609ec1488c0f1759040e44880c30fd503ee0e881d30b31012616e85450a8e01245ec40f384f60aba051c3b7014502be11880ae816b030c5fe8b468147028c3c380b50f1e1e4c3b780f30f020aec16b80fb0d8a09b45d6874681f709dc3a38b470a8a18440288b0113321e52079c0a30ede1e4c3a38755168e15144d88c0500a2052205ac77b0f1e1e4c16c876f0f0208c41338747015f10e4061823f175902b63c0804b84ce0aec13d804a8147027c3b1403b857600ea043c439036101f603185a480eb01d406080bf0e7101d635880c30d690026004805100fa028c21b80750a0a1f640438645136616b43f087a50b962e6c08b87ed03921b5a051c07d0a0a01f4004805101461fc408982dd0be216bc4cd87d881470144004807d0146100406489c309ba0ae4646810281470b7460b88c481271f4405487c280fb0024049807d001222ec05185450b16031c465809f10c102ae38f80bd1111028e05a87e6812710dc3f3407d80a2002446d402385820bb2004c0090a0a008a017c27701c60ee425e80f31902313a013c09f10c5008e0138401004610f40048435005e004c03e84550bce17a42c585470aea02cc05787bf0fae030406388e50f6202ac1648007121631143e6828105ce309203ec3a707561c9407d841b122100be013843d080210d401787d701261f7c26f814d018e0af42c885cb0baa150c22a83e3031a0e9c187807d0fca106c1b94093813e1ec2017c401086a02bc2a285470bd211541d28093014612bc13c84d3096a0e942c58611015a0b9c281802f09ba135a051c0af0a8a0e942c581a9014602b417382310b32215c13d884e815b02b406380cf113902b606788a28147221c063887e8127100421a80af0a8e17a422a8093013f12bc164802909e9024e1d3811710bd009e02880230fd2223c5a385470bd2152c2e480c3000a10f401383a5074e236425680e510c609e404f8aef024e12f462a8b8f045e0b240514027800a10d422a83fd080a23641dd84ad022e13ec16780ad013e0c0c4e5402380a210f401380230009009e21a802702da024c3d0882305c6137c0a680431039024e200843502960ba45ce8093128e15442a985570a8e163c28986190156031c0b284df07c6000424284ef129625242338a76804f100408c87a1103a009c1d381171051046621a814b05d22e7404985510a8e02bc3f281178836041a011c7e9105a223c5a38545136230142858b63028e2334069802909ae0adc1dc802f13b6008a08ac4b51649044e21d8c7c821b00c41cd407989d2221a004c079001200e42f885af010e17a42a38b95086a0eac03487ba801301e421a80510012045420089c309be04343898ba10be216bc16e891d096a1bf405482f30e16099459286f2821b10d42008ba10be216bc16e82f1086a10045d085f10b5e17a42a389c309be137408982b9022e02a45a387d50f921e743d780e30219045e646883c822b002416e811507fa101446184ad0fb6220c27d82b91755045621a8ba10bd2151c3ed8b471105002604385a50c2217fc26e843d05820b7421a80970539001e164827503de001c0048af080f301e421e8114816702cc3804115886a0144002840108ae17a42a38013015e1b4c18087be821b09cc578410581c62bcc0e14079886a01440828277021a10f43f481150802038c22b85e70c222c143ef84bd0772072c1cf81f5190201e2086c435087a045c071810d086a223c5a385470bd2116422b83a507fa12f40e58a870795045e08b8c4d0bce17a44d88547173a30d208bc43d086a20b44478b470a8a151c30885e91752029422b410580a204140e48435022b1fa43d0811385d22732082c051086a0414086cc4d0bd2151c0574105887a10d445682e7111e04145a3810b88ae15141fe861115f200da084c3fd020f00a401b41058bd2151c5a3888e82070b0442940cf84ee033a080c74b168e1cd207fc5050dcd03f613a84bb15f503ee07480c301f3141436940e98a0a1c0206fc2dd191d037636880c10f79033e25e89b704ee039c1dc8b22807f04a4095803f019d024e1d3809281b70e9c1d5870281af0e9c42040d585ce16a2068c0c1187903364b2895b0492261a046c5050119019e16e806680770b8401d40cb859a1172038c27500e1031e17180c68193141464540c7829a08aa062c43708a902de21b829c808310fc30a85510bd22ea45908c0516c6115c26e84b5028e034c020404f8826013a05acb07117502ce5a386d2809f0ef40278460816310dc21a8742815f2d1c583887e8157314c3ef40a985b2099c17940a78f9630243e44051881e0142052c4dd012f0ff401b4017802e025a01ac035004a069a051c229091607f204bc4150a61024e202854e812309ac628408f886a1f82032c43700c9023621e8c1080b70eac02d408b887e) (ReplayFast.packedGroup 6 0x1c5c39382dd083e057438f815b059600845e5802b0e1e050c08281a307fe0264396408780d2021c1d587ed0fb21f9c20e815d0fc200d60ad82cb1672008407580ef0069021e0e480690dae0e9c36a84ad0da6304c09584b30572274c36886f1023101a60438069086e072420f80df011e057c023815d0a2a22241358843000e21e2047c437011e1c0206fc43710fe023e02b808c808b011422c408780d21f0c21a81c90d961eec3df815d0a2a1ef40b38c4480d310ec0348b31086e06a40e4806b08b217a42f885470b5e02cc033c9a500ce06c2035cb31086e1c5c0618b2f010d01a60e4806b01be107c01b84dd025601a43f387df086a13e2034c15d011e01a2035c6cf0fb201ac3eb406785ba145451c806681bf072421d8c4708b217c42d785e70c221b4c06f808d01520b2c0ad84dd02c61b320afc047111903f626e841f006d037e07e815f01be05820b3c0070261058e15a86c882c32c143ef415f960a1f5206fcc0901be1b420aecb05135a30220acc26702af0aec08c41538bd217c42a385af015230da065c0cb0e05054621f8459074a013406d4033886e019416d803303a2018a0a7c5e70112168c3de407980f2223a0a5c43d05ba0e22098c26d0f5503460688bc7101502ce0598726824701440a081230e8904060808752818b04c406241498e6e1d7c5a38756828b2fbc3c1414180121e4203ec7c30fc208c403e413f85ca24d2070c0090f19005e1de844b062e0ed404e836f0616005c1bc80e1073904b644e8505113a03cc40782db10e204b43e4889f17560ae409a8848826714143864033887e26c460189a3037a2bdc1e6814f0066000a098c5d7166903ce09880f3113904c60798133026203941dc8c41109d04ce079871501e621fc03f87d6826303cc004877c80ff09a403f412d80121dc2079c1c901e504a6004873c824b0e841ea8b1682472d1c3b64105988e0e22079c0f30e1603cc37e86cf04ce0b6428284bf0e2d03ce07988710f92040e21b82dd0a0a2f6a079c0f30a0a040c02880050f7602a42d28611160a04ac3ea4103886e00344d5888081fb2c143de40f38012141435c877104d60b64028877f000a10d41d5843b084d038e21b8388819f0ee406740af87762fea056c1310aa101c62088b72804709dc25e8c8280330064011889102ea01c444c40238046006445f817500e2231a011c1c90032107c01b84dd025601444dc8023105e237446f88cf04f602b4457827700e603d409484b5177d02b613d82e90462035429481250aa2092c0df4023803205d4038883711c6329c469402182820f0200cc023003222443b7888511161f1c16b80511136226426f814d004100660118019117e1e0445c87dd057e0b5c02888c9118e2d1c5d6802d0a8a099445089b10c2204140b2812d1041006601180190f1e233c3f5813b00a2237c46e80c717da040a010c4390085006600c802301460b0402882dd015a09ec01081a90276044c13280af01c609744f281e709ae137415281310b1902be0d482dd01f900863fa84df1836008425a826504ce2c043e940ad85ba1f8c46a88d308822d1c5d680af0a8a09940718b010c22279425a8beb09ad00660118019105e233c3c782bd00a203cc46f40199372008c5e080ad048a09dc05182c1024601440a4816d129624fc4a082cf095e2524237801902761ea407987f4803309ec09885410b1a062c0c48019054504c62c38b1d0a1d048e0118bc10fc6209c46984391302014446a40ad937202b45e089b901fa1f8c02587d281fb02bc07e804b116902be45380af11a5008e091809f10aa008c09880e302ce00ba098c09f0ec60b743ff87b700a221bc43684391301008e0118123813e2192011c09f108e027c3b181310266008c3ee82dd175a231a011c13302460b7401141238b4e151c091413384ce2132098c2c110a904be4d88b6301a62bc2081c7eb020610e40d9412985d2054426f89f102c9049644887eb020606a40e7412390da2d1c3db411f84721662089c2d705da044c2d3407d80fa02a2089c1a9027609ec08940ad8f0e02b43bd41138b0e151c0d68291052608ec14340fd835204ec08940b5846202a42c1824080431f743fa80210fc501c605180b5023e01c4442812f01fa03d407e82b90fba12bc0998b470a8a26c4082c8b909d2232207ec7dd168e15144d88b6301a6301407e885480e3047c05a8277014601c44458105101a070c5eb81471136137c2ef858f0c2e04b40b241058246222a038c0b5023e028c0928071057604c2038c27700e204143ff407184ee026c60f81f31636079416684af00e201cc211831d11f6274c4194125814602d408f81250872030c0d88545136230145b180d302520ae407a8135895e304a094c439018606c42a289b105ba06ac07e885d022613a409b89b510dd03f604d8b1b095e0b3407e81e5025204ce20b84fa82530b34257807100e6108c18e88fb0251049608f80b5024a0aec3f1412581461edc13b807101362c6c25782cd183e07940f984fb08460c74092413193a6209a097c9d3104104b625a8b00825323440a888e0823f04ac051411d84ee026c2578b44816b02d408e88a100a2229c15d827b116e137c26d81c91035047604f884c816b047444280a3016a0474118826705b2047a08ec0b5023a222c09181c91019048e15d80f300a2))) (q (q (ReplayFast.packedGroup 6 0x345a3823914561c5a006c00f001610fc00180d305b606f44d885a516920ae42a88547134a04dc2f38065002e1bf460486ff0dde01c400d80ca8017007c00b800f0006034c009800b1016200c36f800d017e2e541d58801121e152c2a3838f0a6e169c2f4890d0222043c604845b065e1fec40282c71011002e00f800f002e10dc00180250a8e169c00586e11731002e06980ed001500965958c3e8017002c371881f04da0eac17e401b8ce60012005c2dd181210dc5ed82f30dca1b7413281ef0016307a00bc00f086e000c0698017087e0b6c59681bd07fa26c42d28b490572023c5854017801e000c0738017003e006c00f8437004a16942d686110b9617fc0528ba0804b200416c8c0905e6201404f8bc4802f003c00180e7003e006c0d480170b4e151c5a3881701aa04ac4124017815201a400b401b9006207c652812c802f30240548810801f000c069801f002e006c21f82db037a26c42ab85a50c32003c36587c3086a01ea00dc013009a1b1a00bc00301a6006c21f82db037a26c42d280e7012610d461483a7002e1f043d5809d095a00fc057401b803e02dc3ce802507fa1e9400180e701b202741b983170065003e16d82a10d9202a41798b490d9e1b3413282bb001e1b4200bc0a90129003e08a8b208007007c00b8003001e10dc00d88070e02223421f83ab0089006e00f80170006003c0098011087e006c05e8b31120202041d58c310142218200dc013079e1c9a008c6e7008e20aa007c003002e1b4c3df801306021f9a001c01f0092000c0328103008e202a001c049086e005c02c843f00061bf400d845707fa1c140a88011007604ac37f4003802e016421f8049086e006c22c83a5008210dc00180a7001e06c45a380ab0e1e017c37c4041887e10dc38b806b168e0e94007c43f0a8a151c4d886110bd201044d185ff08ae0f74008400385b610fc21b81a913fa2f34179800f00050166024801f002e1b7c00983cf0dd1012600b801f0092004c02682db00b21f0c21a83ab00b629bc01c83a301161ee4132813111ea12d4131820d029d016613682a114de16943ec89b10c22268c2ff814709ba0164508800480b3057409587e0809b034448d4049802e1b5c367801f0d8e01241d386d5074a108c026801102ba04ac3684049887e311c22c8c6300fa179c04482650d9a1b4409786c88037179c2f485f11362151c2d789a3134a2d240a381370572068200bc01700360074010804900a204ac625404980922d1c2a2861101fa2ea2024c43703560ee445d88ab0092236c32f804101aa232a024cbef0256232a010c01d004201443f4402197de04ac3ef401d803e10f44038813016e20ac0a982e7021630d200bc01b003a107400b802100c6016421a81ab087a02741dc82dd095a02bc0f28b1b00ba3294024893500fa06c405c837b024e099417985a5136217744d183d71089017602e883a80b31074033809d095a02bc0f28b1b0f5602a42d2861100b1019e04e84ad015e079458d87ac80c7008404e84ad015e079458d83d0807f079458d4021883a005c04e801f004200cc01f8ca5095a02bc0f28b1b0fed00fe096881902ba021a019c7990f361e743d3826702ae045c3cf40218772007c16e88170f4a207c40581a904ce02a45e685a700ee02e401087fc803b0ee400d803f003a018c0198ca5086a01240d880b90042035c03e4033825a10d420f805d10ee0e9c019808d10e6137416584f680bb04b421f82dd01ee05d45a3805d0135018e0318067086a1f041d3807d9852318c12583a280cf10d41338c63074e02640ec8b1b0f65018e21a843f0f9e0e9c22c808900c61f2a00ec3b9003a10dc033813f00fa003c44983ff00a2225a03ec8c107fe01444624067825a21e445880a7114a21e4096865f01360ffc459401d85ba1f0c3e8807d0152169430885ff1642137425a8c0b073e183c165801c807f0ee400d801f05ba02dc03380d9007e3294404843d074e02ea01fc12d1002205421e83a7007d036605b87a30f321e6c1d381531859019e00f881710621e9440f880b02a606a4339804b106a197c412403f88b217a42f885af0a8e019a00dc277005609dc1dc8023097a00fc1cf801b06f2126c47e40bb803e109c6208c32800716942d3813d027226c42a389a3037a06c463f8002816f10dc21a87a480cf06a403340b58a8a01864d8861100c2301202ec545136218444d181bd00ba13fa007c0a7086e0b6c21f81ab0152099c02485a5179a06c44d8861101f604f409c80bb134606f427f83dd01b2003c52440a78356012c019405d87ba0172019cc090066169204dc43705b610fc0d580e3016e115c2f385e90a8e06bc0d88283023d026613380b4812b029c031c09f0f590176308805d0356140427f84830132166404a806304fe07ea04cc233046a12da04ac1ab00c6166413e8154811f137427b4087902201a604f87f8806b08e416a402b813a046a012c01f0f3210f416e814b053a099c15d87970f3604743cf4021813609e4093401f803e072459b8004803f01a400f802107560eb43e188811126057c20e815d006a2222010c1c90e0a036c20e81c90dfa1c040ae80350dfd007e0e48013010e007c04380690392023c1d3841f168e15143088b050132056c1658b39004203ac077802b004a02540d1409980b21c72047c43b0392) (ReplayFast.packedGroup 6 0x23fa01ac3b7006901ce4e9803c80e304ec4e4827b02763062037c4491605000e00180a280db000c07a406b80062f02034c0030e45019e001871080cb000c395406380061cc2030c0030fc5017e00188b880bb000c469405b8006233a02cc0031135015e00186ec809b000c44240498006231a023c0030e35011600188be8083000c384403f8006222a01ec003101900ee00188988073000c44840378006211a01ac0030f8d00ce00187ea8063000c3f9402f80061f72015c0030db5009e00187b6804b000c436402380061b1200fc0030fa5007600188ae8037000c44a401980061cac39182bb0e35005e00180188023000c5e1400f800615e2005c00310c9002637d80038022002c00b801b001e000c004877d02061d9200dc003001e002435c4017801e000c094400f803e006c00b800f0056000c008840102ba1cfc35d81030ecd006e00b800f000600ac00e80110802274c01140178212003e00f8017087a0044001800f086e115c2f485f10a8e16bc59f80251666006c6048766804b1af460486ba801f005c0048003001e00ac21e80110e7e057400d400f8022311c358800f0da5005e001843d0022005c21b84570bd2151c59f81b100ea0094599876a804b10dc21e801108ae17a42a381af03622cfc2f885af0b9606a435a86bd05ba032417982830069005e0018009002e1d0416e843d003a00441c1891d07120b0439b84b504ca2c92011c1450ea10076008800b003a002421e82e70022008c01280910b4a184427f84dd04d6000c00b809707110096011800300221d04023878a8047000c008800b0d821ac435e8ca50d69007e008800a80070044001401d8022002400186b7002200243bb80470e75006e00880030ed22ccc3a040118a0a004400e80f3003600243be801f004e22ec06083ab0045007600e80110a0a207200ec01d003e0eac0088505117500762828011003a009c00f8025003602f400480230ef9009e0088026804b0044012401d802204b400f85050039009e282887e804b14143eb401f8022006c2828714803b004445d864310fd0046008801d001200ba00ec011003600240098051004e001421e85050e821e2c05e83ab121e03141d983ff0f11004600e801b002203a4282801e8047004c011890e803f22343df8b950a8a26c4028812b00f2274c4034011803e006c00e801300a204ac20f8005006e274c26e8023004a2f1c05e80c100222e9c15d87e6804b2444229890e8047107c01b84bd099e132c12f8261182603c4155401f803a006c02880050046274c07f401d8a0a007400f80090ee9007e00f801d007a1f34455843d075603141fe84371656151c2f4854b0b92151430889b1017a006c028812b114600dc002838502ca13a40128377096a204c454844f07660432017c5050ed10076282801d005e00243b4402f803a141401780090e81007621e8505003e006c01887bf086e22341d58b950a8e17a422a83fd003a01cc378401d886e10f41d58b950a8e17a422a83fd0a8a184405f81a905ce01b400e880701a62ce444382df049a015c281403185ce141400f8269046200bc3f383ab086a030409582430fbd00be03f801e804b10ec1d683ff08a9007e00f8024804308c416f401f804206a40048027003604ac074801f0462141416f8545016500ae0288004804f006c28286bc804b006c0994023803604ac20f801f006e13a426e8551194e151c0594021803603e200fc01b0a0a1c7200ec9a70361006e282801b003a007c09580ce803f0144282801b115a236c17381c9105a06ac3f488bd111e08c45a385450b3209ec01388cc8037141400d80090e821e2c3b481a90efa2d1c2a28b290eea0b9c11885990eb609ec04f878280370f4c095801f0966006c04287b110c220fc427884b10ae06a4214401f883e00dc09583d315ea10b421883bf006201bc248812118ae0e6c267825f019a212a00dc2770772008c07384bd073e00ac307400f85820e0a005cb2900060144004800b0ef21e3400d87448017000c00f800900161e2c3a08769168e02d4007400b803e000c00b8bef00120094010877700161daa012c12d00161d92010c00300a2002401080390065007e0018009003e1d4400180090e9a04042a385a718121d3c04f8748803f000c004802f04ca09e413b801f0eb6039422780030772005c028800900420b6401982f3035216942d3843d0c22151c1c485ff0a020094091402f80760144017403b8006002400f800300a20024010803b0f1600743b48741168e0b9c2a285470c2217a429a8673096a32043c4403b8006014400480330036000c004815d00721e1404f875e8073000c6528767013e1d5a019c00300a200243a28739015205642d3873f0a8e027c0a4401b803632943b640218042027c3ac4025896a0492010c7790eea05743b9401f81e61d3200ec05101c1006e0288140802f02c4004c1750011004606e87e0801f10fc21a80c30585003613a812e80170b6c054893500c21692001c00301a6002c006800f003e004421b8c0d0166057c59580b2801f000c069800d001e10dc1748b0b014a2d3a007c00301ce002c00e400d8016000c00f87a1001a1b4c0698b631362179c01c87e6801b002c00180e70041002e00180d3001e06a421b8017001610fc16d8065037a15444d885470b4a26940d88b4905e6)) (q (ReplayFast.packedGroup 4 0xb5c0288005029a137c00b80430872018a005c00f00160064017804d00be0afc16b8bad00910066005801900c200fc05e82dd00a500660058017003200d41608175002600ec018890b11ca0b3c13a801e8033002c16081130035002e0ba8017007200cc02281a9004e02f409d81ad0016151413a801c801f0064007803d009609ec0278039006606a405e813b00b1013e136807280970114136804c803f012c089801e807b016c136803e80230044005403b80262424010c021009e00ea00cc017007a006400d805d008a00cc5f3813b017a2a2202ec2bf17f215da00dc01b0099006617081ab00ca0104023801900562f9c13d8113027602b201ec05b036a01a402f82c100d600f45d2801a807b169c2a3803c80b30b8c03885330359009e09d80bd127216f4484401580b2002c013826d00290166095806c809f00c403180c3005500c606080bd0061008605f80c10069007602d801d004200e201ec061172a017200dc3b7003600d401e80510076016421c82e91301006e0378075002e00d402080770036013c5ca803a80ef100c0288058809f0ff40278107007d013e2a2858b018e013c02c4075889201bc1fe845e80df01bc20c841b003600d409d80390582005c020803b0106063c5ca406f80de01d400b804080eb00d407b803b0026) (q (ReplayFast.packedGroup 2 0x160058023000a0024015800d000e003c033400d80ae018c015801500ce000c0208b470a8a003400440158056003e0328063005a0102001c0050006003c00c8037002a009200dc0f7004100661668134801f005c0028023002e002e00582cd0011002e00b8135001100160058017005601a400b804700ca) (ReplayFast.packedGroup 1 0x1076e000a000c3b7002e00a40038013000a006c48a891b09fa0002003c3b70006005c262802900aa0014009801b092a001461080111211))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17938 : (runProg 6 (evenMask 217) (s17938,get4 s17938 0) p17938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  intro h16 h20 h56 h63 h80 h103 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u126 (R u124 (R u106 Z2984 106) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u54 := (R u118 Z2734 118)
  have u117 := (R u126 (R u120 (R u118 Z2762 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2771 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2774 118) 120) 126)
  have good : Claims4 f s17938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5208 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1017,Z2249,Z3830⟩,⟨⟨Z148,(R (R (R Z5434 u86 86) u90 90) u102 102),Z148,Z148⟩,Z1309,(R u49 Z2579 49),(R (R Z4334 u86 86) u102 102)⟩,⟨⟨Z360,(R (R Z6886 u16 16) u80 80),Z360,Z360⟩,(R u113 (R u65 Z1705 65) 113),(R u63 (R Z3235 u61 61) 63),(R (R Z4802 u86 86) u96 96)⟩,⟨⟨Z579,(R (R (R Z7465 u16 16) u80 80) u122 122),Z579,Z579⟩,Z1946,Z3545,(R Z4986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5242 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1033,(R u124 Z2287 124),(R Z3986 u20 20)⟩,⟨⟨Z187,(R Z5516 u90 90),Z187,Z187⟩,Z1380,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4519 u96 96) u102 102)⟩,⟨⟨Z392,(R (R Z7069 u16 16) u80 80),Z392,Z392⟩,Z1819,Z3355,Z4843⟩,⟨⟨(R Z614 u80 80),Z7699,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u103 Z2027 103),Z3596,(R (R Z5062 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5317 u20 20) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1117 u30 30) u54 54),(R u63 (R u45 Z2394 45) 63),(R (R Z4127 u20 20) u78 78)⟩,⟨⟨Z263,(R (R Z5608 u90 90) u102 102),Z263,Z263⟩,Z1425,(R u120 (R u118 Z2867 118) 120),(R Z4742 u102 102)⟩,⟨⟨(R u106 Z489 106),(R (R Z7296 u16 16) u80 80),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1836,Z3433,(R (R Z4910 u78 78) u96 96)⟩,⟨Z768,(R u109 (R u106 Z2116 106) 109),Z3645,(R (R Z5092 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5364 u20 20) u96 96) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1198 u85 85) u95 95),(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z4202 u90 90)⟩,⟨⟨(R u103 Z330 103),Z5774,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u29 Z1565 29),(R Z3023 u60 60),Z4770⟩,⟨⟨Z548,(R (R Z7425 u16 16) u80 80),Z548,Z548⟩,Z1858,Z3493,(R Z4946 u20 20)⟩,⟨(R Z907 u20 20),Z2211,Z3739,(R (R Z5129 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5212 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R Z2267 u60 60),Z3861⟩,⟨⟨(R Z164 u20 20),(R (R Z5445 u86 86) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1321,(R u49 Z2591 49),Z4374⟩,⟨⟨Z369,(R (R Z6934 u16 16) u80 80),Z369,Z369⟩,(R Z1736 u42 42),Z3319,(R Z4808 u86 86)⟩,⟨⟨(R Z586 u16 16),(R (R Z7472 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,(R Z1950 u54 54),Z3566,(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5258 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1038,(R u45 Z2310 45),(R Z4007 u96 96)⟩,⟨⟨Z191,(R Z5532 u96 96),Z191,Z191⟩,Z1394,(R (R (R Z2654 u20 20) u56 56) u60 60),Z4571⟩,⟨⟨(R Z403 u80 80),(R (R Z7074 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1824,Z3375,(R Z4853 u96 96)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2043,Z3616,(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5327 u20 20) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1155,(R u109 Z2412 109),(R (R Z4139 u78 78) u90 90)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5638 u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R u124 Z1448 124),(R u120 Z2873 120),(R (R Z4752 u20 20) u78 78)⟩,⟨⟨Z518,(R (R Z7301 u16 16) u80 80),Z518,Z518⟩,Z1846,Z3454,(R Z4921 u20 20)⟩,⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R u106 Z2177 106),Z3675,(R (R Z5102 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5376 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1204,(R u49 Z2493 49),(R (R Z4254 u20 20) u86 86)⟩,⟨⟨Z340,(R (R Z6341 u16 16) u80 80),Z340,Z340⟩,(R u63 (R u29 Z1569 29) 63),(R u124 Z3034 124),(R Z4775 u102 102)⟩,⟨⟨Z559,(R (R (R Z7433 u16 16) u80 80) u128 128),Z559,Z559⟩,Z1862,Z3500,(R (R Z4955 u86 86) u96 96)⟩,⟨(R Z957 u20 20),Z2223,Z3759,(R (R Z5142 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5223,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,(R u106 Z2272 106),Z3880⟩,⟨⟨Z175,(R (R Z5459 u86 86) u96 96),Z175,Z175⟩,(R Z1328 u30 30),(R u113 Z2612 113),Z4403⟩,⟨⟨(R Z377 u16 16),(R (R Z6939 u16 16) u80 80),(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1787 u39 39),Z3328,Z4821⟩,⟨⟨Z593,(R (R Z7484 u16 16) u80 80),Z593,Z593⟩,(R u103 Z2013 103),Z3578,(R Z5023 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5268 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1044 29),(R u109 Z2322 109),(R Z4051 u78 78)⟩,⟨⟨(R u1 Z195 1),(R Z5542 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1408 u89 89) u95 95),(R u120 Z2673 120),(R Z4733 u78 78)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1828,Z3390,(R Z4871 u102 102)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z2055 u39 39) u56 56),Z3620,(R (R (R Z5077 u20 20) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5342 u20 20) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1169,Z2447,(R Z4151 u78 78)⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z5667,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,(R u29 Z1475 29),(R u120 Z2885 120),(R Z4756 u78 78)⟩,⟨⟨Z531,(R (R Z7403 u16 16) u80 80),Z531,Z531⟩,Z1850,Z3462,(R Z4926 u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R u106 Z2188 106) u110 110) u122 122),Z3691,(R (R Z5106 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5418 u86 86) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1226 u20 20) u56 56),(R u49 Z2525 49),(R (R Z4270 u20 20) u96 96)⟩,⟨⟨(R u103 Z345 103),(R (R Z6716 u16 16) u80 80),(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1629 u16 16) u30 30),(R u124 Z3098 124),(R Z4785 u20 20)⟩,⟨⟨Z563,(R (R (R Z7441 u16 16) u80 80) u122 122),Z563,Z563⟩,Z1867,Z3506,(R Z4966 u90 90)⟩,⟨Z968,Z2235,Z3764,(R (R Z5159 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5229,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1029,(R u124 (R u106 Z2280 106) 124),Z3885⟩,⟨⟨Z182,(R (R Z5476 u86 86) u102 102),Z182,Z182⟩,Z1368,(R u113 Z2616 113),(R Z4470 u96 96)⟩,⟨⟨Z385,(R (R Z6944 u16 16) u80 80),Z385,Z385⟩,(R u103 Z1798 103),Z3339,(R Z4832 u90 90)⟩,⟨⟨Z606,(R Z7577 u128 128),Z606,Z606⟩,(R u103 Z2022 103),Z3589,(R (R Z5058 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5298,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1098,(R u45 Z2338 45),Z4102⟩,⟨⟨Z247,(R Z5593 u90 90),Z247,Z247⟩,Z1413,(R u120 (R u103 Z2819 103) 120),(R Z4738 u90 90)⟩,⟨⟨Z465,(R (R Z7190 u16 16) u80 80),Z465,Z465⟩,Z1832,Z3417,(R (R Z4906 u78 78) u86 86)⟩,⟨(R Z746 u16 16),(R u120 (R u103 Z2066 103) 120),Z3639,(R (R Z5088 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5353 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1181,(R Z2459 u16 16),(R Z4170 u78 78)⟩,⟨⟨Z317,(R Z5711 u96 96),Z317,Z317⟩,(R u29 Z1555 29),(R (R (R Z2969 u42 42) u60 60) u62 62),(R Z4762 u78 78)⟩,⟨⟨Z542,(R (R Z7415 u16 16) u80 80),Z542,Z542⟩,Z1854,Z3467,(R Z4938 u20 20)⟩,⟨Z883,Z2197,Z3726,(R (R (R Z5118 u78 78) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5422 u86 86) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1246 120),(R u49 Z2532 49),(R Z4314 u86 86)⟩,⟨⟨Z354,(R (R (R Z6792 u16 16) u80 80) u128 128),Z354,Z354⟩,(R u49 (R u1 Z1678 1) 49),(R (R u124 Z3103 124) u128 128),(R (R Z4790 u20 20) u102 102)⟩,⟨⟨Z568,(R (R Z7453 u16 16) u80 80),Z568,Z568⟩,(R u109 (R u103 Z1912 103) 109),Z3533,Z4973⟩,⟨Z985,Z2239,Z3799,(R Z5194 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5209 u86 86) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1018,Z2251,Z3843⟩,⟨⟨Z159,(R (R Z5437 u86 86) u90 90),Z159,Z159⟩,Z1310,(R u49 Z2586 49),(R Z4350 u86 86)⟩,⟨⟨Z363,(R (R Z6902 u16 16) u80 80),Z363,Z363⟩,Z1712,(R u63 (R Z3237 u61 61) 63),(R Z4803 u86 86)⟩,⟨⟨Z580,(R (R Z7466 u16 16) u80 80),Z580,Z580⟩,(R Z1947 u54 54),Z3546,(R Z4991 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5247 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1034,(R u124 Z2288 124),(R Z3990 u86 86)⟩,⟨⟨Z188,(R Z5521 u96 96),Z188,Z188⟩,Z1381,(R (R Z2651 u20 20) u56 56),(R Z4531 u96 96)⟩,⟨⟨Z398,(R (R Z7070 u16 16) u80 80),Z398,Z398⟩,Z1820,Z3357,Z4844⟩,⟨Z615,(R u103 Z2028 103),Z3613,(R Z5063 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5318 u20 20) u86 86) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1119 u30 30) u54 54),(R u45 Z2395 45),(R (R Z4130 u78 78) u86 86)⟩,⟨⟨Z267,(R Z5611 u90 90),Z267,Z267⟩,(R (R Z1437 u20 20) u60 60),(R u120 (R u118 Z2869 118) 120),Z4745⟩,⟨⟨(R u106 Z500 106),(R (R Z7298 u16 16) u80 80),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1837,Z3437,(R (R Z4912 u78 78) u102 102)⟩,⟨(R (R (R Z771 u77 77) u80 80) u95 95),(R u109 Z2122 109),Z3649,(R (R (R Z5093 u78 78) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5367 u20 20) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1199 u95 95),(R (R (R Z2487 u80 80) u110 110) u128 128),(R Z4210 u96 96)⟩,⟨⟨Z334,(R Z5802 u102 102),Z334,Z334⟩,(R u63 (R u29 Z1566 29) 63),(R u124 Z3028 124),(R Z4771 u90 90)⟩,⟨⟨Z550,(R (R Z7426 u16 16) u80 80),Z550,Z550⟩,Z1859,Z3495,(R Z4947 u20 20)⟩,⟨(R (R Z930 u86 86) u90 90),Z2214,Z3741,(R Z5133 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5213 u86 86) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1022,(R (R Z2268 u42 42) u60 60),Z3866⟩,⟨⟨(R Z165 u20 20),(R Z5449 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1322,(R u113 Z2602 113),(R Z4378 u96 96)⟩,⟨⟨Z372,(R (R Z6935 u16 16) u80 80),Z372,Z372⟩,(R u106 Z1753 106),Z3320,(R Z4813 u90 90)⟩,⟨⟨(R Z588 u16 16),(R (R Z7475 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u103 Z2004 103),Z3572,(R (R Z5003 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5259 u96 96) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1039,(R (R u45 Z2312 45) u61 61),(R Z4014 u102 102)⟩,⟨⟨Z192,(R (R Z5533 u96 96) u102 102),Z192,Z192⟩,Z1395,(R u124 (R u120 Z2659 120) 124),(R Z4602 u102 102)⟩,⟨⟨(R Z404 u80 80),(R (R Z7076 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1825,Z3382,(R Z4854 u96 96)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2045,Z3617,(R (R (R Z5073 u20 20) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5329 u20 20) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1158,(R u109 (R u103 Z2419 103) 109),(R Z4143 u78 78)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5654 u96 96) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R u124 Z1449 124),(R u120 (R u118 Z2878 118) 120),(R (R Z4753 u78 78) u86 86)⟩,⟨⟨Z519,(R (R (R Z7304 u16 16) u80 80) u122 122),Z519,Z519⟩,Z1847,Z3455,(R Z4922 u86 86)⟩,⟨(R (R Z776 u77 77) u95 95),(R (R (R u106 Z2183 106) u110 110) u122 122),Z3677,(R Z5103 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5384 u20 20) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1209,(R u49 Z2497 49),(R Z4258 u20 20)⟩,⟨⟨(R u103 Z341 103),Z6569,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1624,(R u124 Z3035 124),Z4778⟩,⟨⟨Z560,(R (R Z7435 u16 16) u80 80),Z560,Z560⟩,Z1863,Z3501,(R (R Z4957 u86 86) u102 102)⟩,⟨(R Z959 u20 20),Z2224,Z3760,(R (R Z5143 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5224 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1026,(R u124 Z2276 124),Z3881⟩,⟨⟨Z176,(R (R Z5464 u86 86) u102 102),Z176,Z176⟩,(R Z1330 u30 30),(R u113 Z2613 113),(R (R Z4426 u90 90) u96 96)⟩,⟨⟨Z380,(R (R Z6940 u16 16) u80 80),Z380,Z380⟩,(R Z1788 u39 39),Z3333,(R Z4826 u90 90)⟩,⟨⟨Z599,(R (R (R Z7486 u16 16) u80 80) u122 122),Z599,Z599⟩,(R u103 Z2015 103),Z3581,(R Z5024 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5272,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u29 Z1050 29),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z4058 u20 20)⟩,⟨⟨(R u65 Z221 65),(R Z5553 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1409 u89 89) u95 95),(R u124 Z2674 124),(R Z4735 u20 20)⟩,⟨⟨(R u65 Z441 65),(R Z7106 u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1829,Z3392,Z4889⟩,⟨(R Z696 u30 30),(R u120 (R u103 Z2062 103) 120),Z3632,(R (R Z5078 u20 20) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5343 u20 20) u90 90) u102 102),Z88,Z88⟩,Z1170,Z2452,(R (R Z4154 u78 78) u102 102)⟩,⟨⟨Z300,(R Z5675 u102 102),Z300,Z300⟩,(R u29 Z1477 29),(R (R u120 Z2891 120) u128 128),(R (R Z4757 u78 78) u96 96)⟩,⟨⟨Z533,(R (R Z7409 u16 16) u80 80),Z533,Z533⟩,Z1851,Z3463,(R Z4928 u102 102)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2189,Z3718,(R Z5110 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5419 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1233,(R u49 Z2526 49),(R Z4274 u20 20)⟩,⟨⟨(R u103 Z346 103),(R (R Z6733 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,(R (R Z1630 u16 16) u30 30),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R Z4786 u20 20) u90 90)⟩,⟨⟨Z564,(R (R Z7442 u16 16) u80 80),Z564,Z564⟩,Z1869,Z3527,Z4967⟩,⟨Z969,Z2236,Z3793,(R (R Z5160 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5230,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1030,(R u124 (R u106 Z2282 106) 124),Z3886⟩,⟨⟨Z184,(R Z5494 u86 86),Z184,Z184⟩,Z1370,(R u113 Z2617 113),Z4494⟩,⟨⟨Z386,(R (R (R Z6945 u16 16) u80 80) u128 128),Z386,Z386⟩,(R u103 Z1808 103),Z3351,(R Z4833 u90 90)⟩,⟨⟨Z611,(R Z7684 u128 128),Z611,Z611⟩,(R u103 Z2024 103),Z3591,(R Z5059 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5313 u20 20) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1101,(R u45 Z2383 45),Z4103⟩,⟨⟨Z255,(R (R (R Z5599 u90 90) u96 96) u102 102),Z255,Z255⟩,Z1414,(R u120 Z2820 120),Z4739⟩,⟨⟨Z471,(R (R Z7200 u16 16) u80 80),Z471,Z471⟩,Z1833,Z3422,(R Z4907 u78 78)⟩,⟨(R Z747 u16 16),(R u120 Z2075 120),Z3641,(R (R (R Z5089 u78 78) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5354 u20 20) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1193,(R Z2460 u16 16),(R Z4171 u78 78)⟩,⟨⟨(R Z323 u39 39),(R (R Z5719 u96 96) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u29 Z1556 29),(R (R (R Z2972 u42 42) u60 60) u62 62),(R Z4763 u78 78)⟩,⟨⟨Z544,(R (R Z7416 u16 16) u80 80),Z544,Z544⟩,Z1855,Z3488,(R (R Z4941 u20 20) u96 96)⟩,⟨Z901,Z2198,Z3729,(R (R Z5121 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5425 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1255 29),Z2575,(R (R Z4318 u86 86) u90 90)⟩,⟨⟨Z356,Z6829,Z356,Z356⟩,(R u49 (R u1 Z1679 1) 49),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z4794 u20 20)⟩,⟨⟨Z569,(R (R Z7459 u16 16) u80 80),Z569,Z569⟩,Z1928,Z3536,Z4974⟩,⟨Z986,Z2240,Z3800,(R (R Z5197 u20 20) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5210 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1019,Z2260,Z3854⟩,⟨⟨(R Z162 u20 20),(R (R Z5438 u86 86) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1315,(R u49 Z2587 49),(R Z4351 u86 86)⟩,⟨⟨Z365,(R (R Z6932 u16 16) u80 80),Z365,Z365⟩,(R Z1734 u42 42),(R u63 Z3274 63),(R (R Z4804 u86 86) u102 102)⟩,⟨⟨Z581,(R (R (R Z7467 u16 16) u80 80) u128 128),Z581,Z581⟩,(R Z1948 u54 54),Z3547,(R Z4993 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5249 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R u45 Z2297 45),Z3994⟩,⟨⟨Z189,(R Z5523 u102 102),Z189,Z189⟩,Z1382,(R (R Z2652 u20 20) u60 60),(R Z4534 u96 96)⟩,⟨⟨(R Z401 u80 80),(R (R Z7072 u16 16) u80 80),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1821,Z3359,(R Z4849 u96 96)⟩,⟨(R Z616 u80 80),Z2030,Z3614,(R (R Z5064 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5321 u20 20) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1148,(R u63 (R u45 Z2398 45) 63),(R Z4134 u78 78)⟩,⟨⟨Z268,(R (R Z5619 u90 90) u102 102),Z268,Z268⟩,(R (R Z1439 u20 20) u60 60),(R u120 (R u118 Z2870 118) 120),Z4746⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z7299 u16 16) u80 80),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z1838,Z3451,(R Z4915 u78 78)⟩,⟨(R (R Z772 u77 77) u80 80),(R u106 Z2164 106),Z3651,(R (R Z5096 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5368 u20 20) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,(R u49 Z2490 49),(R Z4211 u96 96)⟩,⟨⟨(R u103 Z335 103),(R (R Z6041 u16 16) u80 80),(R u103 Z335 103),(R u103 Z335 103)⟩,(R u29 Z1567 29),(R u124 Z3029 124),Z4772⟩,⟨⟨Z555,(R (R Z7427 u16 16) u80 80),Z555,Z555⟩,Z1860,Z3496,(R (R Z4953 u86 86) u90 90)⟩,⟨(R (R (R Z934 u86 86) u90 90) u114 114),Z2217,Z3756,(R (R Z5138 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5217 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1023,(R u106 Z2270 106),Z3868⟩,⟨⟨(R Z166 u20 20),(R (R (R Z5455 u86 86) u96 96) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,Z1323,(R u113 Z2604 113),(R Z4386 u102 102)⟩,⟨⟨(R Z374 u16 16),(R (R Z6937 u16 16) u80 80),(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R Z1761 u102 102) u114 114),Z3321,(R Z4815 u96 96)⟩,⟨⟨(R Z590 u16 16),(R (R Z7477 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u103 Z2009 103),Z3574,(R Z5006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5262 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1040,(R u109 Z2318 109),Z4030⟩,⟨⟨Z193,(R Z5536 u96 96),Z193,Z193⟩,Z1406,(R u124 (R u120 Z2671 120) 124),(R Z4603 u102 102)⟩,⟨⟨(R Z405 u80 80),(R (R Z7078 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1826,Z3384,(R Z4859 u102 102)⟩,⟨(R (R Z692 u16 16) u30 30),Z2048,Z3618,(R (R Z5074 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5335 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1164,(R u109 Z2421 109),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z5657 u96 96),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,(R u124 Z1459 124),(R u120 (R u118 Z2879 118) 120),(R Z4754 u78 78)⟩,⟨⟨Z522,(R (R Z7305 u16 16) u80 80),Z522,Z522⟩,Z1848,Z3456,(R Z4924 u90 90)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R u106 Z2185 106) u110 110) u122 122),Z3689,(R (R Z5104 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5385 u20 20) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1215,(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R Z4262 u20 20) u90 90)⟩,⟨⟨(R u103 Z342 103),(R Z6597 u128 128),(R u103 Z342 103),(R u103 Z342 103)⟩,(R (R Z1627 u16 16) u30 30),(R Z3051 u127 127),Z4779⟩,⟨⟨Z561,(R (R Z7436 u16 16) u80 80),Z561,Z561⟩,Z1864,Z3503,(R Z4960 u86 86)⟩,⟨(R Z960 u20 20),Z2229,Z3762,(R (R Z5148 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5225,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,Z2277,Z3882⟩,⟨⟨Z178,(R Z5468 u86 86),Z178,Z178⟩,Z1360,(R u113 Z2614 113),(R Z4450 u90 90)⟩,⟨⟨Z382,(R (R Z6942 u16 16) u80 80),Z382,Z382⟩,Z1789,Z3335,(R (R Z4827 u90 90) u96 96)⟩,⟨⟨Z600,(R (R (R Z7488 u16 16) u80 80) u128 128),Z600,Z600⟩,(R u103 Z2016 103),Z3582,Z5042⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5279 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1051 29),(R u45 Z2331 45),(R Z4062 u86 86)⟩,⟨⟨(R u65 Z233 65),(R Z5554 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1410 u89 89),Z2787,(R Z4736 u86 86)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z7117 u128 128),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,Z1830,Z3393,(R Z4904 u78 78)⟩,⟨Z724,(R u103 Z2063 103),Z3633,(R (R (R Z5079 u20 20) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5347 u20 20) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1172,(R Z2457 u16 16),(R (R Z4155 u78 78) u102 102)⟩,⟨⟨Z308,Z5693,Z308,Z308⟩,(R (R (R u29 Z1483 29) u30 30) u61 61),(R u113 Z2933 113),(R Z4758 u78 78)⟩,⟨⟨Z536,(R (R (R Z7410 u16 16) u80 80) u128 128),Z536,Z536⟩,Z1852,Z3464,Z4932⟩,⟨(R u113 (R u65 Z866 65) 113),Z2192,Z3719,(R (R Z5115 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5420 u86 86) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1234 120),(R u49 Z2530 49),(R Z4275 u20 20)⟩,⟨⟨Z347,(R (R Z6785 u16 16) u80 80),Z347,Z347⟩,(R u49 (R u1 Z1669 1) 49),(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R Z4788 u20 20) u96 96)⟩,⟨⟨Z565,(R (R Z7451 u16 16) u80 80),Z565,Z565⟩,Z1870,Z3528,(R Z4968 u96 96)⟩,⟨Z980,Z2237,Z3794,(R Z5178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5236 u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1031,(R u106 Z2283 106),(R Z3978 u78 78)⟩,⟨⟨Z185,(R (R Z5510 u90 90) u96 96),Z185,Z185⟩,Z1374,Z2628,Z4495⟩,⟨⟨Z389,(R (R Z7053 u16 16) u80 80),Z389,Z389⟩,Z1815,Z3352,(R Z4838 u96 96)⟩,⟨⟨(R Z612 u80 80),Z7688,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u103 Z2025 103),Z3594,(R (R Z5060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5314 u20 20) u86 86) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1107,(R u63 (R u45 Z2385 45) 63),(R Z4123 u78 78)⟩,⟨⟨Z261,(R (R Z5602 u90 90) u96 96),Z261,Z261⟩,Z1416,(R u120 (R u103 Z2823 103) 120),(R Z4740 u96 96)⟩,⟨⟨Z476,(R (R (R Z7201 u16 16) u80 80) u128 128),Z476,Z476⟩,Z1834,Z3427,(R (R Z4908 u78 78) u90 90)⟩,⟨(R Z748 u16 16),(R u109 (R u106 Z2110 106) 109),Z3642,(R (R Z5090 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5358 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1195 u85 85) u95 95),(R Z2461 u16 16),(R Z4190 u20 20)⟩,⟨⟨Z328,(R (R Z5720 u96 96) u102 102),Z328,Z328⟩,(R u63 (R u29 Z1557 29) 63),Z2999,(R Z4768 u20 20)⟩,⟨⟨Z545,(R (R Z7421 u16 16) u80 80),Z545,Z545⟩,Z1856,Z3489,(R Z4942 u20 20)⟩,⟨(R Z904 u20 20),Z2199,Z3733,(R (R Z5122 u78 78) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5426 u86 86),Z141,Z141⟩,(R u29 Z1260 29),(R u49 Z2576 49),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨Z357,Z6830,Z357,Z357⟩,(R u113 (R u65 Z1695 65) 113),(R u63 Z3216 63),(R (R Z4800 u86 86) u90 90)⟩,⟨⟨Z573,(R (R Z7462 u16 16) u80 80),Z573,Z573⟩,Z1935,Z3540,(R (R Z4980 u90 90) u96 96)⟩,⟨Z988,Z2242,Z3823,(R (R Z5199 u20 20) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5211 u86 86) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1020,(R (R Z2266 u42 42) u60 60),Z3857⟩,⟨⟨Z163,(R (R Z5443 u86 86) u96 96),Z163,Z163⟩,Z1316,(R u49 Z2588 49),(R Z4370 u90 90)⟩,⟨⟨Z366,(R (R Z6933 u16 16) u80 80),Z366,Z366⟩,Z1735,Z3318,(R Z4807 u86 86)⟩,⟨⟨Z585,(R (R Z7470 u16 16) u80 80),Z585,Z585⟩,(R Z1949 u54 54),Z3564,Z4997⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5253,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R u45 Z2299 45),(R Z4006 u96 96)⟩,⟨⟨Z190,Z5527,Z190,Z190⟩,Z1383,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4535 u96 96)⟩,⟨⟨Z402,(R (R Z7073 u16 16) u80 80),Z402,Z402⟩,Z1822,Z3373,(R (R Z4850 u96 96) u102 102)⟩,⟨(R Z617 u80 80),Z2041,Z3615,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5322 u20 20) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1154,(R u109 (R u103 Z2410 103) 109),(R Z4135 u78 78)⟩,⟨⟨Z270,(R (R Z5620 u90 90) u102 102),Z270,Z270⟩,Z1447,(R u120 Z2872 120),(R Z4751 u78 78)⟩,⟨⟨Z512,(R (R Z7300 u16 16) u80 80),Z512,Z512⟩,Z1845,Z3452,(R Z4916 u78 78)⟩,⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R u106 Z2171 106),Z3671,(R (R Z5097 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5373 u20 20) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1203,(R u49 Z2492 49),Z4235⟩,⟨⟨(R u103 Z336 103),(R (R Z6233 u16 16) u80 80),(R u103 Z336 103),(R u103 Z336 103)⟩,(R u63 (R u29 Z1568 29) 63),(R u124 Z3033 124),(R Z4773 u96 96)⟩,⟨⟨Z557,(R (R Z7432 u16 16) u80 80),Z557,Z557⟩,Z1861,Z3498,(R Z4954 u86 86)⟩,⟨Z936,Z2220,Z3758,(R (R (R Z5139 u78 78) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5222 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1024,(R u124 (R u106 Z2271 106) 124),Z3875⟩,⟨⟨(R Z167 u20 20),(R (R Z5458 u86 86) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,Z1327,(R u113 Z2605 113),Z4402⟩,⟨⟨(R Z375 u16 16),(R (R Z6938 u16 16) u80 80),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1765,Z3323,(R Z4817 u102 102)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u103 Z2010 103),Z3575,(R Z5007 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5263 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1041,(R u109 Z2319 109),Z4031⟩,⟨⟨Z194,(R Z5537 u96 96),Z194,Z194⟩,(R (R Z1407 u89 89) u95 95),(R u124 (R u120 Z2672 120) 124),Z4675⟩,⟨⟨(R u1 Z408 1),(R (R Z7080 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1827,Z3385,(R Z4870 u102 102)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z2053 u39 39) u56 56),Z3619,(R (R (R Z5075 u20 20) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5341 u20 20) u90 90) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1167,(R u109 (R u103 Z2423 103) 109),(R (R Z4147 u78 78) u96 96)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z5658 u96 96),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,(R (R Z1460 u90 90) u96 96),(R u120 (R u118 Z2882 118) 120),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨Z524,(R (R Z7400 u16 16) u80 80),Z524,Z524⟩,Z1849,Z3460,Z4925⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R u106 Z2187 106) u110 110) u122 122),Z3690,(R Z5105 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5403 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1224 u20 20) u56 56),(R u49 Z2524 49),(R Z4266 u20 20)⟩,⟨⟨(R u103 Z344 103),(R Z6625 u128 128),(R u103 Z344 103),(R u103 Z344 103)⟩,(R Z1628 u30 30),(R u124 Z3086 124),(R (R Z4784 u20 20) u86 86)⟩,⟨⟨Z562,(R (R Z7438 u16 16) u80 80),Z562,Z562⟩,Z1866,Z3505,(R Z4961 u86 86)⟩,⟨Z967,Z2232,Z3763,(R Z5152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5226 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,(R u124 Z2278 124),Z3883⟩,⟨⟨Z181,(R (R Z5475 u86 86) u102 102),Z181,Z181⟩,Z1362,(R u113 Z2615 113),(R Z4451 u90 90)⟩,⟨⟨Z383,(R (R (R Z6943 u16 16) u80 80) u122 122),Z383,Z383⟩,(R u103 Z1796 103),Z3337,(R (R Z4829 u90 90) u102 102)⟩,⟨⟨Z605,(R (R Z7565 u122 122) u128 128),Z605,Z605⟩,(R u103 Z2021 103),Z3585,(R (R Z5057 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5280 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1096,(R u45 Z2333 45),(R Z4078 u96 96)⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5572,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,(R (R Z1412 u89 89) u95 95),(R (R Z2810 u39 39) u56 56),Z4737⟩,⟨⟨Z459,(R (R Z7188 u16 16) u80 80),Z459,Z459⟩,Z1831,Z3395,(R (R Z4905 u20 20) u78 78)⟩,⟨(R Z745 u16 16),(R u120 (R u103 Z2064 103) 120),Z3637,(R (R Z5083 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5352 u20 20) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,(R Z2458 u16 16),(R Z4167 u78 78)⟩,⟨⟨Z314,(R (R Z5708 u96 96) u102 102),Z314,Z314⟩,(R u29 Z1554 29),(R (R (R Z2942 u89 89) u122 122) u125 125),(R (R Z4759 u78 78) u102 102)⟩,⟨⟨Z541,(R (R Z7412 u16 16) u80 80),Z541,Z541⟩,Z1853,Z3465,(R (R Z4937 u20 20) u86 86)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2193,Z3722,(R (R (R Z5116 u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5421 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1237 120),(R u49 Z2531 49),(R Z4294 u20 20)⟩,⟨⟨Z353,(R (R Z6791 u16 16) u80 80),Z353,Z353⟩,(R u49 (R u1 Z1675 1) 49),(R (R u124 (R Z3101 u122 122) 124) u128 128),(R Z4789 u20 20)⟩,⟨⟨Z567,(R (R (R Z7452 u16 16) u80 80) u128 128),Z567,Z567⟩,Z1871,Z3531,(R Z4970 u102 102)⟩,⟨Z983,Z2238,Z3795,(R (R Z5193 u20 20) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5238 u90 90) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u124 (R u106 Z2284 106) 124),(R Z3979 u78 78)⟩,⟨⟨Z186,(R (R Z5512 u90 90) u102 102),Z186,Z186⟩,Z1376,(R (R Z2649 u56 56) u60 60),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨Z391,(R (R Z7068 u16 16) u80 80),Z391,Z391⟩,Z1818,Z3353,(R Z4840 u102 102)⟩,⟨⟨(R Z613 u80 80),Z7691,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u103 Z2026 103),Z3595,(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5316 u20 20) u86 86) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1116 u30 30),(R u45 Z2386 45),(R (R Z4126 u20 20) u78 78)⟩,⟨⟨Z262,(R (R Z5603 u90 90) u96 96),Z262,Z262⟩,Z1419,(R u103 Z2832 103),Z4741⟩,⟨⟨(R Z483 u42 42),(R (R Z7295 u16 16) u80 80),(R Z483 u42 42),(R Z483 u42 42)⟩,Z1835,Z3430,(R Z4909 u78 78)⟩,⟨Z750,(R u109 (R u106 Z2115 106) 109),Z3644,(R (R (R Z5091 u78 78) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5363 u20 20) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1196 u85 85) u95 95),(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z4194 u86 86)⟩,⟨⟨Z329,(R Z5738 u96 96),Z329,Z329⟩,(R u29 Z1564 29),(R u63 Z3018 63),(R Z4769 u86 86)⟩,⟨⟨Z547,(R (R (R Z7422 u16 16) u80 80) u128 128),Z547,Z547⟩,Z1857,Z3491,(R (R Z4943 u20 20) u102 102)⟩,⟨(R Z906 u20 20),Z2210,Z3735,(R (R Z5127 u78 78) u96 96)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5432 u86 86) u90 90) u96 96),Z146,Z146⟩,(R u29 Z1261 29),(R u49 Z2578 49),(R (R Z4327 u86 86) u96 96)⟩,⟨⟨Z359,Z6833,Z359,Z359⟩,(R u113 (R u65 Z1701 65) 113),(R u63 (R Z3234 u61 61) 63),(R Z4801 u86 86)⟩,⟨⟨Z574,(R (R Z7464 u16 16) u80 80),Z574,Z574⟩,Z1937,Z3542,(R (R Z4982 u90 90) u102 102)⟩,⟨Z1016,Z2247,Z3825,(R Z5203 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17938 ok17938)
