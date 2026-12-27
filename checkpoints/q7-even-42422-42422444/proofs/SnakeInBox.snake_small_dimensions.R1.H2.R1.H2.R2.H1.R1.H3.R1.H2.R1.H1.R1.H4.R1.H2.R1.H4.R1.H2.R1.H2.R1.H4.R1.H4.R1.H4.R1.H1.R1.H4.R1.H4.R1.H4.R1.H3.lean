import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s29521 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828887084204043) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 9150548929844295155764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707800064226900869260) (lf 1130496975696117792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 7674755353052736733222) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1144040757645852683) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 9150539925943575281722) (lf 3691421747) (lf 3691421747)) (node (lf 16711868629) (lf 1103503967784779846) (lf 16711868629) (lf 16711868629)) (lf 991329)) (node (node (lf 1253401) (lf 9371972893730832941080) (lf 1253401) (lf 1253401)) (node (lf 1414164371814629418) (lf 9372062998708729348180) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 6272640659568023879692) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 8117414157133615939724) (lf 9371756731943835041836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953940565911115702276) (lf 1130504670667014152) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1621361843598311524) (lf 8191264177221939052564) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3318163))) (node (node (node (lf 1597587) (lf 1144013269854748683) (lf 1597587) (lf 1597587)) (node (lf 12349374600) (lf 9371981916323250487348) (lf 12349374600) (lf 12349374600)) (node (lf 1513262256791076880) (lf 1130496976098770982) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 909835981346619440) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731785) (lf 8264916047727113371672) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112869908) (lf 9371972912422530613306) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1117015867253227672) (lf 7453115184498247565320) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3293449)) (node (node (lf 101715094462613) (lf 7822230220953321111580) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548469) (lf 9371981935014948159574) (lf 1548469) (lf 1548469)) (node (lf 7181492323) (lf 828739304229896204) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 1297054836503805968) (lf 8265105209906579554348) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 98531217821735768159698950) (lf 1130512367516958732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 8781541974282720559126) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506539))) (node (node (node (lf 10000375941) (lf 1026932871938015243) (lf 10000375941) (lf 10000375941)) (node (lf 128655344099490) (lf 9150503894947532996662) (lf 128655344099490) (lf 128655344099490)) (node (lf 14698602707) (lf 1130525563669954602) (lf 14698602707) (lf 14698602707)) (node (lf 136905708437688) (lf 8191291228506517274698) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161207443) (lf 9150404799263056248856) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8412724216084984234060) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 7674728314962298044424) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277079)) (node (node (lf 12550643867) (lf 8265060165114212745244) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 8486529217773582450784) (lf 1564855) (lf 1564855)) (node (lf 1603338648727339044) (lf 6051252713483388846100) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3260743)) (node (node (lf 11476967587) (lf 9150620983040286703660) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 1130491477466808342) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943847) (lf 828750299346173984) (lf 16040943847) (lf 16040943847)) (lf 3473785))) (node (node (node (lf 1188963496839159814) (lf 1117010363385823243) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3288719403) (lf 8412724203990356328502) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 1130511271360757822) (lf 1761367) (lf 1761367)) (lf 8523735135)) (node (node (lf 7822122132367603810436) (lf 8043744270026546003992) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279119897) (lf 9371909876321398472788) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825498701915) (lf 666609717644263436) (lf 69825498701915) (lf 69825498701915)) (lf 3277089)) (node (node (lf 1279039888305635348) (lf 8634085118581622439964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 9371999958209550696550) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 909808493555744788) (lf 131407143526599) (lf 131407143526599)) (lf 3375445)) (node (node (lf 15369281699) (lf 8043699249423435006004) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 134700241584150) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 7453376408669798318116) (lf 679987) (lf 679987)) (lf 1026904284635267083)))) (node (node (node (node (lf 286727) (lf 1144008871808172043) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 9150566944242804670516) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 1103490771094913056) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 93465468076074) (lf 2007253) (lf 2007253))) (node (node (lf 112161729912964) (lf 6346382606463792283672) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282405043) (lf 9150548933142830039098) (lf 12282405043) (lf 12282405043)) (node (lf 2040023) (lf 1103496271471706186) (lf 2040023) (lf 2040023)) (lf 3227907)) (node (node (lf 18143619768329) (lf 9371999915328597213208) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 9150566962934502342742) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510223393) (lf 747674510937079820) (lf 6510223393) (lf 6510223393)) (lf 3326257)) (node (node (lf 1319063) (lf 9150404810258172526636) (lf 1319063) (lf 1319063)) (node (lf 125908377182403) (lf 1103490769484300296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 6051252714582900473878) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375461))) (node (node (node (lf 872488965) (lf 981884780365135883) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 7527109351664846848054) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206733) (lf 1130507971215212582) (lf 15101206733) (lf 15101206733)) (node (lf 16712130743) (lf 7674737348549831868472) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 6862999526919656341528) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 9371999934020294885434) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275530) (lf 6789068426640514777096) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244301)) (node (node (lf 10805780629) (lf 8486313007608072929308) (lf 10805780629) (lf 10805780629)) (node (lf 12685058205) (lf 8412724223781565628506) (lf 12685058205) (lf 12685058205)) (node (lf 15369789635) (lf 891789699013197836) (lf 15369789635) (lf 15369789635)) (lf 3162431)) (node (node (lf 1319069) (lf 8265123224305089069100) (lf 1319069) (lf 1319069)) (node (lf 126458200121538) (lf 1130488178797658132) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726093) (lf 6789149501329412243482) (lf 15906726093) (lf 15906726093)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 963886874261880843) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 9150539923744552026166) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 134703328297008) (lf 14698569875) (lf 14698569875)) (lf 2056379)) (node (node (lf 46731190542357) (lf 9150422813661565763608) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 9371954907919625748556) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853197) (lf 5903624713299868942348) (lf 14832853197) (lf 14832853197)) (lf 3522841)) (node (node (lf 120409073885339) (lf 8265096193911231774748) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 8634112177562782056544) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 738671705970737172) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195211)) (node (node (lf 12013854883) (lf 9372062976718496792620) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1103475377260806166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654017663206) (lf 936836690403262496) (lf 139654017663206) (lf 139654017663206)) (lf 3416479))) (node (node (node (lf 221195) (lf 1117012562409111563) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 9371954895824997842998) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 1130517868430622782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14093884494345342271550)) (node (node (lf 7822230220957885309060) (lf 9150548914451132366872) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 9371927890719907987540) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 675616916899020812) (lf 69825364451415) (lf 69825364451415)) (lf 3227943)) (node (node (lf 88521223397525) (lf 9371972895929856196636) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 1103463281693196296) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 8191183112428646236180) (lf 135805726941351) (lf 135805726941351)) (lf 3490133)) (node (node (lf 11611185285) (lf 9150503893848021368884) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920055308) (lf 1130494776270176282) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007267) (lf 828753594659766310) (lf 2007267) (lf 2007267)) (lf 810733698323546123)))) (node (node (node (node (lf 286739) (lf 954862082686615563) (lf 286739) (lf 286739)) (node (lf 12416508069) (lf 8634085131775761973300) (lf 12416508069) (lf 12416508069)) (node (lf 6375989323) (lf 1103503965234642976) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7453340383171314171946) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 8264843990133075312664) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 9150566947541339553850) (lf 12550856883) (lf 12550856883)) (node (lf 15101239449) (lf 1130525566220091472) (lf 15101239449) (lf 15101239449)) (lf 3416479)) (node (node (lf 31338296188949) (lf 7822194192156302082076) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227824150620029098) (lf 8634085150467459645526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025113761) (lf 7305676342096147333132) (lf 123710025113761) (lf 123710025113761)) (lf 3473717)) (node (node (lf 1564827) (lf 9371783753541599313964) (lf 1564827) (lf 1564827)) (node (lf 15369543813) (lf 1130525561388253192) (lf 15369543813) (lf 15369543813)) (node (lf 131407546245323) (lf 747680008495218710) (lf 131407546245323) (lf 131407546245323)) (lf 3506533))) (node (node (node (lf 1409392645) (lf 1144014369366392843) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 8633913996089433210934) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 1130525563401519142) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 7674737351848366751806) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 8486313005409049673752) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 9371900864724097204300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765570287405265141786) (lf 6051207670890045292552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211535)) (node (node (lf 12416458905) (lf 7527091322972686172188) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705591) (lf 9371954915616207143002) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 8781559983183671934988) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 10805813401) (lf 8412724198492798189612) (lf 10805813401) (lf 10805813401)) (node (lf 14027382921) (lf 1103489670777962516) (lf 14027382921) (lf 14027382921)) (node (lf 1941677) (lf 7305739400187512029210) (lf 1941677) (lf 1941677)) (lf 3473779))) (node (node (node (lf 188423) (lf 1035944469373550603) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 8486466144289054965814) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647124) (lf 138002265882672) (lf 186922681647124) (lf 186922681647124)) (lf 2007277)) (node (node (lf 99516339626131) (lf 9150503878454858579992) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 9150621000632472748108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 666609713886167052) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 120409073868947) (lf 9150539909450900865052) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752224440) (lf 9371999954911015813216) (lf 12752224440) (lf 12752224440)) (node (lf 1099008066820014244) (lf 738671709728833556) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457357)) (node (node (lf 8338730055520019054755) (lf 8412535051706494795828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128656552321218) (lf 1130504671606538262) (lf 128656552321218) (lf 128656552321218)) (node (lf 15973843152) (lf 6789167521225479897124) (lf 15973843152) (lf 15973843152)) (lf 774702701744422923))) (node (node (node (lf 42333143965709) (lf 1117015860944044043) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468967) (lf 9150620988537844842550) (lf 7449468967) (lf 7449468967)) (node (lf 14967038151) (lf 1130534361105285182) (lf 14967038151) (lf 14967038151)) (lf 140203773386943)) (node (node (lf 10256632912558071889926) (lf 9150566928849641881624) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622745) (lf 9150593983432754987092) (lf 12416622745) (lf 12416622745)) (node (lf 15101321435) (lf 7453178237092054122508) (lf 15101321435) (lf 15101321435)) (lf 3162411)) (node (node (lf 88521223348365) (lf 9371999917527620468764) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 1103469878763061256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846502) (lf 7453340371076686266388) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424599)) (node (node (lf 15369281669) (lf 8486457135990288580660) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849485) (lf 1103490770692259866) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 7453313359374526644262) (lf 2023651) (lf 2023651)) (lf 963856087935844363)))) (node (node (node (node (lf 1204357) (lf 1026919677798285323) (lf 1204357) (lf 1204357)) (node (lf 101166211170440) (lf 9150611980239078457396) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449862223) (lf 137999715532836) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 8191264189316566958122) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 9371648634557661675544) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 8634085135074296856634) (lf 12550824083) (lf 12550824083)) (node (lf 2040033) (lf 134705073422430) (lf 2040033) (lf 2040033)) (lf 3178761)) (node (node (lf 10330428900450345598996) (lf 9150359765465805717532) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548475) (lf 9150611998930776129622) (lf 1548475) (lf 1548475)) (node (lf 1859683) (lf 8781415867995595816972) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 1827007) (lf 9371864818334892130348) (lf 1827007) (lf 1827007)) (node (lf 1630279) (lf 1103475376589717516) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 8191183113528157863958) (lf 131407411765419) (lf 131407411765419)) (lf 3359083))) (node (node (node (lf 4630814725) (lf 1035930175722176523) (lf 4630814725) (lf 4630814725)) (node (lf 102266125508770) (lf 8265060179407863906358) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430150867) (lf 1103490771766001706) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 8191264204709729747014) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 7822239225953552613400) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 9371909871923351961676) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 6789149491433807593480) (lf 120410684874907) (lf 120410684874907)) (lf 3326223)) (node (node (lf 10404224881745549475850) (lf 8633895967397272535068) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1432213954964668462) (lf 9371981937213971415130) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1876069) (lf 6789077440436839301140) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 2617548835) (lf 9371954890327439704108) (lf 2617548835) (lf 2617548835)) (node (lf 1613961) (lf 134700107366420) (lf 1613961) (lf 1613961)) (node (lf 1957999) (lf 8781587012478017601562) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 9739988966106397196292) (lf 981902372551442443) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062952877763674276) (lf 8412697182392592056374) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832804037) (lf 16845176880) (lf 14832804037) (lf 14832804037)) (lf 1941693)) (node (node (lf 99516339626117) (lf 8412670144302153367576) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 9372062994310682837068) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 7305577262904345001996) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522845)) (node (node (lf 18143888236557) (lf 8412697168098940895260) (lf 18143888236557) (lf 18143888236557)) (node (lf 12617973920) (lf 9150639028225121796196) (lf 12617973920) (lf 12617973920)) (node (lf 61029942616103) (lf 747678908983590932) (lf 61029942616103) (lf 61029942616103)) (lf 3211601)) (node (node (lf 55528894275589) (lf 7527109350565335220276) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 1130512368188047382) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 7305739405685070168100) (lf 974931) (lf 974931)) (lf 954846689523597323))) (node (node (node (lf 42334217805837) (lf 1117018059967332363) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369121227842879504) (lf 9372062982216054931510) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16577650839) (lf 1103492972668338246) (lf 16577650839) (lf 16577650839)) (lf 1148555359906676926)) (node (node (lf 12282175639) (lf 8634085116382599184408) (lf 12282175639) (lf 12282175639)) (node (lf 2039993) (lf 9150621005030519259220) (lf 2039993) (lf 2039993)) (node (lf 14967070935) (lf 8191075021639542636556) (lf 14967070935) (lf 14967070935)) (lf 3440941)) (node (node (lf 121506572181645) (lf 8264952087519248678956) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 1130496974085505032) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 8191237155624174780436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 1368103) (lf 8043744285419708792884) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 1103503964831989786) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056403) (lf 8781478932684030279718) (lf 2056403) (lf 2056403)) (lf 1116978477548142603))))) (node (node (node (node (node (lf 155653) (lf 1008900880973791243) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 9371909858729212428340) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854107422429315212) (lf 134700912214048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 936839988938145830) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552966797) (lf 1117021358502264843) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 8043744288718243676218) (lf 3959857203) (lf 3959857203)) (node (lf 1843415) (lf 1130525565549002822) (lf 1843415) (lf 1843415)) (lf 3162371)) (node (node (lf 18143619768341) (lf 9150620972045170425880) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629402) (lf 8265123247394833252438) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338129) (lf 6789149493632830849036) (lf 6510338129) (lf 6510338129)) (lf 3244337)) (node (node (lf 8117414155484147122316) (lf 7527091331768779194412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295802051) (lf 1103486371437723656) (lf 14295802051) (lf 14295802051)) (node (lf 197920146923622) (lf 936830093333495828) (lf 197920146923622) (lf 197920146923622)) (lf 3440993))) (node (node (node (lf 1597603) (lf 837769590141796363) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 9150639001836842729524) (lf 1400875) (lf 1400875)) (node (lf 1513262256791060496) (lf 137999849750566) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 17114800375) (lf 1071965570347876400) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473609) (lf 8633850929201975492632) (lf 3288473609) (lf 3288473609)) (node (lf 1387137825643986964) (lf 9150620990736868098106) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 7674476113383164837896) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 10268893333) (lf 7896017197248293535772) (lf 10268893333) (lf 10268893333)) (node (lf 1548461) (lf 9150639020528540401750) (lf 1548461) (lf 1548461)) (node (lf 6913024035) (lf 8781478918390379118604) (lf 6913024035) (lf 6913024035)) (lf 3473723)) (node (node (lf 10625756950164750401552) (lf 8486466138791496826924) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15503777987) (lf 1130517865075179532) (lf 15503777987) (lf 15503777987)) (node (lf 9224435015574619766954) (lf 7674755344256643710998) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539307))) (node (node (node (lf 11074117765) (lf 1035940071326973963) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9371864823832450269238) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 138000118644778) (lf 14430134467) (lf 14430134467)) (node (lf 2089211) (lf 936859780147445834) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 9371765728147973521432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8486511192379956658252) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 7674755336560062316552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293463)) (node (node (lf 14698127515) (lf 9150503880653881835548) (lf 14698127515) (lf 14698127515)) (node (lf 17114325175) (lf 8634103170363527299168) (lf 17114325175) (lf 17114325175)) (node (lf 1603336999258325028) (lf 6789122476433113088020) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293511)) (node (node (lf 12013838499) (lf 9371981911925203976236) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 1130493676490096662) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114718443) (lf 8191237162221244547104) (lf 17114718443) (lf 17114718443)) (lf 3539321))) (node (node (node (lf 1122437) (lf 1008926169741606923) (lf 1122437) (lf 1122437)) (node (lf 3288719399) (lf 8486511180285328752694) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 1103490773108179006) (lf 47834326425623) (lf 47834326425623)) (lf 8523735103)) (node (node (lf 7822230220957885309074) (lf 8265105198911463276568) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 8265123246295321624660) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701911) (lf 8781316788803793485836) (lf 69825498701911) (lf 69825498701911)) (lf 3326241)) (node (node (lf 1279039888305635340) (lf 9150593952646429409308) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 9372063008604333998182) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 7231952420594004721684) (lf 131407143526567) (lf 131407143526567)) (lf 3391829)) (node (node (lf 125905692565667) (lf 8265060178308352278580) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104516) (lf 137998776467478) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1666396739890462770) (lf 936838889426518052) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116976278524854279)))) (node (node (node (node (lf 155659) (lf 819754091852234763) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 9371927873127721943092) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 1130512368859136032) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 7305739408983605051434) (lf 2007221) (lf 2007221))) (node (node (lf 112161730035853) (lf 6641530511643681980440) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550840499) (lf 8265123232001670463546) (lf 12550840499) (lf 12550840499)) (node (lf 1761433) (lf 1130517869235929162) (lf 1761433) (lf 1761433)) (lf 3252619)) (node (node (lf 31338296188951) (lf 9372062965723380514840) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015911276699) (lf 9371927891819419615318) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457250336) (lf 8781397853597086302220) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375413)) (node (node (lf 1564833) (lf 9371765739143089799212) (lf 1564833) (lf 1564833)) (node (lf 14295867589) (lf 1130512367248523272) (lf 14295867589) (lf 14295867589)) (node (lf 1630363545429098538) (lf 6789122477532624715798) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391845))) (node (node (node (lf 1409359877) (lf 1008906378532012043) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 7896044233139708969014) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843409) (lf 1130512369261789222) (lf 1843409) (lf 1843409)) (node (lf 17114783975) (lf 7674755362948341383224) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 7527082313574408159256) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 9372062984415078187066) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558297154224275482) (lf 7010429355525432049672) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260685)) (node (node (lf 10268876937) (lf 9150395794262824747036) (lf 10268876937) (lf 10268876937)) (node (lf 12684992669) (lf 8486511200076538052698) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 8781541968785162420236) (lf 15369789603) (lf 15369789603)) (lf 3211583)) (node (node (lf 15100813469) (lf 8412697176895033917484) (lf 15100813469) (lf 15100813469)) (node (lf 14027382981) (lf 1103472078591655956) (lf 14027382981) (lf 14027382981)) (node (lf 15906726061) (lf 7674593216869081333786) (lf 15906726061) (lf 15906726061)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 981901273039798283) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 9371900852629469298742) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 138001863180336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056429)) (node (node (lf 46732801155093) (lf 9371783742546483036184) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 8486529206778466173004) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 6051198665889813790732) (lf 14832853149) (lf 14832853149)) (lf 3162395)) (node (node (lf 12550627475) (lf 8412670146501176623132) (lf 12550627475) (lf 12550627475)) (node (lf 17114325175) (lf 9150621011627589025888) (lf 17114325175) (lf 17114325175)) (node (lf 1099008066820260004) (lf 7010501419716539875348) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244363)) (node (node (lf 15235080355) (lf 7527091336166825705524) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 1130496975025029142) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040960209) (lf 8781587015776552484896) (lf 16040960209) (lf 16040960209)) (lf 3359103))) (node (node (node (lf 352267) (lf 1026943867054456843) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 8486529194683838267446) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 1103503967247908926) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 140204310388959)) (node (node (lf 1237015) (lf 9371909843336049639448) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 8412724220483030745172) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418639) (lf 6051225687487578062860) (lf 69825364418639) (lf 69825364418639)) (lf 3260711)) (node (node (lf 88521223397517) (lf 9150620974244193681436) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 1103464381204840456) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 828743702276407316) (lf 131407143297191) (lf 131407143297191)) (lf 3539285)) (node (node (lf 15369347237) (lf 9371864822732938641460) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 1130496975293464602) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 7010591501604692099110) (lf 2007251) (lf 2007251)) (lf 819740897712504843)))) (node (node (node (node (lf 548883) (lf 963869282075574283) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 9150593965840568942644) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 1130525562998865952) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7453376411968333201450) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 8412417942723020161048) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 9371927876426256826426) (lf 12282388643) (lf 12282388643)) (node (lf 2040021) (lf 134704133898320) (lf 2040021) (lf 2040021)) (lf 3449251)) (node (node (lf 31337759285257) (lf 7895981168451274506268) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 9150593984532266614870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304993) (lf 7453250294686092181516) (lf 15101304993) (lf 15101304993)) (lf 3506485)) (node (node (lf 1826971) (lf 8265060173910305767468) (lf 1826971) (lf 1826971)) (node (lf 125908377247941) (lf 137997836943368) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407546245291) (lf 7305676347593705472022) (lf 131407546245291) (lf 131407546245291)) (lf 3539301))) (node (node (node (lf 2483134469) (lf 954865381221548043) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 9150422830154240180278) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 138000118186026) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 8191264200311683235902) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 9150395792063801491480) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 8265105227498765598796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439179) (lf 6789077433839769534472) (lf 121510733439179) (lf 121510733439179)) (lf 3244303)) (node (node (lf 6789122479188201341064) (lf 7822239228152575868956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216672815) (lf 9150612001129799385178) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772442819) (lf 1071933684510949388) (lf 15772442819) (lf 15772442819)) (lf 3547567)) (node (node (lf 15100813469) (lf 8486511174787770613804) (lf 15100813469) (lf 15100813469)) (node (lf 1630345) (lf 1103490770289606676) (lf 1630345) (lf 1630345)) (node (lf 15906676941) (lf 7453376403172240179226) (lf 15906676941) (lf 15906676941)) (lf 3506547))) (node (node (node (lf 319495) (lf 1053958868151468043) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 9150548930943806783542) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531270608053633044) (lf 138002668585008) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007261)) (node (node (lf 117108525670547) (lf 9371864807339775852568) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 9371981929517390020684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 6789068428839538032652) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 981886983818403986) (lf 9371900838335818137628) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104466222612640) (lf 9372063005305799114848) (lf 104466222612640) (lf 104466222612640)) (node (lf 1892455) (lf 6789149498030877360148) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 1351717) (lf 8486322028001467220020) (lf 1351717) (lf 1351717)) (node (lf 128657491853515) (lf 1103486372377247766) (lf 128657491853515) (lf 128657491853515)) (node (lf 1949904) (lf 7453250307880231714852) (lf 1949904) (lf 1949904)) (lf 819738698689216523))) (node (node (node (lf 42334217707533) (lf 1144037459110920203) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600047) (lf 9371981917422762115126) (lf 7449600047) (lf 7449600047)) (node (lf 14967038103) (lf 1103490773510832196) (lf 14967038103) (lf 14967038103)) (lf 1148555360443678942)) (node (node (lf 10256777027746147745798) (lf 9371927857734559154200) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 9371954912317672259668) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 693631315408535564) (lf 140202833862871) (lf 140202833862871)) (lf 3195179)) (node (node (lf 103914654638221) (lf 9372062967922403770396) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 1130491476527284232) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 7674701299961603538964) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490135)) (node (node (lf 125905692565637) (lf 8634031088580233429044) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 1130512368456482842) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 7674674288259443916838) (lf 2023635) (lf 2023635)) (lf 1008892084880637963)))) (node (node (node (node (lf 1335429) (lf 1035926877187244043) (lf 1335429) (lf 1335429)) (node (lf 12349391012) (lf 9371972909123995729972) (lf 12349391012) (lf 12349391012)) (node (lf 1712209) (lf 1130507971080994852) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 909820590197129258) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 6641602569237720039448) (lf 2214731789) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 9150593969139103825978) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843353) (lf 1130534363252768862) (lf 1843353) (lf 1843353)) (lf 3211529)) (node (node (lf 10330428896601853558792) (lf 9371720694350722990108) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685107381) (lf 9371972927815693402198) (lf 12685107381) (lf 12685107381)) (node (lf 6913040483) (lf 999876089398820876) (lf 6913040483) (lf 6913040483)) (lf 3424567)) (node (node (lf 999903581619568790) (lf 8265096202707324796972) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12027664488512300269574) (lf 137998104920076) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 129207851638955) (lf 7453376400973216923670) (lf 129207851638955) (lf 129207851638955)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 1053944574500093963) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575394) (lf 8412634131997808754742) (lf 128654404575394) (lf 128654404575394)) (node (lf 14698586323) (lf 1130512369530224682) (lf 14698586323) (lf 14698586323)) (node (lf 8121032761) (lf 8781560015069509140550) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161191059) (lf 8264961083723387158552) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 8265123241897275113548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 7453250292487068925960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157)) (node (node (lf 10404368996933625331722) (lf 9150404801462079504412) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12819325111) (lf 9150639022727563657306) (lf 12819325111) (lf 12819325111)) (node (lf 57731139264581) (lf 7674521155976508391444) (lf 57731139264581) (lf 57731139264581)) (lf 3162439)) (node (node (lf 2886000675) (lf 8634103141776224976940) (lf 2886000675) (lf 2886000675)) (node (lf 1712265) (lf 137998642249748) (lf 1712265) (lf 1712265)) (node (lf 69826438324327) (lf 6789149504627947126816) (lf 69826438324327) (lf 69826438324327)) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 1008923970718318603) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062944631225090188) (lf 8486484158687564480566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832803989) (lf 138004682096688) (lf 14832803989) (lf 14832803989)) (lf 1810621)) (node (node (lf 117108525670533) (lf 8486457120597125791768) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 8043744303011894837332) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 9371999957110039068772) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 765693303735009300) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 10773348923200854310916) (lf 8264979113515059462196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 1130514567211335702) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 7674674287159932289060) (lf 974899) (lf 974899)) (lf 963853888912556043))) (node (node (node (lf 80999653353768227677749252) (lf 1144039658134208523) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 167129056133136) (lf 8265060181606887161914) (lf 167129056133136) (lf 167129056133136)) (node (lf 9076798001593970114710) (lf 1130514570432561222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9408965512754617893054)) (node (node (lf 118209782161559) (lf 9150593950447406153752) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 9371981933915436531796) (lf 16711622809) (lf 16711622809)) (node (lf 17114587355) (lf 6272631652368769122316) (lf 17114587355) (lf 17114587355)) (lf 3457325)) (node (node (lf 6936696433977169445004) (lf 8412526040109193527340) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953868503918561476612) (lf 134699301601288) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66527500755045) (lf 8781532965983954173972) (lf 66527500755045) (lf 66527500755045)) (lf 3473755)) (node (node (lf 56628540203047) (lf 8265105214304626065460) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 1130525562596212762) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 7674728331454972461094) (lf 2056371) (lf 2056371)) (lf 1144000075715018763))))) (node (node (node (node (node (lf 286725) (lf 1053936877918584843) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 8265123228703135580212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898083468) (lf 137999447097376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 828755793683021866) (lf 2040053) (lf 2040053))) (node (node (lf 94568470126724) (lf 1144042956669141003) (lf 94568470126724) (lf 94568470126724)) (node (lf 3959873587) (lf 8265105217603160948794) (lf 3959873587) (lf 3959873587)) (node (lf 16711950551) (lf 134703462809670) (lf 16711950551) (lf 16711950551)) (lf 3187075)) (node (node (lf 13745439023113) (lf 9371981900930087698456) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814563866) (lf 8412697199984778100822) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332689952801) (lf 7305658327697637818380) (lf 53332689952801) (lf 53332689952801)) (lf 3260721)) (node (node (lf 8117414157133615890572) (lf 8264961094718503436332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15369543875) (lf 1130507969201946632) (lf 15369543875) (lf 15369543875)) (node (lf 1925227) (lf 8781587009179482718228) (lf 1925227) (lf 1925227)) (lf 3490145))) (node (node (node (lf 106663500726404) (lf 954863182198259723) (lf 106663500726404) (lf 106663500726404)) (node (lf 32438613270563) (lf 9371999930721760002100) (lf 32438613270563) (lf 32438613270563)) (node (lf 15101206733) (lf 1103483074916057126) (lf 15101206733) (lf 15101206733)) (node (lf 16712130791) (lf 7674728341350577111096) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 9150359763266782461976) (lf 5435957257) (lf 5435957257)) (node (lf 1387139475112755220) (lf 9371981919621785370682) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232909840411) (lf 5534689829625983565832) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 10805780631) (lf 8264952078723155656732) (lf 10805780631) (lf 10805780631)) (node (lf 1548445) (lf 9371999949413457674326) (lf 1548445) (lf 1548445)) (node (lf 15504023779) (lf 7453340366678639755276) (lf 15504023779) (lf 15504023779)) (lf 3506491)) (node (node (lf 1297089471455625232) (lf 9150548925446248644652) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15503909063) (lf 1103503963892465676) (lf 15503909063) (lf 15503909063)) (node (lf 1941739) (lf 8191264178321450680342) (lf 1941739) (lf 1941739)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 1053954470104891403) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 8043735279319965663286) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 1130534359763107882) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 8781587038866296668234) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 8264979098121896673304) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 8634085144969901506636) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 5534689831825006821388) (lf 15101305051) (lf 15101305051)) (lf 3326231)) (node (node (lf 102814874558611) (lf 9371864809538799108124) (lf 102814874558611) (lf 102814874558611)) (node (lf 2089151) (lf 9150612004428334268512) (lf 2089151) (lf 2089151)) (node (lf 1603338648727093284) (lf 7453205263087864905748) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342663)) (node (node (lf 15235063971) (lf 9150638997438796218412) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1103473178237517846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718439) (lf 7453376406470775062560) (lf 17114718439) (lf 17114718439)) (lf 3187075))) (node (node (node (lf 1253513) (lf 1026940568519524363) (lf 1253513) (lf 1253513)) (node (lf 4228259887) (lf 8634085132875273601078) (lf 4228259887) (lf 4228259887)) (node (lf 65427317907527) (lf 1130512370872401982) (lf 65427317907527) (lf 65427317907527)) (lf 8523604031)) (node (node (lf 7822230218758660702340) (lf 8412679151501408124952) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 8412697198885266473044) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701903) (lf 7231799293808627335180) (lf 69825498701903) (lf 69825498701903)) (lf 3227941)) (node (node (lf 1279038238836817932) (lf 9371954881531346681884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 9372063010803357253738) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 7305739396888977145876) (lf 127008828350631) (lf 127008828350631)) (lf 3424597)) (node (node (lf 125906229436579) (lf 8486421107193269551156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495239061920104460) (lf 1130534358420930582) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023669) (lf 6789167522324991524902) (lf 2023669) (lf 2023669)) (lf 1116976278524854283)))) (node (node (node (node (lf 286731) (lf 837768490630152203) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 8412724202890844700724) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 1130514567882424352) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 7674674290458467172394) (lf 2023543) (lf 2023543))) (node (node (lf 918828892453707908) (lf 6715317487938654404632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170915) (lf 8412697184591615311930) (lf 12148170915) (lf 12148170915)) (node (lf 16711868569) (lf 1130525565817438282) (lf 16711868569) (lf 16711868569)) (lf 3318163)) (node (node (lf 31337759301641) (lf 6641602571436743295004) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911211163) (lf 8412724221582542372950) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212113) (lf 6789167508031340363788) (lf 123710025212113) (lf 123710025212113)) (lf 3391797)) (node (node (lf 1826977) (lf 8043618180232095678508) (lf 1826977) (lf 1826977)) (node (lf 15369609413) (lf 1130514566271811592) (lf 15369609413) (lf 15369609413)) (node (lf 1630363545428901930) (lf 7305649325995941199894) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424613))) (node (node (node (lf 2483101701) (lf 1026920777309929483) (lf 2483101701) (lf 2483101701)) (node (lf 58827831861283) (lf 8043618185729653817398) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 1130514568285077542) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 8781587028970692018232) (lf 17114783959) (lf 17114783959))) (node (node (lf 1204243) (lf 8264952076524132401176) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 8265096220299510841420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558297154224209946) (lf 7305577260705321746440) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326221)) (node (node (lf 12416393365) (lf 9371756723147742019612) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 8634085152666482901082) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 8191264172823892541452) (lf 15772475619) (lf 15772475619)) (lf 3244351)) (node (node (lf 1319065) (lf 9150566939844758159404) (lf 1319065) (lf 1319065)) (node (lf 1630405) (lf 1103475377126588436) (lf 1630405) (lf 1630405)) (node (lf 1941733) (lf 6789167515727921758234) (lf 1941733) (lf 1941733)) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 1008922871206674443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 8043744286519220420662) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1744981) (lf 134703462531120) (lf 1744981) (lf 1744981)) (lf 2056413)) (node (node (lf 46732801187861) (lf 8265060162915189489688) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 9150611993433217990732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 6124985642184786214924) (lf 15101305045) (lf 15101305045)) (lf 3195163)) (node (node (lf 14698111123) (lf 8486457122796149047324) (lf 14698111123) (lf 14698111123)) (node (lf 12819308705) (lf 9371981940512506298464) (lf 12819308705) (lf 12819308705)) (node (lf 1099004218327990436) (lf 7231862348601457147924) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375437)) (node (node (lf 12013887651) (lf 7896026217641687826484) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 134700241125398) (lf 129207314784459) (lf 129207314784459)) (node (lf 15973843152) (lf 6789149506826970382372) (lf 15973843152) (lf 15973843152)) (lf 3383707))) (node (node (node (lf 614411) (lf 1035951066443415563) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 9150611981338590085174) (lf 7449468971) (lf 7449468971)) (node (lf 14430134471) (lf 1130525565012131902) (lf 14430134471) (lf 14430134471)) (lf 140204310388927)) (node (node (lf 30238247673875) (lf 8265123213309972791320) (lf 30238247673875) (lf 30238247673875)) (node (lf 12416639129) (lf 8486511196778003169364) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195735) (lf 6125012663782550487052) (lf 123710025195735) (lf 123710025195735)) (lf 3309863)) (node (node (lf 121506840682651) (lf 9371981903129110954012) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 1130485978969063432) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 8781478922788425629716) (lf 135805189808295) (lf 135805189808295)) (lf 3359063)) (node (node (lf 12148056197) (lf 8265096207105371308084) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082829) (lf 137999044444186) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 7231952430489609371686) (lf 2007219) (lf 2007219)) (lf 837755296490422283)))) (node (node (node (node (lf 548899) (lf 981883680853491723) (lf 548899) (lf 548899)) (node (lf 12416508041) (lf 9371954894725486215220) (lf 12416508041) (lf 12416508041)) (node (lf 6375989319) (lf 1130534359092019232) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7674737340853250474026) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 8486204919017992585240) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 8412724206189379584058) (lf 12282388627) (lf 12282388627)) (node (lf 1745049) (lf 1103512764549021776) (lf 1745049) (lf 1745049)) (lf 3514795)) (node (node (lf 31338296188937) (lf 8264916049926136627228) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227824150619963546) (lf 9371954913417183887446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101206689) (lf 8191120057635816423436) (lf 15101206689) (lf 15101206689)) (lf 3522869)) (node (node (lf 1564823) (lf 8633995055385167888428) (lf 1564823) (lf 1564823)) (node (lf 125908377182341) (lf 1103463281961631756) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962059) (lf 7453250300183650320406) (lf 131407411962059) (lf 131407411962059)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 981886979388424203) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 9371783759039157452854) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107586627) (lf 1130504672948715562) (lf 6107586627) (lf 6107586627)) (node (lf 16577650871) (lf 7674755369545411149892) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 9371756720948718764056) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8412679180088710447180) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 6051252706886319079432) (lf 121510733373595) (lf 121510733373595)) (lf 3260687)) (node (node (lf 1269787) (lf 7896026204447548293148) (lf 1269787) (lf 1269787)) (node (lf 1432179320012849198) (lf 9371972930014716657754) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15772442787) (lf 5903633724897170210836) (lf 15772442787) (lf 15772442787)) (lf 3195205)) (node (node (lf 15100813465) (lf 8634085127377715462188) (lf 15100813465) (lf 15100813465)) (node (lf 1712325) (lf 1103503964429336596) (lf 1712325) (lf 1712325)) (node (lf 15906676909) (lf 7674737332057157451802) (lf 15906676909) (lf 15906676909)) (lf 3539315))) (node (node (node (lf 581639) (lf 1117009263874179083) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 9371909859828724056118) (lf 130303739076749) (lf 130303739076749)) (node (lf 186922681532436) (lf 134705073340464) (lf 186922681532436) (lf 186922681532436)) (lf 2007229)) (node (node (lf 99516339658901) (lf 8043735262827291246616) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 9150639015030982262860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 7010429357724455305228) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 1286173) (lf 8043744272225569259548) (lf 1286173) (lf 1286173)) (node (lf 12752224416) (lf 9150621013826612281444) (lf 12752224416) (lf 12752224416)) (node (lf 57731273482311) (lf 7674593213570546450452) (lf 57731273482311) (lf 57731273482311)) (lf 3539277)) (node (node (lf 55528894275619) (lf 9150404814656219037748) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053962173263995074) (lf 1130507970141470742) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1933520) (lf 765702103586127908) (lf 1933520) (lf 1933520)) (lf 837753097467133963))) (node (node (node (lf 42333143932933) (lf 1035953265466703883) (lf 42333143932933) (lf 42333143932933)) (node (lf 1369121227842879504) (lf 9150639002936354357302) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16577650887) (lf 1103503967650562116) (lf 16577650887) (lf 16577650887)) (lf 1148555360443678910)) (node (node (lf 10256777044238822162438) (lf 8412724187497681911832) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136901614280857) (lf 9150611997831264501844) (lf 136901614280857) (lf 136901614280857)) (node (lf 17114603743) (lf 6051252709085342334988) (lf 17114603743) (lf 17114603743)) (lf 3375405)) (node (node (lf 121506840682637) (lf 7527082324569524437036) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412128323) (lf 1130493675550572552) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108012517094375590) (lf 8191210134026410508308) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359067)) (node (node (lf 125906229436549) (lf 9150539922645040398388) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724033677) (lf 1130514567479771162) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 8191183122324250886182) (lf 2023603) (lf 2023603)) (lf 1026906483658555403)))) (node (node (node (node (lf 1597573) (lf 1053941275965161483) (lf 1597573) (lf 1597573)) (node (lf 11141415048) (lf 8634112153373526245428) (lf 11141415048) (lf 11141415048)) (node (lf 12396644407632502292496) (lf 1103503965503078436) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 891813885987192880) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 6715389545532692463640) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 9371954898024021098554) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 5460866824533992112136) (lf 16711950489) (lf 16711950489)) (lf 3227913)) (node (node (lf 10330428900450345582600) (lf 6715425576528734748700) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12685107373) (lf 8634112172065223917654) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 76972793659404) (lf 7181475939) (lf 7181475939)) (lf 3359035)) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1130507969470382092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234498250) (lf 7674737329858134196246) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 1116994970222805003) (lf 10000343173) (lf 10000343173)) (node (lf 128655344107691) (lf 8486421108292781178934) (lf 128655344107691) (lf 128655344107691)) (node (lf 14295916739) (lf 1130514568553513002) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264484920) (lf 8781587036667273412678) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10403111059) (lf 8412535036313332006936) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 9150566957436944203852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 8191183105831576469512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162391)) (node (node (lf 10404369013426299748362) (lf 9371765730346996776988) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1564859) (lf 9371999951612480929882) (lf 1564859) (lf 1564859)) (node (lf 57731139018789) (lf 675621314945531924) (lf 57731139018789) (lf 57731139018789)) (lf 3211591)) (node (node (lf 6644097059) (lf 9150611975841031946284) (lf 6644097059) (lf 6644097059)) (node (lf 114362498449544) (lf 1130488178931875862) (lf 114362498449544) (lf 114362498449544)) (node (lf 69826438324303) (lf 7674593220167616217120) (lf 69826438324303) (lf 69826438324303)) (lf 3424633))) (node (node (node (lf 1188959098322862084) (lf 1035945568885194763) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062952877763674252) (lf 9150566945342316298294) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295802005) (lf 1130525564609478712) (lf 14295802005) (lf 14295802005)) (lf 1126034063100707004)) (node (node (lf 117110136348821) (lf 9150539907251877609496) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279136309) (lf 8265105231896812109908) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690034775) (lf 7674512144379207122956) (lf 53332690034775) (lf 53332690034775)) (lf 3211553)) (node (node (lf 18143888187405) (lf 8412724189696705167388) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 9372063007504822370404) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 7453250299084138692628) (lf 56631493189671) (lf 56631493189671)) (lf 3260753)) (node (node (lf 11611185315) (lf 9150422829054728552500) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 1103503964563554326) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 828752498369429540) (lf 811091) (lf 811091)) (lf 981868287690473483))) (node (node (node (lf 81000833945388945089052676) (lf 1053968763756265483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 167129056116752) (lf 9150503897146556252218) (lf 167129056116752) (lf 167129056116752)) (node (lf 15101255893) (lf 1103496271203270726) (lf 15101255893) (lf 15101255893)) (lf 1040505)) (node (node (lf 14429905047) (lf 9371954879332323426328) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 9150639019429028773972) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 7453223273088327909388) (lf 17114587351) (lf 17114587351)) (lf 3506477)) (node (node (lf 8117288054694580748428) (lf 8486313016404165951532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940561512599404548) (lf 137997836484616) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361843598311524) (lf 7453376399873705295892) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490139)) (node (node (lf 10846928735012479320070) (lf 8486466143189543338036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898132676) (lf 1130534358689366042) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 7453376409769309945894) (lf 1859795) (lf 1859795)) (lf 810742494416699403))))) (node (node (node (node (node (lf 548869) (lf 1116987273641295883) (lf 548869) (lf 548869)) (node (lf 12282290339) (lf 8412697181293080428596) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 1130507970812559392) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 909820588183650346) (lf 2007269) (lf 2007269))) (node (node (lf 112160656171140) (lf 1144050653250650123) (lf 112160656171140) (lf 112160656171140)) (node (lf 3691405347) (lf 8486466146488078221370) (lf 3691405347) (lf 3691405347)) (node (lf 15101255833) (lf 1130534361642156102) (lf 15101255833) (lf 15101255833)) (lf 3195139)) (node (node (lf 31337759301653) (lf 9150638986443679940632) (lf 31337759301653) (lf 31337759301653)) (node (lf 1414162721943142426) (lf 8486484176279750525014) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 7453232280287582666764) (lf 6510338081) (lf 6510338081)) (lf 3309873)) (node (node (lf 1319067) (lf 8633895976193365557292) (lf 1319067) (lf 1319067)) (node (lf 125907840311491) (lf 1103489669972656136) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 6789095455934860443670) (lf 61030076604459) (lf 61030076604459)) (lf 3514795))) (node (node (node (lf 1089541) (lf 963870381587218443) (lf 1089541) (lf 1089541)) (node (lf 58826892337187) (lf 9372062981116543303732) (lf 58826892337187) (lf 58826892337187)) (node (lf 1712333) (lf 1130504672680280102) (lf 1712333) (lf 1712333)) (node (lf 16712130775) (lf 7453376419664914595896) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288604689) (lf 9371720692151699734552) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447603) (lf 9150639005135377612858) (lf 103916265447603) (lf 103916265447603)) (node (lf 50033349713947) (lf 5903624711100845686792) (lf 50033349713947) (lf 50033349713947)) (lf 3195149)) (node (node (lf 12416393367) (lf 8412526031313100505116) (lf 12416393367) (lf 12416393367)) (node (lf 12685058221) (lf 9372062999808240975958) (lf 12685058221) (lf 12685058221)) (node (lf 15772459235) (lf 7453376395475658784780) (lf 15772459235) (lf 15772459235)) (lf 3522875)) (node (node (lf 10625756950164750401552) (lf 9371909854331165917228) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127008023044291) (lf 1130525561656688652) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726117) (lf 6051252716781923729434) (lf 15906726117) (lf 15906726117)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1117004865827602443) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 8265096208204882935862) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 138001460478000) (lf 14698569923) (lf 14698569923)) (lf 2056411)) (node (node (lf 29139004497941) (lf 8412553050711841521688) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 9150593979034708475980) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 5682263784414951669772) (lf 14832853205) (lf 14832853205)) (lf 3408153)) (node (node (lf 120407060603027) (lf 8043735265026314502172) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866551) (lf 9371972933313251541088) (lf 140200551866551) (lf 140200551866551)) (node (lf 125909316706469) (lf 6272631656766815633428) (lf 125909316706469) (lf 125909316706469)) (lf 3162443)) (node (node (lf 11476983971) (lf 9371999926323713490988) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1130494776001740822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485287) (lf 7674737335355692335136) (lf 140203773485287) (lf 140203773485287)) (lf 3219847))) (node (node (node (lf 106507) (lf 1035947767908483083) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 9150593966940080570422) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1130514569895690302) (lf 52232641372183) (lf 52232641372183)) (lf 69826438225983)) (node (node (lf 7822230220957683957892) (lf 8486466127796380549144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515703) (lf 9150566961834990714964) (lf 1515703) (lf 1515703)) (node (lf 52232909938767) (lf 7305586270103599759372) (lf 52232909938767) (lf 52232909938767)) (lf 3162407)) (node (node (lf 1279039888305586188) (lf 9150611967044938924060) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624729795) (lf 1130480481410842632) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 7453313349478921994260) (lf 135805726941383) (lf 135805726941383)) (lf 3473749)) (node (node (lf 12148121765) (lf 8633995059783214399540) (lf 12148121765) (lf 12148121765)) (node (lf 1495237412451287052) (lf 1130493676758532122) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 7453250308979743342630) (lf 2056437) (lf 2056437)) (lf 1143997876691730443)))) (node (node (node (node (lf 548875) (lf 918833285130780683) (lf 548875) (lf 548875)) (node (lf 126456052375714) (lf 8486511179185817124916) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 1130517866417356832) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 828755796904312874) (lf 8523817079) (lf 8523817079))) (node (node (lf 139275) (lf 7822122132363240767512) (lf 139275) (lf 139275)) (node (lf 12148170899) (lf 8634058113476532584506) (lf 12148170899) (lf 12148170899)) (node (lf 1843413) (lf 1130534361910591562) (lf 1843413) (lf 1843413)) (lf 3350935)) (node (node (lf 18143619751945) (lf 6715389547731715719196) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 8486511197877514797142) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321377) (lf 7231889365801174908940) (lf 15101321377) (lf 15101321377)) (lf 3424565)) (node (node (lf 1269911) (lf 9150422824656682041388) (lf 1269911) (lf 1269911)) (node (lf 15369674949) (lf 1103503963624030216) (lf 15369674949) (lf 15369674949)) (node (lf 1630361895557480490) (lf 6789149499130388987926) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457381))) (node (node (node (lf 4630585349) (lf 1116992771199516683) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 8264979114614571089974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1103503965637296166) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 7453376422963449479230) (lf 17114783927) (lf 17114783927))) (node (node (lf 1543675923) (lf 8412526029114077249560) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 9150539935839179931724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558295504352788506) (lf 5903633718300100444168) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162383)) (node (node (lf 10805780617) (lf 6863008536317934354460) (lf 10805780617) (lf 10805780617)) (node (lf 34638576148527) (lf 9150593986731289870426) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007363) (lf 909804097522712588) (lf 15504007363) (lf 15504007363)) (lf 3277119)) (node (node (lf 1843361) (lf 9371927868729675431980) (lf 1843361) (lf 1843361)) (node (lf 1712327) (lf 134700106907668) (lf 1712327) (lf 1712327)) (node (lf 1941709) (lf 7453250302382673575962) (lf 1941709) (lf 1941709)) (lf 3424627))) (node (node (node (lf 73735) (lf 1026937269984591883) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 8265105215404137693238) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 186922681647172) (lf 138001997414448) (lf 186922681647172) (lf 186922681647172)) (lf 2056381)) (node (node (lf 83417800140907063963435012) (lf 8486421091800106762264) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 9371972922318135263308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 6272559594774731063308) (lf 15101305037) (lf 15101305037)) (lf 3277083)) (node (node (lf 14698373275) (lf 8634031075386093895708) (lf 14698373275) (lf 14698373275)) (node (lf 12685090977) (lf 9150639026026098540640) (lf 12685090977) (lf 12685090977)) (node (lf 9003074083391570215076) (lf 7453223277486374420500) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440973)) (node (node (lf 15235113123) (lf 8264961099116549947444) (lf 15235113123) (lf 15235113123)) (node (lf 119860459299010) (lf 137998776008726) (lf 119860459299010) (lf 119860459299010)) (node (lf 1949932) (lf 7674593222366639472676) (lf 1949932) (lf 1949932)) (lf 702645106632753163))) (node (node (node (lf 1155085) (lf 1053965465221333003) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 9371972910223507357750) (lf 4228243495) (lf 4228243495)) (node (lf 14430134423) (lf 138001460822078) (lf 14430134423) (lf 14430134423)) (lf 140204310257855)) (node (node (lf 47832447000599) (lf 8412697165899917639704) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515701) (lf 8634085149367948017748) (lf 1515701) (lf 1515701)) (node (lf 140202833862875) (lf 6272586616372495335436) (lf 140202833862875) (lf 140202833862875)) (lf 3326247)) (node (node (lf 86322065875085) (lf 9150638988642703196188) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1130488177992351752) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 7231979442191768993812) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408215)) (node (node (lf 15369412773) (lf 8412670159695316156468) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 1130507970409906202) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 7305739406784581795878) (lf 2056439) (lf 2056439)) (lf 954848888546885643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905279020367883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 8634103146174271488052) (lf 12416491657) (lf 12416491657)) (node (lf 7449731143) (lf 1130494776941264932) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 8781541985277836836906) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961593105863934033926) (lf 9150287705672744402968) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12550824099) (lf 8486511182484352008250) (lf 12550824099) (lf 12550824099)) (node (lf 16711852185) (lf 1130534362313244752) (lf 16711852185) (lf 16711852185)) (lf 3383707)) (node (node (lf 10330320810210796666888) (lf 8486276978811053899804) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224218816401005428890) (lf 8486529212276024311894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013431976714698912) (lf 765688909446594572) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359031)) (node (node (lf 1826967) (lf 9150503889449974857772) (lf 1826967) (lf 1826967)) (node (lf 8412670172895966150788) (lf 1130494775330652172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407411962027) (lf 891795194289455126) (lf 131407411962027) (lf 131407411962027)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 1026922976333217803) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 7822338321638029361206) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107586579) (lf 1130507971483648042) (lf 6107586579) (lf 6107586579)) (node (lf 9372063017957162926262) (lf 7674755370644922777670) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10403094675) (lf 7527091320773662916632) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 9150548943038434689100) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245001371) (lf 6789122469836043321352) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 50031738724379) (lf 8264961085922410414108) (lf 50031738724379) (lf 50031738724379)) (node (lf 1432213954964701230) (lf 9150621008329054142554) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 8634112179769926238370) (lf 6124994653782087483412) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227973)) (node (node (lf 1335331) (lf 9150593961442522431532) (lf 1335331) (lf 1335331)) (node (lf 14027366537) (lf 1130525562193559572) (lf 14027366537) (lf 14027366537)) (node (lf 15906480301) (lf 936833391868379162) (lf 15906480301) (lf 15906480301)) (lf 3252619))) (node (node (node (lf 1122313) (lf 1144030862041055243) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 8265123229802647207990) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916693) (lf 138003608223792) (lf 14295916693) (lf 14295916693)) (lf 1941725)) (node (node (lf 117108525703317) (lf 8265096191712208519192) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 9371999943915899535436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 7231790286609372577804) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 18143888236565) (lf 9150548916650155622428) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752191648) (lf 9371981942711529554020) (lf 12752191648) (lf 12752191648)) (node (lf 61029942616135) (lf 8191102047635353419796) (lf 61029942616135) (lf 61029942616135)) (lf 3178833)) (node (node (lf 55528894341157) (lf 9371765743541136310324) (lf 55528894341157) (lf 55528894341157)) (node (lf 128657491845314) (lf 1103490770423824406) (lf 128657491845314) (lf 128657491845314)) (node (lf 974947) (lf 90166933192740) (lf 974947) (lf 974947)) (lf 918817891967762443))) (node (node (node (lf 42334217674757) (lf 1053967664244621323) (lf 42334217674757) (lf 42334217674757)) (node (lf 1369121227842879504) (lf 9371999931821271629878) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430036119) (lf 134703328591940) (lf 14430036119) (lf 14430036119)) (lf 1148555360443547838)) (node (node (lf 100615582834835) (lf 8486511163792654336024) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515673) (lf 9371972926716181774420) (lf 1515673) (lf 1515673)) (node (lf 140202699612375) (lf 7231844329804901122060) (lf 140202699612375) (lf 140202699612375)) (lf 3391789)) (node (node (lf 103914386137229) (lf 7822230229749414133804) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042021443) (lf 1130494775062216712) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720617126) (lf 7305793440084505690132) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835)) (node (node (lf 8412526040113556504708) (lf 9371900851529957670964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301325) (lf 1130517866014703642) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056419) (lf 828753597881057318) (lf 2056419) (lf 2056419)) (lf 1035913683047514123)))) (node (node (node (node (lf 1335443) (lf 1116991671687872523) (lf 1335443) (lf 1335443)) (node (lf 12349390984) (lf 9150620987438333214772) (lf 12349390984) (lf 12349390984)) (node (lf 1513254010252525584) (lf 1130525563267301412) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 7986798647) (lf 101162049536048) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 7822194189957278826520) (lf 5435957261) (lf 5435957261)) (node (lf 1387139475112869924) (lf 9150611983537613340730) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 2039961) (lf 7231754255613330292744) (lf 2039961) (lf 2039961)) (lf 3260681)) (node (node (lf 88520954929301) (lf 7527082315773431414812) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685107357) (lf 9150621006130030886998) (lf 12685107357) (lf 12685107357)) (node (lf 6778806307) (lf 7305739392490930634764) (lf 6778806307) (lf 6778806307)) (lf 3391803)) (node (node (lf 53328528777241) (lf 9371900847131911159852) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511622) (lf 1103490769752735756) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9224444023324234498218) (lf 8191246163922941165590) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 1144016568389681163) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204834) (lf 8633995060882726027318) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14295916691) (lf 1130517867088445482) (lf 14295916691) (lf 14295916691)) (node (lf 16712130745) (lf 8781650087062056714310) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 8486322012608304431128) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 9371927886321861476428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224371956933029609626) (lf 7453367386077380771848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227927)) (node (node (lf 10537361555) (lf 9150422815860589019164) (lf 10537361555) (lf 10537361555)) (node (lf 17114325179) (lf 9372063002007264231514) (lf 17114325179) (lf 17114325179)) (node (lf 1603338648727339076) (lf 6051225691885624573972) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227975)) (node (node (lf 11208532131) (lf 9371972904725949218860) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1103469879702585366) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 7453250305681208459296) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3449251))) (node (node (node (lf 1188963496369373188) (lf 1117010363385823239) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877763625100) (lf 9371927874227233570870) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002017000365523092) (lf 1103489673596534846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 6641530511650192507012) (lf 9371900836136794882072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279136281) (lf 9150548947436481200212) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034767) (lf 8191020978444014092300) (lf 53332690034767) (lf 53332690034767)) (lf 3244321)) (node (node (lf 10477894764999764770828) (lf 8486511165991677591580) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 9150639029324633423974) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 828743699055116308) (lf 61029808136231) (lf 61029808136231)) (lf 3342673)) (node (node (lf 12148056227) (lf 9371783757939645825076) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 1130525562327777302) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 7674728330355460833316) (lf 811059) (lf 811059)) (lf 1008889885857349643))) (node (node (node (lf 81000834017446539126980612) (lf 1117019159478976523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 8265096210403906191418) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 1130517868967493702) (lf 1761493) (lf 1761493)) (lf 1040481)) (node (node (lf 963870386017198226) (lf 9150611964845915668504) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 34638576050203) (lf 9371999948313946046548) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479638) (lf 738667311682322444) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3522861)) (node (node (lf 8117414157133615939732) (lf 9150395803058917769260) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940565910645915652) (lf 1103483072902791176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 197919140266084) (lf 7674737328758622568468) (lf 197919140266084) (lf 197919140266084)) (lf 3539291)) (node (node (lf 10847144907794593103878) (lf 8634040095779488186420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8117504253868195217548) (lf 1130494776672829472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 7674737338654227218470) (lf 1859763) (lf 1859763)) (lf 837764092583575563))))))
set_option maxRecDepth 524288 in
private def p29521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99476a4f73809e00bc02d4c2b8c8e19146154f719eda025a7b7c0a304f5108628284209edb02845b98c049ed719143248ed703fa3c6678c8c009dd3013c78887810dda07f400880051dd13c4602786a10d863c42397c09706721ad43d3872e9ed3061c0c88f678c9e0d525edc6470c8a104420a8bdb1cf62f62779c263188d3bbe62382b9179d311600b80971dde1a1a60cc6450c9230647798c3297fb2ff417f8c449ecb0f5c62847378f6e1cda778c6b9073e1d1639887449d873b0c7a24e6785fe025c77881388d77025c2108e670d5d033e015804f0142055c02d86bb019d3d8e61982ff188d3cbe79781a080f7013c04c807b00b63d8679686a89ebf10cc26e84aa9ebb13745a3471f8f921c7a7adc75f0e621ab27acc1b102fd3d5e33e8a249eab39945b24f53874a11ea3bbc7c90eed1ef63df87bc9ea31adc04b47638f921d8a7a7c28305413d3614183029e97090461b4f4984220d425f5c0530c8a192476b81fd1e322faa7a3c7b70dd23b5a7a2c283053d3d0e0e0823e9e830b641ac4f3f847a2faa342c6850dcd3cf617383509e77193c79cc18706a939963408b508d771aec3e3869a985b39945b74b8b971630b279bc5f70bde190c3228f358aea172273bc26104c63082616c64f181f062c1ac4b8b9dc2190c3258645181e3b3c1a68195032206642e48f070baa106c61682150ad62dcc13e87030f6e1a7473b8bcb16da2f045ef8261009e2e2c76a4e7796e6014473b8c011826302c13084151da939de0288f3304c23b545c58e7717213cce0288b791cef04240304b8b882a10445c58f3518f530b632385f70bde19145e38c2117fe30c42ba805104c2029c73d8ed5082230b2615c415082230aa607cf331d9e0d340fc8ee10bee17bc32186451cee02ac05385c9181e0ec42ba4f339d9e0d347708b731cef098c0fc80530bee17bc3218645033217240c885751e0e0e6473b8ed51e6610446204e7784c6014c32186450b92154c73b8f169e530a0c79446f18f8a1bc279ac6470c8a39ec5d08bd90052042402c4f338c8e191461e8e7b18753cc63db86e89e5f1b7c796c7b70d393cae08481a0985730b473d8c2a9e1f014404b8f0f01e931fe0598c7e9e530a7c75e83028e3b1f3438e4c7f83222fa25d0c6470c8a39ec1e98ba107da31fa5b9c0a701462dca353c7c70d4d3b8e2f18ee30f113c9e04b86af0d0b1a14380827a9e4b010c04246f38f8e1bca791c1b306b13c860298f168d4b025c03e86af0f8a1a9278fc03b01091a3e21383d28d1b1d1404b868f0d7108be37386ed0d0a1a3434c8743045d3c7635980968d17025c35786b30d0a1a2c34c873f045f08bc02e4f1b8f6e1cfa78cc1b704813c5e0dd81fe9dbf191c3228ede9e2b191c3228413082e314473d8c4e801301ac123809d00113c4e059819117d53c4602c800301e13c3678680968d7f1edc35f4f0f8d7e1edc3594f0d8d6a39ac0784f0b84f23c263468706845f001c1ce400984ce191c32282751daa1c04004805100aa1a145e58bd90de239ec117858717b53c1e034806b17d53c162dd897c9e0705c47684f018f8a1af2769c059012e3b4c34c4eff84ce09ea367c7a70d9d3bf632486451df7071c1204ee59dca1b9a76cced5191e3b6277cc7c50dcd3bde3e386cc9deb193c32586490c8a097412f8ef38382090239dc7c50e753bc63668eef8f8e1ac2776c64f06b13bae36086eb8f4e1baa774c0f100b23b9e35e8ee58f8a1a62771c7cd0f553b86324864504793b7e1f683d29dbb1a34376479b8f921e6a76dc6ed012e1a3435b4ed9831a326a76bc1bb03f93b5613a80970e023b4e3e286ae9da301040424c8f8c8e191420a8411190e39ec6474ecf8c96173a0f7c1ef1cf13b362e485ce9d97171433a4ebd9d7a1c72764c1c90396180a763c13702c13b161508ec38f761c363e4870c9d83182c14482ae9d7f071401242f5863e035417a47178f9a1c5a17ac60505160bd41574ebd8f9a1c2a75dc43108a10af607782bc8f5f1ebc2f14eb9893226c23bac6d50ecb1efc3b246d18eea1f343684eb781de1a4625587770d221dbc2344eb585f23ace31186418c0a1902758c6590b9d1a5e34b877509513abe2d785d49d5b12ac1818eab8efa1e1c3924ea98ec23a9e3e687748d271dc425486930ef13a962558ea38bc61de43df87ae9d431d843b6c7cd0ed93a7e3248313062a0a5c11d4e9d85421a5638986950ed2114274dc2f906b13a661508e978daa1c3e3df870e9d2b0c6428783549d2710cc2554e91803e008429b4e8f839e08ea746c6211d1703bc2344e5d8bee17a472e4e89864a1972743c42f089d3a1673a8e83838208ea740c33f062539fe32d818b06a139f61b383ce9cf70d9c1eb4e798c160bbc19082ac9cef09dc37387c50e010c5e324831d062d39d632483169ce7099413c83370e021ca63e287289ce3190c737c3230cb939b63a08e6b8f4e1b020e2c1c3038a180a225c0bb089539a60c68e64823f047c05a80e09ccf1f143ab450d8a1a1972732cb8d094a2e42731c60b03de1542730c36507d60f3a0f2c1f503ca009272fc4d70656197272ec3251cb7135c32e45938b2608f272cc1c70471395e1e0858c9cab1eec3c5c7c90f15394e267865c9ca30f042574e4f8ad6392a3e5c7cd0f95393621e843f0049392e0e3820e9c931374723c4330951) (ReplayFast.packedGroup 6 0xf4c1f783bc8d873db41cf46b98d72025a35ec58718cd0f0e04b86af0f8a0f0a34ec04f021203ca347c5050d751a2e796875a873f00247b4804f0c8619143458bed0d1e311c0c5819503323b3c6028bcf18ae172435881090166154c627841508ce03cc736839e8d1f002434586470c96191434e8f1518b61ac42ea8c4f081e1a3c628469d80123bf43458c331ed22fb417f86470c861914324869d189e39ec62886b118b6161c3318aa88d63190c3228f768d3b3da40048efd1e0e1a2c619826b009e025c35987b70e7e191c3228c590d3a0e741ad83611ec91a7632186450aa6155c7bd468b9ed2002477e8f070c86192c3228ecf0b92154c2b585d508361af4132869d03120634361868b1ed2002477e8f0704ca013c04b86b10f8e1b345f98c8318762f6417f80b3027a3b542528247174231ea361c64b0baa191c32286c31906104437346c38c9617543238645082a103c3478c8c8d3b1af413286450c863b3c32580090baa17242b585530d3a3da477e8f070c8e302c345840f0d1e3032345c04f0d151af676780090c8619142e4856b0aa61a747b48efd1e0e013c5d486bd1802301c6058c1304c2065420a8bc1012e119c77846bd8d3a2ea476780090c8619142e4856b0aa63da477e8f07009e06240c58bd50d8631946368467082a1a36346839e8d3b3b3c35e86e90dd60914376869c8e5f1abc04b46ed801204543768197183e084462e469d9f021bac130869d0f6e1c0c13d46ed821204545e1821117a11bae00486bd1dfa015c6208199032e1b0c5e5827b1f123cca374c64b0012175432186450b9215ac35e8f691dfa3c1c027864f0dd2097476f86eb188230ec61e8199081e1b0c76a46eb8c9600242ea864f1dfa1ba412e8edf0d7a098437581991f0d1bae00486430c8a17242b58f691dfa3c1c0278c83191a103c76a46e9833a193c5c583548d7b002432386430c96191435e84190822105464785c90ad61754373c68f18f51af67b480091dfa3c1c02786bd1e4e1b0e7bc8265186d1af60048f691dfa3c1c02786e70d8600240ca8efd009e015c5e58f1302121af479946e7833a3bb2361c2611e4d00260048189032a3d9a35bc4a518a10f0e34c805c83fb161c5474009878600247b4804f177a2f1c5ef806903fa2f6c3618be504e21adc2ac8be28d8700247b48bbd07862f7c3228bc717b607f4034804f0c8617242a985bd0d82098c5e746c19db607fa35bc1ff0dda1e0435b80970b7b028c5e743c383321baa0fec6450c9206dc0dd8241179500262fd85ef01d62e5c004832d05720b5c37383c30e5e0cb40758f690336315c05982b904de013c2de82ff0d0a07f40dc8c188d0b191c37686e90f021edc361872d01ea0ce427184e9035e295a1e1cba7172e002415c80eb0bf617bc19682d70dce09bc02780a30d0a1b0439783c319351cbe19686eb8c9e06341aa43c380d209bc32386430c8a19243758c4105fe28b451a83c314611bae32386450c92090411e802304860f5c76a841319191b06027826f0572028c34286e700d23da436085bd0dd6199c20c872e8dd719143248ed917fa090c11e46858c8619142e485530d0a080a373c26f1ed22fac37387c50e023dbc5f645bd8c8e19245158a2c80133da45db8bef174e301c5cb80eb0bf617bc16b8ba90b7a1bac7b48bef00d23d2c02786450c9206a477780a304c62f9c63884191daa090c11e8c37001209145ce8f2518352f9e13186430c8a17242a9868503fd2ede5d38b9703162edc1318c04976f013c32186450c9230140518bb7182a17242a9827b0e061edc37481ff1e2e3c625dbc5b91d9d2ea60c68199180d1eb63e487ad0bc51bae7a580b300d2013c32386430c8a3bcc0fe86ed0f021adc36180f508ce319473d8c670822129404b8a5f014a138c634851514ad1b0602780b30d823034208806900ae3dac37687810d6e3dc2360c6470c8a192473d83d71816008c233824101ea300436082690dd63b5a2decc6d0316304a1e1c6470c8a2ea410186ed0f021adc04b83c30b7a323464d8e7b1e6d2ea632186450aa616ec2e48c9a9457190c3248a3509c213a4517848314552e5e5d38bff031a30c4615818b18523da45f48069009e19143248b97184208f41218c2301463dd25cbcba717fe062c614826b031a30c461581a918463da45f48069009e028c76a8243048e09145cb8f25182d2e9e7c38199174e30c463f8109014206740278eed00c21af634c869d0f8a1edc35e86df01e63e340d24ba7974e1b7c3db869d02123e0a5d3c1990212028402781a5034205545d386bd0f8a1a643808059004e00a40178bb718ae14145d44bb784c609ea5d4cb9b18963e146294ba7814204240d08155034a2edc327819d06b206647b4804f17522e9c38187b70d3a01825d4cbe717f63e3407980ad015e2ea402382a9025a037a5dbc6490c9e06741ac810901423da402786451efa1a6434e87c50f6e1af436f8703034a06845d38bed04c609d412182451e7d2e9e0aa81990166055c0ac80f31f1a315c5d38bb704c609d41218ed09f1b191c32184dd09c60bdc4794f7d809e3df27c5c2ff06693e2679687029f0f06747b34f4b8c8a19240db81bb1e953e161fa80869f0702847c0c04f00c13dfe096817e9efb00b402c4f7b8b92316a7b6c0571ed93de61358261188d3dde2b585c89eeb)) (q (ReplayFast.packedGroup 6 0x9b61368f1c8de30bfc13586af0de22ffc008823097ff0bfc09c4bfd86ba0e6a5fdc5af0cb92fde0178bc097eb16942d14bf385060c025f7c3e100f92fb6693855b1a5d2fae2178bce97d305dc32e4be78d323e025f2c17907ee021a5f1c6050cb92f7e23380f497b719642ea436386c60ea25ecc2fd02712f56269865c838b07140fb4bd180ae087a5e7c6890e152f2e2ad835d0739096e316867284af096c32c8256978f109c2ea47738ee61ec25e1cf2d1f012f06796805a977b0fd40444bb7821201625d4c157021e00ac02c47cd8b5609723e4c1551e3d1f1e78586a08f531ea438147c59dce016a3dfc17302ea19721fdc04304aa0fec044425384aa094a3dbc26104f51ed631684f30ce51ece19281808f5f1bcc10147a99e5a0172395c10917451bce76e86a100b90b56379872a859b0b342fa82d480c3013c03046c180a61b023d3c0ab083d08be02a822e8f4b029420e442188161082361c26f0d85033e05880ce80f7019c03d46b780ce1ada3cfc00918591e663248e8080bb013c02e405f809e017a02dc04f00b504e6034813880ff019c03f413b80d204ea09ec06902790e7602a839c878f01b41e3439b80aa0e6a1d0c055074108060298200840b014c102420380a6080a07ac05101e903ce02880f2878b01b41e2407d80ce01f2118c06b04610f2603683c88e93190c3a4478d8f7e1eba3b8c7bf0ee11c6e3df871a8f0f1efc3c646f78f921bda369c7c90da5005e3db80168dcb1edc372472f8f8a1cba341c7c50d051d1e3e287a48e671f143a347278e661c9a38ac7330e291bfe39986fe8db31ccc36c46c98e661b223c2c7870f091df63c3877c8ee71e1c3b947698f0e1da23a9c7870ea51b5e3c386d68f2f1ea43cf47518f521d423c7c7a90f1d1a263e686888f2b1f343cc47318e621e5a3afc7310ebd1ce639887388f031e043ca46e18f4e1b82343c7c70d0d1cd63e387348bc71ed42f147b18f66178a3d5c7b10bc51a263d585e2802f1a2400b46878d0e005a341c683002d0166050804f00b12e9e02780a3021e00ac0ab8058974702cc078c05101e12e863218eca8a97181c2a542b18c160ac22cfc6450b3d19ee321867a8cf3190c33c46758c8619d2189c649062519ce32186728cef190c33b44bd8c8e12f22d1c6450b4512fe32384be8983191c26044bb8c8e12ea2a4c6070a91154630385508a9b181c2a6454f8c0e153a22fc60908bd168632285a08b3b19142ce42af8c160aba159c60b05650ab630582ac862b192418a43118c920c42261c64709852e460048b90971b00245c64b8180122e025bec00916f92de60048b7896ef00245bb4b7580122dd25b3c00916cd2e4e0048b9284a7094c32e40599e5e01625cec0690162055c09c4b9b8a6600925cbc5a90cb92e1612787110df71ea437d4b6f84ca09ea5b6c5a50ba92aa6191825882fb16cc32e417b82fa196c0bd49ab8cb22a3a4c6c26504f3029c13c4061814601823a4c5c30cf11cb613780530e5a3e2a366c65b06a11b2e21383fc8d5f1f1436540979e76025a342c0af020603c21ccc05100a62f1a04bc0090c9e025c342839916dd1a1604b80090c9e1a141cc8b848d0b025c32783990d0a0bfc7b380971dfa193c3578f4900122df432786470c9619245ba82590e911abe0048e688d0b025c77e80090c9e2de41ccc21506a1025e7b3818d07322fd4036809700120eec5b7409797de2fa43668bf717da014c5fd80970d5e1f1438085e7815609ea1ccc68518ce3d9c767818d0c9e31b4252835100122e142f385f70c96085c1cc83b718c2153c4c683b103f9263660d8c470c9e191c3258c3704b209144d5853d18dd1a163428ece8e9309144c641ff80a607fa342c64b0c8a1d2432482411ece06dc36685fb0bde190c0c485c905ae154c547818d031200245bb8b9116da014c0ff80b305721a12541c05317cd1d2632286430b9217ec2f7864b1ece06240c682d715061d24547c3bb0ba92a0e0c681890aa61b346108c411796014c05982b90d0a080a04bc0ab0816025a35ac6b5012d1d262fd85ef05ae0024323864916ee2db45c28c2d0e911cb67a3872c9463013c7694a2d88561752515c3af0ba91d5e39d86988e930bfc15c8a2c8e7f1cf4383c7c70e911ba602780970d5e1f1434c805d000a1b02359c0970d5e1acc3e287b70d321cfc374839a8ddb191c32283d68dd7106c2ea46c380d21b0a374c00700b91b9e15c8ee88d9b09941378c228d8702cc15c8f0e8d7b106c2e846b7805201fa2fcc0970d5e1f143ab841e8b7b3c441cfc7810e0e09ea1ccc64b0ba907f62fb85ef0c86191477e8f3480133da41cf80a317da0e7c05280990146002432386450c921b0c0c5818d07322e842de85f90d6e1af46368c8d19360bfc0fe46bd8d6e16f41cf8099014a0e645d086c30316191c32186450c921b345478a930dce199c35e46e780120e7c05180a5073217e464b83af190d1b36361818b00120e7c0518efd1ec51ade004839f014a0e6477e8c3f075e30ea2fcc6b1189d16f61cc839f014602640528ba118a21b0c252839f031a028c62b43998bf21b0c0c685ef03120e6423d818b073e028c0048efd0c8e19242de86b71ec6315c2338a828d6f0e7c05186c3031a02643668b9b18ae3b7c35b46cd8d860e7c322818d0732029404c80570c8e32445d184a51916) (ReplayFast.packedGroup 6 0x3ffa801cb6d0b9140062d685489dd71cd434d4d998a3614fa6c5c32306b135a62da8e709a8718a417586409a7316d432e4c5186ba31425e7cbcf053d34d67748880994b042c6524cb3820632ca089c113022a04240878d388227044c6a1810d1a69044e08281131b1503d61028eeb01e932f665e8d99020a35a27ffc4cb029205fa7fec70d05413fee19f8ff986320d527fbc4cb0cb93fd67bc8f4e9fe7032c7f68ff19eda3d3a7f7c5250ae93a862178fed1d423a327f6c0cb10fd001e34f87410736001c02d459b8b32166c2b7422f845e07fa0e8c5fd0c0207427f5c24104760a447f4c31d06253f9e1f78fe586ca0f3a7f1c62f0ce9396e18f8e5a9ea301447a84fe182d602127efc4431fbb0dbc3014fdb896e39f27ecc04908ba0e5a7e6c6031c8316541b783d0835706ac7e6494b8f2e1dea493c7950e15236618c8e408a771c2c38a86890f8614ec31e4893924e236444980cb1295236606380cd11b1249e4578927019227ba44ec89d00f2223245fc8bf0af622f2752c285026e3a927ebc51d0a422b2a7eac4ab0da2058a7e9c649063219727e8c5c51f9f18ac33945d98bb2176c74e4fcd89a2145a7e5c62f068619da7e4c6590cae3f1e0c0817f008202227e2c5250a913f0e3a987909f8314743c487950b113efe19585b7010609727dec385072200927ddc04501193ee628e85411dd33ba43c94c29985201727dbc06504413ed67078d21048e387a7d9c7610eda11a27d8c0c910fd2e863158ba09f5f0cb433a4fad818a11427d5c6250c813ea60d883589f4f0de47d2c7b11f471da42274fa18ed21ec27cfc5ad0cb93e762e085ce9f3706d41ac4f998a823e5e3c787109f2b0a0406382a09f270a041504f91818a060a7c7cd4102b2332a7c6c32d06a93e2e28e85409f130f042c44f878a3a3e16114858a9f070f042544f7b8c420af27bcc7130ed221fa6f3c62101de03242348ea108a1365611483c11c22365415c8de69eef14741148f758782163a7b8c43101963a727b7c2a11edb1c543b54f6b886639427b4c4db0ced3d9e11483070b163d963cb87229ec71e3c29f48678862219c3904f61888213dc2614e698c1639a25e0cbc10dbd3d2e1928f4983620d4a7a3c65b06b11cfe0228088839b07340e786028793022419580868743103c1b083a10e7e0f2279fc3d107ae3cee26480e89e6f01b4208872e9e6b070411c4f338a3a150a797ce4b0439313e627839a9e4f00a41ee807c9e33011c0724f178ad6083a355c6cf0d5601f278ac0af0166331a1fcc3f90b620222789c6870d353c4629786330c053c2e20b855707393c1e1448329055d3bce18682389c830cec14883109103146c2a0487f885e114206ac0d5055d21b6266865c81d3110425e40e381d2006407144b19c8221fc25888810cfe12644364ef18f0e1e72777c5df0a853bb62d685d49dd31c5414f4ee58ef63b7e3a883e69db71d8c3c5853f1db317742274ed78876117a769c63508f53b2e31a82d09d031d9422a4e6d8f2e163a734c3210cb9399e3ca86f49c8312c433e88809c6f0e4c2a74c9b9d7a3d3a07dc63501f60b4264bc4cb191d32463ca874c991f052425e4c8b89c212b2641c06900da31a42188c6f8ef2219e3b28450903714ac29480248fef10ec25d44b1896231bc3bd458d863a1972258c06900da206c21684b1095e219a258c58d10da12c440d85f30ce6170c33b87f7088e320c25f83d10852062c28b4c838be631ee0c8867690bb050c25e481b8b1a21b4215858d10da1fdc258881b10ce12f40c38516896301a403684db09de13cc433885d086612c243ec6d710eb03340b24851833a058a41cc6ff049d206e2c6886d00d201b463484af10a210cc23e885c8fef01a403684c5099a219c63488508b1b320c034806b0b1a21f42e18675065a0cfc41c830518de1c8a2c6c68110fe181443a864300d201ac2c687a30e4e1fdc32e8319064220e440d884385060c1a3fbc58d0f421df4034806d191621446348867099613243fb8c7b1085163643a858d0b9d322e641806900da01ac26384d309aa219c42187f718f616342c786730cea17742ef84db065a0cfc756883898f701a403680670f461e8436c875302c614241f2487580da019c63d85af0b5a1e8442188750ea60f9c1bc88510d02124c43f4c8780da01ac6384c838c461a0443f4c7f8f7a1e722c6c06d00d616e42e1858c98df1e5c6378c7b80da01ac2d685a510ea21f4638c51d0b1d31be033875100da175420d83e5108610a4436867f0d02220475a887e98db0be4320458d8b1a21f2634c431095d319e02987431e363b7478e800d03fd319626484c098c301140434c5d873a316e3ab805c98b300bc051805c98af14b42ce4c5389a20612628c02f073a313e3ab805a989700ec0434c47888212ea620c5b7080516fe2ab85be987f18b433a4c3d857203c261dc441098a13b425d4b9b805a017229ac535173530de61b840b082a38da61bce41081238e2619c4d50cb930c616182c906d30dac1b48602985b01ac1358e6698570ca415643fd899e0ff2614cee503fd308e1fb8175010d30863c68c1f8ef212a260dc4dd0345306623b80fe982f18b42798676982b00a41f0805b18273d8403e4c0d808e02d4154812101bd302e2d485a2980f169432e4c058a4e1522600c51b0a852ffe04c802900b5))) (q (q (ReplayFast.packedGroup 6 0x25bc1bc867f019a2ec484d8b4e9af31a0433e8b5116b6289456b8971207a426a119c233098a426c2f58309829e12f2119c233178e41441e88021003a0d9407390a3214a0c240668d6f92e619fc4b1430987a20d9411183bf214e2d145638b530a3a31c41bc879d1af219943308d6f1af60c242e4830d06da192425e8feb0ca6299c140861b0f1a10bc58986311fbd429e33f8b5d15b231c41bc8e810f394296513867f1425428e1198223077e1a0433e8a15159225945a38379019a31c45d8879d0b1a1c3c25a904d1fd629a2850c1d3053d427e2928549213b0d941e8509b898a1632830c44902a212f280dc649067e418433b84b51f9b17d437c44b38c921814311901b17c619cc18484b31f9942661a390978c5e19da84ac91f1246424e1bc8e86a12319241488f10a11f0d9c1e8505189960524828508d826a12b2845c32306a91fb63f688751065418e8318c688eeb1dd443f458d8c921632687c02501be343a844c4e31609421e17382cc9d573aac18350858042007407250838f2e31c2840c42f0f191e661c68798a0ff3af45f9507d8ed21e420e7c1cf0382152a83dc24100460f5a83cc38d1f8941de3dd870d0ec60a8483ac5e108a141ce7248ea910fd3fae19d8feaa0e3109428b506f9fbe0f5a368c6d102cd2c960f5855092132cf457f8a77164a242426e8ea0a0db1894636506b89c2138c56d5069819a032c44c5067888a180a832c43118d23aa422750638da221d2830c6770bca1972736ce6d0ef5417e421905d9d7a3d1282dc78d0f3a163a82cc1c10a9d415633f8a24a0a312f42f586470b19413616e8f92a04b1c547c950218f1a1e7280bd01708a9406e31186769f1b1a044594e8f83d2097a6f3caf11b7f19f45794daf8cfa25926aec67d142934c60ce8f8c9a3322cc2dfc67d1169001e0528006882f105c2df4cf1881a1e9a647c03320352fbe04f8bee98bb10bc6f34bc78b5e2f1a60ac09f18291086054842097cb029c5b740cf821e033a03dc02900f5203e263904c878b101c1e240d586520352400c03120411e6626b8c5c8d0b014434246b781321ada37cc3190f31172e0208be48b27165c747408f8b6216942d7904f07a60f44829801d011901662d2808f191e019c035806d1a2616c481890250b5a0164696880f0df220042c9841b0b960f946988d2f0e9a15643ca84b1190e19847e8887a8b27174c2d8806900ce01b4678806b1a2619642c9830d1e7134561e983d10876343e1b2845e991f023c035806700d2195c407880107b201642d88d0f191e33bc0a183d2906f213441b4c8f87a60f44011836d191e08fa687c5ad011e203c02c86f910020f64036806700d6357468a8d0f0836172c1f28d191a2e0f443a683670f2a344464386610aae21ec7e784b09a1f203c40083d920aa023c40785b110020f64033806b00d233bc2d6865707a60f4425c802300420d941b381f71a1e33ec1de80651a2e037c29e8ccf08be224a6aec80f0b6220041ec8cbb8476008c1e8408f901e016482c85b110020f6404480410076022c0aa808f000201a4036806b20a238646d78cbb1aba05ac6df810f00b61a7c370850703454166407880107b216c482bc08920ab00741e850538cb2195c429c149100b12f43008e748df32004036806700d620142d6887703ae093c37e875307ce0de4429848f0df2124c3408882909b01a4035884280b3203c4269053100216c41ec806700d601b468980691b5e0004045808902aa05ac0b7803b1b7e357465d810f00b1414e40785b1109a414c033806d00d2064c6785053900241461ec904f8112412e00d823a909b203c40085b107b201a4033806b07a20f4c011801d096e08ec0448cee900b16c4402480383ae093a37cc8010cae01b4033806b10de16ac2d3880310d6075c12786f90dea1bf43878ea70ea60f9c1b98379109a413c22f904b092a031443887df05c20a92827c06900da10b421d84af10c541360a49036a0971264435837909262132400c5ad100216bc42048018b5e2002422cc8703ae20e641c87a2900316c4033806b100216940eb8845049e399c643481d85220b3a40bc19d06b1203e2d2881d0b5a206464387a10ea601b403385af101e0f9c2d887fd00d61e8c37f88170a7a093a40bc5ad1032169440e8c870f3a1e1c28e85af101e14fc82588170d0219fc40f8eb51041412e1bc848f102141261a18fe2a08f17fc2ba50458a4e169c2a54577821215da821c28b06360c4a117c24513190016002822ea08313dc074503f86f23cca81ec0cd06f22ec281dc61d0c2618645b1503995f20de45685037887612f281ac531004940ce46188b505ba242a1e2c35f07b60f1279fc5991e7d40c60e3823a807300e429e837ca01f1344195900e8dcb06fc10746bb84ca02ac35d41db8d521b940ed502f8bd6179423d502d82d6021a815c431089d40a621485d4a04f17042b9502580ce01b4683502388ce03ca810c15d013601f280fc5fd08bd40763e0863ca037092c03f5019869e197280bc76b0e2a0a9280ac6010bea11ea809c1bb0d8140467cb85449e4309a4790500f8b621972661c32304bd328e66183df194540362dc85ce8dcf14942a5457784de1b9a2b9c5770be215ca805c5b71cdd402670582471c39401e3038f9ea00b0f342ce4c5d8b6e020c2024005802a001462e4fff863e) (ReplayFast.packedGroup 6 0x594064897d10a6412c68dc6611a35412e24f88b492fb19f42bd8a2092f725d42d789eb13ca432c3ce87a10f0e1d4c8558499219925d62d690c5143512e63198649214e236425c904b039a424401242bb846616c42d785ad077e25ec4ba898106f20aec33e906d12fd0aee2d885ad12f6147415d897d0b121e743c3853f0af625fc24c90aca09f195c8279052a19b148486683790a7e0f9c2bd8079125543362d789eb0cfa27a2862c67d2152126450c50b5841615ca1a4c14f069212f42f98676a0eb0a0430f8688a09b0a0414f501b9f2e0a927b7c6071fa53c1681090ca9adf17fc7424cbb9b5e35ba40ed03110393076387876520ea0a8a119cbc704652e967b78fec90fb18ec2a04853944e16ec50f46bd849231c215dcf05130108ce15d82328bd30de403c90d485770c6480d42339976214c324887d0466254c33e867f12a2435c4a4423390fa08cc57f86490cfa19fc57e831917c613145774233a19e21f465d908f046619241df82bb0bd242d433f88d90632431428e90cd03ae413403c8ba517c6131425a8a471cea0a042fa8c1d0e9e1e741f286bd0b11307638790db053d2e963248319219a19fc826807911b2214c5248d7905021314402865d026a43442c48661174a307486cc043011943463ce87a30e1e1b6414f816305b2205a826caaf209a2ab2866c99d209a430a862caf5209a2baa85ac87d077e08cc8478cbb05761924580831917c612d473a8edf8bea31b22f4c9f713ea19fc30290cd13d915e61f2841b0ba50aee32486391af219f446c8319098a27dc4cf8af71496197428e81d70502185416e85ed0bca17a414f83110e221c2c196878f0f2e1c5c15d85410b1207e42ac85b90af22bea43eccbb10a621f476f89710cfa25bc302867f219a258276fd0cf046632ec429887d1dbe19241df90b5218a0c6486890d90a3a075c1bc903f0f121e443ca87530b120f8c35ec5b90d79436685b904d12cd43464a0904d128543163248919123619fc86b8914a16b214c33e88d9123625144b4893d03ae0a0416e8ee99dd240fa7eec28105ba0a7a76fc92d0c9219f4495867f21ae2492429c4cb063e214a43ed0cf046632ec43e90c5019a19241df90d11fba436403c8edf0cfe236418c90e103ae0de486a83e7098a1d3c532870f216943865ac904d16853b7e0668edea1b319244e389c50cfe26d486bc319209b13145f14fdda17a413456a436d86da3f72868c0cd0cfa2b5c76fcb5b11b20de476f50c5944a19f433f8a231422413630290cc90fb433c43e500d939219fc4db487da18a033465d908f04660efc43e900d21a219fc86b865b098a12d418a8e75065a09fc2fa85ff0522436403c904d168a298430d90db05421c4438587970e2e432c15d8b4103f215d286cc67f158e42bc51c90bb0a3a186c3858689085e122455950d799760c640a78804a1a340341df82331976431443e80cd21ae196c26284b51cea09fc2fa829121b201e48268b4721a20a8438887130ea21b5c86ec3e50a12059a868c2d921a1436656c8acf21721c4c3b4887f09122ae286bd00d077e08cc65d90c510fa436403c904d21ae2d7286cd0d715b140361df82331976431443e80cd201a436432d84c5096a39d413f85f521ba19fc63689b6a1bb27244df837921be436e16c8640a1b308cc65d90c5077e21f480680cd0c92436433f90db06f2236418c8be3131226dc14090dd21bf434c15050dd85b20b6c7cd88a4a1b719244de831917c5436611989c921af18147e950d5819a0f9c3a787550eca1b642298875085a04d425e500d9332265c33f8605219a264a43ec0cd0d0219f486a900d00f241345a384c510f941360eb84b386f212ca43ec0cd11b20c645378805209a04d443e8712a01b2b3c46c851d21721c443cb900ca1ab19f406689bf133223641bc898b209a434e6bd8712a1a319045ae50c5a18a433e82883d0a19b13147e950cb8a4216ec2c450c584660efc86284c5215242ac28e8379219642b2862d0c5046619241df831917c628644f4897f0a3a0de4865c07907ce1d343ca900da01a1622864c07907cd431e3408d5ca18b08cc1df909f0a3a1a0433e898113d6285403c837907ce1d343ca85890b72173621585cca13f19f450d504fa13e412c827831f029206040c181b101c9430e4cf867f133532ee1198cba907342fc41c90c18cfa2bfa41cc67d1562267c41c8af6a17f19f44fb4941928a19fc4a050b792d219fc4ae4daf8d0236ba76fc9c7216e01e476f8710a17b2b1433f8ad6a16f271c85b8a76a17742e433f8a39216e264a85cc999148642de0eb90b585020a8a859cac70cfe2b62858cb5d0cfe2d12857cac10cfe2b3a856c9810cfe25e2855c9eb0cfe278a854ca1b0cfe2832853c31905220cec18950a383ae40fa41cc1d700f220e463850a1804608ea84fc01f047541461b783650a9140f614090a084672f1c82882332079426e7cb82a2a07b0c747ef4feb8f221e4c38a87691bcf379c1514fdf84b209747e1c043010d3b360f582589bcf17842294d7b8ed21152259d03f1f860f9a119cbc7063a08cc259831d20360f441b68d79098a0c226bccde70cfe1a045804233978e0c7411984b3896641b47664bb18cfe2d3a119c233178e427c18e901b1d9908ce18e901b178e414411983d1004200741b280e71af22d645b28a2315aa)) (q (ReplayFast.packedGroup 6 0x4332876c7bb0c7943368668e50a1d71d443b350e9958e435c5978e51169d439e0448182a1cb10c472850e382da0d52870d0db1d0a152a86ec1f10aa1436e2ff852b1a35435e597843115e143562298af0839f073c0a250d3a16e0c42750c4e31d41434630786150c2229ca867c141214d429631190a520c1433625490bb826a42ea4e6c6150c262732865d0cb1416137450150cb89c613844fc50c5863e346c0c1801b0111430e0c5817ea17b42dc18950bb89b63f320a2c31f216e00940a28d1a9faf0c7c0a08fd6a17326b47af89a4a16f0a5c14c80249f9b3f3483050af87823692856c33f06a542ae1eb8402a14b064c82550958866293a848c8f905b62992810c52120413a7e19f8e9ea113184c30a8a4ea1030c4483cc5930c05418619f8676a0b30b7417088baa0a71354828c31f1f3f181c3248f9ea09f0b848194d6f8a9235bc2a8504b83323a7a812c5b320f1406e30385b30e99207619d88d90c6a0b9c40e4f9180de3e427ebc291068e0c4a7d1cf1f07793d561b785489e0b1c343b74edb8ef21dc47464eb98ee21de274cc60f0c2a29da740c19f02c116362d8858c9cb71384844430980f22ec2047c309011e0f4a72acb2f0cfe2cfa6bdc4e909c22c4a047cc1d011d15be68d85f50add346e11d8e74917b0b7417088bc983b18242d784d31fa52fae2748b0c8613023c21d84c7061126563878787054626542a14bb18502031c16d8e9902c92b5e33e892c9597395431e4ab58a5607842a54a3b8b5a3f124ddd01b1e6526561b980c508bd261e5a990cb169525f6263843b009625d6023845e928316b482847538ea608ea2e8c5b10ba1244e7d18790921f0de448b48a3885e2c22429c37920c91af63a88797207e1af41f348398d022d1a402c0cb08a11d4e29590588e9b192472d45e9a18e42922bec3791db512e67aa867d17610f8e03c8166811f2f1c0474233819222d2047c3d30466195c1a4808f07c62bfc33e867f15fa126457743e3846616c42d7904f011e0f8c4a9867d0cfe254424c8948893b249c14f43e387c608cc2d8808f0cae0efc24e84b90a3a15f40eb85e90e9a18a4402867f00f212643a98a470e220a0415180c7093e235a402c07914960a043a987110546031c24f88de8ea71d443cb885307c91d363a68d788c2f119c66f45e98b5e2ac4557867f09322ab22bec5b1218612644ce44b98b5a2bdc57a867f09322baa24ec3e3011e08cc2d785ad0b62196432b83bf0cfa2ac457b899f00f214740eb849d100a236409a8a4b05020b74868829f0b121c442dc87510af112761118838890b10ac2e943e3811e27dc33e89f50cfe12644f6408f8466195c1a4808e8577088c638408f846616bc2d883bf209e023c15d89710cfa25bc33f849912c10aee2d7865705760f8c24285e915ae42f433e849915a912162d68b5b0cfa19fc5ac849916850f8e06685af0b5a16c44ca89bb138e0de433e867f138a26d4314849d130e228c16d890e8577289433e867f14461264508408f877e0aec30b8485011e14740eb8379207e1e243c887950ea60f8a1bac62505f61902047c2330b6216bc82785ad011e25a485b867d0932259a047c4850576185c11985b10b5e413c847808f0cae0efc066807921aa0dd425c867d0cfe244c31489410aa6189432082fb01c6336466f8ce1082a0e742be87810e85250624c85ad14c22d04140861b0a42432c244879d21022c32489c0cd0b5a195c858842b0a2e06740da848302ce23fc58c86d50eca3fb225cc2330576185c24283bf00f203342d684b916ba12642448b47163621fc3b3876b0ea21b6486e44b98466195c2d686810e9a2d1a242c2330b6216bc8278485128a19f44a084991285121615d8617046616c42d785ad0cae19441df80cd1226121428e81d712ea41b433e9061216612e452082810c36120c1518beb156d25d62d785b112ea18a424c867f158642ec49390ca92eb19f42d78ad1219630743ce4485819a0efc857867d159a18a451d82810c3612144ba86250c82114416c90250ed525d67eb8f051595121621784851569244e06685af0b5a16c432b8acf12262b642448ab910fe1dac31487152171245e0668feb1e65244e3408ac90e9b10ac313c1af0a2d185e15d82330b6216bc82786170c4e246c33e906d1231189e313874d06f2147415d83bf019a25d2487d0d31f251d3611985b10b5e413c15d8617133219f483689968c4f189c11946178b620efc313851d0e9a0de44be89171236185c865879d0f0e14fc2bd89191a8612244878913050242024bec3bf019a0de428e89759d021d3c3ce83e387c6214e2c4841b0b72174a314c29111b20cec31482eb20620b3a3aacd7b0f211d362d785b1133219f433f89970932264a313c5ad0b6226fc33e867f1d7226f215dc2330b6216bc827808f077e0aec313874d125a19f4836892a8e9b0efc11986570cb216c404785ad0b5e413c15d862710a625d41bc851d00f20f9c3a7874d0eaa1e1c3ca86d9207e31c42c482450446201409a816502c603240ce8d1b0cb222d44bdc2f706b125d61df808f0c4e16bc4f5867d20da27a2429ca1b0cfa41b450c46278b5e196432b897512f6214c496892921961e743d087870eca1d4c8668c6d0c4e4252429c3790a3a01e41f3874f0e9a1d543c387950db240fc29f8c710b1209141118805026a) (ReplayFast.packedGroup 6 0x52426584c10f120efc8478795130e16242dc856ea1b70bcc6f389b70d7a284c0eb8b4f0a3a1a445a99091063e3b8c86b90d5219e299a86ac2810c36178c38a82a3053e032c16c8fa911f5379e17986911bce4032851c06f07cd379e84886bd0d220bcc18f90a304fe17b414885e9097219fc0eb837521660de481f87910f261da438a8de7053e032c8789032a1471a44179867f2146433c53c50a38d220bcc7718e550cfe1af42f49091063e3b6c878890a861b0c341aa4ee3863e052488e46bd85e64244348831f0c1612e4806851d21460dd45638379216e440c1e08ee3026a1af487450b7829242be19e9042a1470a2c17986910972182c848831f0cfe428c59f837521530aec56c50a586f21d5481f50a385160c7c0a48e851cf1424617986911af1406e7ad841c9edb0b641a846bd8ef21dec3c386bc9dc70a2c86b8b4f1cea3a1411182b10b1e03143ce876521a93ade17b8350979f17142e74b5b8bae15023dcc28105ba1a247d2853b0f720a7c29e863c95830a0416e8bce95772f1c5204aad86f21a5e5e38abc8d230c7c0a08e9e8c53446c3bc43758b5e1d3217ac6211d6d0bce24486970c52051418f8649214a0bcc24b9129223e445c27f82f5168629845868b4711ea2ca4887808f01de13a48578ac085eb0c7c324867f163629bc5ad8901166a03bc26e910f011e36941e08ace85e7429434b8629028a0c7c32482f3168629845868b4715d62ab4217910f15820bd4506911f16520f0427484a90ef21d9488d8fed0a4223d41ba8b4085eb10bc34b8629028a298418f82f521b623d409a814901de2ca4274869085e7429434b8629028a0c7c324867f163629bc57b910f159e0bcc854911f166a3b6c24f890085e72d6c18f828b05e6436c1578149018a438459a469789261a5a556c61b0c422c52527cf6d08a51a5e2448696921342dc3854697921218a418f91190d2e2bbc5888a112036299414088f921222e9234bc629121242948959119223e3b8c55d8aad147226144e78a4f148e0f041bc81d709d210cc34b8f32955b18a4484912b2232447c55d90a51dc613fc047831f2036186c28e911722020a0455684310d121e343c487610ef243fc4d090a3156543fe21884e91fda12a41e088cc955b2ab456e90ff11ad44064f183c122012aee28e89a916062b8c52b8a051576188421791109dc72c545a88b31142a2bcc219851d162a26e45348ac90c42075c1408ee3207d44e631082810f61444e7d6817e9213124c48450cb8876325a484c4890c520c7c3249119214a443c88f8909203706c474d49098cfe44e448490cb2226290c52a8a4b11860f0480d490992122892889c67f22721474865828122763b6c469911311d544ee33f8ae11562444e1e09112a273282c5858a5f226f2ba4479913585020b6c5d250a5863e429283ed07d207d44ce0eb8379207e44bc3c851319f2e3cca60fc4e9183d44be3b4902aa24b44945a8512da0fa3cca889c6210866444a34bc6970f11244e489903ea2570c7c324910ea2530c7c14580dd05e60aba782c2a11e0a11a2893cfa108a52aee50290a31575307e88d8c1ea24b2cc456482bb15e5448e14082db01960a82890c42d1329447e18f8149192e180488ec33d0625446e14086210f19446618f828b05e6436c157816906b1445e0c780ff003e445614c8d1aa2273a8c72450cb940627ac21983c105e2432a887c4d7221d44461408ee291c30dcc2a144e189c2138c470510f8b5e2f8a886c51d0b15442e12786ff0f25325e0a4831f2096325a884c1d71f71441e38686c6a20b252c2c44edb85020b6c7b8436983ae413215dc3c106f240ac8328767026a1e5c15d8e7483df10cc26e8edb1ebd05b61b483a8828b05b40a2828b03dd440e598867d1ca943fe1e090fea20328544e789fb115a43fe07784e91b49414e00d801f20a5436e14582f321b53a7614084311d3943f60bf818121f70104072416d8c0e0c7c0b64edf8196405a0b6c5ad1fa63b7c0b68e9aa197280c45a89d721963a3287cc0cb21bd43be30e90e3885e3e92840c649210143861e090729f6710bc7d94eb9818203fa178ceb91c91035617880d4a1b73a1415650b79d4e12aa829c0e521cd414687380450305408621984dd1d19406e06590728b031e042c0454d872215325d2c0cb17493dfe0988f7e9dbf16b476f90e0828b05142659050828b43e40a285e89adf0b7c4564145863e19240a28d6f21de39526b7c31f0c9219f434090ef1661051680d90db21f205120e7c0cb1d750516829831f0c0e35e425c90b308620f040a2867f0b5a3f4c8718a79050235bc1b98391070a073c85b8e75026a41926b7c5ad147635bc30f8b62828b12e485983c120a635e4218831f0c0e2d4c2d68fd321c6299c140861b204235bc3738391070a07840a250dba1b643e618f864921df401c19f90eea1b71a0433e905320360c7c3038d7909722b2421885ad1fa60f048718a690502185416e8d6f06e6436a6b7cd6f0a9204d428c8ea31ca1438e18f90a70676438a7a4c281063e0a7c16c833f1e9103ee17480faa1ef16b437350f58b5a1542879c62d20c142ee25490bb095d43c60d8897aa0432d2c81089869e970bdc7a550db863e40ac83287670ed604d43a8871521b60f9c150829f00de03140e981830cae152a877d0e31d3d43361e0878d0ef2)))) (q (q (q (ReplayFast.packedGroup 6 0x265477189b5192e297c15d81411485325e34880d7063e307c15d84310f7227ac61fc5af2051307e50587b9085e2b862418b0a936b14744fb8a4b133e2ba40eb8615158210cc2418ae0932b035c0d9831f1179244e218851d13ae244c4f5499381ae06cc18f833b05ce0d4a489c6151f4d14ee14f87130a7644ba3dcc51d0f7111a6140910883db10cc74540d581ae0c7c06a827f0bda0a64145829113260dd40d981ed122623844ca8469138a2b5459d81d706f240ac3b587151e820a7a234c1b3136a120c218851d183e11a47d281d70e0e272260fc4d106f22b6424d8d1a936b26b455e81d706f23d044c3499593d2288c4ea8a09144e0de428e84310c363e92489c0d715fa2abc4fa8a49160214744708ae70782120c56f8145183d23860d984d1063e05244da90fc917b0bbc1ac40d581aa120c06b4469a25a40aa17ac33f182d035606b84d1063e1a44470899303660bd44ca88bd16462b545b28b3b085e0de4274844f0ec23a9c2558135214e30fc53a80d508d2241a45ec0d70366134418f851d192e379c61f8135117a0aec1bc89ad1612244c50448bd863e2af455b89e9028a13a430c84ab117a1de4520876506763fb41a982e911a1379e06b81b309a20c7c06a90cf1a360aec1bc8b09085e113c3b3878f1bce40fa68dcabd156e234452084e908d1325e8548b3e987f035c0d984d1063e346c82989b59efe0d624cac0d711c206cc18f84d10292265217ac69111c2264c56f8b0115fa2abc28e89b5026a0524573814509d20f0472887790ef61e5c638822311b2292417a911b11ba03544fa49b581ae06cc268831f132b3a1468d90c506b204b473c90529327035c18f81b31d35244e21781d71225238606b814189a206cc2148517063e050482548bda2360a043bc87b109561da409a911288d310bc31080ef05ea11a409a876f02fe1d8c7d647078c32186c52946bd8e0e1d62179c43305e907b619f8354828b10c42198ade81af035c0a281ed05e62d14348867d168d0a5e45e89d105be22ba0f6c68101ae0bcc0a286912161035e17988e1052e1af428e80d703da0a4430082f30d22264c33e89b903ae11fc64b9082930f44c414f42978d7a135428e80d703da0a44145827f0c020bcc18f89b71426299c0eb89950e9e1de43ce869116a6186c60e9081158e26d4597843307822c4c2c489870b72198414b84ad08be04d41b990a3030526d60f68601192d1af64c986bd0d22035c0f682910bda09fc179867d1af226e4534837503ae0b747748ac893271a440f6828b05e617a206bc0d705e6238634884b8903b1a04511456f83ae426c79940d78d02035a186c5890617252c256429785320a5c2ff831f01b600941d3856f0616238206bc0d708fe1af206bc6bd09aa14740f6829104fe1804179831f192e0c344c489a5135a188426e84330f5a1e343b787791d1a42e406b88a4861b0c7c17981ed04fe0a2c148851d0d7a180464b830d09aa075c4ca87790cfe1a4472a8b271c9230741e090b2861b13544ea8a010c42282426e84330f5a1e343b787791d1a3d7c45980d7826a035c7ac41ed85e60c7c7a48609103a07b421c8c3f097107b60f6830d103a26d40eb8f4921962cb41798b4f162210cc30984b91fae0cfc5d08a651692146c560481d9e9211fc40e867d0a3a0c347a490cb03da39b4844908d134226a44c289b908660a0460e90cd132539b617988d9214e3f5c1118135162a440c60e843315920f047368e50a11b07b40eb881d0a3a0c347a490cb05e6436c841d0890cfa2c548818a6908662b0240ec51d1e92432c30484d503da0c34179831f136e2cbc0eb9083087230fc5a98c1d158e0f04846899505022074533508d8ef21e742c78589044619848468e74a10707b418682f3136e075c7a490cb165e147458984332106299c3109080a1070c341798f4921962cbc589843311b2429c7eb8223026a2d4c6bd8c1d09562b1c3bd83c12105420618f82810bc61c5414f82db21e223ea81ac6310c063db629790348d9716bc1c586ca9e930bcc34884b90a3a1af434881ed061a0bcc771867d1af2440c4dc843103ae3d2440e8a690f7318543dc4f498d7a1a4458a86131582433c5344b518a6208242ba41ed83da19f41868f4921b62d427a4cf490c1207b4186831f21ae285419f86f906ea0c445d0814913c6088c5078a05078231c42bd86110f3a1ef47b6863c9e930c3418f8691142a182c1ba90b72249379e0e98e7883db0c34179831f0d7a07b4509430d8d020c32470c16906a90c3635e847f061918a63c3870f054a0a7c06285df11c2117a186c31f061a127619d8f3c861b19fc87084a30d7a0bcc6f3831f223a04d4840830d138a26244d290b90a3a10cc314430d826a0c7c0eb8f4916462c9c529851d067e0a0460e8311061a2adc11181b1078223a42c782db09393d2618f8f5f0ef21dec387879721d22d9453a8f4903de241a874c4330a3a446c53c833f183a0c4452082231ee942064ea8a01144e07bc19f8f4b116530fe19f862d210230fa870c67f05e61af48658b3f21b7050437c4de79bce435e18f81ed81ba0bbc15741df83be07b401250d58c66082c2979091874615d26f3c6810d7b1a44179814521620bcc348831f21221af46f38b53169e26dc509851d03ae436c30085ed0bfe0a5c1488a6706ea435456390d7207e) (ReplayFast.packedGroup 6 0x352612482471a91397e2db8e5e9b4f082c10f4d41886641d269fcf8f1a7d33d667a8da702b63502749c4db1d250ede1db85d4a013402468f46258a4a18942ba86e7042219028e4c3b90aa1411e2fa9046a38f131426051c58b4a2a3a8e1c3190629470622084c2a37f008c010829aa03f10cc1e0911b0f3a162274cc4d5064a3a6265bc4d30726407c65b51bd8c8619728ddc52b03c632da193c32703ce096212dc4f704b546e632a8358a36b46d44fa50338cfa40ca8dbc6510ba946d61bc89e8a36706e410051b18cfa2bda8d7c5df053d46b68c588f6a3570fd463051a98a3641d27b9c0a51ee5469e0da897aa34b258c0668af0a34723ec8d0c67f1215467e45981d711fd46764a880cb1255466e48180cb143d466633f8b62936b13844da88fc861b0f041865197850608a4183510f8b4a443a8cac2ef06a1464e0c681871f99464619f831906a130ce304832b1865463e191918d86860d427d7c5b91f5d462e1a28ba0a31316c45e7518783d616d42a551858b5a2f3a8c1c62d09fa19da8c0c62b0b8e15c235ac04f0146098435a517f8f8e3df28bec6090c8e131c32e517b807602228bcc043011145de1988285060145d62198f82a2e716cc2a8442989aa117a1fec42907f9315e2e08c5696a30c941a84a258be628921d3c63116a20e9c01251718b3208ea8b7c09900b945b6111813505fe0c54540516b85ce082c10d41db868a19da019c0330496076c64747058dc21c128b4c01f01bd459e05980f2834f2f040d3516589463f928b1c19d06ad45860e68238800b156c002515f80f22292652c28506050446088819d02263294659515d8206042c669515b8e721ab28acc03d01c9455e1b383a898cf319c1ce800f002a1b028aac5ad0b9d44462d39110a2a70c8c1a84aa98b622aa28a8c3231d6d453e1e68c64a29b131427784bc824304848a5c0b501fd3ff60658ffca29303347c9514785020b745d2514583620c944bd5143880e107a025c04b03ed14be2d285ce874f14bc1d38574a2831b9410f513f89a6101289ec6330a5a15c289dc1ad22670d041ab5131a1ee173c2a585270b9144be1db821ca25b0c6479c8314a2570be4894cc0f06a14496725821a9d830b8c760511f8156102c76a50cb8a3a1e3c3cb90cb0a813916208840b083239121e1c04f078509de0558277083e1d7c3845053805602c40ab80a10276414c02d5119881e0d841cd511787da021c00e83cea22716ac29381eb0a954446293859ea21f170c2e75037898e40da880cf791f2543fe2d88e709ed30cb47b4468581421a1401587c4a1fb1cdc1be50f19d2e0582874c59907a1438626a8e88a1b70e3c80050d78cb20d42867c44109ee11ea866c2830d1139e61448e789e273c4c02e50cba21a074c1118258a18b16c42e7507b810e097a7ebc5ad1f8b0e3c7e240078812001a2f3c2670bcd3c360818e8a986f136c61b48bd864222f2365c4d30d953a6632190069c6f166483d4cb78b6638da647c09d191d313e2628cb68d3b16d47eb431b86363a62200c0511e190ffe200865707fd000e08480071cd61a740098003189d43067af80d6a113131484450b989ea10ac0d78517216f195c2ea42ad864e079c15650ad886604dc25550a98a922ad47de50a3819a3d3a84dc3270cb942567638e971e9d42361a28350a11313bc28b5083863242b2840c2d104220b5a1c4c52907121522791c3251e4541ae2d6839521b9419e2ff85f105a1414e77b869aa0970c943dc503b8ad2180a629c3250366314a814c43108a5404631985749faf14ac0f1854a9f5b3bec2b88fa78b8209027bfc185030202dc78c4d7b80920392271cd7b09c62cba470c52b1c090dc6221837083eb40ec47040d183ea0342126c229049932de27680e89967044c65b8cb319512e2e493858a96cf2df45c58b669ebf192418f87b89eb31c543e1863c887b0e2421e845e9e9318c48334e058b5a152a6e8ce051ba2092c6864f4192820f42771c22906013a6e2d68f9c97173b845c5824716f12fbe01a8bee9d330a2c1574141961205045914e8b815e03ca61bc411186d3a1684a8a569cdb090412c4c97992e25fa376c6ed012d0b3e1698195059d034619480d0983f307c4e44147899611240a388a387a213020f2c14511462b9a068c1e5051a03426f3c63315c6180a068c0d1055d346e2d68bbd047d325e4ee82291445307e5b2822915552ef611c85a2851b0a34147802495c70a4c5714b3d808a2ef2590c47908de180a571c2950049138e2718b08938f41ac4e34add95920f04598444f8f761d8c227902b085e2c0a512c601059d271e56e84e915c5138627088ed09d2238a4dac8f309ba23aa4cac29b0c050e8625283a0817703f476940b9817202ec30149938b56191432e47078c1e1c1a489c283050228ba470c61116411ee6268865c8d2716ac32284d11cdd1a46808829e8a7719f41bac9d705be22d206ac0d7091e03520f6c62108660f04274869303d90aee0c7817e853327040eb8a1e852314742c4414187822ada06ac9930d222654148814101aa430474c867d144a271c53b8b3d03ae0a0416e84310a750a4606b8ee3053223820f6c4e903d9050606b80d50cfa1a440a0827f0bda0a64145829106ea23844da82bb1316297c4eb913314850aee60f84310f72244a0a0c0d50cfa264c34880d7063e)) (q (ReplayFast.packedGroup 6 0x1a40078ccd00a6065466a826f032e1a3c66f400d837e3374204800f199a014c1388cc9015200342338cdf0332064c66a8cc71e2a09bc15c80691e3a100478d8109193a0ee46708bcb19ad00360df8cdd04e233240548409001e3334029800d19aa0644663806904f2099c3464279801e15fc666400d837e33741388cc9081202a40078ccd04de15fc0064271837e3374204800f199a00440c3818d031632746638cdf19aa029423386c2837f06fc1dd8c9c837f06fc6704267801e185c66641bf873e06fc0078ccd075e33642ad8c6704de335410a83a1045f3b9c7c042158316065466481091989084e1388416838f073412041bf812600e41098cde8073003c6668197033206346628cd50aee3322007c00f037e332401c8189030e06340c58c9d198a331c66f8cd5021a01a4669821119a2332c0518265005a0ce40e34213882a0ebc66c41bf801e06740df8c9d042a4574662819506ad071e66e83af19b210541e141bf801e0424662811519a60844665802d19a2065466a80a10f522f92007ccd1001e029c05180f3999200e464e400f84fa003c669821504223274665804f0cce09ec3508cdf1e1203cc66a82651e6e336c0df8cc503123324117898d1dfe333c1218ce3038e45c20dfc00f19a608540798cd504ca327433386a11e1209ec66f83350422332c13e8f0104ce16f46718cc9030e3c5413a9023048a33647278cce81e709f47808335032a06441d08cc51e2a336413380f319c60d6c78b400f84fa3c0400787031e5a199c64e839d00720b641d08356801f0b6419a8213001e336411081bf1e2e3bfc671400f842632743338f2d009e09f478083350742335413282790dca154c13d8cdf082a3c74007873c84f30b64110421384fa3c0419a8039042633246658eff19c609e466781c71c9e336402a83a119aa2634121823b0b32336c036840f12190e860ca81910332331478a902319bd09f619a86990e02199c64e8039042633246688ccb04fa392c667827984c2091413c427d99a200e466480a71dfe338c2a982090ad615a466c8be504fa1edc66a8243199e06540c881990476166c6628cc719be161466d846707411ca60518f7c8ccf018466843358cce327466880a317ce0cd410882b51e021ca4899433599960cd466847298312061c6628ba3198d0cd63338c9d005a0ad4051805b0d321ca478083c7066a33521e3c18b032a0644664872b19890cd6051826522fe0cd41218245078d199e01c821522650f1e66782fd1cb10ce620583c2856f064c33b427b833206342de8cc884cf09ec0c58267199109ee66a8273078e00e410a8cc919a2334c8ae80a7056e09ec38187010d7e1ca45d18339198e199c3a143c7993a0f1c0348cc7030e332408485bc878f327466a8273078e04340848cd3199208440c68cd11996337c051802d08320f0a1e3cc9d19aa09cc2de8cc9030e06346638cdf08320f1c1cfc0a319a1099e0c88199198e337c034841919a2099c053839f1ea11cae3958cc68e87064c66f45bd993a028466a8cd117ca1c0c2de8f2d1efa332a2dec19d04220d5a1e3c0b300d2100451882b7005a24421adc3c70ad60d6a1e3c46100460ea41adc35b19b108162b583a881eb101c1af83c6807300441098ccb01ea33646708039040903d60c48cc50022062c66a821519a6334415b80f4802300441cec3b319b100460088189198908060558c6e80233334670855b0772335c1ae818d19be10541ce87431dba1d0473580110572062c66a4011840200445ef403980721e9a102c3bb19b903d613283b3193a028c08685bc801b014415c800d1e3a3c3c798801104090036005800d01e91a3e205868e9223334c1088cca921b0994397473d873a1d5c7c0461784c633422bfc55b19c10d6e0cc861680730d74204803907360624662818d0c2d00e629e835d0e7a1cd401c83d90e861e04668857f1e36102402a80ab06b6062c78e826519a91e9e1dc8cd68e8f16641e883d3004612d4120858d04750d6e0348cc700da336c0358ccf172a0d6c2ad8ce3199a166477d83d3206212d42c640f981f20b42384c06b20250fae1f5909c8bcf12dc73d44178ab2306c000800d18510d6e2f3826708121c0c38087091e361d1c3af8f0b082e1e9c1ad83610b0a0f641e88cda913f326c7a644758b5e3f22193c5b1064d05b60b68345075e15ac801446d88ea11b4301488981423caa42ed00d0cfa1ac634089b8862f0c7418b436b8466237a0b6c56b02da455c8c185c90b4a28aa1b1c36306d62444065890c86d7031c064897686c7227c44480cd1135072e265885c82db15ac0e583a906d62fd40b642c188663e3a0b6c1cb145615ac1d48023041e1724317836306d6400400e86b10ca216c40b682c1051207dc1d98220839715ac0e585a5194f460c2e441cb8ad6460c2e485a30bfe072c10780fd05ce3b2a073c04101cd31be1ed9142983709c437446cf9cd61b3c37080f3183604ea494cf5b083d004e009839a862f0c5c0c88310912b22544a680cb125108ce8348233125912a62188c6f0951044e09b8eac822339a419280e2820f044c6598111194e041c6574f898a423e228eac3ab0a91474e107821ca3a3148409b8f66a39f0bdc7db4ac18c2a2b028e6c4310d2b1a5415151cb886203242284f13809e3c4a882c5ad14593e3e1e091050951) (ReplayFast.packedGroup 6 0x31625a3cbeb168d34761ed85889a233b0c31e4bd58c122f5267fc33f06230c641884ce3832e0b5a670c08f0fed014e02880531b21337e6a4800099bb260417088a699b726244bf82db1149043e01580a1021e016a66cc06b04c23c723aac06b00ce3442382c5b50e0a1a747de42e585ca3c1a29fc3790eaa14fa66bc7f7092a0f441d08d1489df18bc277867699ab3d647a7425783d643d434e90451dda46ac12b47058e0a15221b5c23306d6254c06389f68e0b206c0f9855084eb07740f48024834b029c13a87050349334e7f88eba99a3067433d4ccf999e467406480c713e9333e46e8897019a22ca63dc4f7208218b463d4a558b86096a2fdc5ff0bea17ec30081cd1f591ea63d484c08c1f18543078a54999b1c1c3108a78949b138c59f474d949a1d32147c4d5051d1ad603586b4999716b48984cc987b603d2361c4cf0d85331e2048bfc96cf3bd45b343fd8b5e0ff2662c2e7231d14b62969180998300a48b74cbf85d244ea0fac63903e932ce2d88cc28fef131c3fb4caf82e20aba602c5a71809315e2d28c56994f16c47364bbd8b4a2ef20fac60f03e9327618c8e9e869313ec1a44c7f8b6a3b32637c585011d319e0238ebe98b706b41ab4c1b8b323a0a06dc0db01a63db2603c5b118651d3606b85b70e9928461968f7a93cf1714824481d903a279c5088c6d0c46415240ec9e7103a2842511c32522f928761428f7a942f082c84349ff9efe097a4f9c5b11cdd279e603849914463d5c7e88a2d143a16b42d7848f0906285c4f389f313fe15ec28d83791836424a436c60910d930f6267907098530e4c51d4c1b9ec61d9a603c4f51eae12645114bf58b6a0c8c76642ab8556038a33dc0cd02c115062a08f9714b5003627d800d097e12ec0c885f30cf5003632b800c89f313e40e54be7817e0a6a12bc25f04ae0c741204bdf88561282165c5cb05952f2e1919128972b149c583c38d20012b8607782be957f067c077831a94b70a0c15141099b76363c0848cb8949b16a43a641fb8b4e07ea518c2850f5928ae01a837b22b601f24c6c1d70f161c348d7854092ef09ec2fe914e9223082c2b4800f1d920a6a338c6710afe1722001c40900052436087905291b717fc14a8293112b3ef48004537874214dc748801b01bd1a4614186908f8b0d148c147b7871a45ca3dac57b1a691ea60a9819309751e9e66083dd197d1e0e1548f188e8722543a180c9019a22c23a1c8db018e27c239ec0cd202d1cae2e1904886ff18ac33b405f8a7a017c775837e8e130604020817e8307011c02181828de7316c88c46eb8b163d941804459864616c48be42af8082021a147c28f055e124c23f8b26855f0a3c37984d3098e133432b82af157e2b645648433092e1374469819f1a86290c74687710f061bac28542af899a131c23084ff055e0a3c379845b0cb611641e0843309262d4c24a84dd1c92242c3bc877f033e1dc436c8e8d14f23b042f480c71d8e36040478aaa88b3124c59f431b818e0b6c08c91071f250abe147849316c90a3e26686390972131c26984cd051e1a0456e428f8c721bcc22c845b09a6131c26686570e061a04881847f092a2c5447e82af051e285417080c70b9e0c6c2dc901f14d10c6e17383d31acd0a3e26688fd098e196c7608a6905be0bbc14742af8a3214748008b46851f2c5447e8a6901de0c6c1578a9d051e04dc07f81531b0d1c0e3408ac88e0331fc31e46f3899a124c65d46e989c62d4a373c5a920091b0e2f285ef20151aae01182388d1f00d404d81590d5604ea23ac5b108e91a3627f81991741199e34084010c79185e2d78e528b7b16c4747459b8b8619d22bfc645180d15de8548ab510363ef486e453f86f214fa2a6c5250a9915961908e79008e3b02200c615080215942bb904914ad15de2b284010c26185430687b50cea0d0c526456d865605fa2b2c4010c1e184459c861514be184c58583a52169100630784011662183c3098ae089e716c45164455874a3fba200c5c50801105e17183508803184c308861514b62cac58383c789e63f2a1e1c5b10ba90e86010801d01bd09be1378d1d19fe091468b439f86320d4a1cec5f30c020b421adc6071a7109a6134870886730a0c0eb91970452200c0ad82a2866b03347f884548597182c84d42bb845245da15cc3b5085109f61b981d31e6504ce15d813284f70f3460542798b6a07ac3734271864a0d52137c26f1c1209246eb426f8496091c6ea426787da415a117c3211d8108561f6808a84270ad48d9802d0de507260e482cb041d07ee293854e837f1654079c3d707a2132425e403984823fa411d40118aca15b4301400f8ac640ea006c6730be21672005c69f1f0100060df8cdd01e600042058cdf001600e464e400180023274005c00d073900060088cc9037e3374079800f199a07ec03480010016331c0c78191198a335408487c5187907ee0088cc9037e337407981fb001e333401c86e919be09bc66a82151f021a8c3af8420802306fc66e80f303f6003c6668011030e062c64e8cc719aa01a413786e881e7029405480f283f7003466c81fb076632720fdc213001e333413781fb19aa085411783c68427154c0068cd9001e33341d68ce119ae084c0178ce3078601ac0368069199e336c66391570b320644653400d837e33740068cc503123324054818f198e))) (q (q (ReplayFast.packedGroup 6 0x8cc5e3863912e22b5c16e904d0e221e5c33e8d79133e2bfc558842b00f214742e98bdb158216e48d3842d0b12237c1df83c117622ba409a91c695af02ec33e8a4a92e3075c883423392e208cc8c58ad68467462c4b8909f1b362f1c4b8881d0c7219f42f489eb085642945ed91a70465366e5e3897103a618e433e898113d617a403c842b0ba62f6c8d380e3046600047dd8f1f077a15ac10e4971a316405c5e38d9b0176437c169828105ba19f44a28ee912e1366e80b82d303ae366a86fc67d1279405e890918b21be033416e91490e261da43408bc710fe0b7433e901722760de4898513b9572120c56450df819a0b748a487130ed221fc14082dd0cfa437c29e91319072120c58d5121a3162f1c89080bb019a19f45378a77214a290a890c0bb0cfa262c0eb8a6ea20f19f44cf44558c621152875c33f17413eb61428fac94a3184c30a8a5087cf43ac1f34a238b5e288a12bc5b104ad438606690de91630b7c458509b8982031409a8164a10316dc5ea4fbd8176236a76fc68114c129a6071800093fb0334000463b85021a5219ac6390cfa1a0431d85e91b5e0cd454e48db8cfa1a04534434ba14603347bc42ab8632469a07bc1a9211502ee05d82ab01ee0e3c31788db21ea0d2c84081970ced03de1558f7f01ed0bb6309861113f903e60c6835681ef3b7c31c84a105da0aac05d80f903e2078431785ad11b63ef407b834b05a103e615580bb05da18bc70285ff069603e276fcd9f0555311e2fb8e4104b517de27b8c468a9716d459244f185c23b7a1cac4f10a2d082e00c83950a960e2430385490bfa17dc2f8820a85730d0484d42ab817616b455a857700320aac1c78e4d0572398e069842885730aac05d85ad0aee006455a8e4d071e438407b8e630571438615580bb11b60e3c86d85f121ea0d0484042ab817616b42bb88db05ce332c1a08351197e0d5c19282ab0312061c1ce80c29f7b3ef440d8548949f18e433e86811af217a48818a4f15390ae68708c050571438605a80df008e152e2a8854b072a206a1c3c387200143762908f8e9e57192479541d183a2361a86ac4c50cb902ee05d849d8632127205dc3410176426e17381df8856426a05dc0bb0686077c869c8390af6427633e90878d022d32829c1d7200902ee65f909d03be414c173835122a61b341ab909b064a061c0c681891f96421c833839d0b92081c72c816d097a2ef405d8e6121a6117c1d08bc7079d434e31c8bde887310e423d4b47968e2ca284ec3412139430e0c482cca16b06a419284cb02863f1a27cc44109f14276173909ca1530ed422f509da1ae173a84dcbdb06a12b3e21d84c70f531ea405b84c086c7075c1b149bf92d226fc03c8acea0e3063c8e042b99bae117a06dc5fd01b60ae2319c1930981082e633845e83bf0b9c5e5916b1b4e00fc173820b0c6643540ef81f705260b3a81ac0b702a524264848f4e873f0cec1cf420d841a40427b1c3431ec50b4e33e896885130cb437541df851208bc0ef80b505a51a5621780cd0d29077e0ef8e788887110c81a5069816e0382727c33d21a50ab614582ef0559203e727880ea0bb41745f950578e3a2fca527c431149e3d3a82ad053031622f2829c32123293b2e0da8ecaa0830cb481dc1b304e1166e19f859b20c206340c9908b19393aae1148eaaa063073411f494b9eee252c8ba501383263f2a805c59b0e9217d40c983129e330a7c38887971e324312802c2290a3a3ddc1e0879d2242416a7f8c51d0e421c8c3c386fb0f2e150c40183df0b1d3fbe845818d0e913f3e19f8fcd86323f268c983549f7f0bdc5e54fad8452416a7c0c2810f693dfe27a8fca9ecb18248704ecb85ee0d5a755c3c1086604dc75584ae863f301c30484d5063d1a363468fd0863f0c7c7654909826e24227b1c2e906a13d6e3c4879522193ab61148c709947090412e4ca18c420b6c75647a78f4e328c1ed83e119413d5e1308de49e0b0c9478242e5831a19da06ec0dd05c93d460c890c29e6f0cfc799c1a904e13cc60da82f721053cae268831f201e15fc06a4447897e111c1e8400d8b860f340064f0f864a132c787857e9e3316e4148487d881610722bec57d21d9177e0eb80cd1d761d9c3b5878f0e2a0a8c15285df10f93c561968f4c9cbf39b47df81c10482190c72f8f0f8bca170c2cd81990ce53c2e4018e679cce31c2783c0cb05b6334a2cfc2230b3d3c161a18f3c9dff074c5544303865a0c0a046c08d1b213bd60468fbb0082117a775c08d1f76010c0fd45358a6a180a5cbc4c9172d3b9e0a78fcc822319640884edd8b8e3f3a3d3c7a7193d3b5e1ae837a86a706d41a94ecd8b5e2f52003ce6b000d3b2e2bf80d68a7f032429f4ec38c1213348de4ec18dae059a756c0ef05023c1274fc4d90cb93a462638ed69d1f10241cd4d5788ce355a736c32b010616dc12f4e4f8a1e3ffa704c51b0a7d1bfe1c78c0486731e243c9871d0dfe1c5419c430f8c060c3c8b041138866044a6ebc67d051d37561df8e489b4b0a1414189ce9b3f0d2c8c148398cfa20e269fcb4304522a52675cceb1a7d33d677d825899d733d40ae815719d5366e33e891a9b2301e4000460f8c26183a6c3ce4d08bd35266a48d9b0822367a6a4c415081e369269cc449088e009252dca1314b62a6a69ac12d17d71174071472f80d21cba3e3c0a30f8e) (ReplayFast.packedGroup 6 0x840a343878a520e1a175c0550d65017e1758350805b00b402f43b181661b3a0d3c0a1034d0e9e196916c86df0c8c65341bf805e1bca06cc36f037d034606880d8872f18541408ec50c790e0e2d8886c86530f44567432780920e5a18fc18d1fa10bbe1988a1c82670c9417b81b102650b2e0f8854c85630cfc1bf42ad98963cba13ac33d029507f60668f792291079e19191a682a7192418f413f871e43d2069c13f0b62175409f80d3084e431407bc15301ee17220a9c3230b6214dc0a940d3978e04fc06983c281b7125406f80250706361a069c13f03ce16c40fe8323218a2f2c15684d501b63d9479985ef1ea2034c1dd834b0422424413a42ad864616c40cd81dd1f4d07f609f918903ce18246eb858c83cf079c213844683cf07f41d3813f0176079c1938e4b05de086a0fec13f03fa0f0a12fce5b168d07f61d3813f06520cac15685b103ce097c193860b06963bec2fd83b10ae60ac40fe82ca888f0f0c09f40c38bfa17fc2f880c3088b065c0ca8676874f04fc194832b01760e9c2d8827903d62c9463f8e4b225e0f0a1d3c13f0b62175409f832909e60e9c86980f7868a03da1d3c13f065206a48458199074e132c22343a7827e13cc8c486390bd204fc19481a9211606640ca833d179613cc33e918905b23efc2bc832b01761d0c10888b10c620e941d3844508f522c631c868111b635e48818a4f1e0e23f23a1c5b107760d2a2dec6150c2229aa2bcc32b010216f229bc345033607748459193048110fe625821c86530ca409f434b99ea0872194c4f30b620c8c5e58bc705de066c0ee82410c920cf48458f39031a3fa404786010bda130c74f41dd8036077483d419b864616c47ef414b863a008400c814b2179054e2e490c4827f0ca44e9813f06961b2c19480bb217241540a98f410b5a436c1c48577156a41ac8aa85fd0a3217fc2f885930f8a0d1410785790b72076c3a18537031a064c0cb835701860b640628681033620744ed897913c628146ca89ce8337244c15087110e161e5c3448e85033610fc2198b11156636544d0443f965a3e144d4419b94f62a64545901f1509054e19481530cb2270c340813f065242e445f80bb027e0ca485c90551b4a0d2c0a9865708fe1d0c32c86cb068a0d540c681870cf240dc2dc8aff0af6283c4d98ac31656414c5a4415386520d140cd8152869f15ec472419b993a0c6479c4153817604fc19485cf0b720d1485c9055158222c41a58681117e36940a9865b098e0d5457f819d0af6257c5078b2b11ee031c84a4153817604fc19490b920aa22fc6d287c50e86173c2dc834b0d96022c1a285d515821824321865d15a60d3c0cd8d150a6e42a421f815315fe15ec56b8a0f13662b0c5958b4903a6401257fc95d13622d0c59491d116812b762908f6695af15ec4af8a0f1366075c675453789f61fda0cdc6090c860e8429b914b07a22b3c81a819b0cd602e406f801b00c6011c8e94ad38baa0eec11949d3868a3cca1a5c34b0b5a28b44e94ab1875a11ea224c44909f605342614a9787823eb24e9c3290f8a18e44e984a0949f276c4628a7f150a244c5d2434b8696293c194842b14a313d40d54a4f827e293c4e9834b01ae0ca41928a51211a0b641778681117e23d45868aeb1fe62832528c13f06520d2c4e98a4f064a035c2bd908d05b20bbc34088bf15da2c3c47b8ff3141d293e3e2832893a704fc05d8ac086970ca485c834a93870cfc7e4434b827e02ec82a8ac106521f141a28fcd11621a0445f89c30af625745758b0d069628324e1c95f141e2bb41a58b0e917f2a542bd8a968e8718445284329949e0ca2338c5ad0417135486d838f041617f4731881a865304fc3a1832909a210ac19281b3035609c48db86710ba522f62188f82916302ec14b857b11611d0e558842b1dda2ac42478ab1117a04fc5588c3f0cfa022c56b80bb117e274c4e1857b0e85270e07189bf112600023a1cb5715a6270c57d8b6114421d0c0eb8379137522fe24d8ab0917b06bc45e48b1917e0b744584a4f827e293a56bc0bb14de15ec53949d385ba0dd245fc0bb052e15ec45f82e113a51b2e2d7842708fe134c1c586cb080a455c7d14ac982a24452560c06505ee08ca558c13f0652293e2e49154865304fc8694233a282088209fd18b027e123c1198a4f05de0ca48944a4f817604fc119847f1fae2f1c33e860f01ae135431c86810bd220e425c8ac9153a26e46d281d7200a42d488149718b5a181c74444478286111c0e5413f846604fc159c42b03560a360cc903a81b30ca461582b301b20a3209fc23301ae2f1c8c59145064a44a4177897123160c9489482ef05b216b451d857706e61cfc09f81a9216a05ec0628a4e92e318e433e86810bd235e441c8ac9137223f40eb837909e10e560d783948467415411943358bba150a119c23321ee28ec1c2839106e646147eb85ad145a3a0c2bc8639066a35e22bcc3191c9d08ce2bc82330c72123c8c585e892a7303c36645798af208cc247918b1b5d161e34089368af3462c2c3828105ba08cc5e38639091e19f4340883909722b244dc851d00f2075c1b48ac1130e1c44389842d06e61bec3a887970dae200c2bc8589077e2b74263909b1d21161e8c58233091e3ef22bcc5b90b0e15e2119c23312a6462c85f4953846625c433e918b12a525c68c582332362)) (q (ReplayFast.packedGroup 6 0xe61b18039063f443c069426f8b8a09ba01cd1cf007109be758831f12f500e601c918b06c500e6340803906c606944fd8e5b20b218f43dd870d131a24544508447130900e61b19055034a00e45d08397067e022c11e826f1cc500e60d28c2b0d020d8c01c89fb85ce03e61a180f91f9500e60d2905512f224944f18079115a0d8c4e7910f011609bc23f89fb0072329a615d0550d02278c49289ed141e30ac4564d0f91ea25742238a6086c706941db83631071330e47a82e114190d8e1b1857b0cfa034c0d285a51f3a421a510d055072e2882607d05513ca0e5e2d28f9c86c7303c33e8363034a473c31c8cbb0d022f2c47e82d905ce031c1cb88da981f19f40d283630c721a0465d89b916b6473c47e4b5b83ae0b84063898d054a1eec388863d0f1e2d6a5edc681142928b682a90c693ef088c2c585b921890d8e31c90550bd206960d28a2d06c60b644fb4a2d834a45ac21590030909177e44c88df0bbe23ca1b1c3630a7f469c32c8a2c86c7123c0d282e7017639e41db80e306c6224c6b54363834a39e44f582e7017614fc0718ddd06c635aa29fc1a505ce02ec73c867d0a7e27de1a18fcb0a1e0d5a4f5c2e7139b0d048a949bf8cfa14fe4fb89eb125a14fc45a42ad8646330c15682589333008c010801d1a1d234e16c8bca834b069416c81df83be10ac5ed8c0e83a30d141ab41a59dc213cc0e88501090a1704469810105ee06d41558e1f1b82022c11e8fb51c1e09840d248d3890a07442e2867d20aa123c1db80e3137e0dac4cc8d5103ae120c4e688d313ed074627990b903a1144675885d3068a19e428883549dc3034c76fc5a51459395e0d7842b2111130626384c09147131c4514cd78c863d922a6c4610a99044632d811092d3131c66b4911a0aa24420e2d05503890c3e770830e9237404c853486783ae3fc21cac0cd10cd074656081d1076e18e429b81d121a218f43dd870d20aa18e433e896912350746868863d0f761c3476f85b920aa0edc1ca842b1582022c5b681d10cfa395c48dc8a71316246c22389809caf1e6c4c6826f13d6282c40e82231cad0e5621583949dbf41541db8639090a14dc31c867d0d0217a446d89b91dbe2d320e8d0d10c7a1eec386867d03a125a64c685e883a324044b48a1b088e29ba026c45f009a07427d4c187206d3e9e33e89ea98b70bdc62d4fa38cfa0daa7cdc0c712113e0619f919321153b7e0eb8f809817185476f4af785d20e7a55cc6090c8a16ac57f499f93ca0de44f8499993162664605899e937f29bc57b890112d226fc30a863d0f761d8c55c8fb116353e561bc85449f0b24b403c89ea86db46fc1b64f838a4e169c7f285a293f310bc8664955a0563a1c4fc8e9f12a93db619282e91f510ede1db8f679ece0d0c6654f67876e0b9c11090d723913d7617391529eb706cc26883251f8d3d4e7048e909e9313dc7e54f1185d23e6a774c197206d04ce19289a8825f04bc09947bd8f7a1c8276ec285060d26ce19589b29d8b18e425c4e9f819a176483b863c9d1310c42f14e8589ee43ca0e3c62d038d39be2e191109cc71a044bc4e5b8c2218545314e4f86320cfc8054e0987420ca21dbd0f50b5a43dc55a820f076d379e31c904f06e9347e1258d1e8a7f14fc2eb857c95730324369876302ca472c09a8c4f166925162d285c10b99234e31e87bb0ec615f44a28ab91f62234a29ac6450a69375e58c8b3316b245d45664daf91e20f044684bfb8c862fea6cdcacd16660f045ac47739eb63e2a0c1c18321cd19d631087728b8f18ac2e38edd033219d20e3c643038d2b0e3408ac28ee71dcc8104d95868a3fba4d0c9a114a6187453849a18c3e188458f443d934210f244ac9a500f22ada40dc81b1129351e1a283549a2b30140694425884a0f3a67acaf106f22b1a675c87f16110ede1db821c99d30f443d44ccd879e2ef2355c6ab16b132de4ce8aaf00f22542653c0ef19d10ade0c882b6839713ec0e54c7f99be351a58bc6130c222c5a615c0c91c11302e30a857c969316a45a447bd8f7a18f21c5c5af084e0e2c89f4a8b804203ca355ca9f045226f2299cd390979092612489c487972bf45458a80830b14cc35583ca825f45ec097818497ab166411f4b978cfe232a5abc64721a92d263228bd4968f116c2bf4b2d9eba2cd2595c68111f92c96861835687970f2c6054703a16619f43814a4d8cfe2d2a374c3b9043d138e27186e9149a13745934b118bea18047a941bf814606fa586c8cd0d022342236c6811471110e2368574804b3d24221802489a729e433f8a668807134c2014aff899a39ba56bc021003a0382559cfc11f152a66015802900012a5e58c8b3309d22d72545c229133926ce32389b2887b32dc1c984d30b6610f485580431b0e46ec04244c18876228c1b284c094f73c447b68de694d746b447e4a4f83a6093a50ec5dd08a517de26485f6938710c454b49b38b6a181c7fb49a98c8e3fda4d0c3931d21228e21d88a291ef08a411f8d1691cb035c53f4799884e1e6245fc29f0bb618f2458c27903d616d489282588e8708a42dd910c8de7099488f46cf833a30f201cc0ff031e065405f801f00711ace03c85fb8452345a2f7c681141915e63218c06872b13141ca45738c8e2e5a2a6c613199903662fe80d88223193c08840038142000a29bc8392161111e16d8f94828f) (ReplayFast.packedGroup 6 0x45608a8cb5021a3622490c00119be092c6ad4635868203f416641158216045465845eb891e333a1b5c2d90bd60daa1cfc1371e990dae65f836b05b20e7c31a89211e0a350c5e59055125e17a46bc80cb234524be82a85e91af212e480681d7178e42cc1bc87c10bc215ba490c2d9139a0e7c65f836b1a860b645e380f920aa333c071892e8c6b0b6449085a5093a18d43228bcb0b9e0d0407e913306a20e74166892d0caa45840b6492f8bd235e465d90b3201a075c1bc807900023eec86c8d4c925b03f40c6839d1da524861cf8cbf123f350c250405f86760c6402f439f873e0b6407c83410b0f161c48ac35111d7172475848998772117a1cfcbc7113232fc16c88eb122a429c0c3839e922b0d0482a91530d9a44cc0c4839d059a419c1038bbd13323332482c65906b123ae16c913311bf06347d44429a0a210a244cc60909aa0c942bf42cf8c020b3a433c18f1dd11f0683e84528f6b350c6bc45df95b20de458045bf949a2d8a042c08508050dae82a88670f8232fc46989050f6a3dfc33e85bf05c20daa2dfc67d0b7e177c66e47b58f82120c3e087b5120a219c65f88d311320b8433e836b81c633741b58bc7007243647c28000913324144338cbf11a616fc33e8cdd1132237c47581d70d2a127414188ca920b1f04440c2d91e45219e24787c1a0aa0b6407c867d197e18e434085e905c223f23dac34309dd1ace02381f68d2308a443391968bd706bc899458786ae062450b42938526081c1674541a0aa0ace2a08ee10565150615980d30af6150418f90c50b8242722a0cbc70566034c2bd81a5063e19142d28f65072e451479990b5067a19f45528a21120a2bec5398f0716710ace159854105b23c8c0d245418566161c34085408b0f45140d24541a0b21aca234c5af1cb90a360d9828d18790ace15989d303490ace23481a50566301c1e183bb172511a623481a5064a0acc2d88541218a16e433e88db0c2a3994865901c8a8313cc1594469834a45141cb90d11dbe19f45ed88db0c7a2cac31c87bb0e1a448c6bc42b38a820acc33e8bdb0d623b1423488da85670acc0d245419dbe19f42a08bda8ae70c8c2b9457d9a12157c69441a5978e06922b9c4c9079a15cc2f584bb032631922a0c6b103ae245229fd0b914ed11b61e6843b0fee064c8a743178dae0592156c5c12189069682a81a485170a2c11b8316834b069429f82ad0af6034c1cb8ac2855b06942c3853f0072074c156828105ba1ed456183970d023ee456242ad834a14fc23641a59dc2161c29f803903a615040d282d9055a0b745e582ab126228fc4c18a2906723e2a0d2c1a50a82161c29f803903a61a4401c81d3147e3ee433e8283148643ac5144541872e06962c3853f0072074c2be82ad05ba0aac51e8a290a36150424881a48afb161c29f803903a61a4451e86110af9161e29f85870d02278a2c3c53f0f82154c2c38c0f01a5161e3e0853f1396161c16f88ab04de3e9a2c3c7c10a7e00e40e985870f761e2c7c5839710391f0629f803903a627942bd851b11021e243c787c10e3a272c30a891f0b0e0b7c45582ab1d9627641968285194a1a2409a8137085a27848a68fa68b0f272c2a2c6150c7914fe29f831f0a7e15ec2a280d3072e42722a2cee10a7f19f42a285870a7e42e4491868120b114fe2c382dd1bce14fc46d45878b0e431c490892384de2b02490c6810d6735bc4e74587a17214fc6f345458cfa151401c85870d66074c340891512421a44531918904de26145ad8a6a92431a043da88810502244c3c98319067e1c5475b82a5018e22ea48ac6810c72236c14087b51f722d341cb84b88d6742e4279803903a62454490839721b21a4453b898b1f1601e43c98d210e2a0bdc359492194e60a047dc8edf16c124563da888105060a043c98a350e2a0aac359c2a5018e230a2c3c67d0a8a00e448a8681142a161c50783971742462440e833f1d0643644bc86b313b5161e34089cf0c2a161a48ac915091e00e40e98edf090a207424d8f8b137e1e442e284830ed227c44cf8e5712a9245630880390b0f074c2becacb1101151633e85450af6034c18f839712d9151648a867d0a8a15f416e82e1111a12442c3457d8cfa24542a2803903a615f42c3828112423ee43408960924300e40e989150cfa15142be858705021ed4340839712bd15f601c81d30afa1a4614086151eb20a7a2bec1d3127a11f449a8613221e25ec49c45458072074c2be82dd05c224cc2c3888d06f2121c2a2893518161e422bec03903a615f449086910b0d2486140904d1f721c444a7878f1f2915f601c81d31242161c30a86810afa2522490c69105021ed482687110f1e15141bc894512991a4649e893306f21a442a2892f0f220bd43b490931269245633e892d063e19f44968a37123a0b7c445892109222452490c03903a624843408379124a151424387911246302e3b49092946f247430a803903a6443c40e897b95963e2a48ac6811249228627482c088a70de42294363892a27b20d2c931019a28da01cc3b7007206941b1891513ce09bc60588a0922b473c48a836305ce464466281a5076e00e482a872b047a022c34089b1198634fc6e84915876e06941b180390b7a228618f9055052e17be2f7863d0f761c343408d0e855b0b7417088b6807300e41b1918900720d8c66285b10559))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0e0b084d1064a18242bf43038e420ba45aa816113822d7c51f80d515450c061748b55053a0a640b0830106062be41a180db14e2448c243890286871c44389878f0ed23b642a1430388fa0582180c47d20710ba656880db14e20a040b081b3064a27041748b5f06022be4248890305b60d0c3908779147e2a8c1e680c505421c2c38b830308fa2c7a181c0db14e20b6c1408302879b134423e817f101e2c7c09a8f6b166d0d0e06d8a7112060b6c140871b08fa2c7c181d0411ef50c060b080db14e20c04387849b2246240a180c16105d22d7c4e084d1064a1c8451f8f9f15450ba6303893c81f72b0448140dd9db6451448140db81b63db453180dd16c6293451e80da81bb077c07d849d15463d3c389876901ba2be448181cf1fda2cdc7a48b1e81bb036c06e8161949a05820c2c6432331037606d80dd143e03ec0d98edf16be06144e0825d85ce362a0c2c0db093a2a8c0ef8f4f1d7a28fa07dc0fb1696036c33f816193a62d8a07dc0c5045e466c57c847d0299036e4b580db15a205844e08079093a2a8c82a8a1f0506061438587130e3a1b5c12e80fb02ce04dc59b82e9068613bc65f8b4b033e240a174c49d154625ac06d8ad120aa287c141825d030a1c2c38e87130dae03ec09b8b37026a2d8c33f8b4b189e09ee24d814c84bb25ac82a8a1f018e32fc481418582c2270424e8aa320aa287c14181df053e074c0eb8f6716a9058665f849d1546415450f828301b62b444b581df1206031c7a7870b0e261c7436b80fb026a04dc59b845915f23fcc58f8c4f1e9216fa07dc30302c1036e82a80db0c8a127455181df143e03ec1918185166e3b3457c892f19a5061607d857301b503ee24e8aa3143e0a0c12e8b5501b625ac0ef818505323d14385871d01f6088c72c905f060204d409b832d166e13241e6914f097e17cc3008ce281f7036c24e8aa303be03ec59b897704f604d40c78f29065a0b9c83340fb893a2a8c0ef8f450e163a9c06d85a912d604dc79480fb0b460efc25684db0cca3f2c5b140fb83be1274551896b026e3ca41968f450e261b5c3858ea70e2a0a0c06d85190bfe16dc48182e901f6419c58f83a9031e10cc6d884ab08ca178a2dbc49d154604dc0638e811dbe2d2a12ec9ff01b7077c24e8aa316be41541a08a1f144a09742db80db16a916de4e08229143e0a6488689271e8909764b5834120aa287c32785b70646127455181df22a62aa484582e904ba074c0ce890300de3d140638932944b2d7c5128f5d138128962dc904916c6127455181df045228947a2870b0cc6415a512c1d722aa2d52327c341093a193c3178b630cfe2d2c361823c8c9f127477d82e706a228948a9864f0caa40c20b0c16102ca067403c908b1381298e82a8a1e947f0a0c1149041060128f61738f229127224c2a08cce946f24ec0668a48946b102c2088e429453077c14b4a21896e0f3a50bc45d1af50b161628e4a86d710cc1b54921924231fa00dc01b22d109b6035826c8d7f1b7477b86df0d7e02cc8b3813b08c2128c27f49ffa226036a4f8c17b1c09279686d84a082fb0c94303864302f9278683f8f4e93b310cc2748c208bc31c343b185e0939b031c0cf9094937f0c6419f910f06aa061c64e499f8b5a0cfc55a910f047644b2402c3310dd5178615085e1100926161148b8b1e9d24e617c8bca923f2a6402d43e3927626241f18a40916322c477641c383862f9a458c5ad1162247a002c4150009247e1e883eb1ea922c61da8c0491334004294852707a1103e02a806d081e3c72149c0d70479097e27185410526097c58d417b8382226435e8047008606a40bd8ef304e1226630385ad11323d7c79a4899913230141da8eec9133035c7a146bd838241540fb45b386460b6445845a18b620c8c12e8aa90ba216841f68fc28b0f0de481f81d3078643145548cb3083616e4111806f221a32441f4454b85ee362a1e4c1d7079114360eb8c00840f181c10343c9a0aa27521cec8a504522322168c2950d7a0f12167c043079245e412a850c8573010c1e48fc307f226a2002c0a304c6001214ac40707b61e92129c0ab1daa17e412183d922f5004e780873b08ce105400990228307094c0c1429384be2cb2103c5b31ca502160208084829b018c882891f071e152c06dc2e701f20532031c2b91a8612841ce806305ce081c317918d068624e4149865b01b60b3c14a80b505a1081e173820706822c92103c2e7073a2264167834105ce2d4417383570312018c1038e4d11320e840c68187097a454c85382e720ce081c5e38ccd0b0d22661738998859f018c4c28207059e22624ccce7f1e8d26161dc8d869307467c45242cf8be60b3a1cec34105ce087c6a184a105ce454c17386cd13060e74103804b0441260e173818906ad25ee6f784151be925d68ea8eec92db0cac4ff496186463f7a4afc1eb076d077e46981de86d713747c741df85b2077c1b54905920a062c86b495580f200044a7cf1f21b20882299c533114924f632285a7209514ce46880e3199e022c6c8889686d7350c1b582d901f214dc0a6c5ad0aee006455a9155093a2f1c49e834106ae1b342c3818d180a3e0c0a68532929b04d4668493d847a165c5ea8d1a92730c948c649358c261844587404b83ee012c4ba417d89ae05f2499ce9702cd24c64b780cd15f924be57c80cd12d5) (ReplayFast.packedGroup 6 0x340a03fc47517c5011e0cb8d8e805b00b4757802d1be6005424a8493161a11746f680471bde102402a83e11a0632bc02082af1b7605540b78da900d201fc2778cb880ff02a400a8f730d3e012e37085090345011e249849508ba37b42268015076632e46fb80a5005e3dcc34c869b0d461abc39a875f008e0f841ed8d031be20abc73e815502de128c6d49037032e0aca023c01511a20e0410580d30af637e42e088ce805b11746f680471be20d7c07a844d002a0eec22b845b092a11fc2498cb91bee00b46e6804b221e37c400a8c2501a6234448383df0782340c15c88f0809705ac31987f6808f11746f680f5089a00541dd849508fe0ebc2498cb9113237dc6f7835d005a373402583cf07a2409c03f910f008e115c6128c2710ce363c2338df5031a066416686371b160712025c3bb19720054226845d1bda03d46fb83af1bde0d740168dcd1132125422d8457184e008c82a83a1180e012a0b5c01509fe26d46fa40f587b2113400a83bb08ba32e46f6802f075e37bc76b87390d46016c0518de880ff239c1a788e8802b005410f4051877632e200ac47301ea01fc6f78055002a01446dd8187031a062c6d48df51bd601a40b58f1f04861bcc6f4416b80a236ec0c48d8f0316005465c81051aa6454c78140f5802a01446dd81711aa603d465c8105020706246c740f5802a014403f8dbb1bde102402a816b02e605d40b8821b1bd202ac6a98da9016205546128c2703060f64130407f8766087a01fd055016a285a00ac0150dd237b2019c09f125201f200ac015197237a468181b107c21aa43a5875b0d6e323c6788243048e37346fc8de50382306c11d8df10b0a03d200acd0307c200d403f803f1b9a37dc29e8de9191e00cc354801521f901fe82a8d0307c200d41b9809f083637a410d81031b52101420f87590d4e01fc12182471bca3bb435e4405883601446dd840d0812101c2058df91bde37c46fa83671442179c73f85910809040e1f0809f00a236ec0808103083e102c084c18d1be9040e1f08035013e1d6c3ac87370d4e2fbc03f815502b6090c1238d531bca038c35e844d0a720e02028c101021232e42328d8f0206354c1d983b9007a0eec6f78ded1be60d742049055015202dc6d480b300a2340c0ac83e106022fbc255868f0a0a1ab425482539bd21d7c100405188ca363c08081031aa6042465c803d077237b41dd8df3076637bc1ae9055015202dc6d480b300d2102402884ef04c2094c3e444ef87b20224129cde90436094c1288f5684c301a46f4821b04a6107c13087591bca3bdc0e0825117b208e205bc0b701be03940aa816f089a340c255c3e1145511960c7846488e70eec6f9446582120e2c65c43cd832a37aa1c5cda900d2065c6fa83bb076637cc6f7897b0a0a01540ca8deb0d7637a2084c057033a0e2c0844395a0aa038a1c5c19522c50c0e0c78da886030f8480d8bee856704ec0598d8e85330ee465c421988e208646f74257880e37c210cc46108e6000c6c7420b881a107a0d8cf2d198102e605c8c6683372eec5dc865c830b41b4576412f8566075c0ef8fb881f72e547c18c0481bb04b407140db81ba2a8c19e812f218a04bc06e8aa301b62d7c11b912c81b716e482a812f01b603ec481908b143e03745518a71035225ac12b844716aa1c4428e87970b16088c89640fba2a204ba06ec0fb025e095c06e40fb94c604bc06e85b501f62d8c66b8af901b629c44d98b371db6240c0d88345211503ee09780dd0b6a03ec1058af881f704bc06e85b50c0e03ec0998b3681f70a6452640dd94c6061459b812f033603ec3228c0715f2036c06e8a70833725ac0cd9055143e08640c28b3715f20a6609780db14e2079c78389028433066c57c8185166e04dc07d812f169619fc5b19055143e0e547a6832d1fdd066e09780fb15722d2c33f910f16c5061609780fb0b560c8c0c2917d15f1061653180fb030a2d8c76f8a4c830b2d5409780fb0ae62b4422680db14e20a1478785c314aa24bc18185a1163e074c7258cb31fea312c16c821881f7298c5aa8b5f030a2be407d879d0a3a04bc0cd81d313ee2aa20cdcaf901b629c4142819b178e40e20cdc12f0646036c5388917130e25ac16c82db06b206c448140fb94c61c3c06d8a71224603ea0c2cb5f16aa04bc2d8818505322d2c0978459166e2b441e085b101b629c4142867f16c6335c4b5813703360c1c1118960833704bc391879718e2088c0cd42998c120c8c57f8ec30b923b3a0c2c185091e2d2a0c2c12f06460614840412f825e2b44180806f07160a62180d0550602287a097ca63138204bc4b5807906010d0e0638447033e24ca180c299025e25ac1a18b4b092a0f344818713018e0c021e6c12f12d6036c538844701f50a6614c8a628603067c760429995f204bc4b580db14e20a74140892f079a2c7c4d0887f085e1a543b081d305322d541808688879b0d0c5a5867f0f8a2d8a1a1c0db14e2415450f848f15f2126c481913509062c7a181c3d915f224bc81c82a31fd61c4c2a1876914390c0628c8e0485d30c64803412f825e298a0b0c28505760cc4390871b1ef504be0b0828d02c2270406d8a7105d22d54097870f06d20b6c24d8902825f0ba41808b1f06060d0c57c829d16aa0a6456880db14e20a040b084d1064a424c3b5871522460a8c48180c5025d)) (q (ReplayFast.packedGroup 6 0x37b4204802b1b7602a41ec80031aa600546fa80330a0a068c20e81570eb636a478d807d198d0126024802b1b76000c6a9807b1bde39f47ed84a3076636a44868cb880f701ec65c917b0486312c0aa80311be6102402a8049005636ec05480031aa6064c6d4856d00d202c426583d3033237ac6168de50b3237e46f482731da901ee0188df3081201146f6835d00aa012426d802b1b7602a40018d53006e0efc00a8f7318a21a6439d86af198e18740c98da900d202c40ab80cf02762e743418e4708660a0c2918ea2809300ac6dd80311be602a400a8df50a0a00cc0d18155189632e40038420806701146f680150dbe3cb47b98cb900661b6c00a80451bda1b7c7968f7319723c6c6fa802b1b76331c03e801300770e2c6c74031805636ec1d78048805700ac1d78def008a37b40018d53002a06340c381891bea25ec6d48d8f08ce02c40439022805737cc10f802b1a0600ec1d98def00aa102403d8031031637ac6f480ab04ca09dc1218fe11e3e36a40aa826080f700ac681803b076637bc204805507b240b46d4806909dd00ae00180451aa6061c6d4815b005a0eec65c801500f6090c01540878d8a1d145fe40458006354c00a80451a060eb46f783b51be600b404f815d1b760ee465c891f0d3206246c780130211011602283ef010e3f9c26583ef0e7e0114043836507a20cac612899280ff0d9c1eb85851cfa0f640018d53008e064c0c681990dba1b6c3718da91b7637ac77b86a70ebe055c5ce80a50de20bf46f98de51c6e10742068df88063000c6a980af01620c0c6c7402d805a00c4019c3b31bdd00c66f980031aa600c4204807f006637b203fc3b9005b37cc0018d530062005465c8c151bda2ffc01686990d460f641ee875f1be20eb46f780ad1bea064c7f28da9094601fa056c0150842004c0818dba80ff000c6a9815b01621a64357813a8057000c6a98da902b632e4015804f016201a400a8ded182a37cc1d78def06ba01ec5ff86990d5e1a0c0db813905fa089411c8de4809301440568def0006354c00a80b30d321a7c370807f02aa05746819117096e37d4009804880ff005403f40b38006043c6a940ad8006354c00a83bb197200ac0508bc1077632e405080031aa636a40ab8015034102960018d5307b20fb44008d0280ff37a405381a080fb119c024c18f1b1d011e0018d53002a06340c98dbb1b52055c0d140419ee61a2c14a40038006123c020849b072901060018501002a05540248d03008205c40b78dbb1b5201a403e8ded00fe37cc05481a30dbe3cb47b98cb9076637bc02a8409008d01fe03e8ded0092340c0b88dbb000605542808015077632e405081a317ee1b7a03ec0491a0605c46dd8155000601f41d582990a02005405081a30dbe1b84796807f1b9a1ca46f4407f967a0fd46128c2704a20b3c6f48de512f61ad203ec2990092340c0b88dbb0006140400a81551be602a40d186df1e5a05dc6128c271efa37341fd87b880cb0f641f782570839012600181550a02019465c807d1b76026400a804880fb06cc001406580ca0ee46f6406580ca027c04c80511be501960aa80030a0201941dd83b31be637bc204830080cb05542808015197230546f985151b7601260d186df1e5a2ffa016cbff0132304a001c0030092340c0168155002a0eec65c807b048637a412582471b9a05ec6f24049805a0124001402d97a232e401680650729012602083f90b9630946138be8805300bc5db4007815200545e1875a800737cc00a8007025204ac6dd8cb9000637bc1d68ded1ee61a8478480491bea37a45f28028809300547b986a30ebe1a7c37080a90a0a102c0d187a502aa0122001c007025236ec0918d8f025632e40278df30152102400184671bea064c6d4806900163c7401acde904ca00a60cc8dea801732e400a8bc2800f37cc0168015000e36ec054800b1bda00a465c83b3007a37bc82a835d01c6456405b8155016a36a46c780351bea068436f86bf1e363acc66384610941011e054801503460c043718d030ebe13bc20e40358152141400986db034500a60058ded1b7602a400a8f730d461d7c0148049006a37d4282887c806b00d4023404987b20f841578d02806b00b456b80151bda3dcc34c873b0432128401a8cc71bde3eac1d44035802a37b47b986a30ebe02a401a80491a060abc28483d9084501260ac803f832636a201ac0151ee61a6c39a86990d5e3c04017804f005a031444787cf112230546818041055e038483483d9015a36a4078813b0c4205ac8394029802a002c6f68f730d3e1b846dd80a9005a309c0aa8c151a0605dc0b78179034614146fa821900fe1282005cdbb0052002c01f8d8e80170ee465c80a9002a002c0aa86e1111100a60168394800f37cc0168015006a37b402483b9075a32e46f78029031a038408f8df5015a363c2338007204500a66f98cb9014a00540aa817102d2340c6d4802917fe1a6434d86af0d4e01f479383d91be20d947ec80d1142e02b48b2813a806b00b40598cb9076637bc82a840901c605540b88d03006a00ce1f08032816700b400a804f014a3dcc34c8f010d5e03d40c680e31bea06240c3818b0816363c6d490af1bd6459c0598ba30e5e0cbc46284dd027903d600a815502e203d20b5c73306be33241e2837d06f61a0c28e84311d760a1c7d040f5982a) (ReplayFast.packedGroup 6 0x415403d808700a2077c03d905505b2021c048c233068a26ac1a8408d83be150414b408783be379c53c407ba0aa01ec02d81df05b23acc53789d703be0b647598fab179608cc4c581d709262f1c1dd8a4b14862db406590a514ed01ee82a82d91dda01ec320807f8be201f61da900080f7077c03d868113a901ee02d8bc700f6077c17085ad22aa15dc2dc867f14f2443c5e787c51e8229d406d8a53089214841b58a5c80f7077c4e582e1148101967d98fec80b7077c02588bb05b2016c4608eb30cfe230a02dc1df00961a0445d404b8076220402d804b0932225a02dc49900b6012c01d8c3f11a1016e469804b0076016c24c88a480b70f64025888105b201e482a894f0932123c023404ba0aa22040ef81a5007628a402582dd187e00e445b81eb21b22274247888d01c627f445c404b978e00ec440888b03be06945148639007207ac86c804b115240cc0f5899e809722ac0f5889b00f207840ef82fd0cfa0dd488780d311ee2072024c1df13d20b6c5204047999e29a201dc48320aa011c24c82d900760b6c0248bcb12fd012601d804709320b6c440804505b2090c2478ccf01c62f1c4aa89e88077011c01d8881093201140ef8a5313aa031c02484cd009629b413c8c2919b6290403c808b0002016c32482e880b730a41cb89d514660a0c5208a751c123aac52e404b85b2012c028d08d0cb22f3a025c4cd03be220416c88d319b60e5c61f8a751482022c28e807900020e84025843b19d20c64670818d06b1012e5208a7514f2294c52e83d509d222841e086631a5a0664692404983be011c24c89d51102011452982d914920124536804b17962622025cfb10ece1e3c1e4804b187e2902025c3791dde1a52024c88101c6077c023849913aa0114063803b04f2336c1659025011a2902023d05505be0b8444081df034a00ec4e891850a7500ee82a804703be00ec1708881034a44144e8403ba0aa011c4408499008a077c06d89a113aa294c063848f01c629242178fb10ec21dac3e5876d0db2012c01d805100b609fc14180491465016e21786950d12074c290851b14ea411453640498632077c52989a101b60b6402d8a791cea0c4c725832d032a3564024855f08ce19a2028c0c7026a063c33d810b1a7900ee24c80db03be268482a804713aa2204022848f01c6294c524842f1f621d843b6876b0db2012c36482d90aaa433451983190d1209fc01d8135102e19ea01dc31901b6156c022905503be27540638a5305b239d472580510075016e841894d0df1014602b8359033a143c6ab8116809741540ef89d5018e294c4d0846b021a042c0b3806f0096455c1d783b3075a1e9c1ff8a40809732b41dd83b91afe35dc1f08aba809334f42ad8d36808f12640ef82df05b6220402282d920aa2804077848f13ea333c0718fb118ba1dac26d86c90466415416f82db008a077c16c8057022e06746c58cdb1e3e000403c8c3d13d1011602282db05be4154495404583be24ec1709055123901061b98d14807f19fc456403b85b2077c11940358cfe22d2018c5fd0a8e117a014c023003a07da00ac029002a24e44cd402980522bc400a899b0a82257c575402995e200544cd8cc51b7d005600a8029063244ac6bc4029802a35e453f803115de16947ce802905f200ce8e28232806300a4523801515e635e40c2802d8a4216ec00340298f6a005600a872b0b863ad48aa8af10a822baa00ac2431d6a2bc400a8a7f093a15044cf8aea802b41544f6828315de08a417e824301a604bc57589fb230a45545238aed0b7208f416e8521130a005470786eb05ee0cb446b8677018e06341388948802b005457681850c5635e200ac5850c1a17c482a89ed048600543118af10a82034c5758e05137e074c6888a7e802b14842a98585148e090c579800711ca35e44a4905513da127c17c88d701c6031c2e48d6c8017063c0cb8eb90979001e11482851009000e0058cb90006001c6f88015075e0eb46f980311bd9002e1d98003801636ec0c48d8f1bde001c6f880031aa600540168029223100b66c78def08ce37d4005818d1b7500ae5fe80298e8239ac745400b805200cc6f98505000e37c400a802b1bde002c6f68041076632e2015c02b001637b2015c0071be20d8401480331be614140548411002a0f6c020841d19721d6c01a8f1b1d1d002e019802b1a0600a46f98505015200541dc800b0dbe1d6c01681a28067001c6f880031aa600541da8ded006e00cc1dd83af197237bc050805b1e5a103a019c03300a100d6014807d08ce00ea019c0910006354c1da8ded006e00a400a805b0d320ebc6f780131b1e37a413283cc805b05540328c60805300a46fa402b8006354c0ae802c805300a41da83b91be602a400586df0a12011a014c0031aa637b401583bb1972064c0cb8da91b1e055c014402b9bda00fc0038df11be6000c6a980150056055c054804b0eb900c67b982530d4500ae1008de8800f000c6a9802b1b76001c681815d006200b2003c04907da37cc0158dbb006a37d4282840b006637bc05483d9083a0ecc0038cb8806b00cc6f7802b1b7601241f68df30152000c6a9847103260ecc8ab8da9197224342518e7b00fe140429684fe806700ac6dd804907da37cc1ec80451b5201a403d8035006501ee2048055015217e2022c193006701241f68df3008a))) (q (q (ReplayFast.packedGroup 6 0x10ec0e54017978e005a022c2f12041005e247847f0926125400b80450cfe0124039829d00ee053453a4077892a124c23f848f007e19fc039910f053a128c59384e3010e12e453c8433093a19142d28aab1eca3e6c65d40738c1201cc2f484b914f20c845a3822e80e7415440e872b13a9012601f847f092601dc0249055103a28042d285c30866393c039828513b90126249848f009101de33f803f091e11fc2498077164e12e455f86450b4a3d9465d4077807e0b6c251847f0926443c59184dd20422afc3b7896f0e1a1ddc3388579209a375c0eb89c480e7408433a876f0a321ddc6ea859c808b005c251803f091e11fc2498b13169e10cc32285a50dfe2d140228a6720aa284c16d80730d1a2d2c28d90750e16111c1b489630af226da039cb1309c632847b280c712c501162478493015a077c24784930b4a191423f8b130866128c01f872b09c63d9424e89631f362a6a00bc03f091e11fc2498017158e2c4c1e0843300e601145339055142601dc08585b90b8a0b042c48b4b09b61e5c30e90990f560a0c54d410b8c5e3f8c339832d068e136c54d8e470506044c3bf89630e4e15e477189b680ef284c1e08b130b0a128c5a984e309fe18644ec88a10506198c54d833b011e38ca022c1ed16a641540228a1280e7123c24985190a3a436c5a2404585020b6c31084330782407c61087ad0b72136c38c8a110cf1005e2c284a3007e11fc24984950c1219fc0228141164e2adc82a8a01016e294c16d810b09b6140c28384df1fa2036c4d08521002e26942bc90ff12ae0f4c22d80c7068635846a2909500e2062c7398d70802f0a04249847f10be218409787110e161d443cb868907ca16242c78437086a01dc0398227002e09b2085c49308fe011433f8b27231611fc24980450cfe2c9c82a8a01092a128c2c280b714a60a040a080db13421484610842d021616e4862847f092641545008585134a04bc388870b0f2e3a9c2c784ad045204d464e8a88825f00fc16d849308fe111c1b489570ce22c62085c03f08fe124c82a8a01092a128c2c280b714a60b6c55b81410b120c343ce81350e1e111c7c98957018a13541928579085102de82a814c808b00fc2478493008a1374219804920aa27a48ba87790ee240844ea904913ce16e486e80da809341542f4404589ba19fc2c2803f091e124c24a829d009201148598cbb078245d433881530ef21dec5ae8aab0ee21e5c63882832042088c60f80871552074c78c404580921374219848f092601140a9833f12862e848ba80db0ef2148486e911b0b72412449d40458092124c02289d3127d01161418049086600fc24980450af2331405b867512750116141804909ba1614251803f0926274c0228943021624648ba82290ef21dec3878797053e31c40e9813f12cd012626e867f007e067c55f803f018e0a74219848f092604bc0ac815d00922904484891b14f905760aa91750efe1b640b38ec707c601e448d898e82b342cc4e480790da245d2097c5850946123c23f84930c1216c419183d3025e42cc27f828f0782323432e412f88fe124c24a860921fe116c0a68a41078235140c68d80816f123c24985190a3a148486d85372312036a01fc48f08fe124c24a812f11f623a482a8035007e05644838459064619fc48586432312420406d8521016d056601f8495092604bc24788fb0cfe3654485403f825e124c24a803f120e123c09dc8fb0cfe443c485403f892a124c0979055007e260c47f88a5006a04ec44b848f08fe23a447d85850a3a2f1c07080b702b20dcc2608543026a19fc3c8833912161b5c46488511ff505662c28035112e038405b8e91018a0e8409c88a30e2604d418b40b791a21614478810908660dac72485b90ef219fc88d890b2092230201fc495092604bc09d90550b5a436c09f8fd7071e1bfc1c486cb0bfe14ac86c823b07a202dc7a9803e82771254249812f091e23ec09d8579234104ee24a812f092619c447f847f11d2123c45284d511f618240a983250afe2324483813b11e204f651190b48277135430484dd0cfe242c5fd894b11a104e615282a303be0a04460412f8d02123c24a812f0dfe23d433e85410e5623f2097c49508fe123c4718613092602ac06988f90c7a1eec3bb813911ea436c2f8867d1dda23f421381db119a136c097917511d904e624a848f092602ac23f88e30c26034c31e87bb0f1623e42a08f8b03a639e40a6412b871e345201fc90701c204241ce8d12806b00d4457803f02563ad44594035a20a22b47c69105006900fe45a8d19093200fa01ac8ad1d6a00d2097c4fb03b504ae2a085390d0219f445688b5078e018a091c49d0a81047e0c4819506a9045e08b8411083238ea08bce39082638fa087cd430dc9043616180fe821725bc4ad83c1128504266d78906820725bc4ab892b12b6250c80f893a81eb25041eb40f1946e2752070c8d122be225a068c33d1ff1033e00f8ac8816f0cf418840b3879229b2058c6550bda39d2048c619085e449a01dc101007641542f481df05b2014404840a583be16ca025c05b0096029405582db05be02b682a8a128157077c47d905920aa22b2054cfab1d6608cc04fc3bb16da17242e9405b8096077c02d807b013e0294533409f83be0b8404f40a585b2077c7d5823313560b64894409fa0aa273a03dc67f05b2) (ReplayFast.packedGroup 6 0x37c02087f3109a1c9436b8875092600520dfc1bf0cfe20fa0f7c67f104106fe03480671a8619fc41087fb106221341a187250fce1b5c24b887510ad06be82a80588317052426583251fa617b488e416d8cfe221a0a0c107110e19fc438410780d2019c82a8eb5103e050441e884d0e461c9437d87510dae041c3fc887502ca016442a80c51d22053430484c71ce2201a0a6c37300da019c035880310f243241c98846820f415440f8141107a21343918797020e21e46438f0f1105041e19290550c0e041a0a0d05506323a1443081411e6e1fe20a0c81f00d2019c02c917d10aa03343ba88748223181482a8325020f01644d440758d024154067807503ae150405d898d0f7602e605d81df0c7a22fc2eb8f988153061c857405180660c6419e83508067014408080330a5e2f2c0a68635015239640b640a9828244ca019c051072e00ca028c1f703de2f2c0548221043e369c104899900a224142e785d50ad2158c78b80b906a20d5c0c68189030e06bc192865500762e040808107094204441da8461202a03a48378a3b112632a46b28d5f1ac606fc6b34107831206bc01d81010872237c4f286b304be32f205cc03b170204040ca818b23720d6408383250742044422b80b883df07dc11980f9122a062c475835881533eac6a1820080770b640ef81ef05b602a401d4201846607de1dd89050ba907be080805a83a300d47a7815a839713f487941c1879e168a0d8c29f019d06b67a28040834b13dc83890ce834714a41b8413d8d02033a012c391070a2b8c30383a50a4a04f4012417582ea3d1a0d0c7070a9a2c9a0c2ceb9021a180a0c1cabf226a00520bec6ed1ff226520bdc319032a0c520bcc67f01bd05de3858ea71bad05ce0f78045094e19d20b8c5810d4105ae2d681698c0e02b4860415d8cfe01020adc15b118e057417c849900823acc5cb415b82d2232488280410cfe056a0b4c681220a01020aec8c90d0219f402088cb1efe15020adceb5119505661e9879e82972f1c1e84105820a1a120a0c18b125904fe3048afe821b02fc086413d8a620832097c0cd086204dc4848f69113d04560d681d082270064191908b0296308c651410b9d3e0052067c0df1426033c4af8a0d13d6150206fc939019f0274509802d0b4a033c6a182f915a500b604e8a13005a127c025402d805a283c067c09d20da284a016c553103a0274509897901be278c016804101ae249403c80cf142a16ec17c894f0b92348a016c81d013a284c4bc8d43139e00b475a8a1481bf027450985af019e285406f8d43139d037e40e85bb0a4202745098979000e01043028fd306320be44a940cf813a3ad4509409d8c72033c06f8a0d034a2f1c04e40dfa18e037c07dc5c322a9037e08580d3103a037c0678925218e03ec507861112f2045408990ec822b267c86341138f361c7c2908611008227ec6d28229060e1eb42c78135026e10b41df8c651409042e4bc881d01a6033c49290c713c60edc86c8079133e01047a185fa81bf03ec0ef89cf05be2b0445640cfa18e033c08589fb01bd042e8638e6f02f60eda067ca0d01f6150424e80ce81f703ec506854113ce431a06fc97901ae01042a08a0d139e207406f8a0f01f7461486340df8c0e185433e8521142a16b40be8e990266278c00a89c31409033e0208a0f0c2202ec0ef90c7209216e466289790e5620743808f86813b278c50980bb019e20742f4904913ce16e4507809d06e60de400a89d30072074c3b98ab304460f0446c8a0506c63d4a067ca130e56357204ec51b142602ec6cc87890bd21e543959049103a16e42c5822311b20104662822912f101d60ef854080e30f0409b8f4f0e221c2c38987971d4e1c7436b8e51095a210c0b285dd086a10dc115822d00ea01c42c48419188900de0eb851d050608a47a2905f130e1c4438580370df61e5c38e8803049a162c2c78bf3013a056c1ef827308261a92059c28303ae3d14388870b0f2e1c747c386631dc502b62d286070a4e27c409980fa810f181c6b4407b9f0e3ebc77140778cfa29ba020c07700822a5403d8077145e021c82a89db122602b2020c077145e021c82a89db1226010454d80ad815a127c462404180ee28bc043905513b618541db903d0e2a1f0c020812b0c79010603b8a2f20aa276c04380b3076e40f438a87c303a62b0400a8077145e185482a89db118a13c4020863c80ef350c54d82e701f201da059c67d230a2a72056c493091200545d28a84810f41544ed804b05ba127c54d407b8a822a6a03bc67d153901262be8d32807b22544ab4017807e123c23f8493092a005c01e8b2f1caa2c2482a8a0913a6256c55f814d14b900f60249055091e124c22c84c7092a182403b803d0a6e16b47eb838f0ce23f4c3658f52807b123c2498459007a04f465d403d80ee123c249803f092a2f1c2f480c702aa116480681d710ce131c21d8ef5216601e400083a11c12228c6708319019e04d40c680df02ca25f401e86d5022a18a203bc493091e17a422c900d098e10ec323803f092a18242d286ff08da3d947e985371dea42cc65d81d700f2031c0008acf077e2db420d83e50e9e1c3c314844700f6296a024c049221e4154043842712d201dc0c68ffa810f131c1a485d520aa125432c85af1ea613040c38d4680ef125421383b51ea501ce05989888093)) (q (ReplayFast.packedGroup 6 0x1a0407388728223011441682dd20aa206207cc0450cfa443c0584049978e41540228049017619f409f80f9026604441db413f890609ea07cc04500ea0b9c07c8bcb101104ce4fd887a809301142a08049008a19f443d86811cae21aa024c0450c0e16b41db81331f86257c776915503c215dc010813f01a63454293839702d60eac5de86e5009104fe036806700d634bc8748d16822301b403386070b5a04cc7e188b11a5d02c6340887280b31eec0af80b120aa1c7c09f860908b2131c088814d00b23f4a088c79b0e3e1bdc022806700d61504643811100ea200c0a0cedf103904fe38f86d3028205bc02285410e3e1e6c643813f0e56062c426816c83170824022416f824601120a0c06900ce20640a6884f10ea1fd402c818a81631eec3bb804500d201b482a816f028212742a080b110c905be3dd871f0eee1e6c82a804502de08040f78540840301a40358865029a21dc60e88411ca217747ba41ef8f361c7c643849d027d05be3dd871f0eee41540f781d30e1a01a403686450b4a080424e872b029a082c436816f106a20fc6458040840301142a0882d1fba20620f7c79b0eee1c7c02281ef02820534643813f0a821694395820c829b20dc40c41418eee1c7c034806d02820804426814c841b19140228f6504162d2401c420b808a1c7c37b806700d60c8c0888803041319f441042018eee1c7c419884d028107be022812306321924022806900da2194634884f1d9a07bc01c41f78cfa21ea0e7c06900d6134481a8bcb0d7a36b20e0d1050a4e1bfc58384d882bf057c24e895f039e2f1c0b5c52702d6181c2d68fd300d2019c0358eeb03ee250410081c1096a33ba100c1f70b3245520fbc16b1dd60edc29385ad18ae12c43728975037d073e0d781cf1d060eda0e7c04501a601b40358e1a835f25040a54187a14e0cec0c3908a82bf181c3dd87770da601a4036806702be06bc2d691050082415440681cf0646331441f8c8b106a04cc8be87ec839f0edc3ff86f700ce01ac52741afa0aa44140b7c0450f761c7c426813c82db19f441f415f8e3e1c34034806b20aa057c4268edd1015057e82a8045101a208c7ee815183a60eda0a6cc6910690506034806d102231a440a413f903a213441d41118a72077c022806900ce01ac09187ff109a1ff42b282e31cf208bc35e8d0d1b5a05bc76841079f163bc464340e78cfa011206fc3ed011102c6634884e808b011424c8045028206bc0588883008a321c3d187a10e4e037c403832302da041c41e88550c9204fa06fc11102bd02c60af80df0ff202c4403806900ce01ac14e805901ce0c6441e884d0e461c9437d87510dae200c43a887910aa053452781fa81cf02c440380e70c8a037c3fc804500d201b4033865d16ae1334434906310a9039e033806b0c16194430486550c0e207c42a8879020e1bf440140b181be1fe4022806700d60c8c55c85ab10aa041c392816d107a08dc0e78b570c1602c45cc881f02a2039c0668bac839f1fe4034806d00ce21a4634877f0db221d4145881e82db0c8c034806b109a0c14183881f065a0a1420b882e820f037c3fc804500d201b403386d70efa21d4634881f10d2182c5ab40df820e011482a881f01be13440d983251b160b6419e883d03ee03147a84107900e041c441804520aa207c0888141a20a21e2088c06700d62112083cedf0089037e81d804580d201b4033810701be011443481110fca050442a8c690efe1b640e7883d02da415419f881f10ea3d2c3fc416d820e037c022816c839f01b4034810701be0114434814110aa31a43bf8727109a057e82a881e8283041c06f8045022212543f2411181be041c022886920aa207c02c814110aa04440cf87f919ae05b2088c10701be01144349055103e050442a805900d2019c23f88610866137433f88871faa335c3fc4045a0aa127c0af81cf008a124c3ec4045839e0804022849309120442022c77f0e4e21340368493091220cc424805f008a2092100c4931021073e0e7803500da12246a18813008a202a0e7c06d00d231a43bf87270ef21d9483283730efa320c2188605039e033442687d50f9e017c3a687d30fae214c3f0848920021f6c28c913882bf057c244885883ef326c426415f893e1f7401d881502be124c42541ef80b23d920afcfed1fe61dac41a871500be448c414411180d201b46348e491091037e083887110c6122442d843300d201b482a84af01be1dfc393884d0082017c088882b0c46464483082fb09b60bcc3ef411190e6017c82a882b01be044442d8481091a00543ef81418196320a088c06909d20bcc0f74107820e05040af811103df127c3ef411182be044482a860503de06bc099867f0ff507be18c805922fa07bc0fb867f10ad07de0348067019a21d436a876510fe127c24487da82bf044482a805f0c0a07dc02c8133040212240af87fb0fd21fc475087ea82bf01a4033819f0192057c36a876510fe204c1a18826840301a403380df10562ec43f941f78222415418c81f7040200520fbc11120aa017c18c860503ee080602c917c83ef019c408882500b20d0c09987ee809312c4034806700d601240fb8ced1a0234143a385571a15012625881bf00d2019c0358cf31a2e1d1c02441f780ce15642ad8d2b0b321d520dfc06d00ce2fb46834111822241540348067037e) (ReplayFast.packedGroup 6 0x23fa033c8d111ba0dcc1bc90f511fd014e82a8029048614ca014c01f11ba009c035890720aa00d41928029114a035c0ad8283178e23440848647099625c447f898306f21a44029856f026a3e42014c01f00d600a43cc89b3021100a647f80290f221da400f88dd00d6415403388d10212424c27c88e880cf16c426b8083035225b2014c01f077e237403589070b0e234426b80831cda09f4620401f804e237447d806b120e00a403382230cfe242c034801f1e6e23fc72f8c7111a21e743c3858680d3009c47d867f1216019c111802911ba01ac4839055006a225c667806911fe461405280db0a42163c3ce870f229207440c388c080d3009c47d867f1216019c11188dd00d6241c638879d0eca21fc3e288e8803f01ac382801f04ea0902033c0291dfe00a45fa802911fe009c47d867f121601ac4839055006a3314460828111a63c62014c02700d6241c0148067073a035c5e380e080cf00a4452905500d2019c4c1824b00d638148aa8eed21ea164c1f58e0680cf415401a806b120e01c40ad828300ce01b4038c06900d6241c82a8035004e035c66780e31a9e04e4388879718e206bc47f406980d6241c82a8035004e23740e9806901ae333c09c87110e261e5c3b4858f0bba1142034c1d300d201b682a803502b60a0c0358907004e23ec33f890b0c86461406d85210b1e1e743d1870f0e4e04e414f8bf3199e0b6419686cd12e101a682a803502b60a0c0e9806b120e019e47f8c710f3a1e8c387872702720a7c5f98ccf05b20cb45a84029914a01ac4839055006a00a40e98069073a3c2c03388fe80d301ac82a802701ae3c94023406780d6241c01388fb049e1bd43ca867f0b1e242c290918501b500a6014806720aa00d40358907114a009c06b839d1e1623fc2d78469071a01ac48388a500d2153c1278e6711fd019e0358907004e00a406b839d11ba41544688067052601b48bd8b7900e20f54265897111fe260c2594071803a0222036c06b004e0a4c48380d7073a415467d8f411305019e0358907004e00a406b839d20aa019c67e8d131306238411f406780d6241c013802901ae0e741498dd320aa260c7768b3d21e900a6035890720aa011c014839d0a6641540718ccf00ce0fcc1f8806d1ede260a036cbab1fa500a682a8047199e229401a802900ce0fbc0348b85027101a682a91731305019e82a80e3199e353c01bc7b7130500a682a8532804f4154882802709e6260a013d10511fe415401a8027112e30fc468806b120e243c0344027a20a123c01480c511fe06cc2688c3f11a201ac48388dd06f2009c03787b3026a00dc47890291d52439201bc1b309a2009c03787b311fe30fc46888dd06f241540149085018a01ac483851d006a395c0a4890b02b60a0c04888e907a230ea013c029187e4154842832711fe234446e8379018a06cc0aa850100d600dc0a390fb22b2039467b8c9f004e069a01bc8d100d623c408483e7205100a6035890711fe14740d984d1064a30fc4688c5302fe01bc09a803700ce123c46e8379005223c4084804a8053056c61f802900d6395c485806d18760f44011836e80db237482a8035050623a421786191f49019e19284d1036605fc09a8c5300de30fc468806b120e19247ff88f10212012c60388dc80970de477290e4806f0c9426881b302fe04d4035890711fe30fc4689055006a22943488066805300a402580c5006e01b40418c5280db4154025803f199d00de02581d320aa00d401b87930e2a01b40ad8f4505b23c8c2f5406d809600a419190550c9201b41c18cce80db192401b87891d4e234402580c5005201ac48384d10366314c2b68fff04aa04d44788c3321ca2372025c1d320aa00d461f80370f261c5409c4037a20a23fc035890703a601b2014c06b120e441447f81d320aa00d4452802902b60e741418037027215bc38886fb0f2e30fc4018c7107be234201bc02902b6229488288ff0a0201ac4839055006a1f8c01b4029a0aa00d4452910500d6241c47f87e30052012c2f54029a0aa00d4882849d11820a04014806b0296229447f81d3120e04e42b7871106e61e3c1fe806d91a240fc0344037808a00da025c0450a0203540ad8037809600da035cedf027501a624788dc80cf03540ad40599e8a249c7bb4053914a0e74885903e809327a4495807912fd00b615482f701c607ac1088049220a0aa460680c505b20b9c0228c05002e34543408053005a010466a86150802299449b8071147101261548bea808b011402c80670092034c0348133105a04442a24069808a0124069806d0a82041c33e88851f961a0427a886e809301b40338049008a01a403586450b4a039c2a0812303be19f4395883f20be208473c856505c608bc73481cf0161039e033804503ee0114033813301f101b6033804500da1504073887b01f320b430a811100b20c7c31e406d83a60124022806900da01ac33e8e79026603e440a882120923f2c39585b909b62074185910c8267011433e8067026503e60e98e79008a19f40eb82e700a203e409f87e703ce202207cccc5197e1f42033c049008a3bb44af83b700ce034c05d8d15072e39841d58b3d09621b940df406792be0edc8aa806d00ce01ac07c91791a2e306c69740f98b5a2ad44af9105009201b4035838701f20f5c11d8e1a816302c4022413f808a)))) (q (q (q (ReplayFast.packedGroup 6 0xd5c16c82110cce1eec38683b5200217fc16b804d8d02019a021cbc7068a196c26c835521b617c417240238b5a021c1e1869d068a044c3824019803a27ec2a08018803b10ac528801d00432f1c01c401d890600744fd8540803b074c00e910520aa2a345038959160a0a0c247869515c900768829055063e12742a08a59140e0b747ee87150f86199a00dc1e7003d00663408b28802344d452b400f91aa29144a3818315b5002682a8a0b001e297c0048b3f0912127c24991371615003e82a8a0b00122cfc0ef805f0926122424f8a9315d22c2c7f988f28013002482a8a0a8013002400889af001e01d400c898d0f76199a00cc0d30af6251459c40118d0213cc598400f83be0b7452f400b81961782004cb350d02441459840038006002c007841509b6104400883af003a0b9c20a84db082200441d7801d024e0024121802300b616540108019032a03fc0c4846f0086180c1aa865b054e063c09380ff09b603a47308021032a0624021846f0012015c121817b04e20a6c0e1821500363b240fd8921009a0be444940438caa0d5200cc243003202fc06080df0086180a010c1270be618fc1648479031e03fc8a5802100d6196c08f406b876a12f422f84250941016e20a84db082200441d7801d024e016c2f982c908f2063c54580fe80b7105426d841100220ebc121801d0046099c02181270012016c0c782c701b206142378b21017e02c40e4405b875e016c2ba84450b91016e26d8415082200440c780d880872e7c61c82471899008e2cc823b00462f1c874401d8486387400e85991836099c68f8dd8803b38741218e0b201209140708dd8802300441d78e2680230ebc00880bd016a36cc6be818917523712008c009075e388463c8127048606547178011003a010c0c7810d031203fc6d98dc5056a0b1c1648dfd174e1cb46be8e130f06164c6f086030496112c69385cb097d010e00483af1c4231e4121846f08f2016c7098247048a349c6f080431d7d016e23c846f032a00241d78c790b2606248b081cd061e410c07e8c7902f900761d7824308fe049c0ca8e2f18f200240c7810d031203fc6d98dc5056a0b1c1648dfd174e1cb46be8e1308ae41e2008c127032a00241d78c79004600740088e4d08fe043407f82c914f614d4048401180120ebc121801108de11e402d8e130b260ed41b8405b803a31e41218247048a349c6f08b3d03460712008c01d0046049c0ca8e2f031e062407f8db31b8a0ad41638dfd174e1cb46be8e1301ca410c11c400f8a5e000c1d780030022090c26d8419082a003c1338d2b1c2e091c711401189b6105400782432142109c1e8400f875e045a005c003082a106400583af1b41002e00184db00160ebc6a4400b800610540058d970486039a005c3af0007000c20584151b3a10446d18b6d178e423a001c243082a102c26d8011000638a461b800f00b606540c78e311b6a002c15a82c7014a37fc3968e148017063c0058db480b730dc205841518fa002426d84790906063c6da80d91642065471881c903b637fc2e485850b3238548e181bb05fe0104272806a801f049c02d8c7d001e00240c780d9208e2c82007c46f0012015c0c7800f017e0ef448883651e7e05ea02dcc7d0012063c06c805b1bfe0b1c2b4818480b707e40c78db52022002e09081891afe2ea46e34003802210442058093012a11dc1d6800b1c5638941b39157005e08142a9800300ba1a6477c81ff1e4206e47068c1b1bb5002e1d68477001210442058093012a049c03885530ace15842b5800b191238d47008185005e0ad43d7400b881610440048071074615ac2a98477024e063c1d68093012a136c07c8e7b211e03cc25184c9206e002c060818900da041c6e4805b0f06360c4868db6820f0ad42a982030dde1cc4037406d9c0637ec6de8dab017624346aa87831b9e14f40b8806c81f3102c20880090b8201c2008c00908221054205841909b632547168e451c7a049c038847706ce063c08680f91b7203cc008913d024206246c28ba91b9503e62f985fd1d720b1c2b840e781ce364c2cc8c1b04ce36341258ce681cf090c123824519ce3634070c04301bd02c64889055011d02962cc8091a12e1722038c477024e455c1d48c89004230c460c406f8aa61704069858280db01745cd802f1bbd016e0c780090816024c26d8a351926380c6f1915701b2154c2b38213030900d602d801f05ba415401a406b84d608c416a833680d32cec4b78aa7215a2c8a033c0cf122606c2029cb5d1cae2d1201fc49b003d00de28989f2805319fc067401f807e415401a8029199e014c033801f0ed61c5409c81d3006d007e01388fb0cfe242c02990550052333c00f83bf11ba21fc47485f71d7623c2033d0550052333c46e802711f600d433f890b17963e0416c815b0f8a3fd4474405380d2019c32b8053114a0c8c014802711f601ac33f890b19663e04625834a80d3019c3298053114a01ac48388d1003e042482a80350052225c667802711ba23ec0e9890f027223fc38981f303c61da469c887f0cfe23a44858bf51d0a071a033c053114a0c8c035801f0212191c48388d120aa00d4014889711ba019c0e9890f06b623fa033c053114a019c036806900de32ca036c41b078501a602988a5064601ac00f81090c8e241c46888dd07d21d3c1ad87870b0e) (ReplayFast.packedGroup 6 0x18ac06d851b15be350438585e50d262544223801a80cf0034033407da28a007a033cbc700fa188c31780671492188c3178a4101c229b43168a530c56036c2f89001230e03ec1b98a751d0e14843b080d9133e28ca070c62d0c4618bc529862b01b614e428d837921261d9c3b0878f01b2150c5198f8100e5019e311862d00ce2c4c00a862b01b617c40708b45200203ec1b98b4f0a4203d2070c62300ce18b4589801500fa0a0431580db0a3633d487740678c4601f407080e90c5e18ac316806712a245142504067957e019a07ac42f00fa0a043068fa481c3188c074807d226a0382074c07d0c4618b42f88adf01d2188c315862f05022b04079c01f006a43e2074cab706e60de48008b1881c3007c317862b1581030e09a86f88157146c2908b5880fb188c82a89f50c5a280431789d50c56036c30685f1015601f450c80fb200220741b9852121c60a144df89dc80fb415431180ab0c5a18ac317860d018601f472789dc80fb415430686230c5a18ac31780ab0186036c28d89f5140210bc4ea80cf050a1e347d2877900fa46d2061c0db0a3627d4500842f13aa030c4ee82851f4a2f1c8da40c381ae2f1c04580491582011a055c62320aa27d43168a010c5e2754067862b01b618342f885f5230e16c450c851b221e20745e389e9236a173c87185b90cda0a141b589dd14120c74070407d8b5e18b43119055140217c42e186e70b3a3754504402194ea2c8c4989100801b00844af8021005a274c01083b703e2078400682b720aa3bb407380e31036030c03e400d8042441401080fb0c1a008482a80d30d02033c00680410156054468840ab8c7200ec07380aa801b00840168681002a00342d6862d01a618342fa919119fe0b643a9863d06e6113a010c9d3004103967838014806306443d9402180421cac01085c7158200c476f802080634154046854100420e5c18f85bd0bdd00864fd80e523163f3c2a085bd004241540e980d3006103968c580d3001a197c00c905513f615042de8bc70072074c2478ac10a8218e404688930c7a1eec3868763054a3aec4f7409d89ea0ac2006c4fb001900c63408031019d003604e8f0f1f961504072809d01e6395c82a8681019e298400685a50b861d2416e80390ce60cb40e985f10b3e01b204ecfcb0a82039472b905501a6027434080cf14c2116416e801501d23a7c4ae40e9828603d204ecfcb01e603a407a813501a615040728e5720aa1a0404e8a6113622d0c02082dd0c2a1ef48cb40f5899612f42f981da80632984018804081d303a407a85b9068a19e2074d0551f96150407280d31cae40dc340809d12ba03a453040f59fa23f2c079854101ca395c82a81350d022d044d88b430082369456e40f389f63b9a072c0e701c903a616e810a81cf0bdc08a40e5876e039472b863909423d2474284f7088203a463d865701cd03a65e3825b0c5a311c72081a5075e42da073c62d0c0e415432185490c06070c5584035807600d2072c4c7010e00b2070c14f0625037e2d685d50776037c2d68ab50b9e350c78b82f9043d037e2d6862505f2087c087822081b318744fc40c1835a033a05ccfdf03ba0902042c8db09a5010e57e80db0a422abc57e8f7515cd00c616e8d10805b0e3c2d68cd701f6181c01684c708763a447e987a912822f1c194402d868a16b466b80fb01ea00b421e8085080500b6060910505ca03ec2d687530172335c02183570aa215240168030818317c480040b999fe17d42cd40258172120c07086390d0202ec0ef867d018226e403a85370172127406c863d0c222d3451d90f71d363cd425c822918860092060c0b901c21a0405d81df0cfa11fc00a863d01d2033c06f8e9f11fa3db44b240b981c21a0405d81df0cfa02e40608b148173039c0ef80bb01ca19f431e861303ea03a450180b903a645aa074c2e31795039e0ef80bb01ca19f431e8613134e039c82a8a0281cf075c05c40e5a20a19f40608b1a81c31a0405d81df20aa1cac4f38cc51b3e18f42ed86130c220bb449a89a3163a44148848b1681bf032c2ec40d98cfa036406f905513bd037e33e80d90d0201048828aa10176077c33e863d017218440e9916b1549036634080410176077c060863d0c220f1c4f38a868183184c31e4045808a0baa05fc0451e2502f60228686816b011435c40b1808a3c72052c0450d8102560228ed481272b544cb822914f9024682a807f85ce0142038c157076101b6067905d008101ae17b801e80b703348e640238382401a00ec67f00110066004910f0012006400e80231d6a2ccc82a8a090b6226b40eb85af157a2cec00b8ae706f240fc02d8feb1612032c245801e80b741f484940238012006400e8eb51666008c23f8b090012006400e8eb51666008c02d800880cf2b0400f405b891e2cbc5e79055141227ec66b8ac114ba256c55f801e80472cec28e8ae7179e036c82a8a090f8a2c2402d8a5d03be18bc011405b85022ab48774023a0aa166c011914500ad00761a28f330039008e5048b0915222b9c7f9801e803b1f1400b801d0045015e50480db12b62c245488ae703ca187406690cd0ec233aa011c34518da3bb462d8bde803b41542f8862f0c46381486d8a0912b6297458481d30c762b9a00cc9d300323bb400c8bc7221e008c1a2803903a6007418f9055137e01fc0ed82e5032e)) (q (ReplayFast.packedGroup 6 0x8f461a40b18c960c94268806500de02c424e8a9e816b19fc05740b196b226f411482fd015e42d411e8f5b1b360f4c0c881931c22199470c40af93a62d72038c31d0c923f3c0578af50a6e0174289908b067629b4324853700e2259c058805d098a001405a80bda0aa286205ac96711fe032416d8e9c816302c40f38536816302c457a831920aa3d8c0e59191143229b458c82d903f902c618c8649015e464c2a540af870614da055c967018e033447f849115e901fe19185b100fd029e53a8aa706622d92052c1d70549028e72b80048007000c22140a180060db204cc003203102360018bfa80ff000c4d4407d8006412a038c003201d01be001861680cb000c2bf406180061efa02fc0031ebd0176001858c80af000c7e9405580061972022c0030c0500be09b889e805718845704029944e0a0c5554019811a006200ec0030e99006601d801e802b28645368b4516322afc4b340119402255c4e68a8880134414006813d05ba236a002c00509120024002849920aa00640028179003a0064008867f14ad00460028493093e004400c802f0c360a0400a84e109d6271c01d80ef1fda032c2178ffd0ec21b1c38c86890232046c7bd82bf0a3e146c05083330149005630d867f002a23b40778064803b350c002401180320014582849f0932124c4778b2915ca4154503803b1d423fcc52c805f1519002606f8005800a006432f800909e63952004c0090089003e01d807c801326b40148a91003a000c004800f09a24154504801116660154059832500550156440800e8097000c79540298006003c0088f2b166500468828044801f003c002801080273de4851400f9a86003a008c00f20aa004419180131e2201fc00f40138022003c6628e548023003c24e800f1522004459989fb0051004600880db135a4154504800f03be075c7a287110f2e006432f874316763b7c72a4011935a4154504800f03be279c24e8009152239548828b331dbe02cc59d400f80260044007804b000a2ccc022800f14ba0a044ad8ae7019a13cc4d681d705461c44389878f0ed21a5c027c379066a114a025c005091e003c022ce55003b197c00c4013801e00144af9105165e004c016801c8027003c8828e5512be415407d91851676267c06d85210f8a015a008d055001e2824002c00d0009003e2498499093e1224009800f003200bc33f801111d9004e00c9055002500be33f8b02802319fc008402b8afe2cea014d1051ca9004e24c8028800b19f40044003800619445474003800619540c6819906a9000e04c804b009e46dc30286090ca20ebc1da85cf0006315463a8c811932028c017835d18b21a6434d86a11e5a3c04784878100de00148178bdd17be04b40988bb5182202bc0828be51e1a02f415a8c6b0c42118c0db8287041e30bc0c88263037a2fe42078c211219001662a819516de31aa001c3b5075e0b643028609000a2f7c230902f01d606540018c49189a00bc1ae841507361d14351805d014206246014003800610540098c5f17fa1d5c62c4013882a028c13280448007028c0278c7318c631641328f2d0f8e000c05840058ca2173c1da83af0202049c096813100aa028c01580610d3e1a84784878100de00145eb8bb318122f94631819100e22fc2002c0610d423c2479686990146013c20a800500262f145df8be519b22f4c1628bc88057194c32a8651190a31dc5f0802b033501566248c4d179a2ebc015c41508ce00aa025cb8f00962dac8db86050c1201545ef8101075e0ed45c48b8708ce10545fe87411cd63a2c5b48129025a46e202ac04b236e0ebc817404b971e2dec8db86050c12012c5ef846108ee2e2402a8415076a2e1c5fe81950e8a2e0c13280b5014e06245b8404b824e2dfc02581252371026632a912880cf333c0068fa28097182c01d86070c0a023400f40438c320cc415e403f83660972005c03f001a010c4b7800b001a415440e82f723222a9c141848b16461a540e991ce8017415440e800d008624c44b78b4f007e007c01d800b033e1b1c08c811d0096075c0ea81d9138a331453a8281068603b4870809906ee02fa025c73d06f22f1c56a4043803631b201fc00d1d6a2bf200dc01b0b4a170c2e68066806f1db438b82811a8203bc15f855d08d5006e02586230c5e003431580db007e02ac0338e570c5a0794306865f178e006401b801b16b229b458c8d9b0502446c82d877921761aaa00dc067006e188c317800d1cae00fc5e3842b009618b40f2801b20aa197c06180730a7e29043e0804301e1030e3158bc70c46003406d80ab20ea1d842428e570cbe0064215862f001a18b431190550b7219ac24d81ab003e472c08140378856179432183230ba219b401b83548097188c317800d0c56036c01f80ab0c5a019c72b81e50036415430685f513aa2864504881d08562f1c02184f320aa27a41e0897f00923eb402580c313b9010e0d581b30cde09c201fd10500cd006e033910500ce395c82a86230c5e18ac316860d001a036c0f289f515be292457a851b05021eb43d887ab0e321df43cb803f00362bf44fa828115ce0c8c0f386c3003e2abc021803b1ef60e9c728403f8c4618ac00680db00ce395c573862f149218b456f905513ea2bd428d8d410e1626741b4803b007d006e82a86230c5a019c72b800d13ea18bc5248ae715ea) (ReplayFast.packedGroup 6 0x4414155806f0026006400f8ad503ae0da406387110e261e3c3b4804f091e2bf2006c009001619fc5b2400b8012415440e800f001a2a9c0058afd23220b640e5891b0041002e004800d154e4644005847f16462d3c007896f20aa207448d8a75157e01aa006c009001a039c00f400d8012415440e828305fa003c0058b4f12de00ec06389cd0542001438986d71d0204d44fd800900162d3c007896f20aa20743218a75157e2c8c31684f71ec23cec05083d08017002482a881d001e25bc72b8005001a00cc00f803b018e0a943858ea7006211f4591843300162a9c034813709b63ca47e5832d14ea0dfc310803701b5002e004800b0062133404389c50066007c007896f20aa20743218319093a32741038a75026a0c2456a40318012415440e800f12de00cc00f803b001a031c15287130ed22bf40188fb1154e0bd459140338012415440e8f7f14ea0a042488009001a395c0029055103a003c4b7805b15f90036004800f12de395c0029055103a00cc01c8aa7026e121c591849115fa24c400d887f0ec23a9c38e8f15001900e679880338012007c0198fcf154d00ce0049055103a003c4b780c70076395c002800b026e3d3c018870b0e26133438e86d7010e210c124816480170024007896f20aa2074009800b03ae2714191803903ce395c019801f0032001455380c7026e4254698889e8017039c004800b1cae0014007896f00662a9c09b9055103a3dfc53a82810026007c00c80c7088e2ec4018905f212a1c2c04d847d1d4e1c5c5918069005610cc27391a904d100ce0048f7f14ea395c0028013001e25bc82a881d06320cfc17a8b230866013400f84470e1646a4019404d85ee0d4a005c009001e004c00b800a8073002482a881d001e25bc009800b169e11fc6628b2314ea2afc00f834522a100ce04e80da8063002472b800520aa2074007896f00a62bf2007c009002e2bf48a28009001e415440e8f37154e0a0c00f8f71174a001427c8b22802f002400b4025864a00ca007c009001d008e06a8012801b002460b86771d262c8a004c02500120c64324800d006244148aa85ad02a645f47e280230b91009600680390c72013429b4009801a00240268039004a20e2026c48f00610026018848f001211fc018400980120034307803100c604ac31e87bb0e1a0edc0e99055009900c6018895f00e900c6006863900ee35e403a8071076e074c01882810c2a01dc00680091fba1c5433e86810f8618f40698d15015a0dcc870896480e3003403a807700fa009601287bb0e1a41540048681093a01c4665407d80ee003446d4077a20a01d600680392362018c03a8483093619f4018800d007224045379147163501d603a8a3d00c501d60318031001201d47708e9e80eb003401c82d28063003401c8031001a28b2022c6370089018e006806280e3074c06040638c7200e429b4031a20a00c2004d05500120b7403191050279018e00482dd001a00e4018c67d0061002600681df007201dc0ef800880bb0ed451d4057804e301a01cc54113d619f401c8541004a1eec05d81df20aa015c03a898d0281015e82a854105ce014424e80250f761c340ef800d130226444538f4503a63eda01cc00d0cfa00e403a86b08073150417380bb004a1eec3c58f8b03a630fc7918038808712ec002403fa06e0012018d0551435009e01383bb0785009e013864b064a096477e8e6d16fa00c45ba8b77037200fc5b98a831d9d00fe3238645069a0f4c04b4027864a009c10b9128804f009c018c647000a1914192835906a22d9c0408083205a06640ac4027804e025c3238645178e0f4a013c64d0c8e1914121834d006208440ca808304a22df41cc8e7716e606645c883d3012a10445c6401380fa00fc02b80bd007e0a74009801589360062009c967017a005457a80cd004e004c54f4015817a0a7402e8019004e2a7c4b3801f018e3d3c3858717007e0a0c00a8b5d08fa2c64021806314d90176248803e804f005429b8483004d00fe00a8536804f0c643248015163200fc24e8a6d0a6e009c54b80650b4a21b42688af512ce317415588fe807f01c400f90551432005402e8a970632192429b806f1bae1de4387803f12ce12742238a6c807f005429b8071003e2c6402e864906322d740378acd000a2d6401f81ed14d901c6038914512cd01c600a8071092214da038d0551432005402e8a970632192457a80cd0a6e06d457b80b100de29b40bb8f9280bb005402e4053803604ba00ad10f002a197c057403389ae023200ac7c520aa00cc4f385c504de144400a801e8067259c7e78b590f8a2c6482a80db0a42014c01988ff197e2b02029d0551432197c17b82e7003e29b455f844700a61c2c6a0800480bb14dc013c071092201c4262805d087601f45e38ef5137a259c566807900fa41540138a1901560002038c07d12ce2bd403889bd178e2b3403c82ab003e01f44b380c9098a120c2158b191f621dac36c816702ca067409a8517214e136c62e8a6c816300ec8d388fe815702ac03ed0550162451403e40b1816a2d1203ec03f143229b400f848f15ea44d402bc4831631009e07189670a02014c0138019018a286402b8a6d05023e4c385871708fa2c6407780431ef60c6c54f832d033a3fe202bc0e308fa018a01fc03f09a202c402b807d0c8a1aac173864503be))) (q (q (ReplayFast.packedGroup 6 0x7c01d8053014a1c2c38b87110f2e30fc76f800b03ae26ec025819700360a040778f7b065a40ec030808301663a5403540618a3a415424784850856038c2dc8d1d1a75014e24c806305ce006c00f803b00623b7c005804b00ce013404482811f261c2c38b82ef1ef601a4196818d1ff1012e0188499220a004c61f806305ce019c0258061018602bc01982810ade123c1bc80c68097126488280130a3a00c400d8c3f00c60b9c26d8483018603b405782810782308424780c88093030c019807d05760302008d105002614742c29055003e00ec0088f75117a11f406a4031893241540188483017900c624c801f20aa018c173809d1dbe002c00d805300624414009803b0092058402580a08093018c17381970932007c82a809d01de30fc03a80670092022c0008d3519c9023e02c82a080c71264047402180420e7c03140a980d201e4035409b80a6033401b4067a0aa026c24784990936019a04dc1b309a20314192817f032240ea047c02d003d020617c823280ff02947cb850c80eb4414009848f01c101b6215800300da01d4267862680eb123c02480b10062008c04d807501c201ee882801280eb011c0da851700a240ac3b3876b0ea21b648648163094a33e47dd8dc2808f022c023406d800600c4011819d0d9e02c488280130856145c02884cd0136038481587670ea243241e08140800b12f40024065897e0012030c4ed0009015e265800480a3131400240458882001201ac61913b100b682a80508057006c2f4402580e2025c198805a80373f3c4fd8eb50036443c005401ba0aa462c06d85850a42000c015809d014200c4075861f050a005c00d809b008a136c012800509ee02f42178a310ede3a34560801e804b462c06d861f0a4241542188fad1d4a0f040118025016100ae001918b217200d4015808d009a2b0400f847f00662afc4e980a68057462c5608003006a00b400981d700b2161482a918b01b6007c00c9109053e261c388870b0df61e5c38b8bc700ae08a40308ead1f0e200c31683df0ab202bc01580b4806b161482a801b006a248c00f803b00ca004c0308bc700ad01860eb8f450e221c2c3cb871d00c1015e031805700d5019677687c517bd0186141807a806b000c034809501ce007c01a8ff30f8a00ca02cc2830502018a02bc2810026075c0058019130e0de400b805a808b19cc33b85b9051100a688280278096004a008c0bd018200cc0eb805880074154001800b008a0ab400880271e660d0472583c307760872013c3c3004e454c0088cb3008a000c00582ad064601941fb8c4b05ce3cba013c00300160ab402283411c960044659832300ca0f0c1fb843e802307a400840098cfe0022008c04503a6000c00582370446257c0098edf178e2f2c7df82e7221e0b64030801108b219fc029802901d203cc0384011808a088c001800b046e074c4af8edf17960b9c88782d900c2015c2d885cf0b2e3efc00f8bc7046a004c15680db0a360c8c032800509b211fc013827f002219fc0b9807480c301040438077066201b202bc00300162f2c88782e71f7e007c16c80451dbe074c11b822300ae01fc7998005065a020403640458006002c19180650c8a16c43e69055178e3f7c279805700fe05d403080051b2a097406882f7003e0114040c67f00a602040388f0700e90116067804101ca021a013c64508fe39340224003978e4314001858501ed000e4af80130a3a161419185b123122f2c27983c3218a2f1c2dc808f00ae01fc0138f33067a06540cc80a9074a18c4588847b077617f40018211069502a600280d901be3e3c381408f8b6243141e185b908362f1c279918912be004c28e858506463f7c05c8223067a03442c58f39033a06240c680a90f424474047877d0f0a180458884c301b2001428580ac817f19fc03a40ad817e45d4056400980124692009c009002500a600480288023002400840f3801203ca049c00901250126004804881e3002465b401f8012007a076c009034101ce0048072807b002401e40478012011a06dc00901b503ae0048c9681d300242ef40e1801246d206fc00903c9036600484e281ab00241e540d38012307a064c0090289031e0048ade8187002452940c180122a2205fc009162502f60048a008177002455740b580122902058c00913d102be0048ab6815b002456340ab8012250a053c0091231028600489dc813b00244ea409b801227d204bc00914910256004899c811b00244db408980122722043c00914cd020e0048ad881030024555407d80122c9a03bc00916a501d60048a7880e30024580406b801229f2034c009131d018e0048a3280b7002454040538012289a026c009131100e6004893e806f00244b9403380122692018c00912fd008e004892a8043002449d400d80122542005c009001600342798b4e802b43c47c9400f888e031c878400b8046123c004800f154e271482a881d0042004c0eb800b004600547a287130ed21c443c78afd1262013c61f8ad4802b008482a80150045002e00584b9001200c41929055103a2714010801303ae003c55384d103662204794813503021c24146808880630024192800f00160cb479e80a68047002c25c400fa0aa003a010c009001a44145a7400f801200345a7800f12de4414011400f801200345a7849d14ea207418c8649138a) (ReplayFast.packedGroup 5 0x16941cb80150022036c01483790e0500a6065807e804b00a4011c0030043006c42e40158036017c6bc4011a0aa00aa007c05700a9003624d800580ce415424c801f007600c42798023001a3b7c0058c3f009600141968091002201440108ff9033a003c0178135002a00fa007c037001e31bc09a80648043126400f84f31dbe012c01080050122002c01d8067011e1c2c389871d0ed2123c0128fed09060122008c067093213cc011800d187e007c01d8edf0016012c01080050022023c38987690e161c7438a80592396009423e80ed009210cc2f1851d00f500461968ff9033a00fc19680671f26003c38881350f2e470c1119105002614748868f750cc6020a002c04b187e1264011800d09e6007c01d8067000a00cc04880350e221c2c38987970e2e1b5c0088ff9033a059c01b82811ef600f423e8e9d01e100ce24c801f01220014010804b09323b7c61f800b0046003482a84f30062007c01d8067220a00b4009803f1f260a04388870b0f2e1c5c7bd848f01c635d402181d7090600ca021d105002614044dd8d4b01d2085c330842b19560a441688d72807f441400980b500e6243c03040058042012c24c8edf187e002c011800d09e6007c002849d007e123c02884991dbe002c018801f20aa00b4637834d0086145c0228bde807f00ec03380350e161c5438b803f010602d4140861b1ef64414057801308fa147474480ba807f1c443cb83c1220a004c14885b9090900d622382a5220a01ca002c04b0932007c01d8067000a0044016879d05ce1c3c04740058042012c61f8edf0046003482a84f3093200c40338051000a02a40c8802f807e011a002c00b003e00ec7a78283113e2784385813504521c7401f8005012a01145d280b7009100460258c3f0046003424c801f0076019c008802f00d50046010804b09323b7c00584f3003e00ec03383c1220a00b400982e70a3a0a44638808f00b2034c38580350cc23a9c00840218096126476f8c3f004600342798031003e00ec03380a31f9e3f2c04780590e221c2c3cb87170e3a0134196839f00423dec3e280c0809b002c33c837f0b72036c2908f890126162a025c499004600c482a806c806f013403c80b4804700c421581aa801b13cc82a8499003e00ec03380a7004600dc0558edf0016441400981d713760de4247800c806f126401b800b0c8a16a426780310932007c0168099187900de24c9055004613cc053801f007600dc01c8649063201ba01bc01b006e02cc03d40318932000c61f806305ce126400f803b00ce441400980311dbe002c02981d71376012c05a837900c3123c04b404b80ce126488280130062)) (q (ReplayFast.packedGroup 4 0x1240078013076e455410885b908aa006401a400f804600ca006c0010c8a169475d800e8003001c82a80dd0001002682a8005005500065e38003000a006c045800d00120002006c00520aa006c2f4800500610026010802500f21c0a002c005000f00b400f849b0036002401b80390076004c00681d3000e077c00e80310e221c4c6bc878f0ed2013c013cbc70e05001e00d8085120a00ec0098003001a00b400f801b00122b041cb800b0a3a01642e780270b7201dc04680070081009e004803720aa000c01d8013007200340e9801b0b0a14742e785b9006a0a8c33f8028801300dc01d802d003e004c01c800d03a6006c24e82ab005e0a045e38027001235e201dc02d003e00ec01e403580161c443cb858b006a008201ed1551dda006c02e85c880770e5c4ff8ac0807300b400a400da0aa006c00685e8806f00b48e7801e806b034c114815c803b3d1400e82a4801f0c9400740118022000c06b400980360a74004803386f20a8c7f587130ed2013a018c01b053a00260048028805f021c00d80be800b0bdc0024029813601c2013c01b0e05008e2f481d70045009600d8cba8033148406d40118022169c00c401d8072033402d4019800605a40084015a28a007a008c027003a009c0a99055228a006400f8003004e035c01280130036) (ReplayFast.packedGroup 2 0x2006c04f8002800341b400040038002350c000906d0101000600b801b000a35e400480030002032c00a4003a0aa001400d85e9000e0b9c00d8005004e0014000801100b2001c16c801b20aa35e417b801f174a023c385871d00061c4c3b4800d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29521 : (runProg 6 (evenMask 217) (s29521,get4 s29521 0) p29521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h96 h100 h108 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29521 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4211,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),Z5388,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1973,Z6304,Z1973,Z1973⟩,⟨(R u121 Z2963 121),Z7618,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,Z4707,Z290,Z290⟩,⟨(R u57 Z1239 57),Z5549,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2271 108),Z6642,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z546,Z4893,Z546,Z546⟩,⟨(R (R Z1469 u30 30) u61 61),Z5788,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,Z6959,Z2454,Z2454⟩,Z3545⟩,⟨⟨Z702,Z5207,Z702,Z702⟩,⟨(R Z1738 u36 36),Z5992,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7160,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4311,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5411,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6404,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z3034 57),(R Z7712 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4777,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5576,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2291 108),Z6725,(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3357⟩,⟨⟨Z575,Z4942,Z575,Z575⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5810,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u57 Z2518 57),(R Z6999 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5278,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1791,Z6076,Z1791,Z1791⟩,⟨Z2769,Z7277,Z2769,Z2769⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5462,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u121 Z2121 121),Z6484,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7834,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4811,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z5732,Z1369,Z1369⟩,⟨Z2346,Z6858,Z2346,Z2346⟩,Z3427⟩,⟨⟨(R u79 Z628 79),Z5005,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5838,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7068,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3647⟩,⟨⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z6176,Z1879,Z1879⟩,⟨(R u120 Z2852 120),(R Z7451 u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4615,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1132 7),Z5488,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,(R u64 Z3219 64)⟩,⟨⟨Z488,Z4868,Z488,Z488⟩,⟨Z1410,Z5760,Z1410,Z1410⟩,⟨Z2404,(R Z6899 u116 116),Z2404,Z2404⟩,Z3472⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5038,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5865,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z7122 u88 88),Z2651,Z2651⟩,Z3707⟩,⟨⟨(R u84 Z894 84),Z5365,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1937,(R Z6226 u116 116),Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z7546,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4251,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z947 84),Z5395,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),Z6322,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7641 u88 88) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4734,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),Z5557,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6654,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3321⟩,⟨⟨Z551,Z4900,Z551,Z551⟩,⟨Z1484,Z5794,Z1484,Z1484⟩,⟨(R u64 Z2474 64),(R Z6969 u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3551⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5220,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1746,Z6002,Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z7188,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4339,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5420,Z1032,Z1032⟩,⟨(R u120 Z2070 120),Z6416,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3048 121),Z7749,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4785,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1328,Z5583,Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u61 61),Z6738,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R u108 Z585 108),Z4947,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u126 Z1545 126),Z5817,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2541 121),(R Z7020 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3606⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5285,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6108,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 Z2806 126),Z7322,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4555,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5471,Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z6502 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z453,Z4824,Z453,Z453⟩,⟨Z1377,Z5737,Z1377,Z1377⟩,⟨(R u126 Z2382 126),Z6886,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3439⟩,⟨⟨Z635,Z5014,Z635,Z635⟩,⟨(R u79 Z1595 79),Z5843,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2607 u116 116),(R Z7084 u88 88),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3663⟩,⟨⟨(R u65 Z851 65),Z5312,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6186,Z1897,Z1897⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7481 u116 116),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4643,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5493,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z6584,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3237 u61 61)⟩,⟨⟨Z492,Z4874,Z492,Z492⟩,⟨(R u96 Z1426 96),Z5767,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2413,(R Z6915 u116 116),Z2413,Z2413⟩,Z3501⟩,⟨⟨Z679,Z5046,Z679,Z679⟩,⟨(R u65 Z1700 65),Z5958,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z7134,Z2657,Z2657⟩,Z3713⟩,⟨⟨(R u84 Z902 84),Z5371,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6244,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z7578 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4275,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),Z5399,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1992 7),Z6338,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7654,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4744,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z5564,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2281 108),Z6680,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3331⟩,⟨⟨Z558,Z4927,Z558,Z558⟩,⟨Z1495,Z5798,Z1495,Z1495⟩,⟨Z2489,Z6975,Z2489,Z2489⟩,Z3568⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5234,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u100 Z1754 100),Z6020,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2748,(R Z7225 u116 116),Z2748,Z2748⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4367,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,Z5427,Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z6440,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z7777,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4794,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,Z5716,Z1339,Z1339⟩,⟨(R Z2321 u61 61),Z6750,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3384⟩,⟨⟨(R u108 Z591 108),Z4955,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1566,Z5822,Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z7026,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨(R u96 Z796 96),Z5292,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1851 100),Z6138,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7355,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4571,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5476,Z1108,Z1108⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6512 u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 Z3204 126)⟩,⟨⟨Z472,Z4857,Z472,Z472⟩,⟨Z1390,Z5745,Z1390,Z1390⟩,⟨(R u126 Z2390 126),(R Z6890 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3451⟩,⟨⟨Z644,Z5019,Z644,Z644⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5849,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R Z2612 u116 116),(R Z7093 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3675⟩,⟨⟨Z859,Z5321,Z859,Z859⟩,⟨(R (R Z1920 u69 69) u103 103),Z6196,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),Z7502,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,Z3983⟩⟩,⟨⟨⟨Z262,Z4667,Z262,Z262⟩,⟨(R u7 Z1148 7),Z5501,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2220 108),Z6600,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3257⟩,⟨⟨(R Z514 u15 15),Z4881,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1432 96),Z5772,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u79 Z2431 79),Z6926,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3517⟩,⟨⟨Z689,Z5053,Z689,Z689⟩,⟨Z1706,Z5970,Z1706,Z1706⟩,⟨(R Z2661 u116 116),Z7139,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3719⟩,⟨⟨(R u84 Z906 84),Z5377,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1959,Z6266,Z1959,Z1959⟩,⟨(R u121 Z2955 121),Z7591,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5406,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u7 Z1997 7),(R Z6360 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),Z7675,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4750,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),Z5568,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6702 u116 116),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3351⟩,⟨⟨(R Z569 u44 44),Z4935,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5805,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2507,Z6981,Z2507,Z2507⟩,Z3574⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5267,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨Z2761,Z7254,Z2761,Z2761⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4403,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5457,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2112 121),Z6466,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z7820,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4803,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5724,Z1358,Z1358⟩,⟨Z2339,Z6808,Z2339,Z2339⟩,Z3390⟩,⟨⟨(R Z620 u15 15),Z4962,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5831,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2560,Z7043,Z2560,Z2560⟩,Z3641⟩,⟨⟨(R u1 Z814 1),Z5297,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6162 u116 116),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2825,Z7391,Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4591,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1124 u88 88),Z5482,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u108 Z2173 108),(R (R Z6528 u88 88) u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u126 Z3208 126)⟩,⟨⟨Z483,Z4862,Z483,Z483⟩,⟨Z1394,Z5752,Z1394,Z1394⟩,⟨Z2396,Z6894,Z2396,Z2396⟩,Z3458⟩,⟨⟨Z654,Z5030,Z654,Z654⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5858,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2620,(R Z7105 u116 116),Z2620,Z2620⟩,Z3690⟩,⟨⟨Z884,Z5329,Z884,Z884⟩,⟨Z1924,Z6208,Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7524,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4011⟩⟩,⟨⟨⟨Z267,Z4687,Z267,Z267⟩,⟨(R (R Z1206 u32 32) u56 56),Z5508,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u108 Z2225 108),Z6630,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u79 Z525 79),Z4885,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5781,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u79 Z2440 79),Z6943,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3530⟩,⟨⟨Z696,Z5201,Z696,Z696⟩,⟨Z1729,Z5984,Z1729,Z1729⟩,⟨Z2665,Z7149,Z2665,Z2665⟩,Z3737⟩,⟨⟨Z917,Z5382,Z917,Z917⟩,⟨Z1966,Z6282,Z1966,Z1966⟩,⟨(R u121 Z2959 121),Z7596,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4227,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),Z5389,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1975,(R Z6306 u88 88),Z1975,Z1975⟩,⟨(R u121 Z2964 121),(R Z7625 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z293,Z4715,Z293,Z293⟩,⟨(R u57 Z1242 57),Z5551,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6644,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3317⟩,⟨⟨Z547,Z4896,Z547,Z547⟩,⟨(R (R Z1470 u30 30) u61 61),Z5789,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u64 Z2462 64),Z6961,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3547⟩,⟨⟨Z703,Z5211,Z703,Z703⟩,⟨(R u100 Z1740 100),Z5994,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z7165 u116 116),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4315,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5413,Z1023,Z1023⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6408 u88 88),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u121 Z3045 121),(R Z7717 u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4780,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5579,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2295,Z6726,Z2295,Z2295⟩,Z3359⟩,⟨⟨(R u108 Z576 108),Z4943,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5812,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u57 Z2522 57),Z7000,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3594⟩,⟨⟨(R Z780 u15 15),Z5280,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u100 Z1794 100),Z6084,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2770,Z7278,Z2770,Z2770⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4535,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5463,Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z6488 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7835 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z436,Z4812,Z436,Z436⟩,⟨Z1370,Z5733,Z1370,Z1370⟩,⟨Z2347,Z6869,Z2347,Z2347⟩,Z3428⟩,⟨⟨(R u79 Z629 79),Z5010,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u96 Z1586 96),Z5839,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7072,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R u65 Z845 65),Z5306,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z6180,Z1885,Z1885⟩,⟨(R u120 Z2853 120),Z7465,(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4623,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1135 7),Z5489,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,Z6574,Z2204,Z2204⟩,(R u64 Z3220 64)⟩,⟨⟨Z489,Z4869,Z489,Z489⟩,⟨(R u96 Z1421 96),Z5761,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2407,Z6900,Z2407,Z2407⟩,Z3475⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5040,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5868,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z7129,Z2652,Z2652⟩,Z3708⟩,⟨⟨Z897,Z5366,Z897,Z897⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6228 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7559 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4255,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z952 84),Z5396,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),Z6324,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7645,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4735,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),Z5559,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6656,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3322⟩,⟨⟨Z552,Z4903,Z552,Z552⟩,⟨Z1485,Z5795,Z1485,Z1485⟩,⟨(R (R Z2476 u44 44) u46 46),Z6970,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3563⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5221,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u100 Z1749 100),Z6004,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7192,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4343,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z5422,Z1038,Z1038⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6424,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u121 Z3055 121),Z7754,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4788,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1331,Z5586,Z1331,Z1331⟩,⟨(R (R Z2318 u46 46) u61 61),Z6739,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3376⟩,⟨⟨(R u108 Z587 108),Z4950,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u126 Z1546 126),Z5818,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z7021,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3608⟩,⟨⟨(R u79 Z788 79),Z5286,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1845 100),Z6114,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 Z2807 126),Z7327,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4559,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5472,Z1088,Z1088⟩,⟨Z2131,(R Z6504 u88 88),Z2131,Z2131⟩,(R u126 Z3197 126)⟩,⟨⟨Z456,Z4825,Z456,Z456⟩,⟨Z1381,Z5738,Z1381,Z1381⟩,⟨(R u126 Z2384 126),Z6887,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3441⟩,⟨⟨(R u79 Z637 79),Z5015,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1598 79),Z5845,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2608 u116 116),Z7086,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3665⟩,⟨⟨(R u65 Z853 65),Z5316,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z6188,Z1903,Z1903⟩,⟨(R u120 Z2907 120),Z7482,(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4651,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5494,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),Z6590,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3254⟩,⟨⟨Z493,Z4875,Z493,Z493⟩,⟨(R u96 Z1427 96),Z5768,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2418,Z6918,Z2418,Z2418⟩,Z3503⟩,⟨⟨Z680,Z5049,Z680,Z680⟩,⟨(R u65 Z1701 65),Z5962,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z7135 u116 116),Z2658,Z2658⟩,Z3715⟩,⟨⟨(R u84 Z903 84),Z5372,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1951,Z6248,Z1951,Z1951⟩,⟨(R u121 Z2952 121),Z7588,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4279,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z5401,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z6340,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z7667,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4745,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z5565,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6682 u116 116),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3333⟩,⟨⟨Z560,Z4928,Z560,Z560⟩,⟨Z1496,Z5800,Z1496,Z1496⟩,⟨(R u108 Z2493 108),Z6976,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3569⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5261,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1755,(R Z6024 u116 116),Z1755,Z1755⟩,⟨Z2749,Z7231,Z2749,Z2749⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4383,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z5429,Z1054,Z1054⟩,⟨(R u57 Z2095 57),(R Z6452 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7784,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4797,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,Z5718,Z1340,Z1340⟩,⟨Z2326,Z6754,Z2326,Z2326⟩,Z3385⟩,⟨⟨Z593,Z4956,Z593,Z593⟩,⟨Z1571,Z5826,Z1571,Z1571⟩,⟨(R u121 Z2550 121),(R Z7036 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3620⟩,⟨⟨(R u96 Z800 96),Z5293,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6142,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u126 Z2815 126),Z7377,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,Z5479,Z1119,Z1119⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6516 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨Z473,Z4858,Z473,Z473⟩,⟨Z1391,Z5746,Z1391,Z1391⟩,⟨(R u126 Z2391 126),Z6891,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3452⟩,⟨⟨(R Z650 u69 69),Z5020,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5852,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2613,Z7097,Z2613,Z2613⟩,Z3677⟩,⟨⟨Z864,Z5322,Z864,Z864⟩,⟨(R (R Z1921 u69 69) u103 103),Z6198,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),Z7506,(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128)⟩,Z3991⟩⟩,⟨⟨⟨Z263,Z4671,Z263,Z263⟩,⟨(R u7 Z1149 7),Z5502,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2222 108),Z6602,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z515 u15 15),Z4882,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1433 96),Z5773,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2433,(R Z6930 u116 116),Z2433,Z2433⟩,Z3519⟩,⟨⟨Z692,Z5056,Z692,Z692⟩,⟨Z1712,Z5972,Z1712,Z1712⟩,⟨(R Z2662 u116 116),Z7140,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3722⟩,⟨⟨Z909,Z5378,Z909,Z909⟩,⟨Z1960,Z6268,Z1960,Z1960⟩,⟨(R u121 Z2956 121),Z7592,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4295,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5407,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z2030,Z6368,Z2030,Z2030⟩,⟨(R u57 Z3031 57),(R Z7676 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4768,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1282,Z5570,Z1282,Z1282⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6708,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3352⟩,⟨⟨(R Z570 u44 44),Z4936,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R u126 Z1533 126),Z5806,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2509 57),(R Z6989 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3575⟩,⟨⟨(R u79 Z754 79),Z5270,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R Z6060 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,Z7272,Z2764,Z2764⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4407,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5458,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u121 Z2115 121),Z6468,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3089 64),Z7822,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4806,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1363,Z5725,Z1363,Z1363⟩,⟨Z2342,Z6823,Z2342,Z2342⟩,Z3413⟩,⟨⟨(R Z621 u15 15),Z4964,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1580 96),Z5833,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2563,Z7048,Z2563,Z2563⟩,Z3642⟩,⟨⟨(R u1 Z823 1),Z5299,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6164 u116 116),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2836,Z7413,Z2836,Z2836⟩,Z3859⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4595,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1125 u88 88),Z5483,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2175 108),(R Z6532 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u126 Z3209 126)⟩,⟨⟨Z484,Z4863,Z484,Z484⟩,⟨Z1397,Z5753,Z1397,Z1397⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3469⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨Z1659,Z5859,Z1659,Z1659⟩,⟨Z2623,(R Z7107 u88 88),Z2623,Z2623⟩,Z3691⟩,⟨⟨(R Z887 u20 20),Z5333,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,Z6212,Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z7526,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4015⟩⟩,⟨⟨⟨Z268,Z4691,Z268,Z268⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5535,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2241,Z6632,Z2241,Z2241⟩,Z3263⟩,⟨⟨Z529,Z4887,Z529,Z529⟩,⟨(R u96 Z1439 96),Z5782,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u79 Z2443 79),Z6947,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3531⟩,⟨⟨Z699,Z5202,Z699,Z699⟩,⟨(R Z1734 u36 36),(R Z5986 u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2668,Z7151,Z2668,Z2668⟩,Z3738⟩,⟨⟨Z935,Z5383,Z935,Z935⟩,⟨Z1969,Z6284,Z1969,Z1969⟩,⟨(R u121 Z2960 121),Z7607,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4239,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,Z5390,Z943,Z943⟩,⟨Z1976,(R Z6308 u88 88),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7633 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4719,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),Z5552,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2274 108),(R Z6646 u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3318⟩,⟨⟨Z548,Z4897,Z548,Z548⟩,⟨(R (R Z1471 u30 30) u61 61),Z5790,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2463,Z6964,Z2463,Z2463⟩,Z3548⟩,⟨⟨Z704,Z5215,Z704,Z704⟩,⟨(R u100 Z1741 100),Z5996,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2719,Z7166,Z2719,Z2719⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4331,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1028,Z5414,Z1028,Z1028⟩,⟨(R u100 Z2067 100),Z6410,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3046 121),Z7743,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4782,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5580,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2310,Z6731,Z2310,Z2310⟩,Z3372⟩,⟨⟨(R u108 Z579 108),Z4945,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5813,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u121 Z2535 121),Z7003,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3595⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5283,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u100 Z1799 100),Z6090,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7280,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4539,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5465,Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z6492,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7836,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z440,Z4819,Z440,Z440⟩,⟨Z1372,Z5734,Z1372,Z1372⟩,⟨(R u126 Z2377 126),Z6884,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3430⟩,⟨⟨Z631,Z5011,Z631,Z631⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5841,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7076,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3651⟩,⟨⟨(R u65 Z847 65),Z5308,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z6182,Z1893,Z1893⟩,⟨(R u120 Z2856 120),Z7468,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4627,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u7 Z1137 7),Z5490,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2206,Z6576,Z2206,Z2206⟩,(R u64 Z3221 64)⟩,⟨⟨Z490,Z4870,Z490,Z490⟩,⟨(R u84 Z1422 84),Z5762,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2409,Z6909,Z2409,Z2409⟩,Z3491⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5041,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5871,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z7130,Z2655,Z2655⟩,Z3710⟩,⟨⟨Z899,Z5368,Z899,Z899⟩,⟨(R (R Z1948 u46 46) u54 54),Z6232,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z7568,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4259,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,Z5397,Z958,Z958⟩,⟨(R u7 Z1987 7),Z6328,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z7647,Z3018,Z3018⟩⟩,⟨⟨(R Z298 u69 69),Z4736,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1270 121),Z5560,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2278 108),Z6664,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3326⟩,⟨⟨Z554,Z4921,Z554,Z554⟩,⟨Z1487,Z5796,Z1487,Z1487⟩,⟨Z2482,Z6972,Z2482,Z2482⟩,Z3564⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5227,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u100 Z1750 100),Z6008,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7208,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4347,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,Z5423,Z1041,Z1041⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,⟨(R u121 Z3056 121),Z7762,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z387,Z4792,Z387,Z387⟩,⟨Z1336,Z5710,Z1336,Z1336⟩,⟨(R (R Z2319 u46 46) u61 61),Z6741,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3380⟩,⟨⟨(R u108 Z588 108),Z4951,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1553,Z5819,Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z7024,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3609⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5290,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6122,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7333,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3835⟩⟩,⟨⟨⟨Z87,Z4563,Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),Z5473,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2136,(R Z6506 u88 88),Z2136,Z2136⟩,(R u126 Z3198 126)⟩,⟨⟨Z459,Z4852,Z459,Z459⟩,⟨Z1388,Z5741,Z1388,Z1388⟩,⟨(R u126 Z2386 126),Z6888,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩,⟨⟨(R u79 Z638 79),Z5016,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1638 96),Z5846,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2610 u116 116),Z7087,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3671⟩,⟨⟨(R u65 Z854 65),Z5318,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R Z6190 u88 88),Z1905,Z1905⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7491,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4655,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5497,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2217 108),Z6592,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3255⟩,⟨⟨Z496,Z4876,Z496,Z496⟩,⟨(R u84 Z1428 84),Z5769,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2428,Z6919,Z2428,Z2428⟩,Z3505⟩,⟨⟨Z682,Z5050,Z682,Z682⟩,⟨(R u65 Z1703 65),Z5964,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z7136,Z2659,Z2659⟩,Z3716⟩,⟨⟨(R u84 Z904 84),Z5375,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1954,(R Z6252 u88 88),Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z7589,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4283,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1004 84),Z5402,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1995 7),Z6348,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z7668,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4746,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),Z5566,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6686,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3337⟩,⟨⟨Z563,Z4930,Z563,Z563⟩,⟨Z1497,Z5801,Z1497,Z1497⟩,⟨(R u108 Z2498 108),Z6979,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3570⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5264,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1758,Z6030,Z1758,Z1758⟩,⟨Z2757,Z7232,Z2757,Z2757⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4391,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,Z5430,Z1056,Z1056⟩,⟨(R u57 Z2100 57),Z6456,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3060 121),Z7803,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4798,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5719,Z1341,Z1341⟩,⟨Z2330,Z6779,Z2330,Z2330⟩,Z3386⟩,⟨⟨Z599,Z4957,Z599,Z599⟩,⟨(R (R Z1574 u15 15) u32 32),Z5827,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 Z2551 121),Z7038,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3633⟩,⟨⟨(R u96 Z803 96),Z5294,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6158,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u126 Z2816 126),Z7378,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4583,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z5480,Z1121,Z1121⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6522 u88 88),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨Z478,Z4860,Z478,Z478⟩,⟨Z1392,Z5748,Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z6892,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3454⟩,⟨⟨Z652,Z5021,Z652,Z652⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5855,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨Z2616,Z7102,Z2616,Z2616⟩,Z3679⟩,⟨⟨Z873,Z5325,Z873,Z873⟩,⟨(R Z1922 u69 69),Z6200,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R Z7510 u116 116),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128)⟩,Z3995⟩⟩,⟨⟨⟨Z265,Z4675,Z265,Z265⟩,⟨(R (R Z1203 u20 20) u32 32),Z5504,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 Z2223 108),Z6618,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z519 u15 15),Z4883,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1436,Z5777,Z1436,Z1436⟩,⟨(R u79 Z2437 79),Z6932,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3527⟩,⟨⟨Z693,Z5197,Z693,Z693⟩,⟨Z1717,Z5976,Z1717,Z1717⟩,⟨(R Z2663 u116 116),Z7142,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3733⟩,⟨⟨Z910,Z5380,Z910,Z910⟩,⟨Z1963,Z6272,Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7594,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5408,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R Z2052 u36 36),Z6390,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3032 57),(R Z7690 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4769,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,Z5571,Z1288,Z1288⟩,⟨(R u108 Z2287 108),Z6713,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3353⟩,⟨⟨(R Z572 u44 44),Z4937,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R u126 Z1535 126),Z5807,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),(R (R Z6990 u88 88) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨(R Z1788 u36 36),Z6068,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2766,Z7273,Z2766,Z2766⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4415,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5459,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u121 Z2117 121),Z6472,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7826,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),Z4807,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1364,Z5730,Z1364,Z1364⟩,⟨Z2344,Z6845,Z2344,Z2344⟩,Z3422⟩,⟨⟨(R Z625 u15 15),Z4965,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5834,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2576,(R Z7051 u116 116),Z2576,Z2576⟩,Z3644⟩,⟨⟨(R u1 Z827 1),Z5301,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6172,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2839,Z7418,Z2839,Z2839⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4603,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1126 u88 88),Z5486,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 Z2177 108),Z6560,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z485,Z4866,Z485,Z485⟩,⟨Z1398,Z5754,Z1398,Z1398⟩,⟨Z2402,Z6896,Z2402,Z2402⟩,Z3470⟩,⟨⟨Z663,Z5036,Z663,Z663⟩,⟨(R u1 Z1663 1),Z5862,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z7112,Z2629,Z2629⟩,Z3692⟩,⟨⟨(R u84 Z891 84),Z5338,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z6222,Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R Z7529 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4019⟩⟩,⟨⟨⟨Z269,Z4695,Z269,Z269⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5540,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2269 108),Z6634,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u79 Z538 79),Z4888,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1447,Z5784,Z1447,Z1447⟩,⟨(R u79 Z2446 79),Z6953,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3533⟩,⟨⟨Z700,Z5203,Z700,Z700⟩,⟨(R Z1735 u36 36),(R Z5988 u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2687 u36 36) u56 56),Z7152,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,Z3739⟩,⟨⟨(R Z938 u20 20),Z5385,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1971,Z6292,Z1971,Z1971⟩,⟨(R u121 Z2961 121),Z7612,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4247,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z945 84),Z5391,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z6316,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7637 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4731,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1250 57),Z5554,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2275 108),Z6652,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3319⟩,⟨⟨Z549,Z4899,Z549,Z549⟩,⟨(R (R Z1472 u30 30) u61 61),Z5791,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u64 Z2464 64),Z6965,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3550⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5218,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1744,Z5998,Z1744,Z1744⟩,⟨Z2735,Z7178,Z2735,Z2735⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4335,Z35,Z35⟩,⟨Z1030,Z5417,Z1030,Z1030⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6412,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u121 Z3047 121),Z7748,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4783,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1315,Z5582,Z1315,Z1315⟩,⟨Z2313,Z6733,Z2313,Z2313⟩,Z3373⟩,⟨⟨(R u108 Z582 108),Z4946,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u126 Z1544 126),Z5816,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2538 121),Z7016,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3596⟩,⟨⟨(R Z784 u32 32),Z5284,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1805,Z6092,Z1805,Z1805⟩,⟨(R u126 Z2803 126),Z7293,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4547,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5466,Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z6500 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z452,Z4820,Z452,Z452⟩,⟨Z1375,Z5736,Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6885,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3433⟩,⟨⟨Z632,Z5013,Z632,Z632⟩,⟨Z1592,Z5842,Z1592,Z1592⟩,⟨Z2596,Z7083,Z2596,Z2596⟩,Z3661⟩,⟨⟨(R u65 Z849 65),Z5309,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z6184,Z1894,Z1894⟩,⟨Z2862,Z7469,Z2862,Z2862⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4631,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5492,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,Z3231⟩,⟨⟨Z491,Z4871,Z491,Z491⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5766,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2412,Z6910,Z2412,Z2412⟩,Z3498⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5045,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5956,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z7131,Z2656,Z2656⟩,Z3712⟩,⟨⟨(R u84 Z901 84),Z5369,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6240,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z7572,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4271,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5398,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1990 7),Z6332,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z7650 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4741,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1271 121),Z5562,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6672,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3328⟩,⟨⟨Z557,Z4922,Z557,Z557⟩,⟨Z1490,Z5797,Z1490,Z1490⟩,⟨(R u108 Z2487 108),Z6974,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3566⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5233,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u100 Z1752 100),Z6018,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7217,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4363,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5424,Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z6438,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3057 121),Z7776,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4793,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,Z5715,Z1337,Z1337⟩,⟨(R (R Z2320 u46 46) u61 61),Z6749,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3382⟩,⟨⟨(R u108 Z590 108),Z4952,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1564,Z5821,Z1564,Z1564⟩,⟨(R u121 Z2547 121),(R Z7025 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5291,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6126 u88 88),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7337,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4567,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5474,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6508 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3199 126)⟩,⟨⟨Z461,Z4854,Z461,Z461⟩,⟨Z1389,Z5742,Z1389,Z1389⟩,⟨(R u126 Z2388 126),Z6889,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩,⟨⟨(R u79 Z641 79),Z5017,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1644 96),Z5848,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2611,Z7089,Z2611,Z2611⟩,Z3674⟩,⟨⟨(R u65 Z856 65),Z5320,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6192 u88 88),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),Z7496,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩,Z3975⟩⟩,⟨⟨⟨Z247,Z4659,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5498,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2219 108),(R Z6596 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3256⟩,⟨⟨Z503,Z4877,Z503,Z503⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5770,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2430,Z6920,Z2430,Z2430⟩,Z3506⟩,⟨⟨Z683,Z5052,Z683,Z683⟩,⟨(R u65 Z1704 65),Z5968,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),Z7137,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3718⟩,⟨⟨(R u84 Z905 84),Z5376,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1957,Z6260,Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z7590,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4287,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1010 84),Z5404,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1996 7),Z6352,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z7672,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4749,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1279 121),Z5567,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2284 108),Z6688,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3341⟩,⟨⟨(R Z568 u44 44),Z4932,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z1498,Z5802,Z1498,Z1498⟩,⟨(R Z2504 u128 128),(R Z6980 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3572⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5266,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1763,Z6052,Z1763,Z1763⟩,⟨Z2758,(R Z7241 u88 88),Z2758,Z2758⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z5454,Z1058,Z1058⟩,⟨(R u57 Z2102 57),Z6460,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3069,Z7818,Z3069,Z3069⟩⟩,⟨⟨(R u65 Z418 65),Z4802,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1347,Z5723,Z1347,Z1347⟩,⟨Z2336,Z6783,Z2336,Z2336⟩,Z3388⟩,⟨⟨Z609,Z4959,Z609,Z609⟩,⟨(R (R Z1577 u15 15) u32 32),Z5830,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2556,Z7040,Z2556,Z2556⟩,Z3635⟩,⟨⟨Z811,Z5296,Z811,Z811⟩,⟨(R u100 Z1857 100),Z6160,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 Z2818 126),(R Z7390 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4587,Z141,Z141⟩,⟨(R Z1123 u88 88),Z5481,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2166 108),(R Z6524 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u126 Z3207 126)⟩,⟨⟨Z479,Z4861,Z479,Z479⟩,⟨Z1393,Z5749,Z1393,Z1393⟩,⟨(R u126 Z2394 126),Z6893,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨Z653,Z5027,Z653,Z653⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5856,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨Z2619,Z7104,Z2619,Z2619⟩,Z3689⟩,⟨⟨Z882,Z5326,Z882,Z882⟩,⟨(R (R Z1923 u69 69) u103 103),Z6206,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2939 57),(R (R Z7520 u88 88) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4007⟩⟩,⟨⟨⟨Z266,Z4679,Z266,Z266⟩,⟨(R (R Z1205 u20 20) u56 56),Z5505,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2224 108),(R Z6622 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z522,Z4884,Z522,Z522⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5778,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2439,Z6938,Z2439,Z2439⟩,Z3528⟩,⟨⟨Z695,Z5198,Z695,Z695⟩,⟨Z1720,Z5980,Z1720,Z1720⟩,⟨(R Z2664 u116 116),Z7145,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3735⟩,⟨⟨Z915,Z5381,Z915,Z915⟩,⟨Z1965,Z6276,Z1965,Z1965⟩,⟨(R u121 Z2958 121),(R Z7595 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4307,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5410,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6392,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z3033 57),(R (R Z7695 u88 88) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4774,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5575,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6723,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3355⟩,⟨⟨Z573,Z4941,Z573,Z573⟩,⟨(R u126 Z1536 126),Z5809,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2516 57),Z6994,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3591⟩,⟨⟨Z771,Z5276,Z771,Z771⟩,⟨(R Z1790 u36 36),Z6074,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2767,Z7275,Z2767,Z2767⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4419,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u69 69),Z5460,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2119 121),Z6476,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3107 108),Z7831,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4808,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1365,Z5731,Z1365,Z1365⟩,⟨Z2345,Z6857,Z2345,Z2345⟩,Z3425⟩,⟨⟨(R u79 Z626 79),Z4977,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u96 Z1583 96),Z5837,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7054,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3645⟩,⟨⟨(R u65 Z840 65),Z5302,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨(R Z2848 u56 56),Z7428,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4613,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1128 u88 88),Z5487,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2187,Z6570,Z2187,Z2187⟩,Z3211⟩,⟨⟨Z487,Z4867,Z487,Z487⟩,⟨Z1404,Z5759,Z1404,Z1404⟩,⟨Z2403,Z6898,Z2403,Z2403⟩,Z3471⟩,⟨⟨(R Z674 u46 46),Z5037,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1666 1),Z5864,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z7118 u88 88),Z2632,Z2632⟩,Z3696⟩,⟨⟨(R u84 Z892 84),Z5339,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,Z6224,Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z7541,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4023⟩⟩,⟨⟨⟨Z270,Z4703,Z270,Z270⟩,⟨Z1235,Z5544,Z1235,Z1235⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6636,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R Z543 u67 67),Z4892,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1461,Z5785,Z1461,Z1461⟩,⟨(R Z2448 u103 103),(R Z6957 u116 116),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3534⟩,⟨⟨Z701,Z5206,Z701,Z701⟩,⟨(R Z1736 u36 36),Z5990,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z7153,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,Z3741⟩,⟨⟨(R Z940 u20 20),Z5386,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1972,Z6300,Z1972,Z1972⟩,⟨(R u121 Z2962 121),Z7613,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29521 ok29521)
