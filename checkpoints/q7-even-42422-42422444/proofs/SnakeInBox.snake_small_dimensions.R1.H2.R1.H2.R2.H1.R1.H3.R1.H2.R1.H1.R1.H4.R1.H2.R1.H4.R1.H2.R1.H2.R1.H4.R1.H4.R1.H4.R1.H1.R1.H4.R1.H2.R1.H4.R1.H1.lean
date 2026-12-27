import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s28113 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136351925076026) (lf 155653) (lf 155653)) (node (lf 12953460909) (lf 7896071254737473241142) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 747672307753074696) (lf 1728595) (lf 1728595)) (node (lf 991329) (lf 936849882931986458) (lf 991329) (lf 991329))) (node (node (lf 117110136316053) (lf 7527082313574408159256) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 8265042170506912530496) (lf 35737953542169) (lf 35737953542169)) (node (lf 12913153249393488019486) (lf 882787994900283404) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 130852890460196) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635340) (lf 8264979100320919928860) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356228129) (lf 8634085144969901506636) (lf 35738356228129) (lf 35738356228129)) (node (lf 57731273498697) (lf 130849266286604) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 855785089236713528) (lf 3359067) (lf 3359067))) (node (node (lf 11208532105) (lf 9150548925446248644652) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 2007082) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857723297968) (lf 82468338352150) (lf 130857723297968) (lf 130857723297968)) (lf 94568469331996))) (node (node (node (lf 319495) (lf 125357748158536) (lf 319495) (lf 319495)) (node (lf 31339638464533) (lf 8486421108292781178934) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531270608053633044) (lf 6789194527430081380360) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 90170691190816) (lf 3227913) (lf 3227913))) (node (node (lf 14362542231) (lf 7527136356769936703512) (lf 14362542231) (lf 14362542231)) (node (lf 12953526453) (lf 9150539929242110165056) (lf 12953526453) (lf 12953526453)) (node (lf 123709823778976) (lf 738678302235164684) (lf 123709823778976) (lf 123709823778976)) (node (lf 3424565) (lf 7674728331454972461094) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 9150485866255372320796) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 8486511197877514797142) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908965) (lf 855765297221812244) (lf 1908965) (lf 1908965)) (node (lf 3424615) (lf 8560226100085774745656) (lf 3424615) (lf 3424615))) (node (node (lf 15637815433) (lf 7527109350565335220276) (lf 15637815433) (lf 15637815433)) (node (lf 114912455598217) (lf 720650709317550088) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023635) (lf 10066673686) (lf 2023635) (lf 2023635)) (lf 100067101294636))) (node (node (node (lf 9887797121270329483268) (lf 126458199326806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638441930791) (lf 9150611981338590085174) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068487) (lf 107761266884616) (lf 135804653068487) (lf 135804653068487)) (node (lf 3490067) (lf 10738024480) (lf 3490067) (lf 3490067))) (node (node (lf 10330428896601853558792) (lf 8634031073187070640152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 104466222637234) (lf 8486529200181396406336) (lf 104466222637234) (lf 104466222637234)) (node (lf 13134550210374361710628) (lf 855775192826560524) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522875) (lf 891813885987192874) (lf 3522875) (lf 3522875))) (node (node (lf 123705863938201) (lf 7084360466799689891884) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530505183301) (lf 9150621013826612281444) (lf 55530505183301) (lf 55530505183301)) (node (lf 15973834978) (lf 8781370836397368541204) (lf 15973834978) (lf 15973834978)) (node (lf 3424627) (lf 13153943620) (lf 3424627) (lf 3424627))) (node (node (lf 10994736874783114616866) (lf 8043681235024925491252) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 42336231399437) (lf 666607516607741960) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 1044917583901966358) (lf 7986667575) (lf 7986667575)) (lf 109963242962996))) (node (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 8633977048683239768122) (lf 100617327796375) (lf 100617327796375)) (node (lf 14899970267) (lf 738671705165299724) (lf 14899970267) (lf 14899970267)) (node (lf 3293467) (lf 7010555471708161441828) (lf 3293467) (lf 3293467))) (node (node (lf 32437673631771) (lf 7379508363183486566428) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 8265123239698251857992) (lf 1564735) (lf 1564735)) (node (lf 65427989127239) (lf 882806686598234124) (lf 65427989127239) (lf 65427989127239)) (node (lf 3490121) (lf 606250) (lf 3490121) (lf 3490121))) (node (node (lf 10773348923200854310916) (lf 8043645201829859950636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 16442884116) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648378493358686254) (lf 7674674278363839266836) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 16643981319) (lf 15972810826) (lf 16643981319) (lf 16643981319))) (node (node (lf 129754989961380) (lf 8265123228703135580212) (lf 129754989961380) (lf 129754989961380)) (node (lf 7449747535) (lf 882780298318921736) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437688) (lf 91262283989018) (lf 136905708437688) (lf 136905708437688)) (lf 119858981978166)))) (node (node (node (node (lf 548899) (lf 117660629778496) (lf 548899) (lf 548899)) (node (lf 1466419) (lf 8486367065097252634678) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 7305658325498614562824) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 104458571202586) (lf 3187075) (lf 3187075))) (node (node (lf 116560313385109) (lf 8633886957998994522136) (lf 116560313385109) (lf 116560313385109)) (node (lf 11511056563710617616408) (lf 7896125303430559924288) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101321431) (lf 87963077918732) (lf 15101321431) (lf 15101321431)) (node (lf 3195179) (lf 882796790993469478) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682645) (lf 7896071240443822080028) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953509409) (lf 9150621000632472748108) (lf 35737953509409) (lf 35737953509409)) (node (lf 1621361843598295112) (lf 675621310784782356) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3539291) (lf 882806687000985656) (lf 3539291) (lf 3539291))) (node (node (lf 15637815463) (lf 9150638997438796218412) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874309) (lf 16443179064) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 8560009908611962896406) (lf 974947) (lf 974947)) (lf 105563585773596))) (node (node (node (lf 79791760533807327459983364) (lf 116561923440716) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1387139475112755220) (lf 8486457137089800208438) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098999269653364884) (lf 8781442887394336833544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178765) (lf 10737762336) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 8265006119719660945432) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 8486466149786613104704) (lf 12953526425) (lf 12953526425)) (node (lf 6778806339) (lf 882793492458504204) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 1044926379994988582) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 8486457122796149047324) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 8634112172065223917654) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2040041) (lf 1071938082556821524) (lf 2040041) (lf 2040041)) (node (lf 3391851) (lf 882809985535868990) (lf 3391851) (lf 3391851))) (node (node (lf 1044931881714614408) (lf 7527136372163099492404) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044945627757707400) (lf 792708304429219848) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1728691) (lf 828744799774769174) (lf 1728691) (lf 1728691)) (lf 112161729380396))) (node (node (node (lf 647185) (lf 125358956118106) (lf 647185) (lf 647185)) (node (lf 34638307581975) (lf 7822284280641524072506) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 108860778528776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162391) (lf 8560289137286418513952) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 9150566928849641881624) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752216242) (lf 9150639008433912496192) (lf 12752216242) (lf 12752216242)) (node (lf 128108474179749) (lf 101158828195852) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277119) (lf 891817184522125354) (lf 3277119) (lf 3277119))) (node (node (lf 123156108116120) (lf 7084369473998944649260) (lf 123156108116120) (lf 123156108116120)) (node (lf 117111747322053) (lf 134699301814280) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726061) (lf 747678904822841364) (lf 15906726061) (lf 15906726061)) (node (lf 3252619) (lf 127556503011396) (lf 3252619) (lf 3252619))) (node (node (lf 26941055131661) (lf 9150485879449511854132) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 675614713715015688) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 792721498568917018) (lf 16712130743) (lf 16712130743)) (lf 119858847760436))) (node (node (node (lf 15944596496403) (lf 8264843990133075312664) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 9150539925943575281722) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 855765297221763084) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 7010591500505180471332) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 8486313007608072929308) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 8412724213885960978504) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214755541699262988326) (lf 12348489740) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490125) (lf 101166881374256) (lf 3490125) (lf 3490125))) (node (node (lf 125906229502117) (lf 8633941012189639344172) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 134705744511002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943847) (lf 882786895791685652) (lf 16040943847) (lf 16040943847)) (lf 100065759117336)) (node (node (lf 4228259887) (lf 9150593965840568942644) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1044909887320178696) (lf 7449731143) (lf 7449731143)) (node (lf 2007261) (lf 96760244813850) (lf 2007261) (lf 2007261)) (lf 128655075131446)))) (node (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (node (lf 3557187603) (lf 7822320307239519846454) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 828737101985300488) (lf 14430150867) (lf 14430150867)) (node (lf 3293443) (lf 108856617779226) (lf 3293443) (lf 3293443))) (node (node (lf 30238247673875) (lf 7527091320773662916632) (lf 30238247673875) (lf 30238247673875)) (node (lf 12416639157) (lf 8486421113790339317824) (lf 12416639157) (lf 12416639157)) (node (lf 6510338129) (lf 96760244682764) (lf 6510338129) (lf 6510338129)) (node (lf 3375405) (lf 828753595867791398) (lf 3375405) (lf 3375405))) (node (node (lf 120958896832669) (lf 8486367050803601473564) (lf 120958896832669) (lf 120958896832669)) (node (lf 106115691421881) (lf 9150566961834990714964) (lf 106115691421881) (lf 106115691421881)) (node (lf 16712016103) (lf 82473304375316) (lf 16712016103) (lf 16712016103)) (node (lf 3514795) (lf 108863999754296) (lf 3514795) (lf 3514795))) (node (node (lf 12416589989) (lf 7527091336166825705524) (lf 12416589989) (lf 12416589989)) (node (lf 12101532530700077023300) (lf 16443293766) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 811059) (lf 738672807227195414) (lf 811059) (lf 811059)) (lf 117658213859356))) (node (node (node (lf 13490135177) (lf 128656551526476) (lf 13490135177) (lf 13490135177)) (node (lf 103916265447573) (lf 8486466144289054965814) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7674674271766769500168) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 101165807632416) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768329) (lf 9150449835259330035736) (lf 18143619768329) (lf 18143619768329)) (node (lf 9150449853405433594008) (lf 8412697187890150195264) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15772459235) (lf 1044923081459761164) (lf 15772459235) (lf 15772459235)) (node (lf 3178809) (lf 855780690384781354) (lf 3178809) (lf 3178809))) (node (node (lf 53328528777233) (lf 8265123215508996046876) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033730115) (lf 8486511200076538052698) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 6493974571253223391252) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 1044939574134521918) (lf 3539307) (lf 3539307))) (node (node (lf 32438747504683) (lf 8265006135112823734324) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829174317131) (lf 74771756843016) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007253) (lf 855766397539041302) (lf 2007253) (lf 2007253)) (lf 123156845821996))) (node (node (node (lf 3288473613) (lf 125359358771296) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407757334) (lf 8486367067296275890234) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 999873890375778312) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 792723697592254500) (lf 3293463) (lf 3293463))) (node (node (lf 88520954912905) (lf 9150638986443679940632) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107357) (lf 7896161336625625464904) (lf 12685107357) (lf 12685107357)) (node (lf 9003074083391570215076) (lf 4966400012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 891820483057057834) (lf 3440961) (lf 3440961))) (node (node (lf 2617548835) (lf 9150404810258172526636) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964864197) (lf 16442015756) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676941) (lf 855765297221943316) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 1044943972181033030) (lf 3473785) (lf 3473785))) (node (node (lf 1351106279510458380) (lf 9150503893848021368884) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062970472298815684) (lf 675614715862499336) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16577781975) (lf 891800691847462938) (lf 16577781975) (lf 16577781975)) (lf 128654940913716))) (node (node (node (lf 46732801155093) (lf 9150287705672744402968) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 9150593969139103825978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 936830091722391564) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 855774094120435748) (lf 3244321) (lf 3244321))) (node (node (lf 10404369013426501148690) (lf 7084369465202851627036) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11732412989545260630046) (lf 9150611991234194735176) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407143297191) (lf 891820483057057804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 7305793455477668479024) (lf 3424597) (lf 3424597))) (node (node (lf 10846928735012479320070) (lf 8043681230626878980140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14362935495) (lf 1103489671851704356) (lf 14362935495) (lf 14362935495)) (node (lf 16040927441) (lf 936830091722833940) (lf 16040927441) (lf 16040927441)) (lf 112160387203096)) (node (node (lf 4228243495) (lf 7084387493895012302902) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 8560009900915381501960) (lf 53331750395977) (lf 53331750395977)) (node (lf 1810621) (lf 114354578341914) (lf 1810621) (lf 1810621)) (lf 112162668904506)))) (node (node (node (node (lf 2483200005) (lf 116561655005256) (lf 2483200005) (lf 2483200005)) (node (lf 12550840499) (lf 8486403093894271664182) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 936823494652805128) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 15570108442) (lf 3547567) (lf 3547567))) (node (node (lf 84023517438318590189256710) (lf 7084387477402337886232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 8265096213702441074752) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890896033) (lf 108856348983308) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211569) (lf 7305766428382346068006) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 7896107269240841109532) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 9150639019429028773972) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712016103) (lf 747678904554307604) (lf 16712016103) (lf 16712016103)) (node (lf 3457381) (lf 12348637240) (lf 3457381) (lf 3457381))) (node (node (lf 15637880997) (lf 8264961099116549947444) (lf 15637880997) (lf 15637880997)) (node (lf 110514274869385) (lf 16443572328) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007267) (lf 8560036930209727168534) (lf 2007267) (lf 2007267)) (lf 126454307012636))) (node (node (node (lf 42333143932933) (lf 126458065109076) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002839869819446395028) (lf 9150566945342316298294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 7305766411889671651336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 104464342564896) (lf 3260687) (lf 3260687))) (node (node (lf 31338296188949) (lf 9150503878454858579992) (lf 31338296188949) (lf 31338296188949)) (node (lf 32439015923739) (lf 8412724209487914467392) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139264581) (lf 90164919828492) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391803) (lf 11811553322) (lf 3391803) (lf 3391803))) (node (node (lf 87045020344130017658339344) (lf 9150593952646429409308) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 9150612004428334268512) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 7305631310497920057364) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342703) (lf 7674737355146901635140) (lf 3342703) (lf 3342703))) (node (node (lf 58827831877675) (lf 9150449850652492824628) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175256455500821782594) (lf 5903624711100845686792) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8121147479) (lf 7674728322658879438870) (lf 8121147479) (lf 8121147479)) (lf 136350985551916))) (node (node (node (lf 3288604689) (lf 126459138850916) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 8043681238323460374586) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275482) (lf 8560226073697495678984) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 90164919877668) (lf 3162395) (lf 3162395))) (node (node (lf 6789122479188201341064) (lf 7822194192156302082076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685058221) (lf 8043744296414825070664) (lf 12685058221) (lf 12685058221)) (node (lf 57731273482279) (lf 855780690384781324) (lf 57731273482279) (lf 57731273482279)) (node (lf 3227975) (lf 1071964470836232234) (lf 3227975) (lf 3227975))) (node (node (lf 55528357404707) (lf 7379562415175108132908) (lf 55528357404707) (lf 55528357404707)) (node (lf 125358554316997) (lf 2007052) (lf 125358554316997) (lf 125358554316997)) (node (lf 61030076833871) (lf 7010555462912068419604) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847))) (node (node (lf 103365905588388) (lf 8634031088580233429044) (lf 103365905588388) (lf 103365905588388)) (node (lf 129757137707204) (lf 747672307484540936) (lf 129757137707204) (lf 129757137707204)) (node (lf 8121032761) (lf 90162772344858) (lf 8121032761) (lf 8121032761)) (lf 105565330604086))) (node (node (node (lf 83417800140907063963435012) (lf 8264916047727113371672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 7527172407557188288576) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832738461) (lf 720658405899026444) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 11006459940) (lf 3260709) (lf 3260709))) (node (node (lf 15944730714125) (lf 7896026204447548293148) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 9150539935839179931724) (lf 12819325111) (lf 12819325111)) (node (lf 9076843046387410583718) (lf 936857579513495564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359063) (lf 11811766320) (lf 3359063) (lf 3359063))) (node (node (lf 15503646887) (lf 9150485875051465343020) (lf 15503646887) (lf 15503646887)) (node (lf 15436792007) (lf 1103509463195516966) (lf 15436792007) (lf 15436792007)) (node (lf 15906709681) (lf 720658405899059222) (lf 15906709681) (lf 15906709681)) (lf 125354526933016)) (node (node (lf 35737416605713) (lf 9150422830154240180278) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432137) (lf 7305649318299359805448) (lf 14027432137) (lf 14027432137)) (node (lf 16510730462) (lf 855785088431357978) (lf 16510730462) (lf 16510730462)) (lf 123157785346106))))) (node (node (node (node (node (lf 286725) (lf 109964048269376) (lf 286725) (lf 286725)) (node (lf 1450157) (lf 8043645207327418089526) (lf 1450157) (lf 1450157)) (node (lf 5839167571) (lf 6494001586253917896712) (lf 5839167571) (lf 5839167571)) (node (lf 991297) (lf 12348489754) (lf 991297) (lf 991297))) (node (node (lf 117110136348821) (lf 8264952076524132401176) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023605) (lf 8633977051981774651456) (lf 66524816023605) (lf 66524816023605)) (node (lf 12913148743045081579550) (lf 82468338319372) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 792724797103882278) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 9150422815860589019164) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 9150593979034708475980) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755017) (lf 15570108428) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 104465953177656) (lf 3440987) (lf 3440987))) (node (node (lf 15637733541) (lf 9150566939844758159404) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874311) (lf 134705744511018) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857723101360) (lf 6789122477532624715798) (lf 130857723101360) (lf 130857723101360)) (lf 98966515908636))) (node (node (node (lf 581639) (lf 126457259802696) (lf 581639) (lf 581639)) (node (lf 1387139475112869924) (lf 8633995060882726027318) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 186922681532436) (lf 7010555456314998652936) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260681) (lf 91270202834976) (lf 3260681) (lf 3260681))) (node (node (lf 117659959230615) (lf 7822284261949826400280) (lf 117659959230615) (lf 117659959230615)) (node (lf 106115288703129) (lf 8043744292016778559552) (lf 106115288703129) (lf 106115288703129)) (node (lf 1859683) (lf 87963749056524) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 891803990651093030) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 9150503880653881835548) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 9150593984532266614870) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712016101) (lf 891794094777647124) (lf 16712016101) (lf 16712016101)) (node (lf 3457383) (lf 127555697705016) (lf 3457383) (lf 3457383))) (node (node (lf 15637880969) (lf 8264979113515059462196) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035209) (lf 738665108095467528) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023603) (lf 1044917583901704214) (lf 2023603) (lf 2023603)) (lf 102266124582956))) (node (node (node (lf 9887797121271134814221) (lf 128657222615126) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 34638441930775) (lf 9150620988537844842550) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976533143) (lf 8560172030501967134728) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178773) (lf 1044923081460105248) (lf 3178773) (lf 3178773))) (node (node (lf 10330428900450345598984) (lf 9150539907251877609496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 104466222637234) (lf 9150611986836148224064) (lf 104466222637234) (lf 104466222637234)) (node (lf 1603336999258325028) (lf 882796790993436684) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162431) (lf 101160036270122) (lf 3162431) (lf 3162431))) (node (node (lf 123708011454621) (lf 7379508371979579588652) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 9150639028225121796196) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941739) (lf 738671705568083988) (lf 1941739) (lf 1941739)) (node (lf 3473779) (lf 1044942872669405252) (lf 3473779) (lf 3473779))) (node (node (lf 10994736881380318601250) (lf 8265042163909842763828) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 44535388872717) (lf 81372987424776) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040055) (lf 127553416003606) (lf 2040055) (lf 2040055)) (lf 112162266251316))) (node (node (node (lf 1812127763) (lf 6346382606463792283672) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 9150485882748046737466) (lf 105015642742935) (lf 105015642742935)) (node (lf 14765744338) (lf 747678904554258444) (lf 14765744338) (lf 14765744338)) (node (lf 3375389) (lf 792723699337134116) (lf 3375389) (lf 3375389))) (node (node (lf 32437539397651) (lf 7527082315773431414812) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244535) (lf 8486484168583169130568) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273252903) (lf 891813885987192844) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 127550328750122) (lf 3342667) (lf 3342667))) (node (node (lf 12148121765) (lf 8265006130714777223212) (lf 12148121765) (lf 12148121765)) (node (lf 47834057990211) (lf 1103509461987557396) (lf 47834057990211) (lf 47834057990211)) (node (lf 16040943847) (lf 101165002326036) (lf 16040943847) (lf 16040943847)) (node (lf 85772107743256) (lf 1071984262045827146) (lf 85772107743256) (lf 85772107743256))) (node (node (lf 1062952877965025444) (lf 9150566944242804670516) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302214727) (lf 891787497707880456) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521933496) (lf 855775192826560538) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 123157516910646)))) (node (node (node (node (lf 9518817198302440767492) (lf 119859653066816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3691421747) (lf 8633941017687197483062) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 747672309900558344) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 12751192090) (lf 3195139) (lf 3195139))) (node (node (lf 116560313417877) (lf 9150395792063801491480) (lf 116560313417877) (lf 116560313417877)) (node (lf 11511308769138242404376) (lf 8043699256020504772672) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14967070935) (lf 90162369609740) (lf 14967070935) (lf 14967070935)) (node (lf 3244331) (lf 91264431505446) (lf 3244331) (lf 3244331))) (node (node (lf 103364831715476) (lf 8043645193033766928412) (lf 103364831715476) (lf 103364831715476)) (node (lf 4362543153) (lf 9150639015030982262860) (lf 4362543153) (lf 4362543153)) (node (lf 15638257893) (lf 6789077440436839301140) (lf 15638257893) (lf 15638257893)) (node (lf 3162463) (lf 7674728341350577111096) (lf 3162463) (lf 3162463))) (node (node (lf 12416508041) (lf 6863008549512073887796) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 1103509464403476536) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 738672805079711766) (lf 974931) (lf 974931)) (lf 109961632350236))) (node (node (node (lf 9740205138888510980100) (lf 119860458373196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716973740181) (lf 9150539923744552026166) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 7231952413996934955016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 96767761055776) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768341) (lf 8412580072309605793816) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711688377) (lf 8634040102376557953088) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 891800691847462924) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 1071947978161864742) (lf 3408183) (lf 3408183))) (node (node (lf 35736342749213) (lf 8634031075386093895708) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194036617376) (lf 9150621006130030886998) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1908937) (lf 6051252713483388846100) (lf 1908937) (lf 1908937)) (node (lf 3441003) (lf 891817184790626366) (lf 3441003) (lf 3441003))) (node (node (lf 1044936279761125512) (lf 7822284277342989189172) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044949476249747592) (lf 828737101985054728) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1108019663920054450) (lf 101165136543766) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 116559775957036))) (node (node (node (lf 9961593105864873607174) (lf 126458467762266) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 93694038668630720082395158) (lf 7896071256936496496698) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108003719927611542) (lf 8560181037701221892104) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211543) (lf 747687700915863588) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462613) (lf 9150593950447406153752) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559227) (lf 7896125307828606435400) (lf 12953559227) (lf 12953559227)) (node (lf 9003074085041039229124) (lf 104457765732364) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309887) (lf 104458571202602) (lf 3309887) (lf 3309887))) (node (node (lf 123158188531868) (lf 7379517379178834346028) (lf 123158188531868) (lf 123158188531868)) (node (lf 125907840344261) (lf 16442785800) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941733) (lf 91269397528596) (lf 1941733) (lf 1941733)) (node (lf 3375481) (lf 130855037943876) (lf 3375481) (lf 3375481))) (node (node (lf 24741897609229) (lf 8043699249423435006004) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 6789077433839769534472) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023655) (lf 828750296124751898) (lf 2023655) (lf 2023655)) (lf 123157382692916))) (node (node (node (lf 29139004465171) (lf 8412417942723020161048) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 9150548933142830039098) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 882786895388639244) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 7305739405685070168100) (lf 3522845) (lf 3522845))) (node (node (lf 50031738707987) (lf 8633886960198017777692) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148511) (lf 8486511190180933402696) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563297027211302) (lf 1044936275599491084) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178833) (lf 8560118009296671146032) (lf 3178833) (lf 3178833))) (node (node (lf 125356406571173) (lf 9150449846254446313516) (lf 125356406571173) (lf 125356406571173)) (node (lf 98531217785703672605851654) (lf 16442982432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960233) (lf 7674728321559367811092) (lf 16040960233) (lf 16040960233)) (lf 102264782405656)) (node (node (lf 7449485359) (lf 9150611980239078457396) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 6789122469836043321352) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 101158828195866) (lf 2007229) (lf 2007229)) (lf 136351656640566)))) (node (node (node (node (lf 1409392645) (lf 128655746220096) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 7896107283534492270646) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 855758700152176648) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 13288128538) (lf 3318163) (lf 3318163))) (node (node (lf 47830433718291) (lf 7822239225953552613400) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107974297) (lf 9150503900445091135552) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025212113) (lf 101158828064780) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 101166210285606) (lf 3457325) (lf 3457325))) (node (node (lf 120958896808084) (lf 8633941003393546321948) (lf 120958896808084) (lf 120958896808084)) (node (lf 106115691421873) (lf 9150593983432754987092) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257865) (lf 8559964871516177481748) (lf 15638257865) (lf 15638257865)) (node (lf 3375461) (lf 8560181064089500958776) (lf 3375461) (lf 3375461))) (node (node (lf 11879620745) (lf 7822239241346715402292) (lf 11879620745) (lf 11879620745)) (node (lf 12101532526851584983048) (lf 2007114) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 679987) (lf 90170020102166) (lf 679987) (lf 679987)) (lf 119857237147676))) (node (node (node (lf 13423018121) (lf 136353133035596) (lf 13423018121) (lf 13423018121)) (node (lf 101716973625493) (lf 9150548930943806783542) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 101164197019656) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 8560118000500578123808) (lf 3162383) (lf 3162383))) (node (node (lf 31338296188951) (lf 8043681219631762702360) (lf 31338296188951) (lf 31338296188951)) (node (lf 1531963) (lf 8486484164185122619456) (lf 1531963) (lf 1531963)) (node (lf 15772475619) (lf 90162772344844) (lf 15772475619) (lf 15772475619)) (node (lf 3277113) (lf 882802288551657514) (lf 3277113) (lf 3277113))) (node (node (lf 53330676293661) (lf 9150566931048665137180) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644342851) (lf 9150593986731289870426) (lf 6644342851) (lf 6644342851)) (node (lf 58830516477995) (lf 6789122476433113088020) (lf 58830516477995) (lf 58830516477995)) (node (lf 3244399) (lf 1071961172301398078) (lf 3244399) (lf 3244399))) (node (node (lf 58827026571307) (lf 8412580087702768582708) (lf 58827026571307) (lf 58827026571307)) (node (lf 50032947060803) (lf 9126903816) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007221) (lf 104463671476246) (lf 2007221) (lf 2007221)) (lf 125355869110316))) (node (node (node (lf 5435957261) (lf 126458870415456) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 9150449853951027707962) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909840411) (lf 1044909887320571912) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 828752495148089380) (lf 3326231) (lf 3326231))) (node (node (lf 101715631349909) (lf 6641602571436743295004) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559221) (lf 8265096218100487585864) (lf 12953559221) (lf 12953559221)) (node (lf 9003074085041038983332) (lf 344076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 936856480001851434) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 7084387488397454164012) (lf 2885984291) (lf 2885984291)) (node (lf 116561924391109) (lf 134701985955852) (lf 116561924391109) (lf 116561924391109)) (node (lf 15906676909) (lf 81368826855444) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 1071965570347909190) (lf 3506553) (lf 3506553))) (node (node (lf 1351104630041640972) (lf 8265096207105371308084) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120960239378628) (lf 82472499068936) (lf 120960239378628) (lf 120960239378628)) (node (lf 16577781943) (lf 87965896540186) (lf 16577781943) (lf 16577781943)) (lf 136351522422836))) (node (node (node (lf 29139004465157) (lf 6641602569237720039448) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 9150611983537613340730) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 9932275724) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 104464611000356) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 7379517370382741323804) (lf 1286173) (lf 1286173)) (node (lf 106115691405495) (lf 8634112164368642523208) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870068535266394310) (lf 936856480001851404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473749) (lf 7674728336952530599984) (lf 3473749) (lf 3473749))) (node (node (lf 10847144907794593103878) (lf 8265042159511796252716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15436677319) (lf 16443015204) (lf 15436677319) (lf 15436677319)) (node (lf 16040927409) (lf 9932718100) (lf 16040927409) (lf 16040927409)) (lf 116558433779736)) (node (node (lf 7449468967) (lf 7527109351664846848054) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 6125057697579801018376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 134156258083004) (lf 344090) (lf 134156258083004) (lf 134156258083004)) (lf 116560715481146)))) (node (node (node (node (lf 4630814725) (lf 117661166649416) (lf 4630814725) (lf 4630814725)) (node (lf 12550856883) (lf 8633977046484216512566) (lf 12550856883) (lf 12550856883)) (node (lf 186922681647172) (lf 999873890375516168) (lf 186922681647172) (lf 186922681647172)) (node (lf 3383707) (lf 15972810778) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 8264979098121896673304) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639129) (lf 8412670166292385923136) (lf 12416639129) (lf 12416639129)) (node (lf 123709958095056) (lf 4966268940) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309873) (lf 855775193632063526) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 8265042150715703230492) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 8265123247394833252438) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638257865) (lf 81366679240724) (lf 15638257865) (lf 15638257865)) (node (lf 3506533) (lf 999900278654844984) (lf 3506533) (lf 3506533))) (node (node (lf 15637717129) (lf 8486322028001467220020) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035271) (lf 16443621486) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007251) (lf 792716001010860054) (lf 2007251) (lf 2007251)) (lf 128653330300956))) (node (node (node (lf 42334217805837) (lf 128657088397396) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 8486511180285328752694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 855758700957646856) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 891800692116209696) (lf 3293455) (lf 3293455))) (node (node (lf 31337759285257) (lf 8265096191712208519192) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414164371814629418) (lf 8486511185782886891584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731139018789) (lf 11006148620) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 1044931877552914474) (lf 3440955) (lf 3440955))) (node (node (lf 87046200935750735069642768) (lf 9150611967044938924060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530236715075) (lf 8634112177562782056544) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630361895557480490) (lf 720657309206052884) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 108864805060676) (lf 3482023) (lf 3482023))) (node (node (lf 58827831894059) (lf 7527172400960118521908) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 6124985639985762959368) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 107762206408726) (lf 8121147447) (lf 8121147447)) (lf 100067638165556))) (node (node (node (lf 5436088337) (lf 136354743648356) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 8265042167208377647162) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 127552476479496) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 11006197796) (lf 3195163) (lf 3195163))) (node (node (lf 828746454143238280) (lf 8264916049926136627228) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 8265105225299742343240) (lf 12685058205) (lf 12685058205)) (node (lf 65428391796839) (lf 11811553292) (lf 65428391796839) (lf 65428391796839)) (node (lf 3293511) (lf 108856617779242) (lf 3293511) (lf 3293511))) (node (node (lf 55528894341157) (lf 7527136367765052981292) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 134705744510988) (lf 1630279) (lf 1630279)) (node (lf 61030076833839) (lf 7010591491709087449108) (lf 61030076833839) (lf 61030076833839)) (node (lf 3416479) (lf 8781695123058330501190) (lf 3416479) (lf 3416479))) (node (node (lf 1062952877965025444) (lf 9150539922645040398388) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815684) (lf 74769609474056) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1693419988264484920) (lf 792723697592205338) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 109963377180726))) (node (node (node (lf 83418980732527781374738436) (lf 9150359763266782461976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 7822320312737077985344) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 738672804676943884) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 1044925280483360804) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 8264961085922410414108) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935583414) (lf 9150548943038434689100) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076870068535266164902) (lf 114354578604044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 114361021104176) (lf 3408215) (lf 3408215))) (node (node (lf 15436529831) (lf 9150503889449974857772) (lf 15436529831) (lf 15436529831)) (node (lf 1646665) (lf 134701985955882) (lf 1646665) (lf 1646665)) (node (lf 15906513073) (lf 738672804676976662) (lf 15906513073) (lf 15906513073)) (lf 126454038577176)) (node (node (lf 11215908654132681342992) (lf 7379562420672666271798) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206733) (lf 738665110645800968) (lf 15101206733) (lf 15101206733)) (node (lf 16510730430) (lf 882806686598234138) (lf 16510730430) (lf 16510730430)) (lf 125356808634426))))) (node (node (node (node (node (lf 548869) (lf 112163071557696) (lf 548869) (lf 548869)) (node (lf 12953460909) (lf 8265006136212335362102) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 6789149491433807593480) (lf 6107603027) (lf 6107603027)) (node (lf 794689) (lf 1044936275599491098) (lf 794689) (lf 794689))) (node (node (lf 98966516727957) (lf 8412526029114077249560) (lf 98966516727957) (lf 98966516727957)) (node (lf 66524279119897) (lf 9150485886046581620800) (lf 66524279119897) (lf 66524279119897)) (node (lf 123710025195735) (lf 10066509836) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326247) (lf 828753594659717158) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305586188) (lf 7379562406379015110684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362592305) (lf 9150611993433217990732) (lf 4362592305) (lf 4362592305)) (node (lf 66527500738633) (lf 675621309711040532) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 8560145035292481929272) (lf 3473755) (lf 3473755))) (node (node (lf 12416589991) (lf 9150593961442522431532) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 16443113520) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857454665904) (lf 720658408717680662) (lf 130857454665904) (lf 130857454665904)) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 128656283091016) (lf 1122313) (lf 1122313)) (node (lf 1387139475112869908) (lf 9150503894947532996662) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330671253) (lf 7305703361494888349704) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 792721498568998944) (lf 3293449) (lf 3293449))) (node (node (lf 117659959230615) (lf 7896071238244798824472) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416622745) (lf 8265105220901695832128) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 828750296124751884) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 108862791794726) (lf 3506485) (lf 3506485))) (node (node (lf 6375596055) (lf 8265096193911231774748) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305118384) (lf 8486529212276024311894) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241481) (lf 81368826724372) (lf 15638241481) (lf 15638241481)) (node (lf 3342697) (lf 130854232637496) (lf 3342697) (lf 3342697))) (node (node (lf 828759099600830600) (lf 9150422829054728552500) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1044949476249747652) (lf 747672307484426248) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1859795) (lf 96767089967126) (lf 1859795) (lf 1859795)) (lf 105564659515436))) (node (node (node (lf 253969) (lf 136353804124246) (lf 253969) (lf 253969)) (node (lf 31339772698647) (lf 9150639002936354357302) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 891787497976676360) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195157) (lf 8560226086891635212320) (lf 3195157) (lf 3195157))) (node (node (lf 10330428900450345582600) (lf 9150548914451132366872) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12752224443) (lf 8634112159970596012096) (lf 12752224443) (lf 12752224443)) (node (lf 1603338648727093284) (lf 91264431472652) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211583) (lf 12348489770) (lf 3211583) (lf 3211583))) (node (node (lf 123708011454617) (lf 7822230229749414133804) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042086981) (lf 9150639029324633423974) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726117) (lf 6789140490831622602772) (lf 15906726117) (lf 15906726117)) (node (lf 3506547) (lf 114362363281476) (lf 3506547) (lf 3506547))) (node (node (lf 1417261) (lf 8412616116499787612212) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104516) (lf 8559955857719852957704) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130791) (lf 738678302235164698) (lf 16712130791) (lf 16712130791)) (lf 116560312827956))) (node (node (node (lf 82814444134824463330082835) (lf 6715317487938654404632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505322647) (lf 9150503897146556252218) (lf 135802505322647) (lf 135802505322647)) (node (lf 14899962066) (lf 81366679191564) (lf 14899962066) (lf 14899962066)) (node (lf 3391773) (lf 96768029491236) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 8264952078723155656732) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 8634058121173113978952) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808136231) (lf 101160036270092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 15570108458) (lf 3375437) (lf 3375437))) (node (node (lf 15369347237) (lf 8412580083304722071596) (lf 15369347237) (lf 15369347237)) (node (lf 56630151012419) (lf 16442900502) (lf 56630151012419) (lf 56630151012419)) (node (lf 1958123) (lf 8560117993903508357140) (lf 1958123) (lf 1958123)) (node (lf 94568200896536) (lf 127557308317776) (lf 94568200896536) (lf 94568200896536))) (node (node (lf 3288719403) (lf 8412724202890844700724) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 74771756957704) (lf 6375989323) (lf 6375989323)) (node (lf 136905574121656) (lf 91264431472666) (lf 136905574121656) (lf 136905574121656)) (lf 125356540198966)))) (node (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 3959857203) (lf 9150449851752004452406) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 91268592222216) (lf 6107586627) (lf 6107586627)) (node (lf 3227907) (lf 107757106135066) (lf 3227907) (lf 3227907))) (node (node (lf 954862087519273109) (lf 7084369463003828371480) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11511308769138242387992) (lf 8265060184905422045248) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 123160269373654) (lf 91262015455244) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260715) (lf 7010591501604692099110) (lf 3260715) (lf 3260715))) (node (node (lf 120957017759892) (lf 8265006121918684200988) (lf 120957017759892) (lf 120957017759892)) (node (lf 4362477601) (lf 9150548947436481200212) (lf 4362477601) (lf 4362477601)) (node (lf 128108608659657) (lf 7010438369321756573716) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 891813886255743032) (lf 3318163) (lf 3318163))) (node (node (lf 15637880999) (lf 7084369478396991160372) (lf 15637880999) (lf 15637880999)) (node (lf 57729259970569) (lf 16443277380) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 6493992586751244533782) (lf 974899) (lf 974899)) (lf 112160655638556))) (node (node (node (lf 9740205143286557491204) (lf 123158993305676) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517816152213) (lf 8043744286519220420662) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 7305739390291907379208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7010591498306157215776) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 8486367048604578218008) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184537) (lf 9150548936441364922432) (lf 136902151184537) (lf 136902151184537)) (node (lf 6913024067) (lf 87965896540172) (lf 6913024067) (lf 6913024067)) (node (lf 3424567) (lf 127554489745446) (lf 3424567) (lf 3424567))) (node (node (lf 35736342732825) (lf 9150539909450900865052) (lf 35736342732825) (lf 35736342732825)) (node (lf 869298094524989600) (lf 9150639020528540401750) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16712016073) (lf 6125039689778361270292) (lf 16712016073) (lf 16712016073)) (node (lf 3457387) (lf 936853181467017278) (lf 3457387) (lf 3457387))) (node (node (lf 1044936280432230536) (lf 7896071253637961613364) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1044949476249731208) (lf 855758700151930888) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2040053) (lf 8560117995003019984918) (lf 2040053) (lf 2040053)) (lf 117659287601196))) (node (node (node (lf 1140957193) (lf 128657491050586) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 8043645209526441345082) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 936823494653067272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227927) (lf 6789149506826970382372) (lf 3227927) (lf 3227927))) (node (node (lf 88520954929289) (lf 9150611964845915668504) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685107381) (lf 8265060189303468556360) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229092) (lf 107756703268876) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 12751192106) (lf 3350935) (lf 3350935))) (node (node (lf 123158188531864) (lf 7527091331768779194412) (lf 123158188531864) (lf 123158188531864)) (node (lf 125908377215173) (lf 1103509461182251016) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941709) (lf 792714901499232276) (lf 1941709) (lf 1941709)) (node (lf 3408249) (lf 8560289157077627813956) (lf 3408249) (lf 3408249))) (node (node (lf 26941055082509) (lf 8265060178308352278580) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 7010438362724686807048) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023639) (lf 855771894291628058) (lf 2023639) (lf 2023639)) (lf 125356405981236))) (node (node (node (lf 29139004497941) (lf 8486204919017992585240) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 8265123232001670463546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 891794094777597964) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 828752496356163620) (lf 3178785) (lf 3178785))) (node (node (lf 10404224882845128286226) (lf 9150395794262824747036) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 96111964126363120197550110) (lf 8634085142770878251080) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777095) (lf 104458571202572) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375445) (lf 104465416306736) (lf 3375445) (lf 3375445))) (node (node (lf 1368103) (lf 7527172396562072010796) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 134701180600356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960209) (lf 107762072190996) (lf 16040960209) (lf 16040960209)) (lf 105563317338136)) (node (node (lf 3154468903) (lf 9150620987438333214772) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 720650712136286216) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941725) (lf 104457765732378) (lf 1941725) (lf 1941725)) (lf 105565599039546)))) (node (node (node (node (lf 2483134469) (lf 136352327729216) (lf 2483134469) (lf 2483134469)) (node (lf 3959840787) (lf 8043681236124437119030) (lf 3959840787) (lf 3959840787)) (node (lf 14698602707) (lf 891787497708011528) (lf 14698602707) (lf 14698602707)) (node (lf 3326211) (lf 606234) (lf 3326211) (lf 3326211))) (node (node (lf 47832447000599) (lf 8264961083723387158552) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526455) (lf 7896161332227578953792) (lf 12953526455) (lf 12953526455)) (node (lf 123710025212065) (lf 104457765601292) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522861) (lf 8560118003799113007142) (lf 3522861) (lf 3522861))) (node (node (lf 990895282853224596) (lf 9150449837458353291292) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 106115691421857) (lf 9150611997831264501844) (lf 106115691421857) (lf 106115691421857)) (node (lf 1908967) (lf 720657306387431444) (lf 1908967) (lf 1908967)) (node (lf 3391845) (lf 8781541992974418231352) (lf 3391845) (lf 3391845))) (node (node (lf 15637815461) (lf 7896026217641687826484) (lf 15637815461) (lf 15637815461)) (node (lf 114912455614661) (lf 134705744511050) (lf 114912455614661) (lf 114912455614661)) (node (lf 1666396739890462770) (lf 7010510428015306260502) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 119860995244116) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424759972) (lf 8265123229802647207990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 8560117987306438590472) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 7305766425083811184672) (lf 3211535) (lf 3211535))) (node (node (lf 31337759301641) (lf 8633977029991542095896) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638576115739) (lf 8634058116775067467840) (lf 34638576115739) (lf 34638576115739)) (node (lf 128658297356515) (lf 855774093314916364) (lf 128658297356515) (lf 128658297356515)) (node (lf 3309881) (lf 891809487940616234) (lf 3309881) (lf 3309881))) (node (node (lf 35736342700049) (lf 8486511165991677591580) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033746499) (lf 9150612001129799385178) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 7010483405318030360596) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3285391) (lf 127556100358206) (lf 3285391) (lf 3285391))) (node (node (lf 32438613270563) (lf 8486367063997741006900) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979623499) (lf 1071931485486940168) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023543) (lf 8560145016600784257046) (lf 2023543) (lf 2023543)) (lf 126455380754476))) (node (node (node (lf 2214731785) (lf 128657893703776) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 7822320309438543102010) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 1071931485487448072) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 855774093314965540) (lf 3490073) (lf 3490073))) (node (node (lf 101715094446217) (lf 7084324429206577840156) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 8634031099575349706824) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 127550328487948) (lf 1892455) (lf 1892455)) (node (lf 3457347) (lf 13153894442) (lf 3457347) (lf 3457347))) (node (node (lf 2886000675) (lf 8264979109117012951084) (lf 2886000675) (lf 2886000675)) (node (lf 125358017413317) (lf 134703328296972) (lf 125358017413317) (lf 125358017413317)) (node (lf 15906480301) (lf 9932455956) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 114362497499206) (lf 3539321) (lf 3539321))) (node (node (lf 1351106279510409228) (lf 8412670159695316156468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129756332400836) (lf 8559964864919107715080) (lf 129756332400836) (lf 129756332400836)) (node (lf 16577650871) (lf 10737680410) (lf 16577650871) (lf 16577650871)) (lf 102266795671606))) (node (node (node (lf 46731190509573) (lf 7084324427007554584600) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558581) (lf 9150620990736868098106) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804045) (lf 1071938082556772364) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 7674728330355460833316) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236565) (lf 7527091322972686172188) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 9150620998433449492552) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394278) (lf 13153894412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 107763951239216) (lf 3490133) (lf 3490133))) (node (node (lf 10847144912193109417990) (lf 8486403088396713525292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200129735) (lf 1103509463061299236) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040730801) (lf 1044916484390338580) (lf 16040730801) (lf 16040730801)) (lf 119856968712216)) (node (node (lf 7449600047) (lf 7822257256844736544822) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 738665108498317320) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577847519) (lf 127550328487962) (lf 16577847519) (lf 16577847519)) (lf 117660227125306)))) (node (node (node (node (lf 73735) (lf 119860189937736) (lf 73735) (lf 73735)) (node (lf 102266796671155) (lf 9150485880549023481910) (lf 102266796671155) (lf 102266796671155)) (node (lf 186922681647124) (lf 1044909887320309768) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 738678302637850656) (lf 3178761) (lf 3178761))) (node (node (lf 118209782161559) (lf 9150422813661565763608) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 8486457142587358347328) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095008) (lf 213004) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375413) (lf 104464745218086) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 8412616103305648078876) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 8486484176279750525014) (lf 106115557171377) (lf 106115557171377)) (node (lf 16712016101) (lf 792714901499101204) (lf 16712016101) (lf 16712016101)) (node (lf 3539301) (lf 1044936275599638584) (lf 3539301) (lf 3539301))) (node (node (lf 12416589961) (lf 9150404814656219037748) (lf 12416589961) (lf 12416589961)) (node (lf 114912455614601) (lf 666607512983797768) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007219) (lf 855766396733571094) (lf 2007219) (lf 2007219)) (lf 136349911810076))) (node (node (node (lf 9887652997286160605188) (lf 136353669906516) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9002857885867424645268) (lf 8634085132875273601078) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248573974) (lf 7305793433487435923464) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326223) (lf 108862389141536) (lf 3326223) (lf 3326223))) (node (node (lf 31338296188937) (lf 8412670144302153367576) (lf 31338296188937) (lf 31338296188937)) (node (lf 1414164371814629402) (lf 8634085138372831739968) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727339076) (lf 1044925280483049484) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473723) (lf 1071953475719790634) (lf 3473723) (lf 3473723))) (node (node (lf 87046201075363972919820312) (lf 9150620974244193681436) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 46734412128323) (lf 9150621011627589025888) (lf 46734412128323) (lf 46734412128323)) (node (lf 15973843179) (lf 87970862596116) (lf 15973843179) (lf 15973843179)) (node (lf 3359091) (lf 8560181070686570725444) (lf 3359091) (lf 3359091))) (node (node (lf 58827831861283) (lf 7822320306140008218676) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 6789068426640514777096) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 936831191234461718) (lf 7986798679) (lf 7986798679)) (lf 102266661453876))) (node (node (node (lf 5436219409) (lf 128658296356966) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 8412616119798322495546) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060556427474) (lf 675621309442588684) (lf 122060556427474) (lf 122060556427474)) (node (lf 3244315) (lf 1044925280483098660) (lf 3244315) (lf 3244315))) (node (node (lf 828750302635278472) (lf 9150359765465805717532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12684992669) (lf 8634040106774604464200) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616135) (lf 1044931877552914444) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408201) (lf 13288128554) (lf 3408201) (lf 3408201))) (node (node (lf 55528894275589) (lf 7822284272944942678060) (lf 55528894275589) (lf 55528894275589)) (node (lf 43435608825923) (lf 134700106858516) (lf 43435608825923) (lf 43435608825923)) (node (lf 1648378493627318318) (lf 7305739396888977145876) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3383707) (lf 13959299146) (lf 3383707) (lf 3383707))) (node (node (lf 129754184655012) (lf 8486466143189543338036) (lf 129754184655012) (lf 129754184655012)) (node (lf 5436465223) (lf 792708304429334536) (lf 5436465223) (lf 5436465223)) (node (lf 136905708437736) (lf 828752495148040218) (lf 136905708437736) (lf 136905708437736)) (lf 112162400469046))) (node (node (node (lf 99516339658901) (lf 6715425574329711493144) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524816023607) (lf 7896107289032050409536) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332690034775) (lf 82466190835724) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 1071946878650236964) (lf 3211559) (lf 3211559))) (node (node (lf 10477894764999764770828) (lf 9150404801462079504412) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 9150566957436944203852) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 606220) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 127555160834096) (lf 3424599) (lf 3424599))) (node (node (lf 11879637157) (lf 9150539918246993887276) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 134702925594666) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638077617) (lf 82466190868502) (lf 15638077617) (lf 15638077617)) (lf 128653061865496)) (node (node (lf 1369121227842879504) (lf 7527136373262611120182) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206729) (lf 90169080578056) (lf 15101206729) (lf 15101206729)) (node (lf 16510599358) (lf 891813885987192858) (lf 16510599358) (lf 16510599358)) (lf 126456320278586))))) (node (node (node (node (node (lf 286739) (lf 116561118134336) (lf 286739) (lf 286739)) (node (lf 1581233) (lf 8412580088802280210486) (lf 1581233) (lf 1581233)) (node (lf 5704933443) (lf 7010510420318724866056) (lf 5704933443) (lf 5704933443)) (node (lf 3162371) (lf 891817184522125338) (lf 3162371) (lf 3162371))) (node (node (lf 116558702772373) (lf 8486313005409049673752) (lf 116558702772373) (lf 116558702772373)) (node (lf 66524816023577) (lf 7822338327135587500096) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101321435) (lf 1044917583901540364) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 855775192826593318) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638229) (lf 7822284264148849655836) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362592289) (lf 8634112166567665778764) (lf 4362592289) (lf 4362592289)) (node (lf 1621361843598311496) (lf 5903633724897170210836) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3490139) (lf 7305793459875714990136) (lf 3490139) (lf 3490139))) (node (node (lf 11879637129) (lf 9150611975841031946284) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 1103509463866605616) (lf 57729259986953) (lf 57729259986953)) (node (lf 129757943038128) (lf 87970996813846) (lf 129757943038128) (lf 129757943038128)) (lf 102265050841116))) (node (node (node (lf 9739988966106397196292) (lf 136352864600136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1387137825643986964) (lf 8265096208204882935862) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098999269653364932) (lf 96766150443016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326217) (lf 87965896622112) (lf 3326217) (lf 3326217))) (node (node (lf 14362787991) (lf 8043645190834743672856) (lf 14362787991) (lf 14362787991)) (node (lf 16711622837) (lf 8412679173491640680512) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 855771894291628044) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 11140677670) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 8412670146501176623132) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118368) (lf 9150611998930776129622) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712016073) (lf 9932324884) (lf 16712016073) (lf 16712016073)) (node (lf 3359083) (lf 8781695115361749106744) (lf 3359083) (lf 3359083))) (node (node (lf 1044936280432230564) (lf 7379562419573154644020) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8560226109437932765320) (lf 74769609359368) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1859763) (lf 7010591492808599076886) (lf 1859763) (lf 1859763)) (lf 109962706092076))) (node (node (node (lf 385041) (lf 123159932829786) (lf 385041) (lf 385041)) (node (lf 30239992635415) (lf 7379562422871689527354) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 7674737322161552801800) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293461) (lf 127554087092256) (lf 3293461) (lf 3293461))) (node (node (lf 88520954929301) (lf 8265123213309972791320) (lf 88520954929301) (lf 88520954929301)) (node (lf 12617998514) (lf 9150620994035402981440) (lf 12617998514) (lf 12617998514)) (node (lf 125909316706469) (lf 96760244813836) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 1044936275599491114) (lf 3244351) (lf 3244351))) (node (node (lf 105563922071704) (lf 9150395803058917769260) (lf 105563922071704) (lf 105563922071704)) (node (lf 46734412128261) (lf 134699301552136) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726093) (lf 738671707715567636) (lf 15906726093) (lf 15906726093)) (node (lf 3539315) (lf 8560226106682844512324) (lf 3539315) (lf 3539315))) (node (node (lf 26941055131685) (lf 8486403092794760036404) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104460) (lf 6124994647185017716744) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130775) (lf 87963749056538) (lf 16712130775) (lf 16712130775)) (lf 117659824472116))) (node (node (node (lf 1220629) (lf 7084252369413516525592) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8265096210403906191418) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 828743699054886924) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 8560081973902582349860) (lf 3440925) (lf 3440925))) (node (node (lf 32437673615379) (lf 8412526031313100505116) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738356244511) (lf 9150566955237920948296) (lf 35738356244511) (lf 35738356244511)) (node (lf 108203214782563847118798918) (lf 936849882931986444) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 7305739412282139934768) (lf 3457357) (lf 3457357))) (node (node (lf 15369412773) (lf 8486367059599694495788) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 2007066) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958119) (lf 855765298027413524) (lf 1958119) (lf 1958119)) (lf 98966247473176)) (node (node (lf 3288719399) (lf 8634085131775761973300) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 9127018504) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 11140382746) (lf 2007277) (lf 2007277)) (lf 126456051843126)))) (node (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (node (lf 3557187619) (lf 7527172402059630149686) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 792708304429465608) (lf 6107586579) (lf 6107586579)) (node (lf 3252619) (lf 1044942872669356058) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 7379517368183718068248) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 8412634137495366893632) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 2818785292) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7305739406784581795878) (lf 3309867) (lf 3309867))) (node (node (lf 990895282853224596) (lf 8412580074508629049372) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 11806208975238511067168) (lf 8265123246295321624660) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638257893) (lf 675621312932266004) (lf 15638257893) (lf 15638257893)) (node (lf 3342687) (lf 7674737348549831868472) (lf 3342687) (lf 3342687))) (node (node (lf 15637733513) (lf 7379517383576880857140) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874249) (lf 1103509465208782916) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 6789140491931134230550) (lf 811091) (lf 811091)) (lf 116558702215196))) (node (node (node (lf 9740205143287027277830) (lf 126457528238156) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103916265447589) (lf 8265105215404137693238) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653250196) (lf 828737103193374728) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260685) (lf 828750297332908064) (lf 3260685) (lf 3260685))) (node (node (lf 31337759301653) (lf 8633941001194523066392) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622809) (lf 8265123235300205346880) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 10737680396) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 828759092217905194) (lf 3522871) (lf 3522871))) (node (node (lf 53328528777241) (lf 9150548916650155622428) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 8412724223781565628506) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 720657307058569236) (lf 1925227) (lf 1925227)) (node (lf 3506539) (lf 12751290430) (lf 3506539) (lf 3506539))) (node (node (lf 1044936280432214152) (lf 8043645206227906461748) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 50033081294923) (lf 891787497707765768) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007269) (lf 7305766419586253045782) (lf 2007269) (lf 2007269)) (lf 119858310889516))) (node (node (node (lf 2214731789) (lf 136354072559706) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 8265006138411358617658) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 9127411720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 7010510435711887654948) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349911) (lf 9150620972045170425880) (lf 101715631349911) (lf 101715631349911)) (node (lf 12685107373) (lf 9150503904843137646664) (lf 12685107373) (lf 12685107373)) (node (lf 9003056068993060733092) (lf 108856349114380) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 1044939574134423594) (lf 3375425) (lf 3375425))) (node (node (lf 1008911880453062808) (lf 8264961094718503436332) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 125908377247941) (lf 134701180551180) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941677) (lf 828743699055067156) (lf 1941677) (lf 1941677)) (node (lf 3449251) (lf 936857579513528390) (lf 3449251) (lf 3449251))) (node (node (lf 1351106279510458404) (lf 8486421107193269551156) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323589) (lf 7305586267904576503816) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023607) (lf 882793492458504218) (lf 2023607) (lf 2023607)) (lf 126455917625396))) (node (node (node (lf 46731190542357) (lf 8633778871607937433624) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 9150566947541339553850) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 81368826675212) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 101166076067876) (lf 3211553) (lf 3211553))) (node (node (lf 10404368998033204142098) (lf 6863008536317934354460) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11732417495893667069982) (lf 9150593976835685220424) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407143526599) (lf 1044939574134423564) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 8560145030894435418160) (lf 3391829) (lf 3391829))) (node (node (lf 56628540137507) (lf 7896107278036934131756) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023060679) (lf 1103478676735262756) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960177) (lf 108861583835156) (lf 16040960177) (lf 16040960177)) (lf 109961363914776)) (node (node (lf 4228243499) (lf 9150639001836842729524) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 87970057289736) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941693) (lf 4966400026) (lf 1941693) (lf 1941693)) (lf 109963645616186)))) (node (node (node (node (lf 4630618117) (lf 112163608428616) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 8265042165009354391606) (lf 12282405043) (lf 12282405043)) (node (lf 119861130461395) (lf 74771757088776) (lf 119861130461395) (lf 119861130461395)) (node (lf 3514795) (lf 127550328750106) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 9150404799263056248856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719513) (lf 8043735284817523802176) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025113761) (lf 107756703137804) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 8781478932684030279718) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 7527172387765978988572) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 9150621005030519259220) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904835915977) (lf 738671705165348884) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424613) (lf 936849882932133944) (lf 3424613) (lf 3424613))) (node (node (lf 12416491657) (lf 8043600170231632674868) (lf 12416491657) (lf 12416491657)) (node (lf 128106595147973) (lf 16443375696) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023669) (lf 747680006481952790) (lf 2023669) (lf 2023669)) (lf 125354795368476))) (node (node (node (lf 42333143965709) (lf 123159530176596) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759956) (lf 8486484158687564480566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 8781478916191355863048) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 855771895097180192) (lf 3244303) (lf 3244303))) (node (node (lf 18143619751945) (lf 9150485864056349065240) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 9150566950839874437184) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 882795691481792524) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 96761989693482) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293657) (lf 8634085118581622439964) (lf 53330676293657) (lf 53330676293657)) (node (lf 97322144410151951708749891) (lf 9150639022727563657306) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1630363545429098538) (lf 7231844334202947633172) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3309935) (lf 891820483325509700) (lf 3309935) (lf 3309935))) (node (node (lf 58826892337187) (lf 8633941016587685855284) (lf 58826892337187) (lf 58826892337187)) (node (lf 58829979639883) (lf 666607513386516488) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147495) (lf 882787995303313430) (lf 8121147495) (lf 8121147495)) (lf 128654404042796))) (node (node (node (lf 3288473609) (lf 136354475212896) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 7896107285733515526202) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 114358336749576) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522841) (lf 891802890870800420) (lf 3522841) (lf 3522841))) (node (node (lf 101715631349897) (lf 7379472334386467536924) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559197) (lf 9150539933640156676168) (lf 12953559197) (lf 12953559197)) (node (lf 57731273482311) (lf 130849266024460) (lf 57731273482311) (lf 57731273482311)) (node (lf 3162439) (lf 999906875724562474) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 9150422824656682041388) (lf 1351717) (lf 1351717)) (node (lf 125358554284229) (lf 16442277900) (lf 125358554284229) (lf 125358554284229)) (node (lf 1957999) (lf 6789194534027151147028) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 8560226107782356140102) (lf 3187075) (lf 3187075))) (node (node (lf 103915728511141) (lf 8486457135990288580660) (lf 103915728511141) (lf 103915728511141)) (node (lf 129757137731789) (lf 720650709317664776) (lf 129757137731789) (lf 129757137731789)) (node (lf 2039929) (lf 1044923081459761178) (lf 2039929) (lf 2039929)) (lf 864791188308672519))) (node (node (node (lf 46732801187861) (lf 7822194189957278826520) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 9150639005135377612858) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 82465117093900) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 107763145932836) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 9150639012831959007304) (lf 12953575607) (lf 12953575607)) (node (lf 8781695141208057757862) (lf 108856617779212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539285) (lf 108863462883376) (lf 3539285) (lf 3539285))) (node (node (lf 88859811120685952352403462) (lf 8633977040986658373676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200129735) (lf 16443031590) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906709713) (lf 127553281785876) (lf 15906709713) (lf 15906709713)) (lf 123155503644696)) (node (node (lf 1450033) (lf 8264979114614571089974) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 6493992579054663139336) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040845503) (lf 828759092217905178) (lf 16040845503) (lf 16040845503)) (lf 119859250413626)))) (node (node (node (node (lf 188423) (lf 123158724870216) (lf 188423) (lf 188423)) (node (lf 1482805) (lf 8265060179407863906358) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 1071931485487185928) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 738678304785334304) (lf 3211529) (lf 3211529))) (node (node (lf 12215058583) (lf 7379562404179991855128) (lf 12215058583) (lf 12215058583)) (node (lf 136901614297241) (lf 8634031095177303195712) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709957996704) (lf 127550328356876) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391797) (lf 8560145025396877279270) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 8633977032190565351452) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 9150566962934502342742) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638241481) (lf 828743699054936084) (lf 15638241481) (lf 15638241481)) (node (lf 3408231) (lf 1071957873766514744) (lf 3408231) (lf 3408231))) (node (node (lf 15637881009) (lf 7084387492795500675124) (lf 15637881009) (lf 15637881009)) (node (lf 128107132035269) (lf 74768535617544) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023651) (lf 82468338483222) (lf 2023651) (lf 2023651)) (lf 98967589650476))) (node (node (node (lf 9887797112474236461060) (lf 123159664394326) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1499191) (lf 9150593966940080570422) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 7674728314962298044424) (lf 122609976631495) (lf 122609976631495)) (node (lf 3391763) (lf 936836688792600608) (lf 3391763) (lf 3391763))) (node (node (lf 10330428900450345598996) (lf 8486457120597125791768) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1414162721943142426) (lf 9150593972437638709312) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727339044) (lf 91262283989004) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506491) (lf 855785088431357994) (lf 3506491) (lf 3506491))) (node (node (lf 106113677893785) (lf 9150638988642703196188) (lf 106113677893785) (lf 106113677893785)) (node (lf 46734412161093) (lf 9150639026026098540640) (lf 46734412161093) (lf 46734412161093)) (node (lf 15839617250) (lf 8560009907512451268628) (lf 15839617250) (lf 15839617250)) (node (lf 3391859) (lf 936856480001900612) (lf 3391859) (lf 3391859))) (node (node (lf 10994520702001000833058) (lf 7896107282434980642868) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 44535388921869) (lf 7305577260705321746440) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 10066935830) (lf 7986798647) (lf 7986798647)) (lf 105565196386356))) (node (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 8486403096093294919738) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060556427474) (lf 81365605449740) (lf 122060556427474) (lf 122060556427474)) (node (lf 3277083) (lf 1071946878649974820) (lf 3277083) (lf 3277083))) (node (node (lf 828750302635262088) (lf 7084360458003596869660) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7084401006900703232156) (lf 9150548940839411433544) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029942616103) (lf 855785088431357964) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 1044943972181000234) (lf 3457353) (lf 3457353))) (node (node (lf 10773132750418740527108) (lf 7896071249239915102252) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630151028807) (lf 1103489670777962516) (lf 56630151028807) (lf 56630151028807)) (node (lf 1648378493627121710) (lf 828743700263141396) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 14630469639) (lf 15570108490) (lf 14630469639) (lf 14630469639))) (node (node (lf 129754989985965) (lf 9150548929844295155764) (lf 129754989985965) (lf 129754989985965)) (node (lf 6376005711) (lf 855758700152045576) (lf 6376005711) (lf 6376005711)) (node (lf 1121531563521933496) (lf 90164919828506) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 116560447045686))) (node (node (node (lf 117108525703317) (lf 7084360455804573614104) (lf 117108525703317) (lf 117108525703317)) (node (lf 66524279136281) (lf 8043681241621995257920) (lf 66524279136281) (lf 66524279136281)) (node (lf 12913153249393756454942) (lf 792716001010696204) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 127554355527716) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 7084387479601361141788) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356228145) (lf 8486511192379956658252) (lf 35738356228145) (lf 35738356228145)) (node (lf 66527500755045) (lf 127550328750092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490135) (lf 7305766438277950718008) (lf 3490135) (lf 3490135))) (node (node (lf 12416508069) (lf 8486466138791496826924) (lf 12416508069) (lf 12416508069)) (node (lf 57729259987013) (lf 134703328297002) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857723298000) (lf 828744798566563862) (lf 130857723298000) (lf 130857723298000)) (lf 136349643374616)) (node (node (lf 1369129474381430800) (lf 7822284278442500816950) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123159329734856) (lf 8781388844198808289288) (lf 123159329734856) (lf 123159329734856)) (node (lf 15973728446) (lf 101160036270106) (lf 15973728446) (lf 15973728446)) (lf 128655343566906))))))
set_option maxRecDepth 524288 in
private def p28113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e38887068dff1c4437f46f58e221bd2374c7110dd11b8638886e08cd31c4433443378e760cda396c73b0e591c8e39d87228dcf1cec37346df8e761b7a38cc73b0e3118fe3ae863e8e4f1d7439346cd8d9a1ce2392c6cd0e491c3e366870e8e1b1c3439b46b58e1a1ad2359c7350d6519ce39a86728c171d6430545958e8e165236ac7450b2919063a185948c7f1cf42ca43378daa0cda032c63f00c9185632080648017185400546118c22002a306c60d0015182e305800a8c0f181c0055049856e04840f782eca04f00848134ff380c6007c7f950478466034c04245178b8a145a2f0c5c70bc13f361668fcc9f1316b47c444cd8b5e133211cc5b3047108ee2d9823a8bbb16b42ee44298b6210a2265c5af0995134e2d784d2899f16bc26744d18b5e1342217c5b1085d10ae2d8842a884f16c4213442d8b6210b211bc5b3046d08f62d9823c846b16cc11a45e38b5a178a822c0cb20093eae2e28faa9f2716cc7c950438196027a820c0cf013d40fe5e080f9176140f6063809e8d271cec349465b8cb604e281dc4b10a7d40e62f98551054205aa81bc2d503b504362a885f2821704342f8810aa06b171c2ee503384823392818d03101ee03d46375031995a03e469d50239c5e03d46af469982420adc32fc65f01d9196e339866f0e6a1d64346865b20451a2634c8688a03f033404f43d18aaa0f4204bc1210042092404b4fe1892e1232475cfe10381197e0e188eb0cbd19fe0f88021024219fc80f502f8be20c92816c11f048a3faa748d0191b2e090c7485019849209046d446e38d9a1b8a7f2c3f907a119663ab86588c63079c0288fe5039218c2801c5150b0118e680181c282e700840b9404b8c72012a363c021203119fe33f86c6a0570ff4814c52b0b0d1b5e36b861c9f3700747cd502783da3f92812c2070b0d3fde0258ff70131408e0e1800701d9408600680408c1f015c1f1860e9f3707fc7cd8fe487e71bac1f9463d8c7a012a319c04b0c661d5c30e802a8c1f0e1c00e860e8ce302c4338473f8c66012a341c75b0e7e1652318c03d0c621a0a80ec01d2039407e15b82ec805f0074017501d801e009a80dc0b100aa079c7f54ff9860607fa7f5c01d1ff21c343418171000e000c7f54ff9803a18943288ff88d931cd4364501980c6047c15b824901da025c80bc64d0cb93fb6005804b1fda182a347c70d0d1d1b2e365870d0cc13f667ec90088c6b18d40254029803a013401e8029202b1884316409780c6025a4ecc2b7037d1ae63ad86b88ce3007402a81190272025c326867091d71cd434648c1838200f4444c68f0c631c34318486f90de22244ec806f11d521be437806d00e224aa437c8c100ee21ba30bc6170de9404e326868a8c7718ec02546ef8eb61bba808c20d0449403e10682bca01b0a54192467f8e9219fc7f2500b82fa09a2804c20d0445401e0728ffaa00b095c04f4ffb841a3fea801c04b1fda1a22343c7570d0d40063a4867e9fff19c4310c7490c413ff634b81fe9ff7088c7e782bc8d6f1d7435b4fe18d121a640fe462b8eb218aa7d8cfe103f91b662ca8fb10e2519ee01081551ff6070433e86138eb21a22304c0211ff5001633d86830c12184c30e86db000918de31b804a8c1f012c31986370c12183c30e86d9000b00140154ffb82aa05ca7fcc0270002025a34cc7590d3119363a4864c9fef19343a486368d37184c34d4005800a0daa324c7570c913fd639a865e9fd33fa433d4ff3823e025a7f8c7570cf53fbe3ac865a8daf1d5c36b4fed8eb218d2327c64f0e6a1a027f5c097004e19247f4c7570c3919163ac86449f631d7439e4f6d9eda3ec43954fe78c261a0a394c75b0e513f960aa81709fc707ec7f0c04b0d2e1d5c3194fdf8ace17ea357c5b1069211d421346198c321aba7e7cfcf0d6d17862d885e08a2f16b428b85dc8c2f185c3a94fdd813a09b27edc0e501fd3f663a6869f8eb61a7a7eac5b31fa93f5e2de8361086d3f5610b82369fa717242d682990bc11aa63ae86a89fa316c4208847700fe10a27e7c75d0d393f362d88219010208da7e5c40508393f2604a824e9f6f16b42e18fb68e831d042ca4fc7883a199e33386f18e9e1bc2380c7010eba198a2efc5ad0a52177a32ac6170ca93f16155844c8c37186c38084569f87116415e8fc18e0e1c4435f4fbf8836115c7dec6ed1f771d743804fab8b5a3eaa7dcc5ad1f6f14a42ee4fb581ca0afa293c5ad0a4e17727d9c5950e063ec63a787409f5f10dc7d6c6ed0df31d7437c4fab8a2217727d4c6670d431d3c3504fa78ad617ca7d2c5c1012a10e27d1c2d70be53e862d784cb0bda109a77ac403083533d667a81cd1de93e7e17a82c29f3b315c1c18c489f3719ec3ab86969f330b3c16346c38eae1b0a7cbc2d50be53e462468f9108953e5606880329f270b3410c82349f2317342464f8f8bba17142e383789f1b03340a34f8b8b3e16942244f898b8a178a7c3c0cd02911c2e3ab870a9f0b031c0434f8388e20f6a2f2c5ad0bc911362d685c30bc1111e22685a1088d3e0624c85f29eff124c2f94f7d8b66059c2694f7b872a0dca7bcc39d06e53dde1d080329eeb11e42f94539876a14e238ac75b0e293dce23885f29ee316a42d0829b02f209b27b7c3b508b53db625385949ed7084c17182ba9ed311f420484569ecf0fc41c8c3610721) (ReplayFast.packedGroup 6 0x3fc46ef9027048206446ff433d83da05547f88687204e0bac0e1431d863a17ca19bc5cd091217f2176c2330277032c042411785da3392073ccb90eae351a070cc830eae343a04cc323019e051a03dc15f1d4e07b40aa802111d6026409d8121022e33b400680270c3a187c7f886870c56191481386090386070411f85bf0572038407381cb207a00fc3038e711ace0eec256807b0832101c19e86411e520cdc1ac84e309923cc209dc8eb1d4e057c04c81ed02aa008401781c3056e0ae4676800d004e187430f86231fe21b4c31586450ce6409c304823f0b7e0d7c6b3903d1c6e03dc01f813b07de3cb42ba857d1e66137c798435f8cb20d92017c1ed00421a2c3098621200218d4013802f0c1200341bd835f09aa0dcc67b455d8a8e14fa1b2c06101f2181c077803f00f612b41b2840d067a41da1b1c1550cfe090411f8ce5207a0bb63ab8d5e813307b40aa80991b620adc0e1868b0c42009c0068c82813307b4816908d1fd60924780806301320644738409983da3fac12481550042003c80e861d0c923fc4369860701321824218836309aa0de4795415f9d4e23ac176855d17ca1d246c0819d1bfe07b40aa8ef920ca19d464d865b00f2072c00a88c11a4a057c07980c9043e021277cc19d1bfe07b40c982011bbe326c0e580790eca03246924c519bbe072c64d4749993606746ff82450e911a060ce8dfe8abb1a046274123824631440f685f718aa137c2ae8ef90c1140ce2a185f281a70c5c32680f301a640fa340c1ed19fa40cc83e9063033a07b40aa80f301ee40c471780c903261a040428e1f05fa087c00a81cb20ca19d40af507da06607b40ce907d1182064c849cd91209639b283ec0f7209d40ce0f6831b033a40cc7c680f320c723040c98e78a0670c6c0f68d851182193433b4d8581e603e40a380d11a1e412c6af475b862e095c17d46c78a8619e62b2853c8c6f07b40aa80210c6e18ec800868f20c5193618d81ed02aa047c031865f05660bec11f864e85db3a9c0f688eb05da38245f2864d1ba6326c3ad8d810d8e055407980fb1a4a03240ce8193010a37fc6ef821f0602090400a81cb02be0a2435986788eb7092464d87498cb607b40aa81cb0e9119360f6864d01e6326c363c8c10cb7064c6ef464d83da055464d865b1b023e340c983231bbe37fc0e5864c8cb707b40aa82490326409c6ef867d0396184c0e0464d838209043a342ed9d4e07b4475903305da19343638c3b17da0adc183865a8d8f07b4460909303da23040c9819d1c3e41f4736467783263642326c1ed02aa03cc07b903117da38dc15b81c30d16193433b80971b0a03240c980851c3e087c00a81cb02bd0bb60f68155018e0bb461d82b70eae1b1c0e18bc117a21a2c84a903c85db07b4460909303da055415b81c30d16400484b875b203d031e0f6815501e603e41768c3b207e0adc0e1868b0d1a1934364809721022f44063814685db0bb46b380d1033a3c048258db11f1a0bf434042ed83da055415b812103861a2c34690010d92425c7c682fd0646420417682411abd425e0ce908ea12b40043ad5093832639c2819c8eb1d4e2ec40f6815519da0adc0e1868b200206748199026a12305540f681c10d1640040ce81a1204e09047368f1d1e1212ec00d8160a11f3a44813508d8242047c6d841178242045c71b508b8af617ca844c04d210f003401350858af63e02841c4970295420617e8323209208fc81e8e90a0ff0adc09080eca0fb07bc15b83010cb541ee16e87598a9e07820b0c15303821d640b046af88221aba32dc1170cb501e60098078a0f315342f94ef98d9a1a12475c8eb1df11d6e11f902680f3072c3ad40198032088403c5077866e1902475c8eb1dc141d62a1853e91d73a9c0aa88eb19f93ffe7ff813a8d03027c042823f043e1a04813507381663c62460c1cb118141c610682baa0df02c46df506d89c619ea835c43501350fce36983f2a0d31b042ca50678a7e12c40b540d381a6051a832c1551fe21a1c831c171038608fc15982faa0c331bc05d8ce4a0bf11d42f9505d9fd2409a82dc63f0d3923ae0e4805111d5416678e84e31e19415e78c8d73015e36fa82ac55f18a936f678b904b1b79414e2e685f88d031a043598288a0a30ff42c341dd99ca412c64141d983ba17bc0ec504f9c5e412c6c2504d87f2161a825c2450c9f409c3278ff291d707944755035886e406e37f86d48c3318642ca4ff98a92077a460c01502a623027cdc6250d3607f27c7c5cd091217e23aec6a90d391d6e0a982210382057c3acc6770d151d5e07c87408e871d0c050474f880a0cfc20d474983821d1e3458745a002409a362c1c30c261b123a1c5d504d11d0603086988e7f07bc15b815504df070c345900102e1099e13385a304dd1cf60f38f9a800b008c002469983de1a6239dc1e91ff11ce62d68f8e8e6f046480d467b83da19ea015c01d0055009e00e8026805b00740164171804205c21b6c02306d90dae011836a86d3008c1b44177804205da0bac02102e9026e00f809a8133007c04c47358b5a40d2390c74f0e811c5e3a787208dfb1d3c37e46ad8e9e1ab2388c74f0e2d01963ad80648ccb1d6c332460d8e92183233bc7490ced1b4e3ab873e8c0f1d5c30346c18da61b02353c6d30d4d1a5636986948cd71b4c33546578da6195a30ac7110c29)) (q (ReplayFast.packedGroup 6 0x3d82017c0a90246039c054814701e63cbc0aa8021024200bc34c80630c423c5c1ee8da907be02842218f1a81cf07b40a380f301ce07b40aa82b70d32070c031868b200219640e0cc83118206446c8412383da055408bc3211e5d026605481c10132048c08b83638636051c0a68499092e044c16882fb012f15d404b41c183da02a404c81170636051c0a680f308e64184089800d11820b4417d823f20ca409c314861d0d0a00fc01586cd03820fb41c7855f06c602ec78f85731e390d8e6a381951ae907066b880bb1e2d048e0918da90176343a08bc09903da045c78080bb1acd048e05a80ad1abd02660f680a9064602640a3814d01e611cc08982d10eb6064467e8123074502660f681550132359c67680f901cf06440e040e18bde15fa04cc12301c20264079819101cd048e0568d72808b01140918c4e867b11dc2f941239d4e006447581231c2a02a40c981ed006606841ce82650c8603dc67e4265995a387c7218e3b039641b2091ce1511d600640548ea702460684019819d0326191419e8363013e028412f8265027a022423b84110222109c2f784068c87190c67e462183da055431043dd9e023c5c78683dd005d19160548123034200cc0ce8193067a0d8c0428087013e028410b8265082208d42f785f1084e101e1cc857f0bee11121b1c1ed1c820d8c8398c83074723046c843639c8241cc07b8c82867b0684019819d032607b40aa8407056e070c3459001204e08fc04f90188247048c6e98d2501721a02091c19303da067481881231182351c70f80b91cd9048e6378ce5017232b2022cea703da055400c80a911d6048c022816117ca2d2419e8147029a041c84241619d4e006405488eb03263e547bb83a302c2101c1b18c5121210586054831b07fa0532022cc4f1c2a02a40b080f3033a011418d814d0932125c08982d105f615d41f7c5cf0bf105860ce83ee824723ac75381ed02aa0064054826f02c22f945a48c4d067a051c0798109020e2ec44608bfb032219042f981950ade314c62a83e1024618da320c1ed0c810cf618d8c3b06430adc362908082c33a9c0f688eb03263e540d083211bbe385c64d80150396058433d84bb09c638341cc8e10864323ac0d08f9506f6006405481931d4e07b419080f30212041c1b1840706360534247833d0c87230473c463981420fd6244849a867b07b418d90650dd633ec5ab85f30ade0cf41fa436383da196a190c1a11f2a06740c983630642101a1b1c1ed02aa0adc1b181c305fa1a2c7c69001211d101e0f68ced1ce23cc400a81cb02c219ec25d84e31e520e64795436386c63a4433f426f989e385447580190152064c75381dd080e09bc18d814d08e6044c2f782d105f606842e7857f0bc61594409860310c101160f68155008a0184256c6991e5d101e05483ef832609bc190c31b028d09be0f6826e83bb067462741c199da230473840e78d32039c03088c118dd04f616d8234805f07bc15b8638805b0e1c271802d1fd205ca00ccee1005e0064069c04d19f9025e13285f880930c842f9404582aa359c3108d5e803338540178ea711d6025c00c80451762013c5f680d3185e014c626904b17a2012481e40d3a08a034c5e84045833a011402d81c1019215ec2ba853d0ef901e60448477022101160ce831b01a2064c0a3814d034203cc08481070c9a011480f80a104be122411a849b01123ddc023c411084d011602381dd212637040298015039636f40b08f77097636da00cc155008a011c00c8bc1207e2ec40308053009e197c6268bed05660c6c17d8049847e1d142564019808a011c0ce80492062101c0c98079009e339465c82210032190c323864520ca1ad433782fd07de04f203cccad1c5e01e470f405b8cea013c02d8cfa8ceb32b40298e3e83830774027904e809306740aa8049008e0c6c33a80cd1f1a064c0a6847302260b4417d823f204e19f434286130d9a07042af86771a02072c73e46778aca1df233ac31b008e07746c2864d1b52343c03c8676895b012402387330aea4152063c7210e06115a04bc02f1d4e23ac04b84ad018e19ce5d8804f17d9031e0ce8155008e0adc0e1868b2002011c81386090482135471781a100b641647bc8f16812f031c4758ea7005e011c04b8641008e03440c981a10cb633b47388f3100a600540e581611e5a12ec7bb8f288cb7055415b81c30d16400484b8659a04e08fc81e409782aa011c0ce8c3b012e0adc81e81c3047e1d1a256cced009e38da203cd3b009e31ba063cea702aa23ac0178047018e101c256864f832609be08b8d6719da3c0403c8e70822f055415b826f022d12b6753815511d600bc02380c7033a101e61d87411781025e0aa8c3b17a20adc04b90130385031e20380c702aa12b415b81c30d16400481382412045031e203864101e6031c0ee8f8d05fa0d8c676464182aa30ec6178621856e09be120826e880f101c0ce8bc101ea2fb2256cd6701ea38da203c0f30132067461d8bd10492193a0afc40508ad01ee10b8234805f00bc770401980c20062017cea711d6057c03d802e87df18041464365872e0dca19ec3e11a0101ee0f6807b0c3a081c832407b804e003467e402f82be3a9c03d8e09005e0d9419e861c86cb421c64d435f892e0532017c15f00f623ac7538e09193600340f68155005e009c0e0861d0396) (ReplayFast.packedGroup 6 0x320c04f80a91c82407c8208e1f01ca15743ef8c551a4e32745f3807700ea013414480270d6a18922aec0a70c72410470f80e50c0238ec1698237047a169c64e8df302c61ec40dc803b10aa15744164de798aa349c70a8c9d17ce0904009801d009a009c6f3861d02f609943698e1b07c613c47094e418af200a47208c829c7f38fc3c24e419c3e38fe0728c6b98d6349a71dc795106e1f2c072807704f2347a31bc5b30c6d377e202841d18d7375407d8c9c8af3029c66f80291906027c0478067019640f463582e105f638dc71785790102377a2bccd4701160b4c19685f31c3e03946c285d90af2386271bc489093938be300884698d731ac04f80cb207a193a70fc6010f2931ae053903d013e032c0148c6b1c2f180c3ec4c6b98d63846301878898d731ac19b8dbd8c0220326a3c5b30b62022a66fc41508c500a6641809f1a8e00a46de8cdf0052027c641808f05c20bec16b813f1b6e042c033807d1bbf377c706c6010fc5377e6ef8df98c021f2a6efc5bb042609e4112875d8eba093a66fccdf1b830b5c6dfc13f064d36f62f685ef022240f40894cdf99be16cc16d807d046e17cc2d3847908da14fc30188051016204c1da8ee11e5e0adc70a4db788e605040884cdf99be36c66d887d905061eea6d8c27d1b5309e43df4d81901a0b8c3f14cdf9c063b1415b8f028053027c6a38c83014e00a42f782dd05ae0b6c17d8cde9a8f033c065810a99bf33b43f588150f721f4c17182751d7e337c0dc81cb10c2419c7344029813e029c6418029027e41040a08ced19f720541a3c60510ad00a604f80a71fa203cc054810b0222019c03e80cb019211e42368ced1066213c3f5883d0fa600a413a83ed102900a620290110d4a1bd4210833f068a0d1c42d802f10c20ed46728c2f1d8606e40144c83813e029c6c080cb19f6320c3c38d81207a351c08884731ae9351e641878705ae351a6c0c09f19061e1c085813f02821fb4680c6050ff1320e0538d011906360467688011aea36467c78489093e12742ba85f1065936167018ce901ee38c26c0c0a7013e34046418ced100205146bac6010ff134066ba8d01100135d604f82a91a8d35ce69080fb1929359e07a80f718d1351e30187ec9a7703e46574d01855e027a641c0a7190633ee4008ced8b8e177a641c7ed0faa029c17d8c8318d5119620a848b08c9320e07980a705f60cdc0a54c6b84fa31ac67682e3190533b666f80f71c59320e13e83370ff204cc7184c6b9b9637e409982e3066e1fe262acd631c0603e46744c5383ca18ea303c02102a2181a460c06311812f4667580131ac92f060a38bc105622f4416d8c51858e0bea627c47305e310441784c4d894e130a5fdc3bf077a31aa5f6c341076a3cfa5e8c21905f52f060a685c70bbe2f442d4900517812f4617d814704a30b44163424b849616341284bc18b8e2d5a01fc3bf007d22260e4803d111206fa5abc48908912d2608f806301d923ae236811280bf017c0318c5e8c3f182c30f48c1803e3fda344c153039606fa0fdc1e503f61a240df475b842e0b6c11b46d18d421b42084c327021217ca179c2f30eaf086c1604749894a12fa3a2c40308391d06239849c8e7f01f411b473381020a8c11b46eb88de17ca36bc46f084d1b362d284ca8d930ab42ef46c58a46177234cc4bd0e221caa345c2270b22130a343c54b0b0d1a062ee867f8b3e133233dc20b0cef1a9c111467588d2104c214467384320b1a337c6ef0e2a12f42c7841a8cbf147c265465b82ce08e232cc2070b01193e103832a8c9b10442154647869a10ba322c2d302ce08f2321c3fd094119062d28353099518e620884288c6f0b4c2f94621842e08e2308c46d08bd157e01883ac895b175404e8448880f0d347d043ed840e0cb21edc34b07b50f86209845c87bf0b3c2f943dd80ee040a1d1c6b70cc50dae10682be86c70804192435d894e14ea190c54f1f2d0bc6041842884df101422d426587ce1b4a12cc2d702210776235846283870adc17841a1866a0e1c0b0c36b02471b5c0154117882a1172073c55507b1034e2e685fa8133028414d80a680b71054233848508b901162218370805f151481d40199dc200bc0698045005e016c339802f1d4e006405488eb032600cc0d0839d04ca013c67e4097815200ca02dc04500b600ba022c097008a058462740979c2a025c7538019015223ac137905706c607b43278640812f07744754045805e3d740298cfc805f385400c8ea7008a00bc04c8117012e039c8228f18822f02f472040e7a0de390204cc0a90132096404f409981ce02641838e4081cf38dc0588db0813307b40aa82b703861a343649049049236fa04bcd73016e3902017ce1511d6011475381ed003202a404c802f01ce045c0a684970642048c6df809720790c86054814701e60644321411791d6006475380450132039c0aa80a9028e03cc08b8dbf207a096611f873f1e5d045e03184ac81cf07b40aa831b022d00be47580191d4e011404c80a9005e0c6c0a3814d0212039c09186391b7d070625a85aa824702d478c40e781320c6c054814701e607b482281c1023e18dc04c831b03da02a40a380f3208a070408f815500c6197c15982fb04b2039c2fc823f004233f48329027001a18a430e8fe70c2200fc015835d06f60fb47a7856706e5039e2fb8f5d07c2))) (q (q (ReplayFast.packedGroup 6 0x376e25384be9b9b06e46974d91890e1182697cd911b9a03dc07c8d2e9b9b364463280f5194536c6072803b055a32440e38c8e9b0336c43cd4d4788e6050c08843b18fc6211c1d888549a1b0ed429a4c839caa362c1248e4a98bb129c0dc853697bb0ed422b46b384261aca0eac46903a9094e12986ad063234323b9cbdd18ba1d9c03b877298bb01bc03687c497bb1d8c3c180710f1d1ace2e0809504a6093a356cd0518ba03dc68342539a120adc68240378b823f2201ac27310021fac01b82530f3a039442786ad08d220f401a821300ee089435286f50e8a119442246ad900200dc129879d01ca213c3f5821304e6337c2308463108a11ec2008413107a18543bf82a30fa601dc11286238d4a187637a87448c2b170404a806f08723eb420e42538fd6084c16b861502220c8c1298e3b0f71185630a8ddf0f7118561098252876306e41da83b11d95181e0dc83b51cb10ec66cf82491d15094e16b827305520a843bf87d30762044c0338089044a16c435185f30e5a094c207c54b0a9a150c42d883310c2103625381b9076a14ea1d8c47708da20f44278405066701c4175c41d051b089408ec6a70ded00de01b879d05ae0aa415087d3051a04743dc82eb064601e603c810a85d70ab40ad885b005e21840dc8c8f039a37a2156cc8b1bb207246ed428d85421f4c3f5821304e6055c0c890090d3a1adc15f828d0f7205ac0dc802f10c10a3616b8e3a84a7213c0eac41308c5047616b81d903c20c8c03ac5ed022100de01b807501e60aa4150877f010a1f4c0368c5f1a2e072c68d407581e60aa40c882a10efe02143e9806d18be34740e48d1a806f1fac10987b900ea0ba417582a90f7208743bf87b905aa03cc3b082fd0322058c0ef80850fa615242aa806d10c220cc62f8d251a3a00dc1d88fe280eb09cc15e86bb0d4208040ec8157201200d615087d28053027c70982a91c26320c01480751b02029c23285cd19da1e743f5884f0426039415e86bf0e0e00d42c4858b0b7e116c22c885f08f617e42ab856910c2386c1da87b91066033e2aa8e40806b320c6c0802900ea029c7098ced0f3a1fac10980cf08ca213c07282bd0d7e19a435e86930d761ab4047824f006a040c0808129023a07dc189825303aa0ab2129c06702ae088411e87d2823b323c1968c910bde0b5416987b9038e06e4645906710c100d66418075014e384c67687eb0426023c6c080290f3a033c232884f01ca0af435d86ad049e1afc334811d01fe019c01a8077107a104421485ed0be211d4419803b1b9a1ee201ac01300ce029c04f8ced05fa02a43e982d3047a0a340b186b30f72188c01a802704a60c6c0c98bd684a70cb480f8bdd03922f6a08ecc8300ea029c04f8e1319da1fac109808f1b0200a43ce8465109e039415e86bb0d5a093c35082fd015204a407d804f023a364412987d305a608f4196828d03261acc5db8623210d094e113815703961ee410ec20103b10476027802900ea029c04f8e1319da1e7407d8c830fd6084c0478d8108ca213c07282bd0d761ab4129816d0d7e1c1c37886a10d821d84064821d17b62f940f68155081a1f4c040883d080a10842ca861508b20ccc00b811d07ca3fb2206c22702ae072c0d282ad84021ee210ec0291a8e013c03a879d01f6320c3f58213011e36040538e1308ca213c07282bd0d761ab4129824f0d42173417e809f01520034013861d0c461acc146821f044e087404584110b56128c390840d081e181a067c09f014e033c676879d055a382a71fc47b0bf90ab605380e508ca213a067c2ad019e1e72709cd8100ea00a404f80a705f6384c06782af0f39384e6768de7902a1814144c33710ad033e06780cb0511360603a8c83013e029c6c08de71c130abc6764de78fd60b8c40a4d819906029c04f80751c1236040148e1301ca0b846f385cd1c7e17ea720c2d51b9938fe2ab87eb04263f7c2b2885f10c212ac1038e1b0f720b5471dc54f03bd386e0dc82bf0a6e385639686bc9c271e143ce82e31bce1e22704c465014d379e1568cec9b03213c3f082e319da0ab4405455d8e3212f203ac0750aba0b8404f8d81040e379a6f9c1b901ca37d26f3c5f1205e033c1944d91991e371c07d8d1a9b03320c053855d05c20cdc3008d808d5700340d0c3e303411576014809f014e157435586010f2a05141548d909bbf17c42f68dcd840a077a355cc8300ea157410386aa9b63039442646ab814e11942f686790bda17c40ef809f014e1aac3f087a10fd203940dc8def076a1f7430084710fc51aae04782130b7636c4355824f04e60cb40a28c551c5e03943008855037237ca6d8c6b9057a0aec30080e51ae606e442a805b109935ce3d7805b0f6134861038324994f180442a4c558c021ec235ac16303c1157670b80291c220bec03a80291906029c2ae84650fbd0a265f382888abb16ec109809f011e039464a8e09057a1aec35686f1049e09f46d8855d08de11c435a8807100a019c20283c10841157664a814b1b9a03ec69080811bbe201a03ac0a719be027c03a87df0aba38ba5f3cd671a6a03e465347df8c06202a2bcc6b90d5501d605385790052320c03a82fb0d6a0cdc0a58e3e8d6b384404f80a901ca31ac6f98e0b1f1a41040f782eb1bcd01d6053809f00ea15760a28e36851335cc6e6407585fa029c2bc86390052) (ReplayFast.packedGroup 6 0x145464f4cd987ee128266bc0150052329c3ca4cb58aae17fa653c7e51b221e343c98ca70d8e1e6a653c1b9076a3b0c6cf85d9048a3b8c6348e8a8fe700a400a80190c021acc2f887f308ce11c465381b918d61e4c3c683b51d8609fc2b0876298d706e46328e4118d5319601d8c651991329e00c8601002a1acc3f9847108ce17b46534c8d992631dc1228c8c994f329c33c879a994f329c659c6791b01329e00a80290d8e20c4648c03b06670ccc63b85d9048a327c6348c8c8fe717b400a80290f2a1fcc235884701ca320c33c8854990706e4635cdeb1afa17641228df51bc231a628a817a8fe71e5400a8029105a00ec3f986c710aa06e4632cc7d048a32fc0bd85d90a2a33523f9c795105a00ec41b8cc9192606e4653802f10a20d641a28ce08d670b5c02f87e30fe61acc09f83ec8d67017c41b87e3042616ec3bb827f0d6617b423c846d105a211c2028c6510aa06e41da8ec298cb00bc29f8851094631861a28c558daa2d7637a841a8d67017c3bb87e304fe0b5c08980890b661acc0dc8ec490871bd436a47f58a9617ca3f9c05f05ae16c40ea8477108e0444089813f01061ddc13f87f3005e21540dc8ec3076a043441647f38f9621440b5815b1ca606e4359c5f30a862152191c2d708ee04fc088401998aa1e8400a8019064609e43cf82d304fe1d942b0c14507d90c8e2b087810c020c8c359470d9a66347c07b8c668d6718043d887a9066603943d7861588ce3642199cc931bfe0f041df8dfb1c020ff41a943238f620aae23887e480331e8400a801903aa1ebc3b2827f0ac21e040728e028033185400c878105ae00d603f8112803307543d780e50c021ec40a28e0318d609e4040879e802b00a413982ab006a005419182530f420aa415083330d6611dc00c46b38f3e1d9410987ab011201c4112869d0d4a1aa437a86b30e1a1072199c2a10f3e0aa43b2821304e61fd43d587f306651fd62b0801983aa1ebc150879f05521d943c0801900da039468280950f5a180408c87b08fe7100420284630f5d1f962a68dde8f2316c42f9470d880a1eb43008d728c2b180423787b08ac3017c62a44f1897e0ec638c86a28647005412987a285d305940ec425385aa06d61028e3a831b082c03682248263082c112401985520a840424015855600d4014801500321f5202fc2d71a8d00662dd827305520a843b587bd04160064042878700da089434e86a50df21bd430087f900be1fcc0ea87f702321fd404a84090872342468784531a390466237863880bf10743a284050fea016c3fb401985ae01e40a18d74802b0aac01a802905520a8400c82d700f20c8c18c814300be383408c82a905420b5c03c83230632050c02f8131036200540c681cd18fa092465f418d9b3609247414015831a05ec0c5801483633ac40e68cca802b135409082e9002a334463e8cc719aa2e9c00f860f00ae333c27881b119ad005626a81cd002a366c6078ebb1d6e007c02681a11d6a13c475e81b187ce1584386863a82630aa415082d700f20c8c18c814300be0bf40988e551906362c6598e591ca20484174818d02f6062c00f80511cba13545fa860f1cae13c472f82651ff904c630081c502d600bc2d7817f05ae01e40a18319026240e4089882d011207541d8413188f211b41d8882c80bf07140dc8131056e336402f8cb4826306e40e28c91055a017e705816a80330a8415481c504e600a4042801906460c6418f814900be04c40dc81b5036234746488773055a16c4237817f02d640e4730802f007620c20d8c08501ca0adc0d88c69039235620dac1b9038a1eec3b487e900da00bc68e816b0fca0adc0ad8cb48263052418f8319064602140e281310f761da40368b5d1a3631946a680e5007607343f087dd1a86119c81c4131810a04640728e4b036231940e6813083631dcc0ea877500da1f22098c2531aa2350c124817f1a9104666478d7d1bd237b412481cd1bc205fc6ec405f8f0a1e0c109805f02320afc6478de90d7607343509008823307140dc8c910f360ab4017816a80bf1d8c0a483370f2202546d081b9056e1e6c0178783038a05ac3cb815b196a395200cc2a905420214155803504e600a402f87850f061d8c2dd8213023204c40dc82b70f3600bc3cb815b20121a74354824f049a180404a816d0f2a1e4400c805b0f26115431f84a320e904c60428d550ec638a40558da082330464017879b037235f468d80ab1b8d04663c181c502d61e5c0ad8d171b8a02ac6bd405f85520a8404281c5005234bc0dc805f1a3a372463b8c8901561df43b3802f02d61de40ad8c8a80bf0aac01a82a90542017c0428d2f03720adc0728be7062e0c4409881190f9104c666f846308c207547098843080211ec41d87e90c2a1df208cc0e5010a34bc0dc81c51b021dd4017806d02d621240ad80739a5603dc630405f810a34bc0da81b1037200a42f6805f0cf2329a02fc0851a5e34743b9846f08ea372464d8c771912017c00f811901561ddc3b88767026201cc73481d50ee939a61d783b31fd937260e481cb01f637240c88dc49a3b317c0e481cb1a3a064468b4e6198ee32341248c94994f36042338ca69c97331c07c8d4c99b3072c0e38cd89c831e34072882a9c27118c23085a50a8217dc1944e0b805e329a648c1cb038e324265accb5039239826efc3fb07ad)) (q (ReplayFast.packedGroup 6 0x32646e880f91955326607d80f519312f5e0588d109183047c4604b9d97422ee45ce80f7176d2e866a88ba101f22f5a6a8c0fb01ea2e7a6a6cd1f1859275614e89d482c3002400181609a9317dc1384d478a96132a6a1c2d5040a0cb268fc38507163c1a14cc5c90532178a68ec5530be5346e2e4829f0bbd343e82d82229a0f15843a44bfd9b262ff40588e2099e70abc2264bcb81562f2a4ecc9d9017a02c405b8d0a93b3276469980b51a0d276605680bb1b0527562e485e2924f055c0fb81a891cf0b6c7ba466188da17ca317c11d202113be25784f882e716f480d8fd681db01c43a24005800a05ca01ec089010a11dc21340078b9e17ea000c2b7039200f40768001000e13ba01ec6611fea1a3c31789d9000600f245ec2ff03fd22261688f7489df0794444409b823e018c04d417783da05da12fc4891f1e0cdc08c8e370cf2126c81e825f082216c422284271ef613bc2d548858e5a1c12435c7270d390bce16582f289731a74353863f0eaa12e42ed47018e0222144358071124d2216036807711791c0644288e700de2752080c701020119de01d867699af0b2c2f94ccd8ace330e2e585f8997f0de41d44cb38b920a742ef4ca78686323625384bc9907162c2c682ea99030a4c3ad4c658b9e0bdc2fe47fb8682141425e47e3868619ba03ac5ef00e9124625784908fab140425284bd078a1e46374871a8d33129c34c85348d7b129c38987270a691ace16e855503bd19de08286670841191625384bf0ac319dc38e41698aa605a40f045478402103e0b181d886670ce421541b1827e042a00cc40f036205ec00c83330bde159c32c433398ca081c00a832d0ace172c32c85f90a9a14f200cc019081e06c40bd8c650666151c400450d806206ba0d8c207081e005400c833310021f543d181a702ae06c4017854b02ce1ffc32c85870f7a155c105827904461a8c39685670ffa12ac29b850d0a061fbc2a3c3fd1ae906c62078207002a06b40d38019066620043ea87a3005205ac169832d03621ff463285670b96196427d85f90a9a0e7429ec49707fd06c63fd8207035a13fc0d880310ed609fc29ccec70a1b33ac0e48eea881f005400c833310021f543d180290a421454295817b036335d43f787fb00be0aac3c387f106aa00ec1a087e28033005422681b100be158400c80150f721e741558029106600ec20781b910c2185442780e5191a34240bd440f991e039430a884e836315841098019002a00a419987b9036216c40ea884f0a1a20cc363886103720ed46cf8cd11d86090c01d82bb0f3a1af416b84770be61cb4207450d83aa213c3dc84750a1a218401785470a7a216c1eb879105ae0b4c2ba879d0fa605ac072815b055914363dc81b908ea075442785b10f7215342f983d905ae0b4c1a7879d0fa605ac42d80e502b63762248c50d099506c600c8333107a06c435988570f72158400a80290a9a14e41eb846b08f2213c3ce80e5193e084c0dc8df11bd635f424882431f8514e62a6883d0f720fe441385390c8931ae2e58fde98d30b842fd46458a9a196432286f30e321cb46348861005e14fc2b1885b0946217c1a18501097931a62ab81b919011916359841b083a0ce41a1806707b2216c32284790fa61f9603b879c8d67100420281dd109d14e63dc85710a7a21840dc8c69104e20f428a852110be0dcc42d835706863b6476884e51d1106c600c83330f72158400a80290fca14ac00c83330f72158463586c710c206e4419883d042600540d88539040e16042f7854b064a216c1708345094e0aec26187110d7514e60dc80150aae15d464181d300761e7416b832505c217dc15d86b30d7a213c3968538836300640d88c9f8d8e21820d8c019106620f43dc8561002a06e40d886590a9615ec42d8359068a3acc0e68ccc836300a42ba81b1039a332463e8245197e159c0bd41b18052331c6cd8eaf1d6e00ec12183b50f3a06c442785f70d6531ae01480150032158419987b90fca31ac42b4c838aae1a443938c818a6e12ac2b3885e98d714ac1038833107a00542c285870bde152c2a1832510b60d6443085f7068a06e476b84911da5319610387f38ace16123f2c833107a215c413835307fe0fc419f87e51da633cc0e481cb1de605f473a47e587e20cfc7508db9048a3c2a3f1cc8119c2091466146b388da11822b0c0190fd60cce00a844c8033005400c86010d660ccc3c287e30ac218543f0456181ca1b1c3f481b9191e00ec15587dc866700a400a80190c0215841994679882212242e684488ac31acc2b0879508de329a2b0c1d50b621acc2b0867908ea31ac36387e48cf31acc33c85f28ac307542a1854d0fca06e43f98c650ac11f966c088310076327a33cc5ef05a6320c33c86c710a919e63f28679007632cc64fcc9f192519e633c883099231b1c3e84c83837231943f98c8304f237ac3f28e4099071f943e147f3908e039464143338052005400c86010d661fcc66b833319221b1c42a81b91906039442384630b36343c2f982d301161f2c03b82791a9d343e2a5854d10a20d64416834500763332648c015005236443f28c909a1315a42a0c4b30a8132463638561192236040dc8c648ac339042b08831037237aa2b0c27904fe1f0c3b882d30ac120a60a2832c866720dc3f28d91105220d401d80e50665327e64685d902f6) (ReplayFast.packedGroup 6 0x180c20290f1147a082c2dd8279080a180c87a904d06720cfc54090ed215e12ac575504d85a2314c37b86f50d4e1d4c82682250446176c033815709fa044c2f684cca1eb2af457682f5067e31ac6298b3b0dea140c3a985da947b101451e8a17140a0ed419f90f388361bb47dd8fc8a1e32c045668a8d143e0bd410585bb04f231ac57f8503095635d2877d0c721d6180441e50ed876a1c843818fc8a1d7431c41b50e7867e0fc487350e9867e0fc41da90e788360f14872c6e70de5438e23d8ccca1c3101422c41178916045a86fc28313fd43764d8827d1331436e1a5865ea19f0b4416250c996661014589487da19a21f443f827d1115264e4ed89ab04fa264a861d0c32191433686590cf219943660508266806b11dc01a4fc99f92115a86bc5bb0b722652869d0d521a53f2623d8fc8a1ab0bd416250d3829a01e2868c2d105813ff62dd85b914013f267e48ffca19f0a0c13a8281112d433650682771161432e13c828505062232864ca3f04ea2afa863c2d108ee1fd2517c5b90b7628ba7fec2f50bf91fd62d787f48d87152c7fe466d84f20a1444a413982721b0c3364f2f8802164c797842ca18b413426550c384f20a0c50250c186e213e285fc5af0aa2222285ec5190bc50b0610d82f905811bf621b86fd0e0542ee2a783dea1730ec43a44c79812a31e285bc34f084d42d64c18ab7204a28e2822d045157d2d062558b40a1672ccc3028ab69cab00c472a41038e621cbc33586e9020542c63028938a15f152c257850b099542b619c8426879309d44a8410380760f24081833900ce10b2855c5a309f142a610d82c8a14f082c6874b5d96ba3232852c40321470d0c6538b5d96ba1c6a850c5f1058d427e1a2907ca13b101484dc403163d426620280770ced425e27e85e4a12b2ce43028ac2a12718043018ab89df30d1477c509182f60692847c13f0229423628a84f2a10f01c420e466f868a19ba842c03107550f461fc83d0a10300ec082428d851a108a83ec0771fe231327f5cfeb0e3541de2e38ed8a0e7081c154832ca0df05e427b506d8a3a35f273ec157067239f2832c1910b0d418e105905b1dad41862559059841616fc31f50578b6e266a82ac20b0445413e2908586a09b169c163504b8a3a2752824c5c70d89411651f9025130941061038e68a07f0a34076503d8dee195c062503b8a0a329a81cc3f90a2615fa816c20b04ea088a812c20b04ea056c111479187921e4426150238b86149a810c20720a1158613c85611c95407e0a2849ca03b082c13c8222a0330ff424d50138a4215fa802c03b079140061fe857e9fff0fac8124ffd8a42132a7f4cfe9121b1804301890c9fef0ec41134ff18e361c7435386f51fe2089a741c2831d053fc62c984209fd71bd42114f3f93b618044e94abd9e7e180455e4fe99272181448a4fe3952635063028b029a53155c17085fe98eb34a46a080f718e93f7e257850b09993f262d18e5e9f830be47dec5cf0bf93eb61a28ef48ba317442794fa18ae217e27cfc5cd0b553cb616a8f2c9f3b0a541334f8d8e561c446464f759f820afa7b0ce751d4d3ace2388eb29ebb171c7dc4f3f9592181459f4f339e66180430189b09e6727a430289b89e631cb41ae4f2f80ce0892796c20103c53cae2cb85f89e53108478fc6f50e353c6e2d2859f08893c3619c84ca9e0f1d3434f86ef044a164c20e4f018a4605942694d93840205940f14d7b9af6364a77cc40504de3ef420d4ef380ee01c44334ee7814e03721b5c36b1f9e402229dc7210e5614ea771c3431de93b6613985de9daf09d40984ed384f204c275ec7210e553ace1fd849a9d6314842664ea79626180c54c4abd8c062af2750c07100ee21a2748c6c1057d3a0e13c8a0a9cfb37242114133826603fa73ac6050c022a82738c5af0be500060f480008c63008431848bd83d222f23eac3410fa9070e0f781c28e7b015c39e4e138b4e0b2269dc5b91a7536e61f58e12987f008461f4653870e194a6d0cda11b7139a62a6904c8e77016439d43e188d20f8239fc2db0e7d0f4623c83d084bf173412f473385a61cca08bc46d022d398602690209cbf0b2c7cf416985b205a2640c07d1901395e28a852b06e5001627280049cab14ac1d34bc18b460b022a2c15b03a50abe15785e489630bdc003436d89621514266432f86322f020b0c32f06d900160b0800482ef05540bb4e519e3a3c9c2988ec69c970d146264d3b880610ea64ecc9d1a763752720c46f0851384e1c28de89af735ec7ce4d9398b635ee6c98d7a9c1b1754221826c9c1703240434e0389da0dca1f7c3ef05f5360623982dd1b0138066ab8bbd03263512688cbc3016a34426fac4891999314e202841a8d1f06fc3478c52882f105c2d54c9d81f603d464e4df18b4a10a26f4cde907160e347ab4de99e720e3c79e405588d60f5a013c055004d30fe0aa860a8ca70e0c61f402781623ffc01341718e1e194a0a8c15102e137860dc8f6a9ba302c469c4dc98dee1a9c1144db99e760e347ac4da187020e1c7a44d93870a0e1c7b24d8387621312304c1ed0c1136062a785f29afb170c2ee4d7b9eaa0e3c7ac4d758bb618fc3a546178c2e176a61fc37f187d35ce25784cc9ab316942cf844a91cf16cc47344fb8d3e08a227bc4fb0b3e13da6aac4750c7135461c08f0a99573b040e48ee69933)))) (q (q (q (ReplayFast.packedGroup 6 0x175c13c89928bbf170c15385de806b446c01a44b99b06088a128c09512a100d625c803504a2279c23985a9085201fc4c685d721fa086c158816b219639bc0ad8e838c061e924c6d0fd04a212e44f384730b5210a40b580350bae086c03f82b10c2226347374e81813e112a4c6c79f1d8a072c67443a58a560e9243eca0b115e025455547fb894e1fea308c5d710fa0a1c13f898c806b43f425c82d1058a16c44f3847305a217cc12f82f91f6e09442d18e79014e00d42fb82b10c2236ac7928f191d8a14c45228b2d012a234273cc49b0ada17e24f7ce5b1cf214c47404611a19a1842444c4a70a69184643e89b904f626721d5c3fd075515863a685da89733f7c25c43ed85420fb225cc9ef13ce09442d48219043615843018a9f0c2212e22b0c251043608642ce820913de129c7418603111244b489d8561080a44644a489fd02b643422b0c96114062a2c0ad8560a27726bc4c689a9080a16ec630512d93ce16a43085123812a36aa741c9ef136f180c403496987fa14ac2c244b9936e2ad44b48a0b02b63a0c10584050b76088c35284b9224544662538ea69fa3082c8844fb9880a100c55149ef93ce11cc16882510b3a168c7dc85f313de050c7e85025868a44627e8c2f5065215bc2fd49ef93ce11cc2ce82d10be6222410d8219041216a44f384730c2220f44f790251fa23e3c2b683f4a04b26245858b37148a2b241a290249fa3129c7e88405227626044bd912d12a144ee20284a702b644741a28a2515263fdc57d49ef93a227bc4ce89e3068a129c2028c550b8216fc4ef8df513d93f4658f84031fa142d620490b49f73168c7dc512d868a44b289cc08902254096812811d18a518462438610a2630bd419b511da23a314a890ccf51ced446e4f3814305a211cc088511986862b3a85ac4a71fef170488c90249fa328e488d90b49f6710142048b0c9ceb11dc21449e79cea279c8988850910b22147b74e759f6621547d98251041216a473a84770852109c03383391fee3f443d850ada242088a7fbcfb304a208643e54fb38c023ecc7db88609fa3056c7fb8c4c9f67180416890d51cea3ecc7e88251043608242d48fb72276433489c90ac9f673f7c73a84a704a2086c2ce82091f6e18145568a0d11123f8c89e8fb3216544f612885a908ee118a856c477215944ee1288219226d42b685682229fcb15341a48fe49d4f16ec75350bf88f642fa89cc15b208944de7db8f32a26b2adc13a8a38a267175414d8fdc86bb22141ae4e7585a2435473a89e7212639d416890d513ce3edc84a4e7585a2435473a50a789fe1b643a44e75a26644c489b913121fa44d48998e75022e3edc1688abd0c063ccc2538aaf02b610141608a05218616ec85351378c06258a89ad131106d44ce8988fb710ad44c63009130a073153481c51319fbe18147db8814a25f00c41d450d1868a392c78f8c52a08b18144b54f8d9f1a442a347c1e50d1d39d616890d51ce93a9e10582790c7e315425c874b044612ec2ed4d0f841609e46874e759f6e43f473a8abd1d4e3ccc25390d1218641143018a2f12c62a94502815b0806429a822cb23080628fc88d90449ceb43f47db8e75157a18043028f33094e2ab420182d122560b045498a0d068a082c896c5c118a940e62b390389ceb3edc73a512b91121674128510d8e2a1bbc6ed910d083922262a68888a15b1a8c38c90ad189944a608e8420a24f170410586d49f670ed47d95125841609dc81f51238dea314a890c3b118992b361a283431599447e15385e4a23b3c7c6264fb38b8210247d9461b8c361c4a84bc2a7212d210e4218420a0b7056c10584090b82416c816511b8b824466105905aa22f082c13b911580e20892889c20b0b821c82888c6e10e353ece7d98f68a21f1294341510d80ce055c11d510b894e14da884c15b0c8943861a190e0a20f129c2558ac0a1d3221429a50e1a1d24382882c5010e91440e1da83c48e1f056c82a400b8e1e002a880c4fd1af943fe2968734a1fb0b4433950fb9f761c4a87cc58703260e9a87bc34518a63c7c26250f5868a2d72832d0650bc9279e168906d0ce6279a879c60315190bae20282eaa1e316f4877c40318a943b61b08f58a1d73eec22c50e98e06439e3788c529f4b102423e8fa4a19f168c2f1503f80e240fa4f3c9e708da0b443fa50c7867e3bd285fc5570bf141362a5865e93cf279c7ffce2f109d279e4f388571f923f7e17a90ce9f93181440a49e7a17e279c3008fdf080a2154862882d076a3f2438286e70a96147c82683391ffe0f12862c6010c062032826c2d10a96147c8624fdf8c0243aa2e8c36f0ba138fe71f84589e7f152c7ef4b098a96134a51ec2a901bd279e85f90c7147a3cfc79989e70c02274458489c893cf27344e189e113ce0cfc20283b521e52c264f189ef080a43a251ed0d1217e43bc51e8601109e18042028b09209a082c20286050c0243c41da90e7150a0bd46358af50b7e12ac87650f184162af457b82f5067e31ac20d8b450dda1bdc2df863f0d4e128c878822304e609dc6e088d0a1e3152c0ab8eb0a09b101452290e914392c263008fe31616289417a820b18d62c242df84ab0c7e1bb420e8071209a22e251ed0ef217e434442b8603147a2b8451a8aaf041616ec13c82f518d62cc428185db0e9a1a7c1128071118e41361548dc0947b) (ReplayFast.packedGroup 6 0x114c4f1518f870a2e428aec34513a11b468ae8b22861f1b44187515d8c0a2ab286fc5910445434629582031cd11b6636c84bca16f2b4c03b891a971f0e541cd8b8ea09b129482c4993828a41ca4c6c98d132628ac13a8aa08f8f0a0c3e35037891212b2809c07712713ebe2d785b106ad3e0e14a82689ec724b403888ec9ea7019c2f485eb0b6216cc0898772967b181459e49278c0a2832367c69d0d9e40b4493830e9e230a6c8684f038bd216bc2d885e707ae0d6277fc5e90b363aae231848c9d5326b403b8908857f08340dc82be9d473a546d682491e090a861508d209d1b16c416e833c86c70b5417b83629c7b0bd41924c698aae31a22b4c56909e5388e28d81aa9b9f180c4544dab82ca154c81b4d6f82ca154c2664d4b88ea42da528c54b2025219e0d381a900620ac2432c5cb0ad213d236dc967158a06e45284633801a18ca011c01d0045083e10782248047007c0118bce8c371044216c5d5013a112a09dc13b0c710fa620284a7068a12f41da861a86d33bd42018fae861310245ee41f183e236ac07c8dca85df1544269422d88ee10b203dc29100f504e61fd8f82807b065c0c9803d033604e20f8c0fb1b5505d6433887104fa21920b0ceff09c63a3209cc033073a3ddc04f80a1047e45743a184310b4e085c75c82ef02723c8c7818f1102c2138c749416186f6058436d8fe71d2607c40ba416182c20da47844139827208b2177c4971f0e053416b8324845b0cac71183091c8e38f427183e9045904e6326812906560c246a58f351dfa35dc08d805903d202e4451887f00ee04e41774d4b845a02e46b78d4b09c60fa64da8285158d08b645888ad09fe4134455403d81923ddc0c08197013e1d0c1f4822d00790fa62d090de800b0fa40024d39809a00aa696c52106d9348e14a8179034d34661a084bc8b27164c21d44e59a323aa47a884e51ec5346668c8ea309ba3aaa68cc4e309be3d4a64bcc9701f203d46544c97992e03ec6e74c6d9a4631b2631cd1918c5349e6398d2701ee34f2691cd3901ee348a68ccd1901ee34b26d5cca501ea324a5e9c85b0f72056c3e940b39b562f4c0598c3297a72f4c6d5c0bd016236aa6d2cc27016236928c6c3b519b5462e2378642a3130274014464f852a193a8c3c46f09394616189908a9a0b16ec2dc8a12857b084c15e4bb79a0a02c45db41fb82a6071c0fd518395f60254512425190f609444c05181896200628b1c54b22c545fe16a8362a2fb0aa4690517b88ce117e243845e8197032c0515179a2f227f41418990a2f309f413c89a8a2ef01dc098517588d2337a8b9c09d01b93e6e02b8f9b00551fce1fe87f2a07f082c13c903ea19f159c279467f854e059c86782350bde19fa8b8c2cd047545be2379018a2db019c7204f8580de108a39fc167095e08d4399c5ef09990c9e14985cf042e1cfc16989ed05ee1ccc1358f85064d45ae1fe83aca2d3020c3ad51678b4a118a81ed03d084545962f884288cff19fc2f146e385a61b8a8b1c2070a4216024f6c28f1fa91b8e147807a8c7b072c66d463589ca137c78943b994862b1c13a89ec80870cd41f18023023e18f431a86e30c2618ac1dc81bf01ca010a319c01d0c650da61f1833506d101161ca8044a0d70c542f94125824a41aa8b0c5650b01188e3119010a2bf05ac0d4515d8a5a27528adcfa901fd456685d89e69e8f0e047a3515788ee3e8a8aac34d2099454e05680ab17e143f6106863ea083082431f4fe58b9613e230fc61f005508162a782050b0112461a684909b270b546c94f0185b643f21f6c2d307d933662388cd8917b11b4231463b8a5641021eac4751fc90f4e2a98f0084bf11bc12f410985ae0422091c3d50bda0f4a004c1e90c761a6c45e4003800600241f1838702460da28a8cd1113cd453e0968666a29b0b640b18234a29701dc808514185b217ca758c54b1d61199e202806f083a199c7ed50d18062027406d40af815e358c61980ad1b5536866d08c412282316a860c3730895265e4cb89af04f2280a4cbc28304fa265a71cc4af1c713bb63bf881505021f4a71cc5d302f24302184d0d11dda0c2471c5149837241c2000c0510001437686190dc9e330d4c269498d931a264a674cf2319d23c6478886ab809a1aaa8a3c5a70b3e09aa8a2c8110a06200a8a1c40508413ae62e984f89d5f0b74732c54b08f239c2731c07f1cb705040854beb85b604425e5c1b9039d2ef64ec8beb17962ef2729c86b0a6d34461688d828eab1a9c3aa85da99b732e473181c91cb133267578e53039a3322669cec51dd207246744cbb99763ae466d81cb1cc932ee65d81c7039a334a65dccbb0392396a5ebc1b905752f0e4fd827f113d02be68880bb015e2f4a1b5c1b906d51b2e3658d3d17ae2f0a365c6cb17a602dc6c346cb815602b45f741c3814209b2030c06120fe1b2c0e147379c8e316c77e8dc30e6e3ab23a1c74304cd45061bf8c48a1373ecc84d8b108c1f07943074ecd8e4e14da739ceed1ce6071c7664e6f9dd239bc0e38ec4a27f0e0c1c78c2ca27b0ffc2c3513b9dca3cd415b8e189637106c6298403163544b6041823c888f02741b98446a23717547ee5119813a099a87ec07d0479437e2d48268a1a30bfc1808e2aa19b11e407349f7841a082c4fb444f813a113a7efc5490a7d3c962a482dd1b0711cc2f9498da1be)) (q (ReplayFast.packedGroup 6 0x640dc881505c605846ce82451d0d00e627e80390a9613342d285a70b3e03bc0b8c5e305f605ec3f588150fa6200442f827505c60582077c54b005e16bc8a882c70be2179423187eb10c220543e987b90f3a213c13a860510ae0aac419803b076a339201cc68520dd008e01e8039009605c401182f509fa05c4077867305c235f43f588150fa61ee442f85bf041609d465d8157032e40b434e86a9049a138c6558ce28377326463640ef8aa62d1a011c03d0072012c0b880ef0ce60acc0bd82e1005e13f417481a9035a055c13991010fd61f4c3dc885f0b7e082c81681bb0d3a07e43548023011e093a011c1bb004606f65d784e3174906ee61284e31805008e01181bb09c630046058bd9178e07240f283e3023e3ec20ddc023188a30545f18c09179e07b40aa81c9023e018c3db81bf0d1e1a341db8ff501e105c617d8dab0a0d03be025817b00720b8401e84fd0ce60bd440a87d90f7e20442f2820b0b7e09cc17481a90f4a055c111869d0d5209342718c15175e0724612404b807a12bc27e85cb219d010e5fa80431746071c5d440438392072c5fb4039807a00bc27e825d02e244043b087eb10c2205414484d70052200415a82e317be304c5d68c3b18462f340dd81b9037a01441f18335023e018c021804b1fda0ed47fa803901dd135e12e88150fd619cc1628c2f09ae1f4c2f787b904ea35cc0bf8c11175607246104289807a00bc43088150fd613f442f817b09560c34400867305920b143e985a90b4e17bc2f88463099a213c0ab902d0d3a4164204860505122112186c2b505c6138c60342b5982a30e45f1417189fa35f40b8425d8c7a36ac00c417182e205ec0c08f3e82e346b43f584fd02e2217c124c4af1fc905c640a84fd02e2069c13984e105c6200416482c50b4e1cca0b8c02f10c212ac40a84fd02ae065c0b387d304ea40b427086a30d3a0b8c39690591002100416482c50b4617bc2f882d10bfa17ec2318557109e14d42c38455210637dc1868dca807b13f40b8803d22021fac15a80330efe15a442f817b049209748d6881504f6138417188010ce630bc30444e182c2065c270425d976a19cc12e816b173f153c5a3c2cf03bd097633987d306f61dfc27e81a710ce0c6416580790f3a0214036825c849344042b4885f02f60ad404f877f0fd6064c1038203033a205413d824902c20bec3398bd31cd6138c726424985c620043398bd31b1e09247264569856a13f404f856900651a1617a8201003118260b588668ad3172c6668567211a13dc2d281870b0a16041fe85ed08963aaa15ad10110b613f415a885f18d6172c2b3908d09ee169c0c381810b0207642f782c70a0f006417d44e183b239cc3dc44d78592384c85542b58a0200c4413425d9a5e318c63684e30c12141c3928684807b05c412e84fd13aa216c635885f0a02209c018803d102a081c14a8d21065617bc16b9051029100f627e89d504ba31ac42f86c710c20984400803d030e080c26b403d89fa275413088010d8e218412e8c6b10be138442d8501104e00c42e785fd056a1ee42a781d90b0e060401e8266856b13f44ea885b04ba31ac42f8501104e39a4419826110021b1c43084e105fa00c425a85cf03720ad40c08cc91dda16cc10b8621027a09ac2d5808708220282270c19d032e062c0ec84d789ae06e43dc425d89fa275412e8bff10bd097617b826109fa216c40088150a02209c01886c70efe218412e84d703721ee42a7820303b246840ef9051032e1f4c77682dd10ae05343ce8085026e01b469944d7856a20cc241c2ab068d0ad621a91a7056910d676d84e31d150ad61dd885b107a0d641a28ed109c63a2212ec0310316061c12e81811cd2076441987b9037233247768621027a021c3ce81d51b62213a0b8cc0d02e2098617c90a882e330342b48c4909fa46c427084e309ba135c8d9885b1002140441383ab0d8e12d443082b504c205c40928c0082e3215c0dc87b904a63f22092c23f182e304c60f83e304c617dc5e48c1b00c6047c21a8453090605c4092426184c246d215acbdb173e2f940dc91a90f722f8486883c1106509862e782b7056a2d1c60b910b0e561c8420084550b56213c1308465179210cc42251b598020adc5ec51b389fa27528d8c4fd13aa217a606c569189213f460684e31afa217a8d7c7eb0fa609d440a4c0d82f630328d6c63d233115a62b48c6aa0df45fc31e8018986f05e427c85a704d130be16782c4802b0a5400a863d85960b122b4c4fd0c7a17942b487d30ce630bc5dacbb505f530be27e8bfe9853209c1d583468ad313f431e85e50ad21fac5ffc56720dd15a62b484fd0c7a179411f8275176a20522b4c4fd0ad218f42f28861182230bc2b38531186d19ce1668672976b0bd48cc463da20213f42b488610ace13dc0bf818503b21ee431e8bb50a622fd65d38bf5039a303a5dacbb5185207345ff463d976218f460b45698b9612cc2b44c39856e30e28d4c3ab10ae46a48d5c63b1f9146a64198359234f0ed40ea884ea05317bc101902887b70fe42f885ef07b546962a884caa347080c0ec511388120ed4889872b0a69468616c816303b50846245905280d708440358224a33f126c2f6857ea33b0d146465015a02a39828aed15d13b5466e17a82f72333094c00c519782f2070a8cac2f70649464e2f39028a323) (ReplayFast.packedGroup 6 0x189a013c4ab03a2333c34884dd1d99003e004910110be00bc43084ab0a960bf400187d3004a13f41308801037216042ab85370b9e1cac39885870d421b0483882e105ce0b942fe800f06060bfc8048157039a06bc651829b06bd003e75b8eb5198e0e1c1244003801244043e987eb0122205413a84fd049e07dc10187b90006200401482fb05c6003c01687eb04ea080c3dc82e3001e06cc42780e9004e06e464f402785c609d40128d9d1d7e3dac66581850c0a1adc00680270d9d06ce30a8346805b0b8c3e9827501e6039442781d5107a022c03b8d67061e04c2007cc951bda072c7fd40038012440412782030f721f4c3f58091102a09d400180a9044a0b443ce86c710c20d1c15586151066213c01d83b519ca334467b8185032206cc0db8cc51972003c016424f801244043e98091102a1fac01284fd049e17bc2c383eb04ce0b44167879d0f720abc17082c90b4e31ac0bd828903510abe0049101049e024427e85ef0b0e099c16787b905a21e741f585810be21fac40a82af0bee1b1c2308861068e213c15590511066209c01d83b5070e33da157c7b90fa60b2473985a70513055c0b584cb205a0d1c19c86a305561b9c419803b0795099e2f885ef0fa61fac40a827510020bec171826703b20b740ab879d1ff6039442781d508c220f4045908300ee359c69a426785c61f4c3dc8e7302ae419c81688610d3a06e435b8f6a849f38ec112c009220202443638861102a000c01284fd0f720d1c6db82ab0c2a1e74419884f00760ed467b8387037b0eac413409180e6094c86a801880e70b5416580188007002488087d30fd6082c00e80250efe027c13b81bd0f3a021403681310d3a1aa411291ad00e60c640488d0b1aba319c6af8063000501ce17089d9049e06ec69786ad00e60c5c818811f0162183c6984225810a027c1588147177906f600491010fa61fac3bf8277013e099c40a82b1037a01e4168880105f60b8c71680b11b4d06f615888150fa61fac3bf8277013e05340de822505a2041c40082e31b4e02b46ad422584ee0b1440082e31b4e025419b8844837b11cc3e987eb0efe09dc04f820b05c20bec16881132272019c33c8225037a2112133c00922021fac01284fd235a0b5c03c8319063606b40bd84d509fa002488087d30efe09dc6744091803a35fc6ff8c931bfa0244001c095066a013400683870006187a127c025049e02b405b8d78849f2edc68a424d9c0e138c6f1424987c6013431941bd8b8202543ae416d8956054e2049058824b13f41c38de880e716fc126824f09c63742028c0731a2d012e6508dc501f234aa011c01d1d0e378c6608e9b1b2a3a647278153009a00340318387066a187a004c02309fa2754004403d8fee06e4426403983721fdc1da87f0801300f40de82e90096008c01784fd10c2217c3dc84ab001220540288125100206e4157854b0b02155c29b87310b0e1a54360816d0fa641c41248039034e0bfc0ab8bca84930a6c0cb8f7709a505b60b38291034d0496130802280a305b401e81bd05d21ee40048815005e2184025885f0956008c27e854b04c220040dc85810aae14dc2e7872b0e62161c38b86c100a2060426684d30b4a0e847bb8827024a0b842fb82bb089e1634422836109d50496124812480a3010c0bf80508493062c0c08cc9099a134c18082ff0b4e3ddc1338e24824b304c0c08e7280a32f6c60a8c0f1822137417f8124801300f40de82e90f72012c42f802f10c21d8401182f3052a20040dc8249055e2f6c5d38c17182a3044607805109ba0f8c09281210011092601e81bd004613f41248181052a152c26684d30b0e173c17b85a71eee0cac133c0cd04d5092601e81bd00460a5427e854b0b0e319417b83250656099c16b84971f0d06f6103804b004600f401784fd13aa1d84430885f102a152c10187b9056a133414485a70b3e01ec1638801037209241868187033a09b401c8eed019a03240de430d855e2f6c5d38c1509ba0f8c60f8575183204941c18053077e0b9c17283f2856b13f401e802313aa012c10187b910be00bc430817d03260abc0dc826110010a262f884fd007a008c4ea88150096080c3dc802f10c2152c42f85af099a1694231884f090620cc1da824903722004339825da2a2086a124cc17030e10d210dc26105bd07e616e8078837f086c7cc41bd9a5e042c3ce40399d0a138c7604023807a13f401180391e7e05f4124417185ea18f2077c2fb18d500e6011803d005e13f40bd803901de05c40fc8507051219fc0df819104ba06f415782b503961e843d1830d0f490ad65fc84e317e50abe60a84e31801097628387fd0fce204442e87b503720b8c60941f9807a16bc077802302e2152c01791510ce613f401c817b037e06440fc82af010a051c12e88110f321dec5d0812d177109760de82b509c630545fc825d177d0ad66008bf3177609760e58ba10f0107e601e84fd01de008c0b8854b0ce606fc0c884cd0b4a169c16385f108c616bc0179151007221843dc88150f3a213c3028857055620cc01d83b5176106fe0b8803d004600e40bd84fd0bca1fac42f87d3102a09d460284e3185905c601181618d0a46b2077c203004500e627e803902d2154c6c98d6f033a169c2cf8f9902e100e60bd802f09fa064c0ce80390cfe19cc3f588610f72200442f80290a0e))) (q (q (ReplayFast.packedGroup 6 0x51c16d84730fea09340a382db029a11cc08980830556019c094800309fa0d6430185d90eda201c40788050a0a0d14401903d07fa00941d6424d8342085c16981a10dc60a3c8ca831b02fa1d0a0e0c0030a0a13fc41140e180061e6427f87968013002430a81488013185423684630b52168466f80a103aa053416b825d2271000e00480e110ae000c0e0884f03aa093c126814908da0b5c66f8463227202842d085a904bb19cc2a38019051e0bdc135424d8efe075441e822502160934097879c844b0754112424f8efe215c0ea883d102a053409b824d044b021c1128088849b042c69e806f0f3908962368bea838303840e0879d00060024112824d05b633ec2a38019051e003a126c0e10012000c0e0879d10ae093403c82d71f9109360048003029a081c0018009029a094c07081c10f3a000c004814d05ae089400c82f7002a0c92112c79d0ce60b4486941c181c2327c07080030efe002442b812f01e605240e083b5106608946e3824d0ce620040dc87b905b2155435a424d81e61dfc3e9808500da3452112c77f10ae04bc079814901ca200433987d3010a01b469e41c181e6374c0729031100219cc0424029840605aa001c0e1005200240018833193e07544278857076a181440a82530f7233f401d83230f3906de2468ccc800700240708857005207542d8800309fa11d40db81c1091a10fc357842706e60f3c63585670be616041898fc8838300a411281b788ea15341eb402981c2002400184fd107a1b1c0db80290006070407080092356215a112c00307f2070666683728053218441981c10aae33341b9837910be173423284ab109e17f420283b50a6a1cac39786f10dd209341e2822506720d142b6885b099616947c584ad00520bd467d424d99fa0f0c20d4225878a0ce42af41c19986414c1bc41b781c21b1c430883d0152000c27e847b036e0de442f8441087e119422184ab109e1014112824d10660ed40e8845709b6137c2ac855b0e061c1439086e70412093c2f3854b0381093e1bc84310afe16041f58f791ef60f141e3834510b6134c0be8de51816365c02688c0849b038441e81b700060de4232884f080a08941b984fd04930fe42a6857e844b0384001837908ca213c363886110be12ac21f837308f6155c2fb81d110660fe4091854d07ae06f478185f108f212d4162879d1f3e200410480e521a2386c3dc41d1876a43a422b41bd8696048a0dbc009000613f40db8567008b172c25784f50b5e31ac857854b1e7e15fc2c0817f072a0ffc02283cd0326461406e80db2116041c0a541b788f603843638861107a002442b800306b6216c253856703a221140de8403036e20020e8c85b107a0dbc413835706863d2c76a85311e8106f61ad8845080606f43f584b11f9106f62e08213206906de33982610fa61fac10585c12069038600184fd0e71002600184fd0e72000c27e8009036e1ee40de822503a2213c233805b08c60dc42d483fd01c20b1a0e8c4fd000600240db87b9037a074411288150ce61f4c684886103663e3c130854b108a1fac85a885a844b0aac4198d0910c220040dc8615109e0ed466681b31f1e11ec2a5884506120d7442d41d182e246020dec567001106de004800309fa153c0d9c5671f1e15fc1fe8370804f46b4011c2f500310026004800306f20dcc27e86c705560ff40118207004e0fd4244825f08e6127c1ac855f028d009e011820700b6213c155883310c20ed442f84ab07fa1fac2df8a510aae0cdc1fa825f0a6a0bec41e872b2142101410487208013000c1bc83730d8e0ff400487b900b6213c155883310c20ed41308801037237bc072879d08e60fd2011c3fd20a217b41fa4009840640a471d4003804646cc004800300460a4440a82d3001f0bdc6904009804646cc1a380030ce600240078023236620041488217229a1ee442f802509fa06cc017816710c206bc09e81b903ee1e7401382ab007620ca0d9c00f10be002401284fd10b614040de4023800619cc27e8023223e2002011c0030342008c84b8814834319cc2a380188047003c0bd80030ce600a400482fd05f6068484b87eb05c609340d982a50efe06dc01184e31b5e025405888451c6a0cdc0a641b780060a94004802509fa059c119885b0a02209c1d5814d02162f9c3ce41b38006003c0bd8009004a13f40d5816703650686001800f09fa447c42f400f800613f400782a71f11003e26a80030ce6002401284fd1002003c3f5856709ee06dc0e880190f72141c40a82e30a8221840dc8ccb001a013476581a11d9107460b1914d030a07620dbc5a30b4e13ca016c1632345003e33988010522085c0bc914d09ee3ae40d681ab0f72155c25184b303ee055c4308bcb03723b34348400389fa4404001800f102a0a5401685d305ee30da016c009220200b43dc87d30006003c40a82f31002083414a802509fa217c10381af02ae05ac017916310c2155c25581b905ee386c29b8d210e561cc416b86a10d2a1e7411380f903a500b6880800f04a62052007c0092202009427e800f0406153c174885b0b02159c016885e801f000c27e8bff2202217c00780092202009427e81b390b600b62808c28801f440442f87b905fa000c25b85af005e152c430800f03ee00b40dc880104ba0b02016c009004e00b41c38edc805b00342848d390e4a) (ReplayFast.packedGroup 6 0xc0e19c842285d309343e4813f00aa022c03a8067000641ec3d7815b109216bc01791510fee1764808424d83aa0154004807f0f2604fc00186030bb2202c1548d8483633b4c3f08229044e0a0c106880b05e61fda09fc0090362050409f90c5000506c602a808b03aa002400183031c5d0156126835d08ca000c09481d5004a185402a81b10c021f2c41b883f105a1e543d8840300ee3f1c17441b18c2a000c00481b1218902ae30180aa80ab094c0a582dd11d500960ee8415000613f4155854d00aa0fe41b8836f004a140c1cac601103d0dbe2d285a1219d0d760018e2f049a00240018303828a1f7a174c03b00ee0412126c10b049a0c4c3c942678c0218543e5424d8216000c12686010c2a1e52126cd2f04ce0ba41268531000617643008465060631d42b38d2f04a60de40dd861510a61ec427181b918c61fe4130817a849b0934001430380120aa40f842e984ba000c30a8dbc85cf080c17442b584a641cc103816b1a4601ca126c6010c2a0c0a112c5f10b52118a0fcc55105cd01e6202806f083900e60558d091025002601c800900f22fac239800307da431203cc009007207e4001807905ae0ad201cc00903f2000c01c8225049a1e0c69786030f7e094c3cf81710f7a06e43e8802f1a121f3427f87ce849b000c0048039044a180c1878789049a34ba187c2d313da0682126c6730fda09340178169102606e43d2424d8ce61fb401680ab049a34240dc881280730024001830f007219cc3638603005a09341f683198f12204c405880501721fb2162c40d0fd909361f687a4817306e412640ab8006203c27f8810807300e418781f90012000c04287cd063213fc68487ce80730c3c0fc8009005e00e40428318807300e42a5802f061e00240018169017202ac70f854b000611bc31b8e10815719cc00482c50f521edc3b287a3076a03946e9812f025a1ec405587a4858b19cc00482c506ba00ec1b7876b0ffe0ed4656812f025a1fe405587ec86df002407281b919121df4097812d060602ac409435d8fe206e441842c58ce609343f8877101ca371c097812d105a02ac402424d8076334464783b501ca1ffa05cc6730eea1e4c41587af007600f4651812f025a211c40580ab88de18da01cc02f061e07e40048087063219cc0b480390f261ebc01e8d2e807300240fc830f010e0c6433980390ec61e1c3c6879b0f020ed40dc8d531c4e02ac05c8d9f1d860a4404f40398ce600246978267058a00e441d88310ffe1edc037803b01ca317a01cc6730072093218cc7c90f061f0c3e883b504cd0c3e1878318837b0fe40de4319855607e41b787ca861f0c64155830f02460d2c2a683d708ea021c27e857f00120c4c1ae436f8c02000a1aec56701c10c3e18780028633000c15583f9061f18041874313993a349a187c003103e140c282885310a207ee0b38f3e83f3087c004800303f607540fc80f3010a099c18782c50a9a0b9c1ea87790a0a1dba187c21f03f203cc042800900da349a186c6030d8e204a181c00310aa00bc684885109fe214a162c0030eea1dc41da877d005e0c32133d031061e374c07d8c9a83f307ec004800303f20b14142876308ee09620fcc1fb0012000c18181f902161d8c30187890c021e54237826702321fd401980a100e60a545de41f983f60c0c2a582e7005e07542d8821f0012000c27e808508ee07e412c91510512180c30087a50eda202c3f68813101a0ed40dc82ff04be389c6f78033014220240758c171b3e0254338430383f60024001830308ee09640a185050c061804401864310190c0e00184fd062507ee10f8009000613f4044810b03f60c0c189c79701c214143c586030c021e243ca82070fe50c363bc8d0909fe1dea181c009062507ee10f80090112042c3b98003005e07ec18685031a4e0c0a0fdc10b043e09cc0fd82c5050a350c17987630efa1d946e6876a861b000c10f80090112042c27e830d0627087c044810b0ee6349a187d0311a490c362a5878b0c0618043c490210f290c0e3cc878f215e39f479f42ff869a1b3436b42e788ea0d3c1ec42b3869a011a133c46f0c8d09361da87a8801300240a681710012053412980190292003e16b800e80bb180442840258c02214a004c0250012000c155824d00ba051c133802920f60acc16882b50c06203c40284ff10223424301880b101e1e943f6881302b6181a172c2c50ece0b1414387be858b0a0c142876c856701740a38473004a44e413385b11b0615bc2a1824d005241ec00182b3056b180c3df42b38006180c40787a51026056c4f7426780ba051c126802504ce05ac157c2dd1c75099e02e824d0556009400480030c061b1c13342898c062012133c1d91016203c40288130f4a1efc0ad918c84bb180c00141438c06203a02ec24d004a000c27e82fd04a6050c0b58085040e09741598e5f0c7a0bcc2d48319035e00cc1fe81fb00ba39043b941fb83f61d9c13c876883f70a1413f87ba80bb35846a28d571a9e01740fd425d84a6006412e85ef001f0a54007425d840e0094126825302d613f48288033052a06ba126c4fd0b5e152c126825304ce097400c42678c7a0b2c18d8f810b0d09762a585af18ca125424b80490d0d09362a5802f0b5e0aac0048003028e11cc68885f305ba180c40587ed100a204c3d283b503723b82012c24d029a)) (q (ReplayFast.packedGroup 6 0xd2000c1210001181e2a586068273153409c4775852a0d8a3b8c4b310c91dbe0068d388cff148c33f476988de10ba030c12100c11d962f68e7885cb0b947764611a19618423b1c997226a278a1e5c47109410c3e1e5830f1e751d866a68f0e8ebf11bc24d455d894a13fc2ae475da2223d9a3abc46d22b11d0e2a78e8c8e7309ec17187308e67159c258455d8aba3bd2307c2d70c1d1cc6109803685df1494177472f82f23e721efc55507bd1c961a2855d1f591c5e237901e8e1b16c4375455d8aba1bca382c4a50a02139a374c345080601bc33b46d386c23cf2187c30f1ea91b3e03b842281ff01dc07f46cd897e0ec436641c38b9e070a313c475084d0c0e313830318f91b3610682268d6b152c26643a381ca04b41718fdb07460af2356c3b5110a14d2350c4a509ad0a3e17b828e8d230d54213468f859638f2346c2130d051a160ad86798e2a1a7c061d0df097d007e00f801d01850a7e14f8cec8ce302c45d9456f8ade17ca323c06d00e2241a25cc4a50b7a16521a5c20d09710bbe1a582ee8c6713fc68346278606362c0e68d9a8c3f27144dd8345137906f60de861f00de01dc443461f917e01b44eb460f852e36fa304c5650961181e28f84cc8bb30bec2fe45698a6e385415d45478bda081c82745458aca034a2a0d0dd218627a2284c2a51e0113ce30084550bb513ae2a68f7289c315942fd44d7868a12f222ac5bb08aa135c51a84b10c062aba26bc4550b7216ec2da8f8f0bf628b417b860315450a4e10b829322350ade7828ec7056e381222ac56708a90c9616c816300f50a3e16982170dc60a3c805832489070bdc19b44558b7216dc2dd8a3716622c742448c6508a3180c559444f80de01c447243e387c6337465e81c719a911062f7832484d716842d4826a887f16bc68e430f87960e2c62440b381660c3a15fc20d02b60afc0dc854501f2089a21ac4111a95107e03b862f08450fce2d9914087db1414262433d85a216c419e43e387c63aec0e58e6687c707340e48e5c843308648b8411b823607a436943cf8136405c5a44397872e380a1e6c2f9059a1d5a1e5c3cb18820e147a243cb86fa0e0462b43c7810e3f521e2c8cb0c0a22c21d5c6011b9d0d768499094864f41144c243198c0a26120f8c1f10e190c3e5f78e31016a361a181c3030396071c63f430398f607246c642e985d20c0c46c807111a50c0e036806f12890ba643b886300ee21ca15ac40903a10abe5fd8d6a84cf099c6b883c118e1099e1e183bd18dd09968c78b96839f00a40f041bd90da24a403888e881c3325c69b404581ca3f0a01ec38506fa310a01cc3891ea900963018811001306cc02240038072000c01e82e71d0603840e78009007209340de8025007a000c301830d100a1e241da803b19f909762558d0c84b3180c40841f58aae0fac52841b38a9606ca070c0390a9613f40e780e1036712bc2b385cb036613ca070c003007a180c07041cf800600f486241b185564312022c4af0ace33342e5804509e503868a28002807b00f410380090552000c2ec8cd2807b081c00482a904a6000c04886010f620bdc0a2832a8073002400184fd007a141427f81f504ba00e43d287a70f6a0aa41038031035a06bc0bc81a102d500e60fa80e1043e05ac01e815b04ba002401280030a0a13fc27e81b11022200c01c8031094e073c139829b0fb2082c85690c5067245aa0e7c1ab02f207043ec81cf1cda16ec22a8d0e836307d4070821f02d600f40ad80030a0a009400484fd0552081c0d782ad19b600c422a81b11a12348c41287db036f129c2dd8d0e81c30974001803d0a0a002427e80e10362200c3e0830f03420a8c1f6820702f203440d640e184ba07d400484fd006203840b587bf0552081c0d740e184ba00240128003007a07d427f84510ce60a9407088111a1203bc10b8c8102f2174c0558fdd055606da070c009054a00c4001803d09fe009427e830f03420fb4103863b00ce020403e8129035a05e4070882f10720d142028676849b11cc0a0864283eb09740fa4075810601d20fac2530a9e000c01e850509fa200c1019051218900f60018143007a002400184fd04a60aa4103816b035e00c40d882b5028a017201ec009007a050c00141cf992637ac0e581c91bba05f46fb41c1850609e43ec413f82f206b2055c3190f4901d616d805588ee044a012c02500aa097430a880a80ab000c8628025804a002401ec3270341009602a813f049a00f4045846d08c616942d0811105a2096403a800309fa00940e080ab0ace31ac27a817905f50706045846d02220b4423185a50802096403a806706720d64266815704ce070435286f5083e26da0e0c229044e0a0c10687ec8157000c27e84cb015506c600181c11042140c42c403d80aa093404580670012000c27e87c9007a055c0d886a50dea073c0e990af1096140c40e803122d638ba0e9c16b00520aba0e7c83500ce0c0a01ec7c900aa019c00182e903620ba4126883500061a8c38c803d109213fc4258d09109a38bc72582ab105500f634e86b70d461cb434982e90f920154126808b027e01d483d87af0ebe13f42d7802f099a21348a8803d09461fdc6ec8e1d03a6073c72c853720e2048439d804f03ea099434b42e98f920154126808b027e01d483d87af106a019c27e815b05d2212435284d30dea) (ReplayFast.packedGroup 6 0x173c14747718aaa078226dc1790ee112b6256871c81d73edc0758816840b167c83a40eb81d6112c41082051a122074666847b0ace12c426d8ad515ae28441da84a7042616ec063840915a237d441144db8006136a3f9c2130b761c8226dc5cb0fe62092102c81d10421b1c40c840510562bdc57a84a7105e13f441a855709b612c41028a1d12f2084c75e840c906b129c1da81d1111211ec3958c65143a084c2df8720905f129c2028345191a1fcc38985b50b9e18fc1098a1c905710141a2882b09fe2bcc253882f0aae12c450c82130b763152417c3b5068a2224873872a9057101487a834515e612942db855d0db2180456e821315da120c50d48238c022b4a3ffc60314fd112e4018603104d0ae625383b5080a0d142258fad18aa1bcc15c8f308d330ed434c40eb94ba295452c8a63068a10140758a61076a1ffc52f8ccd08f63efa3ffc3450aba13fc52b85cd0fe503ae52a85650c02296c7c78a570aba342452f40e981d203ac7f647f3876a0d141f490bf0d311fc62ab8f8e8f432bc43008ae88f2f180452d478f8b7a129483444539e9a3d0c2298e0e8c3f27244de89c70c3e27142ae89be88bb190422e475b95ae4094578473588ce121c2d2845c8e1723840ad891c8e0f121c2fc46f1868a29ea35fc14b1dcd1aee2a191608d6b0bdc6e046ad810219d234ac695116e09ec50e469584fa0a1c44743d38a9a0f4a333d03313cd198e1fe851f040e1a1a31cc5a11c81178e04185e287e7020c16d822d0b5208da121c54f07e5090612182411b310e661cc8e9e8c6b0d0c877462f80ce10ba314c7130e3a1adc34a86a7057d01162048044807b00f462c8f471ead0a8e169808105463f540d0403d9b7200f462545e388ee10ba028c5cf00a1178603787448b8f173486040fb841a1a7c804868302ae128c35a405193ce0be4270404b80a2012c07d80f51915148e07b8000865b17ac19644ad8d2a2f2a01cc37f007112067a48f5906fa3d9222cc6cf00ee1df2227ccf91e9e0f0479c444b876a3be2224c54f20a1107e2048a96807f004c07c803e874b0ff41d243e583b21eb21eecfd90bb50f4e2d8905e84e309c414b80a0873309146da436584c605ea1a3c41508910c6e79386351d290c0618d82fb042e173c13642eb85b2058c11e42e388e2377a167c2910eb50a761a28feb09ad09be03b8403068a210a0b9c40901ca1ab209dc501094a3462095c41322f503fe16e879c81cf16842fc4041881211f40b9401785ba12b43f98365002e42c425687f305ba1e3c00b836502760d1c16782d50be203fc5388b3301ca04ac14090c3119617540208b13219201dc14e86bb0d7e1bc4334870708420f7413783390782039c581429d81ca403c17083010bfa3f6c23d90eb0cc504ae2f8812b053a019c2f0429d966604ce07290110d3a1a9435b8669201e0c1c7ed412b9666039420c8077229618e434e86a5147e3eec35b86690baa04ca07fc60506c9010614d83990c35005e1b286050f1e12b416e85f1059e0b641a382e30b8e0d9409d82d5038a005c4988b0f14da43fc57080411c12231a020c2810f2e0f4c59740178be20b8c00b8e091202299c03b814f011a226c140812d1a660a744fb82ea802f005c49280411c1221a4140862e80833824750401781ca005c020806d1c1222ea020c639144e0a7c45d82810f41005e0728431080a01dc83b80ff229604ac34e86a51f7619a437a826f08b20f7421083e50782005c02084810e1618a21e9c3d30a460ce42f18273083d0d967ae87f305aa205208ec11d1f950b8e39a8411008e0d94225413b895a1e3c16c82dd059e0b5409d82e3089e1814472444f85b20b7416a82cf0f1e04ec17184ad089e18144d1444f85b20b7416a82cf0f1e04ec17184ad01ca1ffa171c9af11be03944cf413b8fe212b43c782dd05b20b3c16a85f105c611ec227813b1046237c4cf8cf30ccd208e302844e8277171c208813a889f26c44728cf3029e220c0968dd485c71fc487f84ad0f1e0b6416e8347059e0b542f89049089e208c41589b11346278417189c2905718144d789a721c226aa411c9e50c0a26ca227c41106e6112a171c9d3080a0d0c22c87030e121bc4360842105c6113c14f89988a3317c42f783d6868f0b543f98519102a12b43f98519068d18e676b8fcf05c504ce807813305c22ccc8648e3e8bc318e4589413b8bc204ec224466790fe04bc333481f8c0a2b823ffc60513c1146628c87348ffb1d54808461b86e6186a1ccc0470c36052c1cc91728fef00c48b947f385aa12b486247f1895a0b6416a8f32889f274c22788828fcf12242ec47e189121eea3dec7bd05062002256c4890be20b7416a84ad0f7503fe072914b1f5203fa256c2d5059e12243f091890fb612b47b884468fc312242f890188fbf262c477807713e91f6e17d83368f9f03e40004667935e21fc33389aa8f93104436b47bb828e12723dac603126518be3178fca8f434044096915a809f013c7b1806f00da276a027c8c310e201dc4454041809e0102171c2e305791e7e69f91531b111e6610686448f2f0d0c20f479387f6161a3c7c5f119bd1e360c481d88897171c2f0813b08951e1e8bc89d1152609d451247819ef635623bec11d044d1dee2b282108e7f152c82740098a1600220d9c50b036500f61c1803c8243143c39f4035896e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239439988e5042e174c14881790a2a13dc640911b0ace13d427585a510b223a486248598102390442c44f7842e0a442e9817904da14542b38ccd09ee383405048e98a2a00c48b582ab06b123960d088e491cf100c87a48e58ce603ba470c50718d5236628383368b270b6c8964037812a164c01b441f883e2a5246bc339219922de05288b691a72a9c3a28a9a85e311dc17848c785ae423a45fc14108e638da45dc3391f0922de13f9122916b100c75348b3828a28f244dc2d50402112a447c34d1611079e0f38f9a875b0d641d6488b891a1762443c25f23161a540a345378a6a14dc1da81b9149922160c983ac90ef12ac1da853a90e7122c2ec486d8b76415a423c5b7108d21a62028bdc90b30a9442c486590ca09e413e89b490cb2824141899a90c7081c0bd81ac90bb16a4740428784fe0a1c4784859806202040a580de90ab180447d485392ba056c54d484985ea31aa29dc2130a75211e2dc85bb1461209601d8824907309f413f88ac851b01dc1464653842606e47da450982ce1422092c1250ca630f41c48c46906b44fc61883871e1d20be13e827f115520a630189b2904b01bc6394823841a1212410c2cb1325207e13c827d136510fe16e843e8fe716e42db89dc8fdf16e42db8603155109c6301860112c509a62e7827104d11e9e30089b086270c4c48647a1869e46923cbc34d006232fa3c9c4731f45134e2518f0c899f059c03d445b899e134c2d2845a8efb0b6c6c1470b80620a6c0d7470792c600ec54646b58956074234ac3fd06f2421232cc5ef0b0116562f385868af316e415c44938bda124c2bf44eb86e213da224c2030891138614b86b489730a6c018814122e5121620180770efa107222dc5ed084d112e154882887971014894901086d7158c32c43478a9a1e4a169c14510450aee242834685470fec1e542a18a9a239a0dbc2130372116a075cfb701d5040e5e084e081d7209c2258171020606dc07581d5105d06de0818821089606dc150823f0c1212c42ab877505460a3c072860112e620e44e18aed094a083470d42a3889620d425882f701d616c423b82d70ade4032150d199089506de3cb81039042112c42487ef020606dc150869518c90a8607582a10fe60b4c151821302b609e411186330d3a1adc15d85cb0ace31ac38382e122922b92169cd090546084c0ad82790c660aee0958ae2854704ac4e042a18b6211bc19087a0836f1fbc42480eb0b62112c237832104be20840db86090f160aac3d3881b102e212c41241b7904221243f7810301d616c4225846f0642097c68282a105461b1c0db80e5057610244df8add02b609e41b542bb81ca084c40f85950fa22bcc0ad82790c6506de47089190e16247c20481b6854734144c788f3142608340ad8409103e286425290a68543250c46b896f129608342048279103e12e44ba410381d616c4225846f04be0b4c151828f09d640cc08187f3054204ac56c42a18b6211bc190828f0f42097c6828847037204ac10988b304fe0a845718c6b05c200dc2bc82ba85430b4c27f85db0e9a1ae415d82e10541211e2d8846f05a640cc0958ae48fe704ac50a47a1825625c2081c5b106420a3c68287f310a6211c48c8acb15ba039420687a1076a100408148478426102442380e5103e21542cac4a70372165242ac8b515e609fc25284ff1ae9211e48b8847123d14ee0dc853a90a71e2c5098a0f1436212e07284090f411fce46b896f12da25dc4a580e508123dbc25387f30e05212602f844a908f3db4206483b8b62455a411c2a90655116e1da840901ca3dd422d46678e8616c423b8666903f03946668c6b08f60b847e144b98b72083425284ff09712076200916c8203040422d47a1910a10322cace910b291dc62e6848b0bf9199e16886668d2b121c40e4693881241321e1c69517862a121e0c03303510ef61e083c3077e0ef467043c39e120f0c67243c199ce3c5c1e08f0a8c6f0bdc283405585ae0152317c083059d12e625c86d90d4e0ce431790108c473694715461f85ba1dc2307c033035503ae07581710c1d187601d8cae8c1f3edc22543638252041215fc47305a23604819803484df0be419b411781da0a046e440eb9f6e03ac08b826f15ae207c411426f81d6045c2358cdf01d6045c13786c708d615344238637103e1fbc307861d15be2bdc49089c90806129c10680770c461d1413986f30dda1bdc34986b70c7e1a9c15f85c112f20d8c50e461d8c022b6c57689c3080616e4253820d216e187436a460f81d6045c40f87a084df03ac08b846b108e153416b85f30d8e1acc40f87ef0c1e180457b826f12f1183e576897304df06e45c04117903203ac232883b0d8e045c42387ef0f42212411f82f7051e31ac30f820d04de18045668adb0aba20e208bc0eb022e03ac42386c70c2a0b5c23687ef1096212417b828f0c1e44e2424c85315be2bdc4248a1d0806129c37a82130b821b52429c601159a2b6c5768a17145e100c253884d84263152425c6150f4121265678fad15bd09be5678adf15ea24842de84a504dd211e41d882a908706e42b4483b8c2a03aa2b0c66f0ac1207e2438eb281d73edc0754395903e29fa075c0eb104e0aac1ca483995d61ccc50b48358c02246a417c60115c11ace10186b2905720ac542860515dd20ae3018601150112b62568dda851f) (ReplayFast.packedGroup 6 0xb4308800b000616ec04985da80d3002c03480e30232180c2dd80030bae2a6c4ae88a304fe176c3a687291ec23e3c2ab910b037219cc5244119805a01a2071c0690c06002c071827f04be0eaa071c02d0b76002c0018119024e038c00185bb0bb61d3435c8715191a0ce43e4860101d624344b187fb151a0f4c8ba82cd155e194c52741278006002c2dd85db0e9a1c542f18c4f0672323484941198bb61d3438a80e305e21abc64683390f9214ac68186010e0e2432071c25f212501a62dd80030c22176c3a6869f00d2038c3018a9b12ba1c3c4d540e380d218440058603000616ec2ed874d0d3e038c4d9813100ce046484940e3800616ec2ed874d0d3e1c542eb8c8d06721f2407187a70e1e04c443a806d11a9038e3e484110d3e08b403381311e6501a600180690c0616ec30885db0e9a1a7c38a8a9b1356228c6ed811b02ae241c30f8a870ff629ec0c685d71ec101a630180030b7618442ed874d0d3e1c542eb82b1001601a43a180e310fe227c455820b0ff6129c646868311420ce423a8f2e81c716ec30885db0e9a1a7c04989b30236243a049c0170e9a1c546ed81570eb101a6001860e8017002c00dc6031025002e30187d900363ff400580030bae024c308806904fe0f0c0fd86fb0e3e228c45688a509560d8427482451a75024e00d86011ffa002c00185db0e9a1a7c377809314fa2a544528aa50fc602f455389ad0a96059c032855911762422049c0031ffa176c3a586f90d521d44391874d0dde006c005809303f6038c2018ef50672049c0b38558824f03ac851836681c7228c54e816f14f5024e7fe85db0e96175c15889170125006e3ec8ffd0016006c139861104fe07ec29588a3075622b445284030956038c417816702723e4c19c884d1131038e2ae83450672049a00dc0030bae006c0fd851b0c4d006e00d8808817b082c88a401b80063ff42ed874b001602f4403874d0dde3bd419c852b0272038c00d83aa8273152c7be40e3a20e1d2c37c80951a760d6c3a686ef0bc214ac3a280671dea0ce420186830d1a082407188f3046e08ec849819707fa0e9a071c2db059a23fa05ec0030bae0ac40718403017a22b4830887e81c70ac445180bd8a56246a049c5d7056222dc45188ad10fe100c83040698dde1c547fe800304e618440fd806913fe22345008a0908061784255868302ea082409e815702ce1d24503406984e61c5441c827f0956228c45284030d1a22647c9815702ce1d2441740658b661df200dc8a3115619bc15588a08017000c48c88470c06002c505887d158a22bc555827f0bb61d443a587230d521be400d8a8306c200dc21d843d05c2163c23d8cb509cd006e29580a51b85002e30086031232002c139861108fe2814443827700360a1c503401b941228044fd8361111a211c001801b06723234389871b0df21b841c8839307d602d422d401b8c2209cc00183f302ea006c38f871500ca323200dc94900d228044fd83610956223413984e909ce156c032801b191a1b7438d83930cd202ec05e810480d300ec09c406593f60d0409c401b8fae1c546ed8c8d0676055c00d815902a23e4c33e89f10c16102c034809301c60854032428782ce0a1a23fc6030891116e21e847b0ebd112613f876c8017180c48c88470006175c2ed87510dbe1c8c005844914122804255854b0a42116c1ba89fb03ea0d8419c8f131efa0ac2224c00b0006246442385db0ea21c8c36f86010c06175c224854b0a420dd423f8339069e18dc03a8167005a3ac4251888f0e1a0b34482891f03ea2a444b389110db600ec66a491f92be2a24484891d149507d61b0839103ea139a482c95914f22414523891d807606e466a488f90562a948768aba8c6f000c00585d70a42189e1588f2288ff211c30185db089214842a58f7d08fd15662908b0888ff1d3434f85d705621484584815706ea407478989a7136a0d844d644498a4a116a005c0031232211c2ed874d0e2a1804301800b140a281c646833910ca27ec3fd8139827227f2005c0031232211c2ed874d0e2a156431380eb06ce323419c800a86cf176c3a586f90d521d44391860311562a9c560816f812a0d84255843d09ce00dc23d8d288017000c48c88470bb61d2c37c86a90ea21c8c3a687150c02180c6ed8c8d0ff60cec00d8449094e002c09c8a8880170d9c1b084e9004205bc005812782722282005c095006e10ec21e840b0812049c005847e8c4f1d2c37c874d0e2a180430185d71056424c4548aa5157632343fd809506c20ce4546843b0802189a2acc8470bb6156431b888780ea14ac443486586f20e9231bc5d70562183e2958f228ab31d3434f87150c02180c2eb909311522a9455d852b094e323404a83d506722a342ac890d02363ccc01689630076028c643455988ee178c31b89b088b70d3465f845b032e3c8a1b3c4ab0ab20d9c27342878a4205ec30741758bae0a1c0ba46378e9a1a7c3a58f2f20b112a61b08ede889304e454842778a9e0b64386405385ea18da01fc053007d07ce28f888e831b14ac224411b84ee063202cc059023500160f98004877321941dc433b867612a425e491b812a028c6d6491983f6175c15886110006245e28a8f229203180c4d448fb88f2231a479c4a70806410488648e98aa21332472c54f0e1921661ac83a889ef16a48bd41fb83f6)) (q (ReplayFast.packedGroup 6 0x2d0429a43898a5a0a621c2c8d1118a233445c88e711850df63008a1e86cf1e7c05b80b11a250d8e1a982cc855f3bf470c8ee51e6a35dc3e78d0284cf099c1578d6885770aec4c4434f984e3bec1c28ef6869332143388cae859b0b341a483890716316a1a4cc57071a3d92199c51506ed0cbe8a98bd485ff025418142f188de3e5a171c2e309be138c78a42e39d1e137474b403d807a03aa166cf491e8a0e3c62042bb92fa09dc4c341258d7a376a01ec12500790ace7ad8f510a623b7a150c835054108de3b082371aa230c2150cc351e420e14789428f812a2902143cb0d012a28aa0d0c28f034109de1a18feb194d091e0dc897c846f347c1be8c2a83eb021c11e41c18b8a0a9c85e41758baa027415d4169828e190a0acc5b70b722aa2087c1790ace145427540d1951a0d1454c40bd85b61fd2005c00b1c2d01e61418a008017180c40986030015016e46b8c52801701e400582372189002e02d80790006034421a800b0556175c0ac85bb0bae176c3a6869f03e9002e005807900b6034421a85af017a15342eb810f22a205a40ba85bb0006175c2ed874d0c023d847998aaf149e148420280fa82d3173443940d1817a016c2a6800305c605a205ec2e7042a01e202dc60300b6002c03c90c5038202f445f80d080b701e402d90c4817b180c12381c1017a201c3d287890f7e022c03b8c730076201205ec0bd00f1091e8628079117e002a0e0c6030381085600b81cf8a9e073a0e0c00300f2431410a82e7038109162d78d828383070411bc5cd091219cc2ec41c18b76203c40387bf100a07042b041cf839e077a116c3410de1085686280790a9e005c386416f950e314c54541698bae18048498f3312c615047e841598c02150203cc60300f10546152865a821f050415140e38a96029e2908f1880fb13dc2d5407980fa431400580a700f207ec0b385210d2a1564155835280f3029c03e90c500f2002c356846f010205a4217834f01a1029e6d4807d218a01e40058003014e16ec07185db0e9a1d4434f86df0e4606cc08786ef0a42152c10a815102de431c105823682a326ac54e81590956054210aca7b134e082c0b740e38a421a5426a8024814f202403e800300164314290854b01c616ec2ed874d00120dd4053817b1ebe3d646e18ee51d5a10cc12385330d05043e54a810f135901f640790c500fa20240058003080642945ae80eb067208261fe811880fb01f440341319f72107a03ec07d218a16ec005800308de0204214842f08020ce4098820904260852104c2731f9a1fb2098c80f010216ec237842f0672000c1168c8c81a319cc055407da18a002c00185d700fa034413c881f131a26b4852840316ba269c87a83390f0e0fdc08cc52b0abd034603e8079023226cc4878a9b01a201dc35286f511a50466001807d0b76046407585db0e9a1f8c40341198006431403e818d02321efc253820b0c8a22d442940d19366243c8bb8a9a80fb36a403e407f8a561a5203ed0c50b76000c06880eb0bb61d3438a869f00fa019c104807f101d01f603e81310ff608de15589a8845b1c643a885da81a3002c03c90c508de16ec001818d01a2390421784010672082410ac215101d082610587be81a311bc0338209121e259403e864301a21a9409483490cd2041401d8a8e8413019c237820901a21c6c38e83490cd21a9c09888df128226a4321803b06c5085625386d88413323419c80d188de190c1d280d106f2144c8b541f59ec224348bb8f3282eb09e479941598d3e4152087d177121101fe25387150d063234200833280fb04c44d94079801636f40a0847300f201f408740799b52002c03f85090006002c6de807f02b2398c12685af08e6152c68882ab00f2000c2dd85db0e9a14842a5864102de26b452580fb08c63ee20b7c6ef08063bd4269868282b314242dd824d0b5e398c2a581b3152a26ac53d8d11153a176c52484ab0ea20f7436f872302a3055c0fa83390ab101fe03f800b1b7a396c2dd800300ce01f412685db0e9a1c5434f81311366329c4d3410f85b6043a09cc2db1b6d01fe001800b1b7a396c2dd806700fe01f44d587550261049e23782b2823326b44af8fd1154d038e28f82fe80f3082c03c4093844616342ed40699de6191c451400b8c061f6430188130c06024c071806902ce156419c8eb10b7604640058003024e0ce47c7855702721d342ed82731f261f6a09cc4a30dde1ca415585350e6a04e42118c53121601bc4534139950e0ed454b41278b76175c7b0890d075601bc13f86170845046600580bd84be4312049c60300d2152c04980652189024e00185bb0c22176c3a6869f0bae002c03480930a9616bc8a881190c02236479980bd1151046630180e300ea201a071c5d700d2148400186110c4d024e0b280170eb101e6109899e80d301a404980e3000616ec41785db0e9a1bbc30188ab121e180403c8ab90c2a2ac2071c0690016000c30185bb0892176c3a68715207603ac300880d066e122430783fd065e127a049c09300d2002c07182a10286000c01a811904fa09fc43a8899114206e41a283ab0fe23e3208cc5bb0006158414440e3800616ec30885db0e9a1a7c2eb82b100d2046430180e28233000c2dd85db0e9a1c5481d860f01d5024e301809300d200b400185bb105e176c3a6869f01c722ac05e89b28127) (ReplayFast.packedGroup 6 0x108c7ca412b88de108c07583771af615ec18240c98ce600e415380a50522068415280c9020218540a783c505fe35048588137195e34f401d843a82031b1c1d386c7020224fc0b4892c82030bfc096812b07222c444be8af914d23ecc1da80e5007604020b4c12b11fa24f4491893b125e240c49985bf057104ae0378c73027a00ec1d240c980720a9c052829103420a9406488b10c0a232c363812b074d032614882a50146068415280c9015a05a40cb814f0d9505a633a81a1054a053c15386c7052200e40708137036e17c411d85a9085600e40b441b7885e00e414882a703421b1c0708137054a053c0b4c16900060cbc6588d891c860e848c183bf1c8905a601986ca81930a9414880a305220684363812b00720a9c06480e192d624545068a93155a294c55b81b71591032605280ad054a0a9c01c81a108de05a40758377028e0324070893d0a0224ea070c46f02d203ac096834903760dfc0704349886606ec1c38b9c819300cc19740a5854a059c2ac80a5046203243fa40a58522059c75880ad054a02942d384a306da0a9c01c81a1043208ec2f88349069e21ec44b88b1119e231446188d1113a16fc201821320d237821a7c36d0ab20bfc1a7814f026e34f46578e211c52091c0e5847e869f051c2198003065d0d266f88eb085ff25ac48a8a93104a2a82147c28f164d0aee49d8ac314822cd41d18a7284a323f44978739120508ae59e8ac6815b02b40cf840e815b148429580eb015a1b1c0cf819909fa0a9c01c822b06a20fcc0339121057508ae14880ad208600e4153822b0462068c0cf8199054a06840418349029e11d417f814f08ea094418c434988de0b1c182c0671976364409e4251829e0d22056c02d05221b1c1528251013e0a440cc8039054e0a9427e81a30a4214ac07583f3015a173418282db0476395c42e430580720a9c0d081a3054a0c140a786cb07890c161488039054e0a9427e81a30a4214ac07583f3015a066410c85cd03421f9a056c3511ada31041c280ad014a36ea128c291054a094404f852b0822171a17fc6051195094603a85210332086436381a3054a0a9c1488039034209440a786750726028c36542518256066410c86c700720a9c29082a507260a4429580eb0346067c0d08639014a0dd436585d905fe3f8417d834f060a0942089c47302250f1e2f8849c859f1294202844885270a4415380390342141c6f341fb807206843ce877f10021fac40a83a3109d04f64b5895710f6254446e83a3130503262128086807300b406481fb052600e40b38291099e17c410b813d1f260684758916704ed0a4e017803883f700e40d080dd805e002a06cc1ef03da3a7201cc1fb09d20f3401c80c98556068486240658c0618042eb890d157a293c4b18df3155d00e627484d7007245a436381a103aa09da01cc6c709d2000c0d085cf00720324167806701b20194244876481b3175c3008603157a3d841ae8a8d094e0a72064c6c709d200e406484d70342139c06c8087078e17c43f080dc81b30364136c489088d03661498181013a03ac00181a101b2019c13644e789d200e40d084d709ce0f1c2f890c507eb0ff41fa44e7875a052e0a587f6862701942b58f8e81bb053c189403989d2032410b84d70072139c64081c306b20de40c080dc89cf1b1c0d084e70c2a09da273c5d70c02180c7b0835d154a03442ae8aba80730324274821709ae060c0e18c8103421b1c064803904ef180c05540398a560dd407583510c2a0ffc01c40c989d2135c3108067042e04f436381a10192021c13b84b589120eb422342778006052c3fb80eb04db175c0c3cabd1ec209dc1ae40c989d2085c26b8621027a032404340dd8752368407540c98b66068426b84e9042e1b1c310813d09ce173c06e826d019206aa06ec4e909ae188410b813d0d8e16cc0d0807b09ce17bc2e7835906f213dc07584b5227a061c06e44f786f20d6489744e7810e173c295837501d60d4427b826d09ce03242be830e89ef173c295837501d60d440c780dd096b185420bc4b5082d0f9665d83e50f561ea43d987b70f4615e43d740dd861e06bc0a5800704c60372275c3d907ae0fe41ab41af8ae215d40d744e98342134a273c26d1c16069226fc5b90b6e2c9226ec5a122f5135e0d0829109a71b1c00544b38a560922250c52b200104de09b812d127112062b184b30ba111fe03788dc88470ff42378422825f22c4097891488eb22c41a4896a88b72bdc56783b515cd11261a28f2909ad10f653988cd14821cc4593443b80de25f2128ce7304a236ca1b3c8cd162a2cd4539893b229e2b0a1a4c34917fa0734311432f86ce0cbc5e240d9829603621e9c19307a510d60b38eb10b4e08e2219cf770847051c250441f8c0627f21fbca730372261a1c1c38314c90bfe50688b112d60bfc5564383952628944bd8de11615091e58c824714d100e6187819b090200e47a283831e750fce1f983f716290eb6295803107fa0eb2205c3f3220a31345a243f7867e0d0c58243f386820d0c57c43dd8f7206e440043d3833644f2097c12f025a2afa1e1cecf1dde072467743ab874a248a1d3c00b07250e965328a2515fa0e8c549439391a221c446288c9113a233445c884b10f50a1e4968a6912fa2be458882870076039463b4391931224fc5a18b2d16321ba4585438f9112))) (q (q (ReplayFast.packedGroup 6 0xbdc06e829502a20b5c690415181ba0bdc0b3815101ba05a40a4864e82d3147c103870a82cf198c0a8c20702a1058e0468ee51cfe340c6bb81cb05d1054606e816302a2319417b832b092e1cfa0b1c29501b905462a5814f8a4244f209ec2f705a504e62a58244826f01dc6418f070bb504be2db85bb1475040e16582f50205037606e812f0aa63cb209ac2a9028a00c47739131003104c68729004825f009c06e412ba02a4222090c5f103c5044e57c803b12f904462a185630a264002086c51f161104063008776810302046d040ef867e0da2070d0c519f5032e2359078819329941da8a6e8183152c28f9050812b159c28980948173144c2b39000816723241da88b8815b11ac08640a3960a2cd41da8b42813f2a4c56483b5156d00f62e0803c812b330c2e8848c80f7180457f403da0363e9201cc039146616f452140398b7e170459540058ce600140e08005007a068401c8df519f500f600281c100f6001401c803d064a085c0bc8121012a043c28a80310006136c09f81ab03ee055c3dc880110b612b44304095807a00142e9821700f6465a041c6190e7101ee148803d800a068407740058bbe001401c81a1055633ea01bc1d509d500b61ab83d8800b19cc0168005089a00dc01c81a119f500de01b82db000a16cc2398d830106085c2678c810c5e01ec1ac803d1f1e0c4c1fa856d01d600cc166403d83860de40c0818301920ea401e4083806e1b1c01c809502ce032c04188d900ce055c04f835910c9027e1a880871daa091c0708feb037502560028037027211cc16d81a10b6608f411a85930b4605ec088809f0bb20d7c3ed87f5012a14ac0d3856f060217ea04ac35101d63e541bb830e806f19cc01b408787e61d6a040c571061d00de016803708ca1b1c2ef8094806f0014226802d006e021c04086c700ce028c05680310a5602cc1bc88590072059c26786070be2459c03740b3806e021c03380810d8e028c05681a10062001435f40ad8072068405680eb06ba061c280822a815b059c07140a38d8e00e430a806e810f00dc002803903421b1c05182170c42054404386ad089a18540ab80b306b9028e002844d006e0014051807f015902ce11881bb0e363d8437a8ef50da1028e00280370d8e021c05c86ad00720bac0d080eb06a20fcc06080b302ae3b5412380e108161c4c38d8fe30d6e1bd477a80a3155903861fb8b428167001405982388183185404340a38226431c59680a3146502e60b381510167089411e40ad8062068435f40a393023784535408780721b1c00282eb0bbe01ba01bc0a3006e075404340a586ca02ca051c1a1006e028c30a8217000a00e431081c30306179412740a3800a113401c81a1014a00b40a780a3078a3f8c0568319216204dc30e40a58c2a00de002844d006e1b1c1928095807201be430879d10021ee441980b9109d00de0378005089a00da037c0950d8e0014052844d03420014175803901c210d41c98101026201bc85840a5800a0254363844d000a0bac0d0814f0072038418c80a5072642c409b8d4100763294651827b148a06e44fc40a5800a059c11c823d0b52459204ac095000a113204ac0a5012a1b1c2d980c1042e173c20b40c18072029404a86c7000a068406080670202058c16c81f482030d9c1c980e1027a0eac0db81308183068401c8095014a00141758100814b02543638005007211bc2268243072600e40d0814701561e743dc8169106502560028095010e10d204ac1670cfe1b1c0028039034211bc290855903e610cc1bb8003104e35ec430885f108a06bc03ac361056500de03381fa800b00b433982930ce6029403a823305b61d640d08005054e00e467d400585220684002848709ba1762002c291014a0b6c23980750106019c15282a704e600e40d086c70fea04bc098909d083a1bcc37686f70e321cb435486b70df2195c1c1823b04320c1c21e8005042604ac3988b2d163e10344c04005913a29d45358a6f14ee04d409d85bf012a0ed401b80c1049600141c7423b93f229044a88a39081a291210cc219119a2274109812a843302fc1478095165a2c7c4c0840d14d504c65158b11161a2c5c58a8a6902263ecc109878e825f25ac5068ac71526294c0988ab7159216fc43b411394562c644be8de114d101d6052807505b623aa03ac12f00720a9c0b381570226068484a80750d8e0864118cfe3068a3d8210cd0b31ec2447455e41bb898631342528b44825f044c05282db0522068410c823b0b46222a095c8971172233c46288c30b7e12942018c6082270294065c2db022503261fe80eb06a20ddc6d0407580ea029601680a4815b053c4b58915141a04bc54940a58ce60a4406480cb046600e415380a5015a0a940d0812b03aa18541ac9095078a3f8c0a781bb12d62454506812f955a04bc01d8c78837742c409b8319007632c465484bb194104ae14880c90196019c05282a5054e00e40d086c7074e038415d813d075604ac14381b7a13a0d1421086ed0d52094409686768257068401c8291054e0a9405680a50192019c2d986c7074e038409e81b7046208cc09541b78756053c858813700763224859860501ca29c2095c0670d8e0e9c1d5813d05760384375812b231603ac1a0816911fa24fc49e892f120624cc2df84a70a02084c20486d882d304b430e412b8256) (ReplayFast.packedGroup 6 0x1c12097c0050eea43140978203068e063400184b701d601f41aa83411e9105d63e3880882cf1abc30d412f82ce04ba0b7c5d5013a3dc45ab4167896e052e00b8005039d04be3ba812e826f060c10e412f8a56043c0d8852b0c0612dc075816702ea201208dc09109a504360b78b9081c7159425940cf85aa08047fc407b86721302011c4d3004e033c25b8005004604340b48003021a038c011806902ae046c10582790c6601ec11986010c8a2c0208dc10d00460df2086c003004604348bc800b01c601a40ab841f0416180c3198d0915210436071802300d2055c363810d044a09e4129882111ea288c4a689f3022318a46ed410d821a1b1c071802300d2055c088820b0c8a20c2088c06902ae288c322820d109227ca086c6c701c6008c0348157021a089413c889b104223d45108a23129a27cc3148748821b01a40ab87dd041618cc3228b0681c7008c480802301c618044e640e3825e008c0348157139e13fc25287490e261c643a886b7132216ec47180e304fe081c440882105a626841708213057a18fc072840122f6272a071c9910b76176a011c6030006134c0e180e300d2044401181570c02043408d820b0c8a06dc3638b3a823706dc51d410d8c0218cc3a4820b13ee1c7416582f50d4e45f4114806d1129008e011846f0b6201a4190816a804701a40ab82070236008c08682530a2a159c0dd4023a35a0634011410d821a131409b871d0cf628a208dc6330e920834105871d0d4e08a403680770fbe208444941119bf201a408d811101d5046e034815706820fb438c87510bb621b46fa90d6822306340b540e380061e0c08887890f06038c034815702362154105814b0c8a180449b414b80d2055c3c180e30236215410586330c0208cc49a411b80d2055c3c2811b041619143cd411b80d2052c0b540e381c6044613c878481c701a40ab81110016038c08d885481c7082c82a86450d4624ac38c80e2822301a40ab8e1f04860444478424382360446105863320aa1a8c38c84c5068a04340888928823723dc1a2834b098a23bc38d91310dea3eb447c40698c06046c06e8069101d08e600b82de843315947c7407d900a0a0c3e1406982360a24034811b218901a611c811b00d2097c30185cf00fa086413086c70495086608d823902ce180c06e80eb021e05d61a0881106aa0dcc1b08f3a80d3180c123806904e608e408d8175048605e410c810e8487046c4038005000620441a284a50aba3aa414e4175813a05d47b8903682eb090c0ba826f0912111c125c18d0155091e03485d70236091600282e4845b0d14210406980d2046c1444069800a01a4130823880d3180c0348247048a046c862811b1026129c00180dd08de097c3f6820d221208b464687130e3a1a9c80880670496093e2dc8808849743f42008428845b097c19c834101d61da436b80670802404434e90fd0b7206344af40698c06091c12282390006046c06e85d7049e0834128910904961854134822d191a1c74353914b2022257454b8069031a039414d83511bf508b61a2822d031a2572134c9071216101487a424b8c02175c48680d11ec2092c6464251957a2a7c4898615068a01dc1e58ab4849f23fc09b8a4884970ec48a542478c06046c3df407d8b62104c39a807c848b14bc08d830c848714bc1864079848609e403c4243935a09f44ca42398236134a0dbc2530471046e0db80dd0236017211ec03b076a33fa11dc1d5091908e60118c6a844b09e41428890823708740018601023507d617b872e825f05c43999198823708e408d82a9036e081c112882d01ba03ac0db83410f621e541aa81f48237180408d823b036e1ddc14281b7040e1ccc635851505ea0f8c46d8955129e01b42dd87fc82371804103823b036e046c14a82f702920caa08dc12f0cda176c3a6869f0d0a236c43c811b129d08ee3008239800a06dc3e54235840e0aa411242338a8614541b5422b82f20862112c52b0a1908660188e22842f024409ec207027907d60ad803b196d06de0488207027a024437181f5052a097c23782f7014209ac0db41fb840e145469141f583ea0244129820701ba319417984870c120f920fac4830121070e139820703831a3c8cc41bb8cb2161402985ff092e0ca20dbc0850851045e0388116821b12dc08641af8a2612020d5c00510cd069e17b8268834314943cb4187855214ac018886282df0e045c6415189560ad20a5c5b10a920bc2086c34101d5038e1a284c481bb3cfc032c0dd02a200142eb82e502a2038c0328e632189038e071810d01ba01940a880050bae093417240dd81ba04360a890c481f70a6c79140dd81f60194239843f02a2000c2d7854b1a22181c08683fd07ea18540f9851f09460ce42bf855701ba1d3437787290c060c340b785370f4903ee03286150b5e152c688800502a2038c12f800301ba1d3429081a10c06202440587ed0f7e102407d40dd8fde176a032c14b02a20014001818701ba34b40d3852105ce01920d3c4690a960b9c16f8e7081bb098406e41a18b7216dc4204187800a03740a8814b0a9616bc375826105ce0b7a0b4c60121e5059e301880882c7100c87e414b85ce00140a585210006058a0a5c14b01c6054403f90c48297038c0a880dd013a173c2a5851f0c0e04342d38f8b0f021224343857f029606146a4415181ba)) (q (ReplayFast.packedGroup 6 0x205a089c49b08e61d7c04540a79d6604643af835281033acc24d85ed08e6029c08c806902261d7c040412980122632040c36306a60202082c119093611cc3af87c1103201dc3c540a7814e0414294849b0bda4192089c1930336161a082ceb310661f4c3af8eb30232041425b8087014e055c24d84730262044c094822d0b1e3fc4261412995ae04a438e86a70452089c004820b145504a6626813b1632158c58b41138de61bdc38c86a70d1504163e9875f014e055c08c849b08ce11cc75981b70226041441e807712460cfc4904105814e055c24d84730ebe3acc24f8129020a04644138eb302260cfc41941138936119c427875f014e126c2398eb3093e044c098c7e51079044e0ab8473025204c437b9143020b24b40dd82290d4a19a40828165022506ee0048547131904c60ab81290cd61a9c11482270012082c0b28130836f021c49d8b35162a101403b84210dee1a9c11482270012082c52040a78232126c2f6875f1d66029c0db85731afa126c2398eb302321d7c1a881f4836f0464759875f06a2126c23384730be217b424f858709fa14a428a8087036e39dc0dd830f1f2a078c67a804b1ad9020670180808377126c2f685870232380a0dbc9c915e22b3c4908ad715ce2bd403b82ce82333acc24d84670232127c2398339037606dc034875f02520634679879d10661f4c41e884f21321ee208cc119037507d63ce88330fa620f4045807704cd06ee24d84730bda127c8158207028d06de24d84730ebe3acc24f81bb036e0d643318146836f33cc24f8145036e15cc3af8eb3075a064401780031e46002400591ae837706dc2b98884836f126c2f6902a80f3002403c89df146609d455640cf8812033a0d8cea304820e620d3c3bd02d6132478e83bf19d5012e025894683070b5c73241758b861b14075416f8372394c8084149895e143c47480dc826323f44a890811449041e0018d09024e174c684812702f2145409881b7000a34240938477096e169425185a703a607ec21384b703a641ec23b846306720d5425e87130e4e39d48628643020e0b1c301830d100a202c16287a48263153441d81b0824f024400541118012002a05ac009077102860ad8005133901f6276837680cb0284057405d85de0192021c4e30d55002600280b500860174004829f00be01f40b7826d1e2212e4093808a80fb0a7c07040258f7a1fb2004c05d016a010c68d805f0012010c02e80b50222346c02f82e70a420aac017800306f201fc098835304c204f41198175044a01f4012833f0da504f61bc800310be2114413809d095104c602e80b50222346c021805f05ce152c731821b0e1901d61bc800310c2217c4228075104d044602e8cb319f61804109409d87ba218202fc7cd101e0a0c42d405d816a0274241811100ba05e42e9850f09de12bc04e805f06e200c4459808b080e16a40d341118376017204ec05d02f209cc08882f72231017609e827300ba044404e82f718ca11948a3826b0a42081c39f8d471ef63e42088c05d00060bdc27081c303aa1484103808b055d01767e9804300ba216a05ac005022202d482582e4822302d413982f718ca3484103873f05ae0cac24b8148816b010c3bc8111016a203a088c281000a1f3205ac00500861de413987cd050a216c67680430ef20a1442d838900660a6413980a1016a0bdc86c40b58456060c0c480b50f6502ee5428aa115262454556896b013e02ea080c20d0ad1033e23e81d08177431c19f813080e316e42db8b2080ab143c71c404b92fa01dc46e4043800a04040fa804b05ca0bcc400877f008621843ba84a70fa6000c25b8bd30f721b34088806700e21e7402a883c8087001417280cf000a0b943e9877f000612dc5e987b902d6081c83a83e3094614ac36680330176010a115c1830f1902d602180b5060507d62e48ed882cf1404852413f8686059a097c3410eba04ea025c003000a040425b812f05e604fc68d805f113605143e988010f3a2f4c0b5804b041a019c04581d50d9a089c38b884f0b1e1a7423d80e521d504fe097813f0b921b2209fc22b020202a411f812f05fa0a2c3588649000a12dc42f8253040e2f4c0b587b9027e0ab44138ff303ea0274181422b825e12dc0dd412f820212dc139822b1a36205409782ab048e097c25a4247855620cc42f8003096e0de4422807f104e0d541b083411e7a3cdc67883bf0616113c2be8ef0825f12dc0b7812f021d08ae68d810119f507d642288570fa609842de84a510020834020884f03aa18d441e412f800a00c40978029045504460ad811083770014129816b03f506de2b384f482cf0d842de8ef506d21bcc23d8723036e17e209fc00502d608d2097c51b027d04060b3812f0bae12dc00282e502d606ec0b3800502020a146fc416782ce04bc12384b7000a05ac0ddc05f0485059e0b3812f000a091c25b816b04e61384045806903763c44103854d005a014c81741bb85e618043d887cb0ff21e5441f81bb106d059e0978005048e12dc0b5832300d2092c04e81f502cd092e0ea81c2848f12dc097800502d6000c8628247096e05ac1218225096e05040858067049601f414e84a70619092e6db85ef08e6050466c802c848f398c121c2ab00d108ce40182830f8108963e28283100d084e3e582831019070e2468c648377056c41141b78aae) (ReplayFast.packedGroup 6 0x4e610181de825f0d340a541138a923a32088c2230f9503e689b80f7a0121fe206cc5210006000205ac003056e14e43d1409b877a08dc40b4063833206442c24061802a03aa01fc009012202d2009c7d10006376a000c0091e4610c411f8e191dca340c0098dc304ae3cd40008d7701f20182000c0091e4610c40098dc31dca096c12b80d922763cd46818e19047e00fc17680f30002064477e403f9d5a39fc3a386888027340c7728e1900123c8c11f809b00c6192c3098fef002635dc01f82551e6a44ec83f81ef0d1203cc07b8e7f208e391a01fce19013619447f38ee5204e3ab2009c23f1c32026c3288fe70c9618ac0318f5f1a063b940048f2301f2004c01f83cf1eca44ec12a8ead187e05dc19a833109aa3d647bd8f488207040c4f3410582ae0372080c501025d03ee004878681eb029c8cf40df8012265a066c1691fc503262eb801c80bb052402e40c180121d8a05ec03107a502ee14b8f22816f00242a040b3801202442a040ab98ba31a45eb40a182ae01a2044c0a112a102060e1919880b30eec03440499dc63c7c09d403988e20f7a00ec1fb04890056290801480372bdc1b08b2c802b0054233801b0c86005423380490a96117c2098640802b14846be80031ebe0224040802f0a9616bc00e801508e6344421f809d183900560448015003a006c01780490072020400280c100b202ac5e2405997e203d45f4401d805e012401c8081016602ec0028089002a006c00e80b722a6392405e80c11bae01b48c8401d802a006c3a0801b003a34fc0028039002a02aa00ec02f009200e404080b30176001405880bd003a11bc0468d76803b0304096809f0a9616bc3fa8cd706220c7416a80c1003a03244bd8b0b15fa29940dc83c3076e016475d40c9803a032459b8989075e00ec1e1805919b9032606483b5123a260a060c93f12660ed449140bd8102001401c8015005e152c2d784731a2210fc3c982b11f7a095c04e8da2817700e41098f22816702cc4684081809203740b2804901ba055c01780050072084c00a801b0176002c7e08fbd05c21d0404040bb802a319401340aba30e023204cc00b013e1d8c3c383b50fa209d45224043841643c201cc54b0072132c024801500361274237804306a500e600a801b093a11cc024846f0a96010c78c85f1011200bc251859f095e131c2ee83731b423c6c04c800502ca0644225829b0016287456b8ae71242272405d8039022502660db80de8113010c00a8049003614840448b09230e0d4a044c01500360f1c2908193005e05940248089032e17940c0801b0272112c04c80ab1d2607c40a2800300163b1c7758ceb17a208fc31840ab8012002c0a24099800a005400d849d08de04e404540898066010e00a83fd0a96147c0824015802a03040fb85210a96400400d918b000a11ec0d984890bea000c03f8527042602240a88379021605f40ab81910ee6010c74a40158a42012401784891afa026417380ab002a064406e8144802b02ac024802f09120264173854b0a4235f400285af0e7e16047bf85f7028a005410d800a8157152c290802f0092122404c82e7000635f400d80ab0b0217dc0a2832b022208aa055c049005e122404c82e70a42000c6be8207028a02ac00540998a96148400181b31afa012400d802f0b5e11cc688843f0f2604f406e800b00123c8c11f8099032e06440bf87368103180c0a340498546006e290906d010200bc2a585af0036125c24a85870afe000c15580490ade075c00281910156002c3f5881510661f4c13a81a71e4102ae0048f22803741b4017854b0b5e3acc08283fd0932076411980cd05c241ac07d85570156344405e82dd05f606cc2e7810104b2006c25586030f4a1fb43df820d1085040642f886109560402055c5af0a9641ac040906d005e059405541478fda1e2440590070f7d02ae0a2800b0c063f04055414580061ee43ce8861106608f442740fb8a96041424c85af005e08cc066906b010241b42c0800307de00140c88d110f7603ec00587eb102a1f4c43082751ca103ee00180fa820b029c2bf40cd828e05040a280cd000a0b9c85482de819b17fc2b3802f20da17c424d81bb028e05142ba800b02f606b406680030209051e2a585f10b5e051c66b8c652331051e0408165028e17c424d83fd20da00bc0d98fbd066e002c09e41478a9616bc6888146837741b4040822f063e06ec7de82b083b30f8422e41bb8bfa050418f8081045e168c164816505bd02062a580810a3a1a02040c0050376020423d8489090e29440a8cf3f005e155c15580dd10be2184419884f02a22112040c1bb045a02042fc41bb892e08b41fd80dd0bf215d42b881d9000606ea080c5570bfa1f4c4308801013a0b8408042338b5e152c7c0422d8b3e3ac2021cc731aca38046af80431ab908ae7828e051c663b1c775852319d501d6171831a806f1b1c01b846b08c21534290846b0fea0f6c2d78cd703ba16a420a8371059235f41b782610bee002c03a40378a9a11ac01b40a181422902114c0050fa5089600488cb0cda00144414213800a09cc0fd844d05c907ee004809083eb41743b741bb87c61ee202cc73b00b21a5a0dbc005011506c65b185f28263056c25f83b1201103ee00480fa8227101403b9062820b06c43f540a7800a020608980a701020414759811904ce)))) (q (q (q (ReplayFast.packedGroup 6 0x3154255886080ef170c42b405b8b86173484d80730b96217c00285cf0b6a081404680ad00ee023c41b8a3f16722ccc04d805b04161bb44c280ed083a056c7fb877f00ce059447d8abe80ef426c5868a33164e082c82c8c550d3a1bb419c9087083a1dfc0338077125e11e446390cd00f21c3c4c0408f8b86172c42f8205011a02b403985cf0b46023c054820d13f2397c49340a98b86172c42f8205011a02b404785cf145629045228167143a28e423e85cd213601cc2da86830daa1bec37a843701da0d6c054877e815b12942558b42811f01cc105808d0b86173484d85cb10be449c37a808f00822c447718b34811f01cc2e185cd2136449c37f820b011a16d409b847d007a10dc3bf835b011d02a631d83f91caa0ce4302841b100d023e075852b07f24212046c5c3040a173484d80730b96217c2e785b50b3e12dc2a890db01422b5c40d8af7026e023457784ab08fa082c893803d18aa1bd437f877f06721d1421c84d10996019c047819b0332036a050c5c30b9a426c03985cb10be173c2cf85210d860ddc41e833902f6106c37686f50df2026c0508a3320c22cb2050c3611fae3d64752847d09b2449c51c409b964628fc599816d167d023652090db1439016e51f91270dea107402d901280e7170c114404f927623b4497869311f9000600082e7009d018e3008110809f00040b880550031003e2d18e5f00310006048800f02e246640b880a9011a05c400c80630006013c03980010385018e002816b0485013e28a8073040e018c02782a9042e028400482f70962070c817857122320dcc1eb8355031e026a050c20705520702027c04f052a0242027c00503f6081c347804f0ece1dac048807105ee12c43a68d210ae21a7c80485190141018e103854d0ad615dc03484b100c60702039c2530c2a01cc30081a4811b001416a81ce80e7148400182e702e201cc00c8009017501ce0ea800500e60b5c236913880e707540568005011a18542eb80af00e606640018d76815b075430a80050c021f2c750883680e703740ea85af015a01cc00280dd030602340bb40af9ac604e43008224814b16f40b1409981ee1f2a013c743004d01763a6807080ab412c0178261002a036402e80550012148405a80a4810309c4193405d84c2147c017808100e21d3434f80150a3e002400280b500ba055c30080f88103000c04e8ee480eb00548624027805e009c00a807501b2002c8248cfa80eb07e40178005002a009c2a5808100ea02bc248851f22aa16042518557034209140a6809900ce021419e90c510021ee4430816f0fa502be03a81f90a9600540a740758a4201d42a58015015e12441a681f306f243e42ba823b0bf102be0ea80af03f200541ff8371005e0204013882b028a03740058009030102be2a581f9002a0ffc2bf85670102009c01780ae813307548628098815f0cf4052d0c502790266085814481031b1403ac5210b96170c01780270b9e002c42f859f22aa00142a587a1099a0dcc0ea817b010216042bf84e50322026403a40818b96170c2e7800b10be173400a80050aae020405780b700f2026405280c0815f0054005885f0aae02041ff81808103206c57b84ab015d009e04080d9004d020600a81d502e20202038c071218a01c430180030012069c12785da834f00540388603000600246fa81470432097c07585db0b1616dc5628ac121462a72038c6010006002400286090e66094c0d385db0b1a16e42db87f300e225fc59480152212137a0d3c25318ca180424480d9034b1ec4032885080eb05f42ba807483031484343819303220a820bbc295001200143b98d62823b01dc08e822682cb00143e58b23106e121449c415182b613c48164137826e05440759023109d054600a8151072a005481190b282a3094c00a815100320364040415180a618f209bc1371c5e00540758171015202420a3c3fd000a3e3c24481188153002405440b5852a02d209bc1370ffe05443018ab1002a051a0a8c5d7000a03040018603135e29341068601155e06344b0910902b62ad43198d091565051e3008aae826f04dc0a384d305f2005406c848d1f79051e0a3814b8c062ac20a3c005028e052630189ae828f000c2eb80050182180c4b086850e9a13ca09bc1bf09a5042608481cb039a2dea084cb6d03922dba067c357171902ce804886b081902be5678ae715ee033c57740a9852a14ac05a40a588fa3da420485bd06c21bf204bc06504e1024e2eb80050c0202ca032c601000a175c3e580b302b6431404880030d0a1d3400180090bb6024c2c484f0809f081c347804f0c124662027c20705fa04e40548147012e02940849199047e013c16b8d21015e3ba461982631d261cf4762404f815204e40a38097014a042402780650a4214ac084864d1aaa0d52032c0a900c9013e0548139028e025c05281091ac6025c0a385150a4213f42268207027202a402781bd10de1c042db85db0e9a1c546ed8157034a04dc73782e882131454290810902920c541039091036a05aa0a4c5150a42081c8bf816b212104261038b8905ee11040848084814b025c0a385150a42081c6a1832b02d602940d24097828e14ac04b40b584a6081c17b80b4828f04e4103825300a602d209cc0a9042504be0978017027104be2aa8047082217b42a98690808f04bc00b80470bda) (ReplayFast.packedGroup 6 0x1f65a5800b0b2a179c2c1919300fa099401e4089872e1112043c52b007901fe0018b7880ef002c5c38b75038e2e0a039c5af0b6605aa02fc00b02122d4c5a781c716a10136271885e805317ac00585e703bd00960018b4c804316bc2d685b10b66017c094834501f500365c6838d1731002e00585af0b6216cc1ab820302d60034012802116a9009600585b10b5e179c2f4802d0b5a00d4043402196e2072c5bf400d840616c400585af0bce166429f8003007a00a43d987b70f5a42943d5400b8bd216742f585ad0bce16cc2cd800308c60b1c039800b038a0784100819502fa064c5b48b8316b62e545c58b79169a003409c8025018200840aa81ed009a04ac1d983af01d1002e0398003001600242958b8a801717ac2ce82c7003214ac00540738bce166429f85eb0b3a0b1c001837b0b5a06140ce819f03222de45a68b8316b6078404e81f5047e049a014c029001201ca027c1390b5a03243bf4029809e165c2ce807300523e0c0278317171100a60398179005101ce0b0804f8052013c28a800a80b716b42d98947079225aa027c0290bd216742f585b10bce16cc28a81792266000c7a99139011606c2014c5ad00c2013c103824500b600a2030c5b10069016e0cf8b88809f081c027400b8b3241d40058028809f013c2d880350053080c2d785ad0b66000c0148bd316e9013e027859d0bd615cc62880d2809f013c2ce9132809f06140c4817b0012000c5c5403d82ea018401e80eb00aa209c093802f01d500f6129882a806b175c00080350d8e2af401a86c7009e00f425b812700e21d3438a80030002175c81d919d1056010c8688168809f00d40009093000201d2024c11b0d8e0124038874d0e2a000c01a80010bae18043018f61157a013c849903b191a20ac19c83d101a1013e000860100e21d3434f8009000a06fc757810501f1012601a800100aa010e1388065212500d601a86150002005408d80710ea21cb402086030556098418687ed101e1e94402840d1015010600a800505ba073a01ac2ab006a010400a8023000a00044144041806a0014000806902ae01c43a680150e2a1b1c3018040806b010c1308049007a0054011806902ae180c01a40498432049a021c0430c2a000436382768087046c038874d0e2a000400280150556073c13080690472055c0c6810f01d6096488281428083004c4d94035800218545478ab1140e2a9c105901d207e047435288ab121e1bd4126874f01d5006e102801b006a0aac2e78127009203ac02d85c30b96217c056801b0c2a173484d80410b6a021c0278a4100862c9a01ac01b006a01cc103896880e70ff400285f50231016e2e185cf024e08a2027c5010db2082c3f490a5146500d600d82ab0b86173c09385cb10be012405685cd0036185484d8041000a16d402d899d13be27ac4f1915d0fa227440b383b5139206344a3853b134a3bd437986ed006a1b9c802804e80b7016c2e185cf024e006c02485cb10be01042e680730fd228cc5208167031a2872039c01b0b86173c09385cb10be012405685cd0082082c0c6808721e2211202dc5c30b9e049c00d80490b96217c02085cd00b61fa45198a41011228340b38117143a01fc3bf405b8b86173c093801b0c2a172c42f8049015a173484d804120b21a7437691170efe01fc043841a8093005400d40418036005400d8615000a170c2e785cb0b9a00f442f8b1113b62c345158b15094a054c3898041031a2b5c09d82ab15f101062e185cb007a217c00d86151622173c51585cd161a00144ed8b15094a054c34e871312fa1c3c0ad8139025244143bf813515ad00f600089b68037173c08d801b0b42077403985c30b9e00f45158a3f0b86173c51280411482173451985cb10be167c361802f0672291477a84ab0dda029430289f902e22832020c5cd0b86173c51985cb10be12dc25283451f5a1c9402486f309fa287438c84c302ae022410e820302f606aa01ec5c3107a00f4039820b0b86172c42f85cf0b3e44943bf80410d86152c01785211d620ce40ab80bd1dea1bdc3538223205a09cc431805b09562b22020c5c3007a01cc892877f0416172c42f85cf0082129403b8187010e43c203bc5c30b96217c252823100b7100c039820b0b6a3152020c5c3007a01cc892877f0416172c2e7859f20ea217c05690f106ba061c043403d80e6006c2e185cd0b3e2c3401e85cd0b862bec10585c30b96217c2e6859f0b42001402088bd125d010622c828d0d9e055c09c80790de63ac43bf82350e322c9c09d881a803701cc2e185cb10be173c2e685b50b3e426c02d801b161a28cc105803d18aa12942558b27005e2cb201ecafb06720d143618b268037016c2e185cd2136173c2cf801b145628fc51c8a2508fa00f420d86ed1f7621a43638a44807b0ce41a286c31481006e02d85c30b96217c03b801b007a04dc0808afc807b170c2e5885f0036129425b807700e6082c02d85cd213616d423e8041007a031c075877f0b9e172c2e186c7030e181404f401b8b8620f42e1801b166a04dc1bd802f0141006e03b80730416016c2e185cd2136172c42f85b50b3e11f400d9075014602b4063401b8b8601cc03b847d0416016c2e6909b0b96217c2da802f011a023c2558b0b15ee006c077408f88fa010422d80c6811b152c2e1859f0b96217c2da865f0672)) (q (ReplayFast.packedGroup 6 0x333481c800b042211ec0668011076a02b47b0804702d6000c73d40ad9c9643ec43440a5828e12dc0028f3302b60854040404b8d8e002a00fc0f30e86023c363800b015a029400280b70a9e007c79980a9041a025c85681570406012a056c60500e902a6680806e814b0b9c05040a384062e7a00ec09720fa3d82000c00100390286000885a809b0004026409f80021dfa04ec00110bd026e000809c812f000411840958002426a049c00107e5023e00080fe811b00045e9408b800220ca043c0010fa501fe00087ea80fb00043ce407b8002215a03bc001108901d6000881480e7000453540718002277a037c00114a501b60008a2480d700044bd406980022742032c0011525018e00088dc80c300044dc405f8002276a02ec0011455016e000897c80b300044b5405780021ee2027c00112ad010e00089f8807f0004534403580022002019c00112a100c60008914804b00044c04023800224ba009c00111f90036000892c80172184000c00100ea00040a1800d00260024049800b024d004e00680230b4a3f7c018800300e21d3438a8025006601a40ab84bf0b221a7c0028223002500ce006854f001a3a3401a4031804616940068fdf024d008e0068025004641ec034402382ae00c400680350226055c01a8023000601c43a68715098a0ce436b8023000601c43a68715097e164434f800500c500c60028003024e01c43a687150d3e00c2005c00b0045009608d80710e9a000c012803302ae19e2019d1a30019009608d80710e9a1c54001800d0aaa001436387d1002632340ab833903c217c41ec400d80020094363800300661c54002803508ee0034155854d07b2019419c8c8d0f6d003608d8003001200cc25b80430c0600344ad8685135100ce3a680710235003600685d70e52001401a8e630c2a097c0838245002220240ac84090066267c4a0840d192100ce006803312a6259c106910e8067000c3424025812e0094238800d000a0b7c0194025801a001416f802300e21d3434f87150006002403481571bb612fc2c882230fa200d42378024801b003416882c10235003625b800c8063030c009401d8082087c00e804f1cc60b5c09482d10282216c45f801b00f200241398ee7006200f409f88e1007d013e6db801c809b31ac2fe85fb10be11ec2ab86b4809717b4090400b80163c92024c00b019500e60058fa68067002c83c402d80161982015c00b0ead00a60058f72804f002c15f4025801640ca010c00b2175007e00585f280233edc008884f00420124013814b026e213c0148503005600440248743000a008400f802512c226bc501868500b900a6008884f00920084014810708a100ae427823f023500a6008884f00920084013814a804b180c42740218002213a00fc84f0002001406040118022007c679884e803f007c0088fb70efd004601a80050022037c0128021004601c4001874d005201a40ab81490d3e1c5427d822300ce164403d876880530aac012401f826e3edc427801f0043180c0128011002a2ac200fc025091e1154014802b00da04e400880230a0a01c43fe874d0ea61c54332869f0d0a13ec32a806b041e055c0ae805900d2007c0968a4d0042258200fc01f018a02fc016833b0c1900b6316865d1cc203f408f80f080573edc0028011135e180c4f140299f6e00443da890a804b3edc7ff4021801600e2008c0011f8a213a006c2610046050a005c02100c20044006800b0bce00940c58029073a161a014cb77173216642cb85ad172213e402640258022068c0064021802200942f3800b0bd6078c0104025832e0032010c00d0022009406a802100c217a42f5811500be00f42d785ad0b6216cc4c3897d00960d0c1ab8b5e804b0044006800b032e068c0c583c08043004400680d7006500465c4800902362d64014800b170a00445c48009001a16b42d9807316e607344a3805b04420cb47ca8b6080232e240278031001b0084006852b0bd2166c231800d001639a42ce85eb0586009400885af0b5a16c42d980350a8a38ec0d481d300dd0096006807d0116023a010c07d001a002c2f385f7010d0046006808f07fa01f477f8011001a023c1fe807d0b32122c04a817a8023023c006852b07f2004403e800b0bd216742f585ad0b6216cc2cd80350d760084216848b058e38ec89c806e804317a403e802d00190046006852b004a0034047808d00220034047839b0016000c5c34011802201f4006808f0016179c1cd85810bee0dec02b802b0c4a1a6c02b808f001a0e6c03f809b001a0fe40ff81fd05fa008403b409b83d207945be4077801600341cd800300ee05fc29c407f80fe0044006837b001616bc2d981e7038a457a047c00d0016464a045c5e9005b166c1fe8eaa801b2d2c2d785b1019e002c5c2803d07162e5c00683390bd2179c1ec400d807a015c1c6807d005a14f45cc800d16d615c4218844317362d940f580b117260f9c4608b66805b00f42d785b1005a0d44086402d8b5e16c42f385e9005900362d785b106a200f4199800c80fb01f45a5808b007a023c00685711e55023e7d7808b8b2e022c03e808f06723e841d4408f80fa000c5c6839f1731022e045807c811b000c5c7408b8736000c5cc4089806a2c32043c52b0b0101f65a58b9700161654043800b0b2a179c2c1807d0b2e166c1c580891719) (ReplayFast.packedGroup 5 0xad403b4001801a003c2a18fb7001600140008086801f00342a7800f00a617ea007c4b1001a153c007400d9f6e012c30a8011076a097c7db8015014200342e5809d094200f43ea83eb0ebe18540088fb708f6004a006c25f0c2a00447db85f908f600342508013813a0054050803d02761c4c7dd830900ed00361dd861500220ed47db8015014202e401e83410a2a000c1aa8f4280030054050801d0c2a00442538029000200340098095006e028c01f4013801a000400a80a1003a185429780110056129c23780210089003600080150142007430a852f002200a401583b5094e0014006805708de03cc0ad803b0f220ce41a0842f007a0824042400d802a028404a8089100e01747fb805a80030054050801d0c2a14bc00880290056129c00080950112201c02e800d1fee010402d4001802a028400e86150a5e004401584a7000a01240098e630002027c01384a7003a00942048023009e00cc02c820d0b82020a011c409094e056c059806f1fee010a009c0310046004c82d80628093023c4724045800a0114404807900e604cc40e8036808b0ed4204803700de010c10585c12226418c063855700ce11ec0738e40806f08340728f6f0e061c2439086c10b6a403c170804c8057004401b80050016021c0158076804b01c4039802502b602ca01bc5cf001600441da8037009a102403b4037896e0be403e80050082023404d81d31cb100ae2e78409009a0b84253802b041a05cc85f804480570be401a40298832006c014802b006e11ec023c0a70bf100de20284a707d2074427e8557092603d2015c49b08f6000c1f44029876a0d141f583fd220600f437287d51f760274871815e803b038400e803d096e185410c8f8f1bea097c15580110016155c04e80930a021a6404540178016055c01e84b7000a18547c78df504be00442ab809d0a02005c15580930d3201a40ad806a802f00f46fa809d0a023e3c30a801104be122425b854f002e00a4049835108a615cc0ed401f8d66007a00ec0a5028e001479980af013a129402380110ef6084424587710016155c170801d015208342b481b90102153c09780171ec2012401680cd213e3fa200ec00b000a3ccc015803707c200747f44047815e027405280470e561c440018748808f025c0a3852b0492155c73480ad0016011c0548c5d04060202023c097028e02b400583f9008e3d840028f33014a44ac7f4907d0672048a056c0e3012f051c0238f61015e027425285cd014a033404b84c30e261c9c02580ad217e0972023c6c7028e0f540668005008e12dc0b580a500160ed4001852b1cf502be0a38005014a12dc0d785130ace))) (q (q (ReplayFast.packedGroup 4 0x9c01281572345009e00c85290015009605487991e6500560548081002a3cca011c5cf00430024659801b800a002c0508057006a005404340198032005c0008009196602d40704019814605c413086c7001a001400c8d7d0007000c04e800b0142015c043807500fe12ac0a84019800241b4070400f8a52003a00bcfb7001f004c00c800e802b056c80486a30d3a1cb435b820d0155004e129800f80020382006c00d0a2e31ac000919b01c1003601e800d0ace000436383ff00260044007857f0a22142c03d800b011602841aa83f117d9003e0008c6b0a9e014c0074013801a00041ff856708ca0dc428a857f06de17b4231400d801a0004103800f9f560382006c54d0ace400a000cfb70556022c363800100363edc00a80a10c2a004400584a7076a003404a80130bf211ec22b87030e22003c01e80031a31003e30a80111f6e002c1da8001001a025400d80130bf211ec22b87030e220054050800500060fa46ed800f00bd004e7db86150022002c000801b076a003404a804d002a02842ab85670bee222404e872b0e2204ec01e83fd008d003e0ad818d00b500367db800b002a02840a38df51f1e00f400b809d0aae140409240018c2a00447db80150142097c00085570ace159404e800b094a0ed4444872b0e2204ec01e916f08f6) (ReplayFast.packedGroup 3 0x201c00d805913ce00bc2a180a1005a056c87b80108037028c00bcfb7002a000c000801f0032003c0048fb7002a01bc0028061001a027427e805900aa02842528130802b000c00c800104a6040c00780090b9e0154304801a8017000c0008050800f01ac0a8806c8007006429480190a42002c0038017001a0014363800280170244003c01700321b1c01080070072002c16580550045002e00c8021000e00e400b80050435001e363801700aa173c00480190002001c25882f90a52001400580150141008600b80550be21b1c2e782c10041005e36380250146005a012c005000206fc0048253003213f42908fb70142)) (q (ReplayFast.packedGroup 2 0x274001800f00260154050800905fa3ccc040860502b642e404c40038146000c000866705a244ac006809d00220bf400c84fd000a279c005802f0a86028401684a5000e00547b04007800e01a200ac2fd068a1a8438d801d0c0a1bd458d40118006006427e8001000a3edc00a8061002e44ac168866700ca) (ReplayFast.packedGroup 0 0x642948011003213f40068001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28113 : (runProg 6 (evenMask 217) (s28113,get4 s28113 0) p28113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h44 h64 h69 h84 h108 h120 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28113 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4416 69),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1219 84),Z5434,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,(R Z6806 u85 85),Z2083,Z2083⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7357 u77 77),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z482,Z4788,Z482,Z482⟩,⟨Z1406,Z5591,Z1406,Z1406⟩,⟨(R Z2426 u63 63),(R Z6909 u70 70),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3503,(R (R Z7563 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4972,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1612,Z5734,Z1612,Z1612⟩,⟨Z2669,(R (R Z7026 u70 70) u101 101),Z2669,Z2669⟩,⟨Z3733,(R Z7735 u101 101),Z3733,Z3733⟩⟩,⟨⟨(R u84 Z999 84),Z5283,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,(R (R (R Z6478 u44 44) u85 85) u108 108),Z1822,Z1822⟩,⟨(R (R u120 Z2926 120) u128 128),(R (R Z7182 u77 77) u101 101),(R (R u120 Z2926 120) u128 128),(R (R u120 Z2926 120) u128 128)⟩,(R u69 Z4056 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u69 Z4492 69),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1302,Z5459,Z1302,Z1302⟩,⟨(R (R Z2161 u46 46) u58 58),Z6829,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R (R Z7407 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z4827,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u84 Z1431 84),Z5615,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6932 u70 70),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3566,Z7607,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),Z5000,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,Z5797,Z1646,Z1646⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z7059 u77 77),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,⟨Z3787,Z7761,Z3787,Z3787⟩⟩,⟨⟨(R u84 Z1015 84),Z5329,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1857,(R Z6716 u70 70),Z1857,Z1857⟩,⟨(R u121 Z2956 121),(R (R (R Z7234 u44 44) u85 85) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4196 69)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u69 Z4604 69),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1346,Z5497,Z1346,Z1346⟩,⟨Z2232,(R (R Z6859 u44 44) u108 108),Z2232,Z2232⟩,⟨Z3408,(R (R (R Z7475 u44 44) u101 101) u108 108),Z3408,Z3408⟩⟩,⟨⟨(R Z570 u44 44),Z4864,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R (R Z1495 u85 85) u125 125),Z5638,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R Z2584 u58 58),(R Z6962 u70 70),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3596,(R Z7645 u85 85),Z3596,Z3596⟩⟩,⟨⟨Z797,Z5195,Z797,Z797⟩,⟨Z1724,Z5855,Z1724,Z1724⟩,⟨(R (R (R Z2771 u85 85) u101 101) u125 125),Z7081,(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R (R Z2771 u85 85) u101 101) u125 125)⟩,⟨Z3837,(R (R (R Z7804 u44 44) u101 101) u108 108),Z3837,Z3837⟩⟩,⟨⟨(R Z1046 u5 5),Z5355,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1931,(R Z6742 u101 101),Z1931,Z1931⟩,⟨(R u57 Z3034 57),(R Z7281 u101 101),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R u69 Z4268 69)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u69 Z4716 69),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,Z5528,Z1381,Z1381⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R Z6887 u70 70),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,⟨Z3447,Z7513,Z3447,Z3447⟩⟩,⟨⟨Z602,Z4940,Z602,Z602⟩,⟨Z1553,Z5680,Z1553,Z1553⟩,⟨Z2621,(R Z6993 u70 70),Z2621,Z2621⟩,⟨Z3658,(R (R (R (R Z7674 u44 44) u85 85) u101 101) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R Z887 u20 20),Z5239,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,(R (R Z6154 u44 44) u108 108),Z1773,Z1773⟩,⟨(R (R Z2850 u56 56) u63 63),Z7132,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨(R u69 Z3966 69),(R (R (R Z7839 u44 44) u101 101) u108 108),(R u69 Z3966 69),(R u69 Z3966 69)⟩⟩,⟨⟨(R (R Z1127 u70 70) u85 85),Z5390,(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨(R u7 Z1987 7),(R Z6771 u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7320 u77 77) u85 85),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩,(R u69 Z4340 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4436 69),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1235,Z5438,Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6811,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,(R (R Z7364 u77 77) u101 101),Z3318,Z3318⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4795,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R Z1415 u20 20),Z5599,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u127 Z2433 127),(R (R Z6917 u70 70) u77 77),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3519,(R Z7570 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z691,Z4982,Z691,Z691⟩,⟨Z1623,Z5745,Z1623,Z1623⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7041 u85 85),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3741,(R Z7742 u101 101),Z3741,Z3741⟩⟩,⟨⟨(R u84 Z1003 84),Z5308,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1830,(R (R Z6554 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u57 Z2939 57),Z7200,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R u69 Z4072 69)⟩⟩,⟨⟨⟨Z163,(R u69 Z4516 69),Z163,Z163⟩,⟨(R (R Z1314 u30 30) u58 58),Z5468,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2185 u108 108),Z6838,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3372,(R (R (R Z7430 u44 44) u85 85) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z546,Z4831,Z546,Z546⟩,⟨(R u84 Z1437 84),Z5620,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2515 57),(R Z6938 u70 70),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,(R Z7621 u101 101),Z3572,Z3572⟩⟩,⟨⟨Z758,Z5016,Z758,Z758⟩,⟨(R Z1656 u128 128),Z5807,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z7067 u77 77),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,⟨Z3803,(R Z7770 u101 101),Z3803,Z3803⟩⟩,⟨⟨(R u84 Z1019 84),Z5341,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1868 u108 108),(R Z6720 u70 70),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2963 121),(R Z7251 u101 101),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 Z4212 69)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R u69 Z4628 69),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1358,Z5511,Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3422,Z7486,Z3422,Z3422⟩⟩,⟨⟨Z574,Z4881,Z574,Z574⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z5648,(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,⟨Z2602,(R (R Z6972 u70 70) u85 85),Z2602,Z2602⟩,⟨Z3610,(R Z7653 u85 85),Z3610,Z3610⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5209,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1749,(R Z6006 u101 101),Z1749,Z1749⟩,⟨(R u126 Z2807 126),(R Z7095 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3854,(R (R Z7813 u44 44) u108 108),Z3854,Z3854⟩⟩,⟨⟨Z1079,Z5361,Z1079,Z1079⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6752 u85 85),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),(R Z7296 u77 77),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 Z4284 69)⟩⟩,⟨⟨⟨Z441,Z4744,Z441,Z441⟩,⟨Z1389,Z5549,Z1389,Z1389⟩,⟨(R u126 Z2380 126),(R Z6892 u70 70),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z7522,Z3456,Z3456⟩⟩,⟨⟨Z615,Z4947,Z615,Z615⟩,⟨Z1564,Z5687,Z1564,Z1564⟩,⟨Z2637,(R (R (R Z6997 u44 44) u70 70) u108 108),Z2637,Z2637⟩,⟨Z3677,(R (R Z7693 u44 44) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z908,Z5243,Z908,Z908⟩,⟨Z1787,(R Z6286 u77 77),Z1787,Z1787⟩,⟨(R u127 Z2862 127),(R Z7146 u101 101),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R u69 Z3992 69)⟩,⟨⟨(R u7 Z1137 7),Z5401,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z6777 u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3205 126),(R (R Z7332 u77 77) u85 85),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R u69 Z4356 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u69 Z4452 69),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1245 57),Z5444,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2112 121),(R Z6819 u85 85),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3325,(R (R Z7377 u77 77) u101 101),Z3325,Z3325⟩⟩,⟨⟨Z496,Z4802,Z496,Z496⟩,⟨(R u84 Z1422 84),Z5603,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u64 Z2462 64),(R (R Z6921 u70 70) u77 77),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3527,(R Z7591 u101 101),Z3527,Z3527⟩⟩,⟨⟨(R (R Z702 u70 70) u77 77),Z4986,(R (R Z702 u70 70) u77 77),(R (R Z702 u70 70) u77 77)⟩,⟨Z1633,Z5766,Z1633,Z1633⟩,⟨(R u120 Z2697 120),(R (R Z7049 u44 44) u108 108),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3763,(R (R Z7750 u44 44) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z1007 84),Z5316,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1839 u44 44),(R (R Z6638 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z2946 57),(R Z7209 u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R u69 Z4088 69)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u69 Z4540 69),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1326,Z5476,Z1326,Z1326⟩,⟨Z2189,Z6843,Z2189,Z2189⟩,⟨Z3378,(R (R Z7449 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z551,Z4836,Z551,Z551⟩,⟨Z1443,Z5626,Z1443,Z1443⟩,⟨(R u121 Z2538 121),(R Z6944 u70 70),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3581,(R Z7634 u85 85),Z3581,Z3581⟩⟩,⟨⟨Z773,Z5029,Z773,Z773⟩,⟨(R u1 Z1666 1),Z5818,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z7071,Z2735,Z2735⟩,⟨Z3809,(R Z7785 u101 101),Z3809,Z3809⟩⟩,⟨⟨Z1025,Z5345,Z1025,Z1025⟩,⟨Z1874,(R (R Z6725 u70 70) u101 101),Z1874,Z1874⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7259 u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 Z4228 69)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R u69 Z4652 69),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1366,Z5516,Z1366,Z1366⟩,⟨Z2295,(R Z6871 u101 101),Z2295,Z2295⟩,⟨Z3428,(R Z7501 u85 85),Z3428,Z3428⟩⟩,⟨⟨Z583,Z4899,Z583,Z583⟩,⟨(R u126 Z1536 126),Z5663,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2611,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2611,Z2611⟩,⟨Z3616,(R Z7660 u85 85),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z814 1),Z5220,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u97 97),(R (R Z6054 u70 70) u85 85),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u126 Z2815 126),(R Z7109 u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,(R Z7821 u101 101),Z3862,Z3862⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5371,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1971 u101 101),(R Z6758 u101 101),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u121 Z3058 121),(R Z7300 u77 77),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R u69 Z4300 69)⟩⟩,⟨⟨⟨Z456,Z4749,Z456,Z456⟩,⟨Z1393,Z5570,Z1393,Z1393⟩,⟨(R u126 Z2388 126),(R Z6896 u70 70),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z7533 u101 101),Z3471,Z3471⟩⟩,⟨⟨(R Z625 u5 5),Z4953,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1579 u63 63),Z5696,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2658,(R Z7009 u70 70),Z2658,Z2658⟩,⟨Z3710,Z7705,Z3710,Z3710⟩⟩,⟨⟨(R Z938 u20 20),Z5250,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z6370,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u120 Z2910 120),(R Z7158 u101 101),(R u120 Z2910 120),(R u120 Z2910 120)⟩,(R u69 Z4008 69)⟩,⟨⟨(R u7 Z1146 7),Z5418,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z6791,Z2041,Z2041⟩,⟨(R u126 Z3209 126),(R (R Z7338 u77 77) u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R u69 Z4380 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u69 Z4476 69),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1268 121),Z5449,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R Z6824 u85 85),Z2136,Z2136⟩,⟨Z3339,(R (R (R Z7393 u44 44) u77 77) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z515,Z4813,Z515,Z515⟩,⟨Z1427,Z5610,Z1427,Z1427⟩,⟨Z2495,(R (R Z6925 u70 70) u77 77),Z2495,Z2495⟩,⟨Z3546,Z7598,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),Z4993,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z5784,Z1638,Z1638⟩,⟨(R u84 Z2701 84),(R Z7055 u77 77),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3780,(R (R (R Z7755 u44 44) u101 101) u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u84 Z1011 84),Z5320,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1848,(R (R Z6694 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u121 Z2951 121),Z7225,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R u69 Z4104 69)⟩⟩,⟨⟨⟨Z265,(R u69 Z4572 69),Z265,Z265⟩,⟨Z1338,Z5486,Z1338,Z1338⟩,⟨(R Z2212 u44 44),Z6849,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,(R (R Z7457 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z558,Z4857,Z558,Z558⟩,⟨Z1464,Z5632,Z1464,Z1464⟩,⟨Z2563,(R (R Z6953 u70 70) u101 101),Z2563,Z2563⟩,⟨Z3591,(R (R (R Z7639 u44 44) u85 85) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z779,Z5040,Z779,Z779⟩,⟨Z1712,Z5841,Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),Z7075,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3825,Z7798,Z3825,Z3825⟩⟩,⟨⟨Z1032,Z5350,Z1032,Z1032⟩,⟨(R Z1893 u5 5),Z6733,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u57 Z3021 57),Z7267,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R u69 Z4248 69)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R u69 Z4676 69),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,Z5524,Z1374,Z1374⟩,⟨(R (R Z2318 u46 46) u61 61),Z6876,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R (R Z7506 u85 85) u101 101),Z3441,Z3441⟩⟩,⟨⟨Z593,Z4927,Z593,Z593⟩,⟨(R u126 Z1544 126),Z5672,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2617,(R Z6983 u70 70),Z2617,Z2617⟩,⟨Z3645,(R Z7666 u85 85),Z3645,Z3645⟩⟩,⟨⟨Z871,Z5235,Z871,Z871⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z6086 u44 44) u70 70) u108 108),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2837,Z7119,Z2837,Z2837⟩,⟨Z3868,(R (R Z7828 u44 44) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R (R Z1123 u70 70) u85 85),Z5378,(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6766 u77 77),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u64 Z3089 64),(R (R Z7308 u77 77) u85 85),(R u64 Z3089 64),(R u64 Z3089 64)⟩,(R u69 Z4320 69)⟩⟩,⟨⟨⟨Z461,Z4777,Z461,Z461⟩,⟨Z1398,Z5587,Z1398,Z1398⟩,⟨(R u126 Z2394 126),(R Z6902 u70 70),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3493,(R (R (R Z7553 u44 44) u101 101) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z657,Z4957,Z657,Z657⟩,⟨(R u127 Z1592 127),Z5715,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2663,(R Z7017 u70 70),Z2663,Z2663⟩,⟨Z3716,(R (R (R Z7719 u44 44) u101 101) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z952 84),Z5256,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6442,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u120 Z2917 120),(R Z7173 u77 77),(R u120 Z2917 120),(R u120 Z2917 120)⟩,(R u69 Z4028 69)⟩,⟨⟨Z1196,Z5429,Z1196,Z1196⟩,⟨(R u120 Z2068 120),Z6799,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7353 u77 77),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,(R u69 Z4396 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4424 69),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5435,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2086 57),Z6807,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R (R Z7358 u44 44) u77 77) u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z485,Z4792,Z485,Z485⟩,⟨Z1407,Z5594,Z1407,Z1407⟩,⟨(R Z2427 u63 63),(R (R Z6911 u70 70) u101 101),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3505,(R Z7567 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4977,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,Z5736,Z1614,Z1614⟩,⟨Z2674,(R (R (R Z7032 u44 44) u70 70) u108 108),Z2674,Z2674⟩,⟨Z3737,(R (R Z7737 u44 44) u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u84 Z1000 84),Z5290,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1824,(R Z6486 u85 85),Z1824,Z1824⟩,⟨(R (R u120 Z2928 120) u128 128),Z7192,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R u69 Z4060 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u69 Z4496 69),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5460,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6830,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3355,(R (R Z7419 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4828,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1432,Z5617,Z1432,Z1432⟩,⟨Z2507,(R (R Z6934 u70 70) u85 85),Z2507,Z2507⟩,⟨Z3568,(R Z7612 u101 101),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),Z5010,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,Z5800,Z1649,Z1649⟩,⟨(R u84 Z2707 84),(R Z7061 u77 77),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3789,(R (R Z7764 u44 44) u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u84 Z1016 84),Z5333,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1863,(R Z6717 u70 70),Z1863,Z1863⟩,⟨(R u121 Z2957 121),(R Z7236 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4200 69)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R u69 Z4608 69),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1347,Z5501,Z1347,Z1347⟩,⟨Z2233,Z6861,Z2233,Z2233⟩,⟨Z3412,(R Z7477 u101 101),Z3412,Z3412⟩⟩,⟨⟨(R Z571 u44 44),Z4866,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R (R Z1496 u77 77) u125 125),Z5641,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6963 u70 70),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3606,(R (R Z7646 u85 85) u101 101),Z3606,Z3606⟩⟩,⟨⟨Z800,Z5196,Z800,Z800⟩,⟨Z1726,Z5858,Z1726,Z1726⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7083 u85 85),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3839,(R Z7806 u101 101),Z3839,Z3839⟩⟩,⟨⟨(R Z1049 u5 5),Z5356,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1937,(R (R Z6744 u44 44) u108 108),Z1937,Z1937⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7288 u44 44) u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R u69 Z4272 69)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4734,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z5530,Z1384,Z1384⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R Z6888 u70 70),(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,⟨Z3451,(R Z7516 u101 101),Z3451,Z3451⟩⟩,⟨⟨Z605,Z4941,Z605,Z605⟩,⟨Z1554,Z5682,Z1554,Z1554⟩,⟨Z2623,(R Z6994 u70 70),Z2623,Z2623⟩,⟨Z3670,(R (R Z7676 u85 85) u101 101),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z901 84),Z5240,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1776,Z6162,Z1776,Z1776⟩,⟨(R u120 Z2852 120),(R (R Z7133 u44 44) u108 108),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R u69 Z3976 69),(R Z7842 u101 101),(R u69 Z3976 69),(R u69 Z3976 69)⟩⟩,⟨⟨(R Z1128 u70 70),Z5395,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R u7 Z1990 7),(R Z6772 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u108 108),(R Z7323 u77 77),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R u69 Z4344 69)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4440 69),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u57 Z1239 57),Z5439,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2099 57),(R Z6812 u101 101),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,(R (R (R Z7366 u44 44) u77 77) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4797,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R Z1419 u20 20),Z5600,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u127 Z2439 127),(R (R Z6918 u70 70) u77 77),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3521,(R (R Z7572 u85 85) u101 101),Z3521,Z3521⟩⟩,⟨⟨(R (R Z699 u70 70) u77 77),Z4983,(R (R Z699 u70 70) u77 77),(R (R Z699 u70 70) u77 77)⟩,⟨(R u64 Z1624 64),Z5748,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u120 Z2693 120),Z7043,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3750,Z7743,Z3750,Z3750⟩⟩,⟨⟨(R u84 Z1004 84),Z5313,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1831,Z6562,Z1831,Z1831⟩,⟨(R u57 Z2940 57),(R Z7203 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R u69 Z4076 69)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u69 Z4524 69),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1317,Z5471,Z1317,Z1317⟩,⟨(R Z2186 u108 108),Z6840,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3373,(R (R Z7440 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z547,Z4832,Z547,Z547⟩,⟨(R u84 Z1438 84),Z5621,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2518 57),(R Z6939 u70 70),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z7622 u101 101),Z3574,Z3574⟩⟩,⟨⟨Z761,Z5017,Z761,Z761⟩,⟨(R Z1657 u128 128),Z5809,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 (R u84 Z2711 84) 120),Z7068,(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩,⟨Z3805,(R Z7776 u101 101),Z3805,Z3805⟩⟩,⟨⟨(R u84 Z1020 84),Z5342,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1869 u108 108),(R Z6721 u70 70),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7253 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R u69 Z4216 69)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R u69 Z4632 69),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1362,Z5512,Z1362,Z1362⟩,⟨(R Z2239 u108 108),Z6867,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3424,(R Z7489 u85 85),Z3424,Z3424⟩⟩,⟨⟨Z575,Z4887,Z575,Z575⟩,⟨(R u126 Z1530 126),Z5654,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2607,(R (R Z6973 u70 70) u85 85),Z2607,Z2607⟩,⟨Z3611,(R (R Z7654 u85 85) u101 101),Z3611,Z3611⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5210,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1750,(R (R Z6014 u44 44) u108 108),Z1750,Z1750⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7103 u44 44) u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3858,(R (R Z7814 u44 44) u108 108),Z3858,Z3858⟩⟩,⟨⟨Z1082,Z5365,Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),Z6754,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7297 u77 77),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R u69 Z4288 69)⟩⟩,⟨⟨⟨Z446,Z4745,Z446,Z446⟩,⟨Z1390,Z5557,Z1390,Z1390⟩,⟨(R u126 Z2382 126),(R Z6893 u70 70),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z7524,Z3458,Z3458⟩⟩,⟨⟨Z618,Z4948,Z618,Z618⟩,⟨Z1565,Z5688,Z1565,Z1565⟩,⟨Z2639,(R Z6999 u70 70),Z2639,Z2639⟩,⟨Z3689,Z7695,Z3689,Z3689⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5245,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z1788,(R (R Z6334 u44 44) u108 108),Z1788,Z1788⟩,⟨(R u120 Z2905 120),Z7147,(R u120 Z2905 120),(R u120 Z2905 120)⟩,(R u69 Z3996 69)⟩,⟨⟨(R u7 Z1139 7),Z5406,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6783,Z2030,Z2030⟩,⟨(R u126 Z3206 126),(R (R Z7333 u77 77) u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R u69 Z4364 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4456 69),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),Z5445,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),(R Z6820 u85 85),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,(R (R (R Z7379 u44 44) u77 77) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z497,Z4803,Z497,Z497⟩,⟨Z1423,Z5606,Z1423,Z1423⟩,⟨Z2482,(R (R Z6922 u70 70) u77 77),Z2482,Z2482⟩,⟨Z3531,(R (R Z7593 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z703 u70 70) u77 77),Z4987,(R (R Z703 u70 70) u77 77),(R (R Z703 u70 70) u77 77)⟩,⟨Z1634,Z5772,Z1634,Z1634⟩,⟨(R u120 Z2698 120),Z7051,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3775,Z7752,Z3775,Z3775⟩⟩,⟨⟨(R u84 Z1008 84),Z5317,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1842 u44 44),(R (R (R Z6658 u44 44) u101 101) u108 108),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z2947 57),(R (R Z7211 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R u69 Z4092 69)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u69 Z4548 69),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1328,Z5479,Z1328,Z1328⟩,⟨Z2204,(R (R Z6844 u44 44) u108 108),Z2204,Z2204⟩,⟨Z3382,Z7451,Z3382,Z3382⟩⟩,⟨⟨Z552,Z4841,Z552,Z552⟩,⟨Z1447,Z5627,Z1447,Z1447⟩,⟨(R u121 Z2544 121),(R (R Z6947 u70 70) u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3585,(R Z7635 u85 85),Z3585,Z3585⟩⟩,⟨⟨Z774,Z5034,Z774,Z774⟩,⟨(R u1 Z1669 1),Z5821,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2738,Z7072,Z2738,Z2738⟩,⟨Z3821,(R Z7786 u101 101),Z3821,Z3821⟩⟩,⟨⟨Z1027,Z5346,Z1027,Z1027⟩,⟨Z1876,(R (R (R Z6727 u44 44) u70 70) u108 108),Z1876,Z1876⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7261 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R u69 Z4232 69)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R u69 Z4656 69),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1367,Z5519,Z1367,Z1367⟩,⟨Z2310,(R Z6872 u101 101),Z2310,Z2310⟩,⟨Z3430,(R Z7502 u85 85),Z3430,Z3430⟩⟩,⟨⟨Z584,Z4921,Z584,Z584⟩,⟨(R u126 Z1539 126),Z5665,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2612,(R (R (R (R Z6978 u44 44) u70 70) u85 85) u108 108),Z2612,Z2612⟩,⟨Z3620,(R Z7662 u85 85),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),Z5222,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6058 u70 70),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u126 Z2816 126),(R (R Z7112 u85 85) u101 101),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R Z7822 u101 101),Z3863,Z3863⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5375,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z6760 u44 44) u108 108),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u121 Z3059 121),(R (R Z7301 u77 77) u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 Z4308 69)⟩⟩,⟨⟨⟨Z457,Z4768,Z457,Z457⟩,⟨Z1394,Z5575,Z1394,Z1394⟩,⟨(R u126 Z2390 126),(R (R (R Z6897 u44 44) u70 70) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,(R (R Z7535 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z652,Z4954,Z652,Z652⟩,⟨Z1580,Z5698,Z1580,Z1580⟩,⟨Z2660,(R Z7011 u70 70),Z2660,Z2660⟩,⟨Z3712,Z7707,Z3712,Z3712⟩⟩,⟨⟨(R Z940 u20 20),Z5251,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z6386 u44 44) u108 108),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u120 Z2911 120),(R (R (R Z7159 u44 44) u101 101) u108 108),(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R u69 Z4012 69)⟩,⟨⟨(R u7 Z1148 7),Z5420,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),Z6793,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R (R (R Z7339 u44 44) u77 77) u85 85) u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R u69 Z4384 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u69 Z4480 69),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1274 121),Z5450,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6826 u85 85),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3341,(R (R (R Z7394 u44 44) u77 77) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z519,Z4819,Z519,Z519⟩,⟨(R u84 Z1428 84),Z5611,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R (R Z6926 u70 70) u77 77) u101 101),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3550,(R Z7599 u101 101),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),Z4995,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5789,Z1640,Z1640⟩,⟨(R u84 Z2702 84),(R (R Z7056 u77 77) u85 85),(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3782,(R Z7756 u101 101),Z3782,Z3782⟩⟩,⟨⟨(R u84 Z1012 84),Z5322,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1850,(R (R Z6698 u44 44) u108 108),Z1850,Z1850⟩,⟨(R u121 Z2952 121),(R Z7227 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R u69 Z4108 69)⟩⟩,⟨⟨⟨Z267,(R u69 Z4576 69),Z267,Z267⟩,⟨Z1339,Z5489,Z1339,Z1339⟩,⟨(R Z2213 u44 44),(R Z6850 u101 101),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3388,(R Z7468 u101 101),Z3388,Z3388⟩⟩,⟨⟨Z560,Z4861,Z560,Z560⟩,⟨(R (R Z1469 u30 30) u61 61),Z5633,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2576,(R (R (R Z6955 u44 44) u70 70) u108 108),Z2576,Z2576⟩,⟨Z3593,(R Z7641 u85 85),Z3593,Z3593⟩⟩,⟨⟨Z780,Z5045,Z780,Z780⟩,⟨Z1715,Z5843,Z1715,Z1715⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7076 u101 101),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,(R (R Z7799 u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨Z1038,Z5352,Z1038,Z1038⟩,⟨Z1924,Z6735,Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R (R Z7268 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 Z4256 69)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R u69 Z4688 69),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,Z5525,Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6879 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,(R (R (R Z7508 u44 44) u85 85) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z596 u108 108),Z4930,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1545 126),Z5673,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2618,(R (R (R Z6988 u44 44) u70 70) u108 108),Z2618,Z2618⟩,⟨Z3649,(R (R Z7667 u85 85) u101 101),Z3649,Z3649⟩⟩,⟨⟨Z882,Z5236,Z882,Z882⟩,⟨Z1765,(R Z6094 u70 70),Z1765,Z1765⟩,⟨Z2838,Z7128,Z2838,Z2838⟩,⟨Z3875,Z7832,Z3875,Z3875⟩⟩,⟨⟨(R Z1124 u85 85),Z5380,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R Z1976 u70 70),(R (R Z6767 u77 77) u85 85),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7309 u77 77),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,(R u69 Z4324 69)⟩⟩,⟨⟨⟨Z462,Z4782,Z462,Z462⟩,⟨Z1400,Z5588,Z1400,Z1400⟩,⟨Z2401,(R Z6903 u70 70),Z2401,Z2401⟩,⟨Z3498,(R Z7555 u101 101),Z3498,Z3498⟩⟩,⟨⟨Z663,Z4959,Z663,Z663⟩,⟨(R (R Z1600 u79 79) u87 87),Z5723,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2664,(R (R Z7022 u70 70) u101 101),Z2664,Z2664⟩,⟨Z3718,(R (R Z7723 u44 44) u108 108),Z3718,Z3718⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5266,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z1818,(R Z6450 u85 85),Z1818,Z1818⟩,⟨(R u120 Z2920 120),(R Z7174 u77 77),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R u69 Z4032 69)⟩,⟨⟨(R Z1203 u20 20),Z5431,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2070 120),(R Z6800 u101 101),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7354 u77 77),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,(R u69 Z4400 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4428 69),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u120 Z1223 120),Z5436,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2089 57),Z6808,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7360 u77 77),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4793,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1410,Z5596,Z1410,Z1410⟩,⟨Z2428,(R (R (R Z6913 u44 44) u70 70) u108 108),Z2428,Z2428⟩,⟨Z3506,(R Z7568 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4979,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u64 Z1615 64),Z5741,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2680,(R Z7037 u77 77),Z2680,Z2680⟩,⟨Z3738,Z7739,Z3738,Z3738⟩⟩,⟨⟨(R u84 Z1001 84),Z5296,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1825,(R (R Z6518 u44 44) u108 108),Z1825,Z1825⟩,⟨(R (R u120 Z2929 120) u128 128),(R Z7196 u101 101),(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩,(R u69 Z4064 69)⟩⟩,⟨⟨⟨Z141,(R u69 Z4500 69),Z141,Z141⟩,⟨(R (R Z1311 u30 30) u58 58),Z5462,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2180,Z6832,Z2180,Z2180⟩,⟨Z3357,(R Z7423 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4829,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u84 Z1434 84),Z5618,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2509 57),(R Z6936 u70 70),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R (R Z7614 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z723 7),Z5014,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1654 u128 128),Z5802,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u84 Z2708 84),(R (R Z7062 u77 77) u101 101),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3800,(R (R Z7765 u44 44) u108 108),Z3800,Z3800⟩⟩,⟨⟨(R u84 Z1017 84),Z5338,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1865 u108 108),(R Z6718 u70 70),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2961 121),(R (R Z7244 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4204 69)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R u69 Z4616 69),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1349,Z5504,Z1349,Z1349⟩,⟨(R Z2236 u108 108),(R Z6863 u101 101),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3413,Z7481,Z3413,Z3413⟩⟩,⟨⟨(R Z572 u44 44),Z4874,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u125 125),Z5643,(R (R (R Z1497 u77 77) u85 85) u125 125),(R (R (R Z1497 u77 77) u85 85) u125 125)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6965 u70 70) u101 101),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3608,(R (R (R Z7648 u44 44) u85 85) u108 108),Z3608,Z3608⟩⟩,⟨⟨Z803,Z5198,Z803,Z803⟩,⟨Z1729,Z5864,Z1729,Z1729⟩,⟨(R u126 Z2803 126),Z7085,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3840,(R (R Z7808 u44 44) u108 108),Z3840,Z3840⟩⟩,⟨⟨Z1076,Z5357,Z1076,Z1076⟩,⟨(R (R Z1945 u46 46) u54 54),Z6746,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7293 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4276 69)⟩⟩,⟨⟨⟨Z410,Z4736,Z410,Z410⟩,⟨Z1386,Z5540,Z1386,Z1386⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R Z6889 u70 70) u85 85),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,⟨Z3452,(R (R Z7518 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z609,Z4945,Z609,Z609⟩,⟨Z1555,Z5683,Z1555,Z1555⟩,⟨Z2632,(R (R Z6995 u70 70) u101 101),Z2632,Z2632⟩,⟨Z3671,(R (R (R Z7683 u44 44) u85 85) u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u84 Z903 84),Z5241,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1777,(R (R Z6218 u44 44) u108 108),Z1777,Z1777⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7135,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,⟨(R u69 Z3984 69),(R (R Z7844 u44 44) u108 108),(R u69 Z3984 69),(R u69 Z3984 69)⟩⟩,⟨⟨(R u7 Z1132 7),Z5397,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R (R Z6773 u77 77) u101 101),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u108 108) u128 128),(R (R Z7326 u77 77) u101 101),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩,(R u69 Z4348 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u69 Z4444 69),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1242 57),Z5441,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),(R (R Z6814 u44 44) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3321,(R (R Z7371 u77 77) u101 101),Z3321,Z3321⟩⟩,⟨⟨(R Z492 u66 66),Z4800,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R Z1420 u20 20),Z5601,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6919 u70 70) u77 77),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3522,Z7588,Z3522,Z3522⟩⟩,⟨⟨(R (R Z700 u70 70) u77 77),Z4984,(R (R Z700 u70 70) u77 77),(R (R Z700 u70 70) u77 77)⟩,⟨(R u64 Z1626 64),Z5759,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2695,Z7044,Z2695,Z2695⟩,⟨Z3756,(R Z7748 u101 101),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z1005 84),Z5314,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1834,(R (R Z6614 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u57 Z2941 57),Z7204,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R u69 Z4080 69)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u69 Z4528 69),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1322,Z5473,Z1322,Z1322⟩,⟨Z2187,Z6841,Z2187,Z2187⟩,⟨Z3375,Z7444,Z3375,Z3375⟩⟩,⟨⟨Z548,Z4833,Z548,Z548⟩,⟨Z1439,Z5623,Z1439,Z1439⟩,⟨(R u57 Z2521 57),(R (R Z6940 u70 70) u101 101),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3575,(R (R Z7628 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z770,Z5019,Z770,Z770⟩,⟨(R Z1658 u128 128),Z5812,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u84 Z2712 84),Z7069,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3806,(R Z7782 u101 101),Z3806,Z3806⟩⟩,⟨⟨(R u84 Z1021 84),Z5343,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1870 u108 108),(R Z6722 u70 70),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7255,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4220 69)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u69 Z4636 69),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1363,Z5513,Z1363,Z1363⟩,⟨(R Z2240 u108 108),(R Z6869 u101 101),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3425,Z7491,Z3425,Z3425⟩⟩,⟨⟨Z577,Z4892,Z577,Z577⟩,⟨(R u126 Z1533 126),Z5656,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2608,(R (R Z6974 u70 70) u85 85),Z2608,Z2608⟩,⟨Z3613,(R (R (R Z7656 u44 44) u85 85) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5211,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1752,Z6022,Z1752,Z1752⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7107 u85 85),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3859,Z7815,Z3859,Z3859⟩⟩,⟨⟨Z1088,Z5366,Z1088,Z1088⟩,⟨Z1961,Z6755,Z1961,Z1961⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7298 u77 77),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R u69 Z4292 69)⟩⟩,⟨⟨⟨Z452,Z4746,Z452,Z452⟩,⟨Z1391,Z5559,Z1391,Z1391⟩,⟨(R u126 Z2384 126),(R Z6894 u70 70),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z7525 u101 101),Z3469,Z3469⟩⟩,⟨⟨(R Z620 u5 5),Z4950,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1574,Z5689,Z1574,Z1574⟩,⟨Z2645,(R (R Z7003 u70 70) u101 101),Z2645,Z2645⟩,⟨Z3707,(R (R Z7701 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨Z917,Z5247,Z917,Z917⟩,⟨Z1789,(R Z6354 u85 85),Z1789,Z1789⟩,⟨(R u120 Z2907 120),(R (R Z7148 u44 44) u108 108),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R u69 Z4000 69)⟩,⟨⟨(R u7 Z1141 7),Z5410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,(R Z6787 u101 101),Z2031,Z2031⟩,⟨(R u126 Z3207 126),(R (R Z7334 u77 77) u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R u69 Z4372 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u69 Z4464 69),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1254 57),Z5446,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2121 121),(R Z6822 u85 85),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3327,(R (R (R (R Z7384 u44 44) u77 77) u101 101) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z503,Z4806,Z503,Z503⟩,⟨(R u84 Z1425 84),Z5608,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2484,(R (R Z6923 u70 70) u77 77),Z2484,Z2484⟩,⟨Z3534,Z7595,Z3534,Z3534⟩⟩,⟨⟨(R Z704 u70 70),Z4989,(R Z704 u70 70),(R Z704 u70 70)⟩,⟨Z1635,Z5777,Z1635,Z1635⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z7053 u77 77),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,⟨Z3776,Z7753,Z3776,Z3776⟩⟩,⟨⟨(R u84 Z1009 84),Z5318,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1845,(R Z6666 u101 101),Z1845,Z1845⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7218,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R u69 Z4096 69)⟩⟩,⟨⟨⟨Z261,(R u69 Z4560 69),Z261,Z261⟩,⟨Z1336,Z5481,Z1336,Z1336⟩,⟨Z2207,Z6846,Z2207,Z2207⟩,⟨Z3384,Z7454,Z3384,Z3384⟩⟩,⟨⟨Z554,Z4845,Z554,Z554⟩,⟨Z1459,Z5628,Z1459,Z1459⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z6950 u70 70),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3586,(R Z7636 u85 85),Z3586,Z3586⟩⟩,⟨⟨Z775,Z5037,Z775,Z775⟩,⟨(R u1 Z1672 1),Z5826,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7073,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3823,(R (R Z7792 u44 44) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z1028,Z5347,Z1028,Z1028⟩,⟨Z1879,(R Z6730 u70 70),Z1879,Z1879⟩,⟨Z3018,Z7263,Z3018,Z3018⟩,(R u69 Z4236 69)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R u69 Z4660 69),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,Z5522,Z1372,Z1372⟩,⟨Z2313,(R Z6873 u101 101),Z2313,Z2313⟩,⟨Z3437,(R Z7503 u85 85),Z3437,Z3437⟩⟩,⟨⟨Z586,Z4924,Z586,Z586⟩,⟨(R u126 Z1541 126),Z5668,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R (R Z6980 u70 70) u85 85),Z2613,Z2613⟩,⟨Z3627,(R (R (R Z7663 u44 44) u85 85) u108 108),Z3627,Z3627⟩⟩,⟨⟨(R u1 Z823 1),Z5228,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6070 u70 70),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u126 Z2818 126),(R (R (R Z7114 u44 44) u85 85) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,(R (R Z7823 u44 44) u108 108),Z3864,Z3864⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5376,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1973 u70 70) u101 101),Z6762,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u121 Z3060 121),(R (R (R Z7303 u44 44) u77 77) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R u69 Z4316 69)⟩⟩,⟨⟨⟨Z458,Z4771,Z458,Z458⟩,⟨Z1395,Z5579,Z1395,Z1395⟩,⟨(R u126 Z2391 126),(R Z6900 u70 70),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,Z7541,Z3488,Z3488⟩⟩,⟨⟨Z653,Z4955,Z653,Z653⟩,⟨(R u127 Z1583 127),Z5700,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2661,(R (R (R Z7012 u44 44) u70 70) u108 108),Z2661,Z2661⟩,⟨Z3713,(R (R Z7708 u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R Z942 u20 20),Z5253,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6394,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u120 Z2914 120),(R Z7161 u101 101),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R u69 Z4020 69)⟩,⟨⟨(R u7 Z1149 7),Z5421,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u56 56),(R Z6794 u85 85),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3254 127),(R (R Z7341 u77 77) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R u69 Z4388 69)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u69 Z4484 69),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5452,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6827 u85 85),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7399 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z529,Z4824,Z529,Z529⟩,⟨(R u84 Z1429 84),Z5612,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R (R (R Z6928 u44 44) u70 70) u77 77) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3563,(R (R Z7601 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),Z4996,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,Z5791,Z1643,Z1643⟩,⟨(R u120 Z2703 120),(R Z7057 u77 77),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3783,(R Z7757 u101 101),Z3783,Z3783⟩⟩,⟨⟨(R u84 Z1013 84),Z5325,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1851,(R Z6713 u70 70),Z1851,Z1851⟩,⟨(R u121 Z2953 121),(R Z7229 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R u69 Z4116 69)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4584 69),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1340,Z5490,Z1340,Z1340⟩,⟨(R Z2214 u44 44),Z6856,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3390,(R (R Z7470 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z563,Z4862,Z563,Z563⟩,⟨(R (R Z1470 u30 30) u61 61),Z5634,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6957 u70 70),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3594,(R Z7642 u85 85),Z3594,Z3594⟩⟩,⟨⟨Z781,Z5049,Z781,Z781⟩,⟨Z1717,Z5845,Z1717,Z1717⟩,⟨(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R Z7078 u44 44) u108 108),(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z2769 u85 85) u101 101) u125 125)⟩,⟨Z3833,Z7801,Z3833,Z3833⟩⟩,⟨⟨Z1041,Z5353,Z1041,Z1041⟩,⟨Z1925,Z6738,Z1925,Z1925⟩,⟨(R u57 Z3032 57),(R Z7278 u101 101),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R u69 Z4260 69)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u69 Z4696 69),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z5526,Z1378,Z1378⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z6884 u70 70),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3445,(R Z7510 u85 85),Z3445,Z3445⟩⟩,⟨⟨(R Z597 u108 108),Z4935,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1546 126),Z5676,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2619,(R Z6990 u70 70),Z2619,Z2619⟩,⟨Z3653,(R (R (R Z7669 u44 44) u85 85) u108 108),Z3653,Z3653⟩⟩,⟨⟨Z884,Z5237,Z884,Z884⟩,⟨Z1766,(R Z6122 u85 85),Z1766,Z1766⟩,⟨(R (R Z2847 u56 56) u63 63),Z7130,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩,⟨Z3881,(R (R (R Z7833 u44 44) u101 101) u108 108),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1125 u70 70) u85 85),Z5385,(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨(R u7 Z1984 7),(R Z6768 u77 77),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7310 u77 77),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩,(R u69 Z4328 69)⟩⟩,⟨⟨⟨Z478,Z4784,Z478,Z478⟩,⟨Z1401,Z5589,Z1401,Z1401⟩,⟨Z2402,(R (R Z6905 u70 70) u85 85),Z2402,Z2402⟩,⟨Z3500,(R Z7556 u101 101),Z3500,Z3500⟩⟩,⟨⟨(R Z673 u30 30),Z4964,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1606,Z5730,Z1606,Z1606⟩,⟨Z2666,(R (R (R (R Z7023 u44 44) u70 70) u101 101) u108 108),Z2666,Z2666⟩,⟨Z3719,(R (R Z7728 u44 44) u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u84 Z997 84),Z5275,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,(R Z6458 u85 85),Z1819,Z1819⟩,⟨(R u120 Z2923 120),(R (R Z7176 u77 77) u85 85),(R u120 Z2923 120),(R u120 Z2923 120)⟩,(R u69 Z4036 69)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),Z5432,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2073 120),(R (R Z6802 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7355 u77 77),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,(R u69 Z4404 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4432 69),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5437,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2091 57),Z6809,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3317,(R Z7363 u77 77),Z3317,Z3317⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4794,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1413,Z5598,Z1413,Z1413⟩,⟨(R u127 Z2430 127),(R Z6915 u70 70),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3517,(R Z7569 u85 85),Z3517,Z3517⟩⟩,⟨⟨Z690,Z4981,Z690,Z690⟩,⟨(R u64 Z1616 64),Z5743,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2691 u20 20) u56 56),Z7038,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3739,Z7741,Z3739,Z3739⟩⟩,⟨⟨(R u84 Z1002 84),Z5301,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1828,Z6526,Z1828,Z1828⟩,⟨(R (R u120 Z2930 120) u128 128),(R (R Z7198 u44 44) u108 108),(R (R u120 Z2930 120) u128 128),(R (R u120 Z2930 120) u128 128)⟩,(R u69 Z4068 69)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u69 Z4508 69),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5466,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2183 u108 108),(R (R Z6835 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3359,(R (R Z7428 u85 85) u101 101),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z4830,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R u84 Z1435 84),Z5619,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2512 57),(R Z6937 u70 70),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R (R (R Z7619 u44 44) u101 101) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),Z5015,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1655 u128 128),Z5805,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 Z2709 120),(R (R (R Z7064 u44 44) u77 77) u108 108),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3801,Z7768,Z3801,Z3801⟩⟩,⟨⟨(R u84 Z1018 84),Z5340,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1867,(R (R Z6719 u70 70) u85 85),Z1867,Z1867⟩,⟨(R u121 Z2962 121),Z7248,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4208 69)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R u69 Z4624 69),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1355,Z5509,Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z6864,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3418,(R (R Z7484 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨Z573,Z4876,Z573,Z573⟩,⟨(R (R (R Z1498 u77 77) u85 85) u125 125),Z5645,(R (R (R Z1498 u77 77) u85 85) u125 125),(R (R (R Z1498 u77 77) u85 85) u125 125)⟩,⟨Z2596,(R (R Z6971 u70 70) u85 85),Z2596,Z2596⟩,⟨Z3609,(R Z7650 u85 85),Z3609,Z3609⟩⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z5206,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨Z1730,(R Z5982 u85 85),Z1730,Z1730⟩,⟨(R u126 Z2806 126),(R Z7089 u101 101),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3841,Z7810,Z3841,Z3841⟩⟩,⟨⟨Z1077,Z5358,Z1077,Z1077⟩,⟨(R (R Z1948 u46 46) u54 54),Z6751,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3047 121),(R (R Z7295 u77 77) u85 85),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R u69 Z4280 69)⟩⟩,⟨⟨⟨Z440,Z4738,Z440,Z440⟩,⟨Z1388,Z5544,Z1388,Z1388⟩,⟨(R u126 Z2377 126),(R Z6891 u70 70),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,Z7520,Z3454,Z3454⟩⟩,⟨⟨Z611,Z4946,Z611,Z611⟩,⟨Z1556,Z5685,Z1556,Z1556⟩,⟨Z2634,(R Z6996 u70 70),Z2634,Z2634⟩,⟨Z3675,Z7690,Z3675,Z3675⟩⟩,⟨⟨(R u84 Z905 84),Z5242,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1782,(R (R (R Z6278 u44 44) u77 77) u108 108),Z1782,Z1782⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z7139 u101 101),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,(R u69 Z3988 69)⟩,⟨⟨(R u7 Z1135 7),Z5399,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z6775 u44 44) u77 77) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R (R (R Z7328 u44 44) u77 77) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R u69 Z4352 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u69 Z4448 69),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1244 57),Z5443,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),(R Z6818 u85 85),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3322,(R Z7375 u77 77),Z3322,Z3322⟩⟩,⟨⟨Z493,Z4801,Z493,Z493⟩,⟨Z1421,Z5602,Z1421,Z1421⟩,⟨Z2454,(R (R (R Z6920 u70 70) u77 77) u85 85),Z2454,Z2454⟩,⟨Z3524,Z7590,Z3524,Z3524⟩⟩,⟨⟨(R Z701 u77 77),Z4985,(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R Z1627 u30 30),Z5761,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u84 Z2696 84),(R Z7047 u101 101),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3757,Z7749,Z3757,Z3757⟩⟩,⟨⟨(R u84 Z1006 84),Z5315,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1837,Z6622,Z1837,Z1837⟩,⟨(R u57 Z2945 57),Z7205,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R u69 Z4084 69)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R u69 Z4536 69),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1325,Z5474,Z1325,Z1325⟩,⟨(R Z2188 u108 108),(R Z6842 u101 101),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3376,(R Z7447 u101 101),Z3376,Z3376⟩⟩,⟨⟨Z549,Z4834,Z549,Z549⟩,⟨(R u84 Z1440 84),Z5625,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2535 121),(R (R (R Z6942 u44 44) u70 70) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7633 u85 85),Z3579,Z3579⟩⟩,⟨⟨Z771,Z5027,Z771,Z771⟩,⟨(R u1 Z1663 1),Z5817,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R Z7070 u85 85),Z2719,Z2719⟩,⟨Z3808,(R (R (R Z7783 u44 44) u101 101) u108 108),Z3808,Z3808⟩⟩,⟨⟨(R u84 Z1022 84),Z5344,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1873,(R Z6724 u70 70),Z1873,Z1873⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7258,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4224 69)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R u69 Z4644 69),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1364,Z5514,Z1364,Z1364⟩,⟨Z2241,(R (R (R Z6870 u44 44) u101 101) u108 108),Z2241,Z2241⟩,⟨Z3427,Z7492,Z3427,Z3427⟩⟩,⟨⟨Z578,Z4896,Z578,Z578⟩,⟨(R u126 Z1535 126),Z5661,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2610,(R (R Z6975 u70 70) u85 85),Z2610,Z2610⟩,⟨Z3614,(R Z7658 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R Z810 u72 72),Z5215,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1755,(R Z6046 u70 70),Z1755,Z1755⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7108 u85 85),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3861,(R Z7818 u101 101),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5368,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1962,Z6757,Z1962,Z1962⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7299 u77 77),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R u69 Z4296 69)⟩⟩,⟨⟨⟨Z453,Z4747,Z453,Z453⟩,⟨Z1392,Z5564,Z1392,Z1392⟩,⟨(R u126 Z2386 126),(R (R Z6895 u70 70) u101 101),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R (R Z7527 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z621 u5 5),Z4952,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1578 u63 63),Z5691,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2651,(R Z7007 u70 70),Z2651,Z2651⟩,⟨Z3708,Z7703,Z3708,Z3708⟩⟩,⟨⟨Z932,Z5249,Z932,Z932⟩,⟨Z1799,Z6358,Z1799,Z1799⟩,⟨(R u120 Z2908 120),(R (R Z7154 u44 44) u108 108),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R u69 Z4004 69)⟩,⟨⟨(R u7 Z1143 7),Z5413,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,(R (R Z6789 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u126 Z3208 126),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R u69 Z4376 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u69 Z4472 69),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1265 121),Z5447,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6823 u85 85) u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3337,(R (R Z7386 u77 77) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z514,Z4811,Z514,Z514⟩,⟨Z1426,Z5609,Z1426,Z1426⟩,⟨Z2489,(R (R Z6924 u70 70) u77 77),Z2489,Z2489⟩,⟨Z3545,Z7596,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),Z4991,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z5781,Z1637,Z1637⟩,⟨Z2700,(R Z7054 u77 77),Z2700,Z2700⟩,⟨Z3778,(R Z7754 u101 101),Z3778,Z3778⟩⟩,⟨⟨(R u84 Z1010 84),Z5319,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1847,(R (R Z6674 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u121 Z2949 121),(R Z7221 u101 101),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R u69 Z4100 69)⟩⟩,⟨⟨⟨Z262,(R u69 Z4564 69),Z262,Z262⟩,⟨Z1337,Z5483,Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z6847,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,(R Z7455 u101 101),Z3385,Z3385⟩⟩,⟨⟨Z557,Z4847,Z557,Z557⟩,⟨Z1461,Z5630,Z1461,Z1461⟩,⟨Z2560,(R Z6951 u70 70),Z2560,Z2560⟩,⟨Z3589,(R (R Z7637 u85 85) u101 101),Z3589,Z3589⟩⟩,⟨⟨Z777,Z5038,Z777,Z777⟩,⟨Z1680,Z5833,Z1680,Z1680⟩,⟨(R (R Z2741 u54 54) u61 61),Z7074,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3824,(R Z7797 u101 101),Z3824,Z3824⟩⟩,⟨⟨Z1030,Z5348,Z1030,Z1030⟩,⟨Z1885,(R Z6732 u77 77),Z1885,Z1885⟩,⟨(R u57 Z3020 57),(R Z7266 u101 101),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4240 69)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R u69 Z4668 69),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z5523,Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6874 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3439,(R Z7505 u85 85),Z3439,Z3439⟩⟩,⟨⟨Z589,Z4925,Z589,Z589⟩,⟨(R u126 Z1542 126),Z5670,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2616,(R (R Z6981 u70 70) u85 85),Z2616,Z2616⟩,⟨Z3642,(R Z7664 u85 85),Z3642,Z3642⟩⟩,⟨⟨Z864,Z5233,Z864,Z864⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6078 u70 70) u101 101),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2825,Z7118,Z2825,Z2825⟩,⟨Z3866,Z7825,Z3866,Z3866⟩⟩,⟨⟨Z1113,Z5377,Z1113,Z1113⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6764 u77 77),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z3071,(R Z7305 u77 77),Z3071,Z3071⟩,Z4317⟩⟩,⟨⟨⟨Z459,Z4774,Z459,Z459⟩,⟨Z1397,Z5582,Z1397,Z1397⟩,⟨(R u126 Z2393 126),(R (R Z6901 u70 70) u77 77),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,(R (R Z7542 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z654,Z4956,Z654,Z654⟩,⟨(R u127 Z1586 127),Z5703,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2662,(R (R Z7016 u70 70) u101 101),Z2662,Z2662⟩,⟨Z3715,(R (R Z7714 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨Z943,Z5254,Z943,Z943⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z6434 u44 44) u108 108),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u120 Z2916 120),(R (R Z7168 u44 44) u108 108),(R u120 Z2916 120),(R u120 Z2916 120)⟩,(R u69 Z4024 69)⟩,⟨⟨Z1182,Z5424,Z1182,Z1182⟩,⟨Z2067,Z6795,Z2067,Z2067⟩,⟨(R u127 Z3257 127),(R Z7343 u77 77),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R u69 Z4392 69)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u69 Z4488 69),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1288,Z5457,Z1288,Z1288⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6828 u85 85),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3352,(R Z7405 u101 101),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z4826,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1430,Z5613,Z1430,Z1430⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6930 u70 70) u77 77),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3564,Z7603,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),Z4998,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,Z5794,Z1644,Z1644⟩,⟨(R u120 Z2704 120),(R Z7058 u77 77),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3786,(R Z7758 u101 101),Z3786,Z3786⟩⟩,⟨⟨(R u84 Z1014 84),Z5327,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1856,(R (R Z6715 u70 70) u77 77),Z1856,Z1856⟩,⟨(R u121 Z2955 121),(R (R Z7232 u85 85) u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 Z4192 69)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4596 69),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨Z2226,Z6858,Z2226,Z2226⟩,⟨Z3403,(R Z7474 u101 101),Z3403,Z3403⟩⟩,⟨⟨(R Z569 u44 44),Z4863,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5636,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6959 u70 70) u85 85),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3595,(R Z7643 u85 85),Z3595,Z3595⟩⟩,⟨⟨Z796,Z5052,Z796,Z796⟩,⟨Z1723,Z5848,Z1723,Z1723⟩,⟨(R (R (R Z2770 u85 85) u101 101) u125 125),Z7080,(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R (R Z2770 u85 85) u101 101) u125 125)⟩,⟨Z3835,(R Z7803 u101 101),Z3835,Z3835⟩⟩,⟨⟨(R Z1044 u5 5),Z5354,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1928,Z6741,Z1928,Z1928⟩,⟨(R u57 Z3033 57),(R (R (R Z7279 u44 44) u101 101) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R u69 Z4264 69)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R u69 Z4704 69),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,Z5527,Z1379,Z1379⟩,⟨(R (R Z2344 u77 77) u125 125),(R (R Z6885 u70 70) u77 77),(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,⟨Z3446,(R Z7511 u85 85),Z3446,Z3446⟩⟩,⟨⟨(R Z598 u108 108),Z4939,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1547,Z5678,Z1547,Z1547⟩,⟨Z2620,(R Z6992 u70 70),Z2620,Z2620⟩,⟨Z3656,(R Z7671 u85 85),Z3656,Z3656⟩⟩,⟨⟨(R Z885 u20 20),Z5238,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1771,Z6138,Z1771,Z1771⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7131 u101 101),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨(R u69 Z3942 69),(R (R (R Z7838 u44 44) u101 101) u108 108),(R u69 Z3942 69),(R u69 Z3942 69)⟩⟩,⟨⟨(R (R Z1126 u70 70) u85 85),Z5388,(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨(R u7 Z1986 7),(R Z6770 u77 77),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3119 u128 128),(R (R Z7314 u77 77) u101 101),(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R u69 Z4332 69)⟩⟩,⟨⟨⟨Z479,Z4786,Z479,Z479⟩,⟨Z1404,Z5590,Z1404,Z1404⟩,⟨(R Z2425 u63 63),(R Z6906 u70 70),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3501,(R (R Z7562 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4966,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1611,Z5733,Z1611,Z1611⟩,⟨Z2668,(R (R Z7025 u70 70) u101 101),Z2668,Z2668⟩,⟨Z3722,Z7734,Z3722,Z3722⟩⟩,⟨⟨(R u84 Z998 84),Z5280,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1821,(R Z6462 u85 85),Z1821,Z1821⟩,⟨(R (R u120 Z2925 120) u128 128),(R Z7178 u77 77),(R (R u120 Z2925 120) u128 128),(R (R u120 Z2925 120) u128 128)⟩,(R u69 Z4044 69)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z5433,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6805,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7356 u77 77) u101 101),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,(R u69 Z4408 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28113 ok28113)
