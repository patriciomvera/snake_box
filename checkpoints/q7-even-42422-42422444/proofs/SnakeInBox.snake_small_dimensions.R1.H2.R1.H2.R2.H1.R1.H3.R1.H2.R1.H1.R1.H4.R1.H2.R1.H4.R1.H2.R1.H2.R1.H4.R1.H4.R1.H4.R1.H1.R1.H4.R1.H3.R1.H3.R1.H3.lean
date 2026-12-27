import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s36912 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441003) (lf 7010456379322219577356) (lf 155653)) (node (lf 127554490237064) (lf 8043645201829859950636) (lf 1044942872669356088) (lf 127554490237064)) (node (lf 128107132035271) (lf 981894678385999944) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755017) (lf 1130514567882424352) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828891447050372) (lf 1116992772475125814) (lf 8781370836397368541204) (lf 918828891447050372)) (node (lf 3959857203) (lf 9150503893848021368884) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 9150566962934502342742) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 1130531061630828592) (lf 679987) (lf 679987))) (node (node (lf 10805764233) (lf 117657073221718) (lf 7674566195271317061658) (lf 10805764233)) (node (lf 105015911276699) (lf 918834387058524214) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040023) (lf 126452293828710) (lf 2040023) (lf 2040023)) (node (lf 1040505) (lf 5903624711100845686792) (lf 1040505) (lf 1040505))) (node (node (lf 12953329821) (lf 837755300114546716) (lf 7305676356389798494246) (lf 12953329821)) (node (lf 15235342531) (lf 9150566947541339553850) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 1130491477332590612) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473717) (lf 7305676339897124077576) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3449251) (lf 747674507715854348) (lf 1204363)) (node (lf 8633913990596238000266) (lf 963864885774172204) (lf 8781650082664010203198) (lf 8633913990596238000266)) (node (lf 1486246157188948034) (lf 109959619412040) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1117020816129425608) (lf 1103489671851704356) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 663565) (lf 102263910547514) (lf 7674728321559367811092) (lf 663565)) (node (lf 31339638464533) (lf 8634103146174271488052) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 9150639020528540401750) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 1130525565012131902) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 123154631360608) (lf 1044919782925074458) (lf 120407060603027)) (node (lf 12684992669) (lf 8412724203990356328502) (lf 12684992669) (lf 12684992669)) (node (lf 1558295504352788506) (lf 1130493675550572552) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3285391) (lf 7305586267904576503816) (lf 3285391) (lf 3285391))) (node (node (lf 15235113123) (lf 954848890426392604) (lf 7305793449980110340134) (lf 15235113123)) (node (lf 125907571875973) (lf 1116994970223247418) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442787) (lf 1130493676490096662) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 936823494652919816) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 837764098019508268) (lf 999876089398886412) (lf 9463472261)) (node (lf 103915728511117) (lf 1026915281496997932) (lf 8560289158177139441734) (lf 103915728511117)) (node (lf 1679437) (lf 1035940072937799756) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 1130514568285077542) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 1026930675263766600) (lf 7231844335302459260950) (lf 12013756563)) (node (lf 65424767508503) (lf 7527109351664846848054) (lf 65424767508503) (lf 65424767508503)) (node (lf 14698569875) (lf 9150639022727563657306) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 1130525565817438282) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230805) (lf 126452897923174) (lf 909815090625576992) (lf 121506572230805)) (node (lf 864796144299327662) (lf 1116992771199991862) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832804045) (lf 1103496267042521096) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 6051252706886319079432) (lf 3211543) (lf 3211543))) (node (node (lf 15369347237) (lf 8634112140179386712092) (lf 891806189405798442) (lf 15369347237)) (node (lf 127007083520195) (lf 8634085138372831739968) (lf 127007083520195) (lf 127007083520195)) (node (lf 9003074085041038983332) (lf 1130531059885998102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457357) (lf 8781541966586139164680) (lf 3457357) (lf 3457357)))) (node (node (node (lf 145140366778372) (lf 1116991672963498036) (lf 6051225691885624573972) (lf 145140366778372)) (node (lf 16040452267) (lf 8486322028001467220020) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323589) (lf 8486529211176512684116) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344681134) (lf 1130517867088445482) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1237015) (lf 1117004867103031372) (lf 1044917583901818902) (lf 1237015)) (node (lf 66524279136309) (lf 8412580088802280210486) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856248672278) (lf 123153758945376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056429) (lf 5903588682303826657288) (lf 2056429) (lf 2056429))) (node (node (lf 10671579287) (lf 8043555121041219354652) (lf 8781695102167609573408) (lf 10671579287)) (node (lf 106115557105825) (lf 8486421110491804434490) (lf 106115557105825) (lf 106115557105825)) (node (lf 122610245099679) (lf 1103478675124649996) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227943) (lf 7453223270889304653832) (lf 3227943) (lf 3227943))) (node (node (lf 15503581351) (lf 7084369473998944649260) (lf 1044931877552980016) (lf 15503581351)) (node (lf 44535120453641) (lf 1116998269160849472) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 1130531060154433562) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 666609714423037964) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 6125039685380314759180) (lf 548883)) (node (lf 58827831877675) (lf 864785694911365164) (lf 999907975236206648) (lf 58827831877675)) (node (lf 128107132035269) (lf 9150593976835685220424) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 1103509462792863776) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433739) (lf 900822189384204346) (lf 7305676346494193844244) (lf 1433739)) (node (lf 12282405043) (lf 8412679166894570913844) (lf 12282405043) (lf 12282405043)) (node (lf 16040714439) (lf 8634085150467459645526) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 138001997414456) (lf 2007267) (lf 2007267))) (node (node (lf 1319061) (lf 1008926172358901850) (lf 7010510430214329516058) (lf 1319061)) (node (lf 9224227824150619963546) (lf 8634031089679745056822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2040021) (lf 1117021358905032810) (lf 2040021) (lf 2040021)) (node (lf 991345) (lf 7305577260705321746440) (lf 991345) (lf 991345))) (node (node (lf 1008911880453079196) (lf 7822320292945868685340) (lf 8191147093527231856678) (lf 1008911880453079196)) (node (lf 1613893) (lf 8634085135074296856634) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 1130507970007253012) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 8560054936911655288840) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3219847) (lf 7010528436916257636364) (lf 1597587)) (node (lf 26941055131661) (lf 8634058105779951190060) (lf 7674755369545411149892) (lf 26941055131661)) (node (lf 120410282221763) (lf 9150539935839179931724) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 1130517866685792292) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 401441) (lf 981890281211904064) (lf 7674737328758622568468) (lf 401441)) (node (lf 1387139475112755220) (lf 8634112153373526245428) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 123159329751240) (lf 1117010363788755030) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007253) (lf 1103492972534120516) (lf 2007253) (lf 2007253))) (node (node (lf 8043618172539944263818) (lf 123154631475296) (lf 8560172040397571784730) (lf 8043618172539944263818)) (node (lf 69823350956091) (lf 1008906380545622070) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 1130496974085505032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 8559964864919107715080) (lf 3482023) (lf 3482023))) (node (node (lf 55528894275619) (lf 963856089681149980) (lf 8191246172719034187814) (lf 55528894275619)) (node (lf 7822338331541218279556) (lf 9150485886046581620800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 1130500273559961622) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 7305766411889671651336) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 981879285827190828) (lf 7674728317161321299980) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1035922480751755308) (lf 8560289160376162697290) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1117004866230616140) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 1103509463195516966) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801187861) (lf 109960223391816) (lf 8191093041535610290198) (lf 46732801187861)) (node (lf 105015642841255) (lf 8412553067204515938358) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681647124) (lf 1117012562812010586) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577781975) (lf 1130525566220091472) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386137229) (lf 128652189614186) (lf 1071944679626833952) (lf 103914386137229)) (node (lf 860289795624386718) (lf 8043645209526441345082) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 1103509461182251016) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7231844327605877866504) (lf 3326231) (lf 3326231))) (node (node (lf 125906229502117) (lf 1053928082228723740) (lf 1071950177184972842) (lf 125906229502117)) (node (lf 127008023044291) (lf 8634103152771341254720) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 1130493676758532122) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 8191291192222633558024) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1269899) (lf 900819990092513334) (lf 7231817312605183361044) (lf 1269899)) (node (lf 1450033) (lf 8043618184630142189620) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 1035944470044786772) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 1130534359763107882) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 152837888065559) (lf 1026937272333533268) (lf 7305793441184017317910) (lf 152837888065559)) (node (lf 11511308769138242404404) (lf 9150449851752004452406) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14967038103) (lf 9150621013826612281444) (lf 14967038103) (lf 14967038103)) (node (lf 2007261) (lf 6493884492663606050824) (lf 2007261) (lf 2007261))) (node (node (lf 14966579351) (lf 8486313007608072929308) (lf 8781442902787499622436) (lf 14966579351)) (node (lf 106115624206496) (lf 8634031091878768312378) (lf 106115624206496) (lf 106115624206496)) (node (lf 1008928926708908190) (lf 1130507969470382092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 6272640657369000624136) (lf 3162411) (lf 3162411))) (node (node (lf 11879637157) (lf 8412535047308448284716) (lf 7674737344151785357360) (lf 11879637157)) (node (lf 57729259970569) (lf 9150503904843137646664) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266394310) (lf 1103473178908606496) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375461) (lf 7453151215494289850380) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 7231844329804901122060) (lf 1138821)) (node (lf 1342130966965346338) (lf 8265060173910305767468) (lf 999910174259494968) (lf 1342130966965346338)) (node (lf 8560226109437932765320) (lf 1026930673720262728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608659657) (lf 1130494776941264932) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695879) (lf 1008908580441292858) (lf 936830091722686484) (lf 1695879)) (node (lf 12550856883) (lf 8634058110177997701172) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 1026938370301657174) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 138003608223800) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 119856096477274) (lf 765696602806763546) (lf 1269787)) (node (lf 12685107381) (lf 8265105215404137693238) (lf 12685107381) (lf 12685107381)) (node (lf 2040009) (lf 1130484879457419272) (lf 2040009) (lf 2040009)) (node (lf 925761) (lf 8781316786604770230280) (lf 925761) (lf 925761))) (node (node (lf 2886000675) (lf 9150485866255372320796) (lf 891803990382542886) (lf 2886000675)) (node (lf 55531042054213) (lf 8634103149472806371386) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1130517865612050452) (lf 15504023779) (lf 15504023779)) (node (lf 3309881) (lf 7231916385199915925512) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 7010555458514021908492) (lf 1409359877)) (node (lf 1351106279510458380) (lf 8412724198492798189612) (lf 8560289157077627813956) (lf 1351106279510458380)) (node (lf 129206509461699) (lf 963882478899740748) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 1130496976098770982) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 105562176880704) (lf 8191291198819703324692) (lf 1543675923)) (node (lf 1098981675319574676) (lf 1053941276368257076) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6107603027) (lf 1008926170815397978) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 1130514570432561222) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 125353654616164) (lf 8560027928508030550048) (lf 18143888236565)) (node (lf 1432213955031851062) (lf 1026920779055136822) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 9224362949183415074970) (lf 137997836550152) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 6272586614173472079880) (lf 3260681) (lf 3260681))) (node (node (lf 10773132750418740527108) (lf 981870489130188828) (lf 8191291208715307974694) (lf 10773132750418740527108)) (node (lf 8412670172896167501956) (lf 9150539929242110165056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603336999258325028) (lf 1103489670912180246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 7453367386077380771848) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 8560226075896518934540) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 1116987273641852972) (lf 8781695128555888640080) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 981901274516242516) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 134701583368234) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12147925139) (lf 109960491941960) (lf 8560036930209727168534) (lf 12147925139)) (node (lf 135801968320663) (lf 9150422830154240180278) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916741) (lf 1026943868799320160) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 1103509466953613406) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939732) (lf 9329164400) (lf 7674728328156437577760) (lf 8117414157133615939732)) (node (lf 4362592313) (lf 8633941019886220738618) (lf 4362592313) (lf 4362592313)) (node (lf 69825364451415) (lf 1103463281961631756) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 8191075019440519381000) (lf 3277083) (lf 3277083))) (node (node (lf 161631833481250) (lf 85770363600924) (lf 8781541985277836836906) (lf 161631833481250)) (node (lf 8486466154191170060422) (lf 8634112159970596012096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 1130500273828397082) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 8781695088973470040072) (lf 3408215) (lf 3408215)))) (node (node (node (lf 3020005381) (lf 981884783653765174) (lf 6125039689778361270292) (lf 3020005381)) (node (lf 1369155863667154988) (lf 7527136372163099492404) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 8707800064226900869260) (lf 9150639019429028773972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584161841) (lf 1103489672657010736) (lf 7584161841) (lf 7584161841))) (node (node (lf 14429708439) (lf 116557561708628) (lf 8560181045397803286550) (lf 14429708439)) (node (lf 34638576050203) (lf 7896107283534492270646) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 1053967665586847844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1810621) (lf 7305541231908302716936) (lf 1810621) (lf 1810621))) (node (node (lf 6509830173) (lf 7084369465202851627036) (lf 1044925280483213348) (lf 6509830173)) (node (lf 5033730115) (lf 8265105217603160948794) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1130514566540247052) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 7305658325498614562824) (lf 3309867) (lf 3309867))) (node (node (lf 15637815463) (lf 819749698637578284) (lf 936853181466918968) (lf 15637815463)) (node (lf 12101532526851584983048) (lf 954873080621727816) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9076870068535266164902) (lf 134700912279584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506533) (lf 8781316788803793485836) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 8191075021639542636556) (lf 1138823)) (node (lf 6862972516324592599178) (lf 8043744281021662281772) (lf 1071971067906097208) (lf 6862972516324592599178)) (node (lf 58829979607107) (lf 9150620998433449492552) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835899593) (lf 134701180715044) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927837191354269830) (lf 1053944576715079738) (lf 7231979442191768993812) (lf 927837191354269830)) (node (lf 12550824083) (lf 8634085131775761973300) (lf 12550824083) (lf 12550824083)) (node (lf 7583965257) (lf 1035945569556414550) (lf 7583965257) (lf 7583965257)) (node (lf 2056403) (lf 1103489673596534846) (lf 2056403) (lf 2056403))) (node (node (lf 1270064574820999186) (lf 1026943869671735392) (lf 882790193923817498) (lf 1270064574820999186)) (node (lf 12953559213) (lf 8265123229802647207990) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 1130488177992351752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 6272568599774962565128) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 9150503880653881835548) (lf 1044926379994841126) (lf 12013838499)) (node (lf 117111747289283) (lf 1035930177333149754) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 1130488178931875862) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 855758700152291336) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 1035913685531148316) (lf 882782497342423052) (lf 2483134469)) (node (lf 103915460059301) (lf 1008900882987483180) (lf 8781560015069509140550) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 1008918474234003532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224435015574619766954) (lf 1103486373450989606) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10403094675) (lf 918844284206678088) (lf 8781695095570539806740) (lf 10403094675)) (node (lf 1499191) (lf 98964503134260) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8634112174264247173210) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 1103509465343000646) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223397525) (lf 1053968765970890854) (lf 792721499105919008) (lf 88521223397525)) (node (lf 106115691405471) (lf 1035927978309894198) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 1103490769484300296) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 7305604282303086018568) (lf 3195157) (lf 3195157))) (node (node (lf 15369281699) (lf 1008892086894460956) (lf 8781650069469870669862) (lf 15369281699)) (node (lf 1468220762355195970) (lf 9150548936441364922432) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9003074085041039229124) (lf 1103496267982045206) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244363) (lf 7453376393276635529224) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 94567060717612) (lf 7231799298206673846292) (lf 1237127)) (node (lf 12819243183) (lf 7527091336166825705524) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849541) (lf 8634085149367948017748) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411994799) (lf 1130511270018580522) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295474325) (lf 1026932874555457612) (lf 882787994900561942) (lf 14295474325)) (node (lf 1107986125593821334) (lf 7822284278442500816950) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1761367) (lf 1053965465624068192) (lf 1761367) (lf 1761367)) (node (lf 136905708437736) (lf 1130534363923857512) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10805829787) (lf 6862963500321660567580) (lf 7674755349754201849888) (lf 10805829787)) (node (lf 35737953509409) (lf 8265042167208377647162) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025195727) (lf 1130491476795719692) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 738665109437841416) (lf 3178789) (lf 3178789))) (node (node (lf 1324114369164140578) (lf 8486313016404165951532) (lf 891809487940681776) (lf 1324114369164140578)) (node (lf 44535120453701) (lf 9150639008433912496192) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 1130512368456482842) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440987) (lf 6051198665889813790732) (lf 3440987) (lf 3440987)))) (node (node (node (lf 112711552835717) (lf 1035927978913873974) (lf 7305631310497920057364) (lf 112711552835717)) (node (lf 12953460909) (lf 8633941016587685855284) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 1117009264277127252) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 1130514568956166192) (lf 974931) (lf 974931))) (node (node (lf 7896026205551422750854) (lf 1026938371845161046) (lf 720660606532976666) (lf 7896026205551422750854)) (node (lf 1414164371814563866) (lf 7896125297933001785398) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101255881) (lf 1053968764158951526) (lf 15101255881) (lf 15101255881)) (node (lf 8523735103) (lf 8559919828922833928200) (lf 8523735103) (lf 8523735103))) (node (node (lf 123705863954589) (lf 819740901605031964) (lf 8191237164420267802660) (lf 123705863954589)) (node (lf 14161584323) (lf 8265123232001670463546) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 1103509461450686476) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 8560036922513145774088) (lf 3178801) (lf 3178801))) (node (node (lf 15637717129) (lf 8633913990591875072044) (lf 891820483057057848) (lf 15637717129)) (node (lf 13490512069) (lf 9150548940839411433544) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 1103489671583268896) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 8191029985643268849676) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 7231817308207136849932) (lf 286725)) (node (lf 127555161342088) (lf 8486367059599694495788) (lf 1071964470836232248) (lf 127555161342088)) (node (lf 114912455614601) (lf 8486511190180933402696) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642341) (lf 1103496268653133856) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828892453707914) (lf 100064618856502) (lf 747678905762365460) (lf 918828892453707914)) (node (lf 3959873587) (lf 954862084565925940) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 981902374967394390) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 1130534360165761072) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1319063) (lf 1117010364392734806) (lf 8560027925209495666714) (lf 1319063)) (node (lf 105015911211163) (lf 9150503894947532996662) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101239497) (lf 1117019159881777254) (lf 15101239497) (lf 15101239497)) (node (lf 1040497) (lf 666607515399782408) (lf 1040497) (lf 1040497))) (node (node (lf 15100813469) (lf 8265006121918684200988) (lf 8191120071929467584550) (lf 15100813469)) (node (lf 14161633475) (lf 981886981804605498) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1130494775867523092) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7453250292487068925960) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3473785) (lf 8191102043237306908684) (lf 1335435)) (node (lf 8633913991695749628042) (lf 9150548925446248644652) (lf 7674737355146901635140) (lf 8633913991695749628042)) (node (lf 113813212455107) (lf 1117002667207360584) (lf 113813212455107) (lf 113813212455107)) (node (lf 1925227) (lf 1103490771363348516) (lf 1925227) (lf 1925227))) (node (node (lf 270345) (lf 900825487650652224) (lf 8191237155624174780436) (lf 270345)) (node (lf 1387139475112869924) (lf 1026919678603984948) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1008921229322191048) (lf 1053959969005453398) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056518695862450) (lf 1130531062570352702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073885339) (lf 1117015861950873696) (lf 1071941381091950618) (lf 120409073885339)) (node (lf 7084401006900703232156) (lf 8486511180285328752694) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610379350171) (lf 1103473177297993736) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293443) (lf 7453160220494521352200) (lf 3293443) (lf 3293443))) (node (node (lf 8338730055520019054755) (lf 954848891365916700) (lf 7674728331454972461094) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 102263038017594) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 1103473178237517846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 999873890375630856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 864785695783780396) (lf 1044912086343680012) (lf 10000343173)) (node (lf 130304007577741) (lf 8634112148975479734316) (lf 8781650087062056714310) (lf 130304007577741)) (node (lf 44535388921925) (lf 9150639015030982262860) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 1103496269055787046) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 1026930675532202056) (lf 7305631311597431685142) (lf 14161240211)) (node (lf 34638307581975) (lf 7896044233139708969014) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 1053962168028708954) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 1103509465611436106) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386186381) (lf 126453166358630) (lf 936836688792453152) (lf 103914386186381)) (node (lf 864796144299327646) (lf 100064014762038) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832803997) (lf 1130517864806744072) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 6125039683181291503624) (lf 3227927) (lf 3227927))) (node (node (lf 12148056197) (lf 1035913683719208988) (lf 936842186350592042) (lf 12148056197)) (node (lf 127007486189767) (lf 1008911877164236864) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7674755336560062316552) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122437) (lf 98965375664180) (lf 6125012668180596998164) (lf 1122437)) (node (lf 12819226791) (lf 8633895980591412068404) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 1026937270790029396) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 1130525563669954602) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 47832446984211) (lf 112159515197516) (lf 1071939182068695062) (lf 47832446984211)) (node (lf 66524816023607) (lf 8486367065097252634678) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104419007622332438) (lf 1117015861346893920) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056413) (lf 6051162634893771505672) (lf 2056413) (lf 2056413))) (node (node (lf 12819095707) (lf 8486276978811053899804) (lf 8191102056431446442020) (lf 12819095707)) (node (lf 106115624304816) (lf 8633995063081749282874) (lf 106115624304816) (lf 106115624304816)) (node (lf 1008928926708973774) (lf 1130500272888872972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260711) (lf 7674584199774221926408) (lf 3260711) (lf 3260711))) (node (node (lf 15503646887) (lf 7822239236948668891180) (lf 1071953475719856176) (lf 15503646887)) (node (lf 57729259986953) (lf 8412634141893413404744) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 1130534358689366042) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 7010429357724455305228) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 6272613637970259607564) (lf 548899)) (node (lf 58827831861283) (lf 8265042159511796252716) (lf 1044943972181000248) (lf 58827831861283)) (node (lf 15638077641) (lf 1008916276150272072) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960349040712) (lf 1130531060557086752) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1695883) (lf 918836587893719098) (lf 792714902036152340) (lf 1695883)) (node (lf 12550840499) (lf 963869283820683316) (lf 12550840499) (lf 12550840499)) (node (lf 16040845519) (lf 1008923971792142422) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 138002265882680) (lf 2007251) (lf 2007251))) (node (node (lf 1220745) (lf 1008926172627337306) (lf 7305658335394219212826) (lf 1220745)) (node (lf 9224218816401005428890) (lf 954863184077553718) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711950537) (lf 136347898544240) (lf 16711950537) (lf 16711950537)) (node (lf 991329) (lf 7674512142180183867400) (lf 991329) (lf 991329))) (node (node (lf 1335331) (lf 7896107269240841109532) (lf 8781442903887011250214) (lf 1335331)) (node (lf 55530236715075) (lf 1008908578629353530) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181492323) (lf 1103489670777962516) (lf 7181492323) (lf 7181492323)) (node (lf 3178809) (lf 8781415865796572561416) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597603) (lf 3416479) (lf 7231889365801174908940) (lf 1597603)) (node (lf 24741897609229) (lf 981879284283686956) (lf 8560199085085080240196) (lf 24741897609229)) (node (lf 129206375243971) (lf 8043744298613848326220) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098570) (lf 1130525563267301412) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 663585) (lf 1008911878707740736) (lf 8191246162823429537812) (lf 663585)) (node (lf 103915996995749) (lf 1035926877858742324) (lf 103915996995749) (lf 103915996995749)) (node (lf 123159329734856) (lf 8412724223781565628506) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007221) (lf 1103496271069052996) (lf 2007221) (lf 2007221))) (node (node (lf 8043618171440365453450) (lf 1035953267681312868) (lf 8781541976481743814682) (lf 8043618171440365453450)) (node (lf 69823350956087) (lf 8634103147273783115830) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029675210) (lf 1103478674856214536) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 8781325793804024987656) (lf 3514795) (lf 3514795))) (node (node (lf 29140078338053) (lf 9150548916650155622428) (lf 8560181054193896308774) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 918839884616663104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727339076) (lf 137998776074262) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227975) (lf 7453340364479616499720) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 981879286095626284) (lf 8560172032700990390284) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1053936878321745964) (lf 8781650089261079969866) (lf 8707709976289488486564)) (node (lf 1495239061920104516) (lf 963886876006727764) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1957999) (lf 1130531060959739942) (lf 1957999) (lf 1957999))) (node (node (lf 10182836931262867980292) (lf 109960491827272) (lf 747680005273993238) (lf 10182836931262867980292)) (node (lf 105015642841239) (lf 8486340043499488362550) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 8486529217773582450784) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 1103509466014089296) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 136348502524016) (lf 7305766425083811184672) (lf 121506572181645)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 1130531058946473992) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 7305631303900850290696) (lf 3162395) (lf 3162395))) (node (node (lf 125905692565637) (lf 9150638988642703196188) (lf 8781505956480817807402) (lf 125905692565637)) (node (lf 127008023109831) (lf 1026926275673751616) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808365607) (lf 1130494776270176282) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490133) (lf 8560226073697495678984) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1400971) (lf 918834388870463542) (lf 7305604288900155785236) (lf 1400971)) (node (lf 62126769446957) (lf 8264979113515059462196) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886822541) (lf 9150621005030519259220) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 134701986021424) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1252047979033059346) (lf 116557293158484) (lf 7674728322658879438870) (lf 1252047979033059346)) (node (lf 1405189058732695606) (lf 864791192469504054) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14430036119) (lf 1035953267077333092) (lf 14430036119) (lf 14430036119)) (node (lf 2007229) (lf 630578718380752904) (lf 2007229) (lf 2007229))) (node (node (lf 14966841503) (lf 8633886960198017777692) (lf 855774093315080228) (lf 14966841503)) (node (lf 106115489988768) (lf 954865383100809274) (lf 106115489988768) (lf 106115489988768)) (node (lf 1008928926440472734) (lf 1103489670241091596) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195179) (lf 747672308692598792) (lf 3195179) (lf 3195179))) (node (node (lf 11208532105) (lf 8633895976193365557292) (lf 8781541988576371720240) (lf 11208532105)) (node (lf 57729796874249) (lf 918844283602698312) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 1130494776672829472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 7674512144379207122956) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 7305631306099873546252) (lf 1204357)) (node (lf 129205167038635) (lf 8265096202707324796972) (lf 1044946171204288568) (lf 129205167038635)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 1130496975964553252) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433759) (lf 1026922978950807610) (lf 999880487445397524) (lf 1433759)) (node (lf 12282388643) (lf 981883682330198068) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418185) (lf 9150611998930776129622) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 134705744511032) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 1117012563684425818) (lf 7010528444612839030810) (lf 50031738724379)) (node (lf 12685107373) (lf 963870383332311094) (lf 12685107373) (lf 12685107373)) (node (lf 1117015867253227720) (lf 1103464381204840456) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 794689) (lf 5682272789415183171592) (lf 794689) (lf 794689))) (node (node (lf 3422871587) (lf 900805695837372444) (lf 909818389160460326) (lf 3422871587)) (node (lf 55530236715013) (lf 1026922978078392378) (lf 55530236715013) (lf 55530236715013)) (node (lf 15772459235) (lf 1103509461987557396) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 7305703361494888349704) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 774704907143184412) (lf 7674638245168773726220) (lf 2483101701)) (node (lf 1351106279510409228) (lf 8486511174787770613804) (lf 8781695121958818873412) (lf 1351106279510409228)) (node (lf 129207314800843) (lf 9150566957436944203852) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234498250) (lf 1130500274633703462) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812111379) (lf 105562445316160) (lf 8560226080294565445652) (lf 1812111379)) (node (lf 1098977826827436180) (lf 9150639001836842729524) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6107619411) (lf 1008926171754922074) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1103496271203270726) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 1117018061242564708) (lf 747685502832132128) (lf 18143888236557)) (node (lf 1432213954964701238) (lf 8634112154473037873206) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9224371956382669815962) (lf 1103486371437723656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 693629113164054536) (lf 3293449) (lf 3293449))) (node (node (lf 10773348923200854310916) (lf 8412724189696705167388) (lf 8560226090190170095654) (lf 10773348923200854310916)) (node (lf 1630279) (lf 954868682575216704) (lf 1630279) (lf 1630279)) (node (lf 1603338648727093284) (lf 1130511268676403222) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408201) (lf 7674728314962298044424) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 8781695091172493295628) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 94566456623148) (lf 8781695136252470034526) (lf 8707709976289488437388)) (node (lf 121510062301387) (lf 9150566961834990714964) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438324327) (lf 138000118251562) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108525670547) (lf 981896878281670732) (lf 8191120063133374562326) (lf 117108525670547)) (node (lf 855784546461073558) (lf 837769594705231926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804037) (lf 8634112177562782056544) (lf 14832804037) (lf 14832804037)) (node (lf 8121032761) (lf 1130531064717836382) (lf 8121032761) (lf 8121032761))) (node (node (lf 8117414157133615939724) (lf 136348502573176) (lf 8560172043696106668064) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 864793390553235514) (lf 35738356162593) (lf 35738356162593)) (node (lf 1576329145255452758) (lf 1130484879725854732) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3326235) (lf 8560009900915381501960) (lf 3326235) (lf 3326235))) (node (node (lf 161635054706722) (lf 1116978477951549468) (lf 8560289142783976652842) (lf 161635054706722)) (node (lf 8486466157489772093574) (lf 1035933474928508992) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 137999044509722) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 5534689831825006821388) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5167751181) (lf 1008906381149601846) (lf 720657307998093332) (lf 5167751181)) (node (lf 11879702701) (lf 7822284277342989189172) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 1053958869493825620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 1130511270421233712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429905047) (lf 981902375571374166) (lf 8191291199919214952470) (lf 14429905047)) (node (lf 32439015923739) (lf 8043681236124437119030) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101255893) (lf 1117018059967430756) (lf 15101255893) (lf 15101255893)) (node (lf 1126034063100707004) (lf 7453115184498247565320) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1297089473536073756) (lf 7379517370382741323804) (lf 1071946878650089508) (lf 1297089473536073756)) (node (lf 5033746499) (lf 963872582355566650) (lf 5033746499) (lf 5033746499)) (node (lf 6510223393) (lf 1103496267310956556) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 7453232278088559411208) (lf 3375405) (lf 3375405))) (node (node (lf 15637733513) (lf 7084387488397454164012) (lf 999903577189630008) (lf 15637733513)) (node (lf 12101532530700077023240) (lf 8043744296414825070664) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9076870067985174806694) (lf 137999447162912) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 5682272791614206427148) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 8560009903114404757516) (lf 1204359)) (node (lf 8633913991695816810658) (lf 8265105209906579554348) (lf 1071978764487606328) (lf 8633913991695816810658)) (node (lf 1486237360156401730) (lf 1053952271484534856) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16712016101) (lf 137999715598372) (lf 16712016101) (lf 16712016101))) (node (node (lf 106505) (lf 102263910432826) (lf 7305766418486741418004) (lf 106505)) (node (lf 6863008549520194945170) (lf 1008905280094470196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7584096337) (lf 9150621006130030886998) (lf 7584096337) (lf 7584096337)) (node (lf 2056371) (lf 1130512370872401982) (lf 2056371) (lf 2056371))) (node (node (lf 1270064576834265106) (lf 1035951068658057312) (lf 891797393312776218) (lf 1270064576834265106)) (node (lf 12953559197) (lf 8486484158687564480566) (lf 12953559197) (lf 12953559197)) (node (lf 50033349713947) (lf 1103469878763061256) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 675614714654539784) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 918820094346887196) (lf 1071947978161717286) (lf 15235063971)) (node (lf 125907840311491) (lf 1053944574903140410) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 1103469879702585366) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 882780298319167496) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 1053928084040663068) (lf 891789696731381772) (lf 2483200005)) (node (lf 95119232770189) (lf 8486529189186280128556) (lf 8191291226307494019142) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 1008918475173527628) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224444022773874507946) (lf 1130507971215212582) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10403111059) (lf 954873081225707592) (lf 6272586621870053474326) (lf 10403111059)) (node (lf 34638441930791) (lf 1116991672091082804) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698602707) (lf 1035947768579670106) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 1130531063107223622) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521223397517) (lf 126452897808486) (lf 7305703374689027883040) (lf 88521223397517)) (node (lf 106115691372719) (lf 1053942375879884854) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853149) (lf 1130512367248523272) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 7674539163777948139528) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436579) (lf 8486529180390187106332) (lf 7010555475006696325162) (lf 125906229436579)) (node (lf 1468229558448218178) (lf 8265123235300205346880) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9003074085041039229092) (lf 1130517865746268182) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260747) (lf 7674737322161552801800) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1368199) (lf 94567329153068) (lf 7305586274501646270484) (lf 1368199)) (node (lf 16040468655) (lf 7822239241346715402292) (lf 16040468655) (lf 16040468655)) (node (lf 112713566560397) (lf 1008922872280514644) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877774) (lf 1103490771766001706) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12147925125) (lf 1035940073541779532) (lf 909809593067438102) (lf 12147925125)) (node (lf 1107989974220062870) (lf 7896071254737473241142) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232641470487) (lf 9150639026026098540640) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056427) (lf 5460866824533992112136) (lf 2056427) (lf 2056427))) (node (node (lf 10805829783) (lf 7084324429206577840156) (lf 8191291205416773091360) (lf 10805829783)) (node (lf 106115691421873) (lf 900822188511789114) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195679) (lf 1130493675819008012) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309861) (lf 7010501413119470108680) (lf 3309861) (lf 3309861))) (node (node (lf 12282290339) (lf 8633886968994110799916) (lf 909823886718599216) (lf 12282290339)) (node (lf 57729259987013) (lf 1053947874377547840) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 1130514567479771162) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473755) (lf 6124985642184786214924) (lf 3473755) (lf 3473755)))) (node (node (node (lf 112711552966797) (lf 1053942377691824182) (lf 7674566191972782178324) (lf 112711552966797)) (node (lf 105564995961004) (lf 864790092018352180) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027448519) (lf 8265123247394833252438) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 1103496269726875696) (lf 974899) (lf 974899))) (node (node (lf 10805764245) (lf 1026938372113596502) (lf 7010483408616565243930) (lf 10805764245)) (node (lf 1414162721943142426) (lf 8043699250522946633782) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711950551) (lf 9150639029324633423974) (lf 16711950551) (lf 16711950551)) (node (lf 8523604031) (lf 8781280757807751200776) (lf 8523604031) (lf 8523604031))) (node (node (lf 12953329823) (lf 9150404801462079504412) (lf 7674737337554715590692) (lf 12953329823)) (node (lf 15235326147) (lf 8412697184591615311930) (lf 15235326147) (lf 15235326147)) (node (lf 15101305041) (lf 1130534357749841932) (lf 15101305041) (lf 15101305041)) (node (lf 3375413) (lf 8781397851398063046664) (lf 3375413) (lf 3375413))) (node (node (lf 15637815433) (lf 837764096207568940) (lf 909834881834975288) (lf 15637815433)) (node (lf 128106595147973) (lf 963880279876485192) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273498697) (lf 1130511269347491872) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 6051225687487578062860) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 7305604284502109274124) (lf 548869)) (node (lf 127555161325704) (lf 8633941012189639344172) (lf 909835981346619448) (lf 127555161325704)) (node (lf 13490512009) (lf 8634085142770878251080) (lf 13490512009) (lf 13490512009)) (node (lf 62129454227529) (lf 1130517866417356832) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046286980775231620) (lf 100064887291958) (lf 7305658332095684329492) (lf 7527046286980775231620)) (node (lf 3959840803) (lf 9150539922645040398388) (lf 3959840803) (lf 3959840803)) (node (lf 16040714443) (lf 8412724221582542372950) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 138001460478008) (lf 2023669) (lf 2023669))) (node (node (lf 1237129) (lf 1117010364661170262) (lf 6272640667264605274138) (lf 1237129)) (node (lf 9224227824150620029098) (lf 918834387998048310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843413) (lf 1117021358502314090) (lf 1843413) (lf 1843413)) (node (lf 1040481) (lf 7010429355525432049672) (lf 1040481) (lf 1040481))) (node (node (lf 123708011454621) (lf 864776897878818844) (lf 8781415882289246978086) (lf 123708011454621)) (node (lf 15235375299) (lf 8412724206189379584058) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 1130496974890811412) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7674611221371986198536) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3539321) (lf 8560036924712169029644) (lf 1597579)) (node (lf 1417261) (lf 963864886713696300) (lf 8191246189211708604484) (lf 1417261)) (node (lf 120410416455883) (lf 8486457149184428113996) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076801099) (lf 1130514568150859812) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 401417) (lf 900825487919087680) (lf 8560172037099036901396) (lf 401417)) (node (lf 1387139475112869908) (lf 9150611980239078457396) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 114912791199944) (lf 1117010363386036310) (lf 114912791199944) (lf 114912791199944)) (node (lf 2040053) (lf 1130534361105285182) (lf 2040053) (lf 2040053))) (node (node (lf 6862900449933387776138) (lf 1117015862219309152) (lf 7305766421785276301338) (lf 6862900449933387776138)) (node (lf 1564735) (lf 1008906379606097974) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1130494775062216712) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 7674521149379438624776) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 8412679153700431380508) (lf 7453376409769309945894) (lf 1351717)) (node (lf 125907840311429) (lf 1116994970625966138) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1130494776001740822) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1044909887320424456) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 954857688331354156) (lf 1071933684510556172) (lf 11074084997)) (node (lf 103915460010125) (lf 1035922479812231212) (lf 8781695123058330501190) (lf 103915460010125)) (node (lf 44535388921869) (lf 1117004865827897420) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 1130517866820010022) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 1035937874518523976) (lf 8560009908611962896406) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 8043618185729653817398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1117012562409291866) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 1130531063375659082) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223348365) (lf 128652189499498) (lf 999887084515164192) (lf 88521223348365)) (node (lf 864796144299262110) (lf 1116992771602710582) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832738461) (lf 1103503963624030216) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 6272613635771236352008) (lf 3277079) (lf 3277079))) (node (node (lf 15369412773) (lf 9150620974244193681436) (lf 999892582073303082) (lf 15369412773)) (node (lf 127008023060679) (lf 9150593972437638709312) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 1103469879971020826) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 8191264170624869285896) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646729) (lf 837769595577647158) (lf 693635710233821204) (lf 1646729)) (node (lf 16040452263) (lf 819754095744565300) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 9150611997831264501844) (lf 121510062301325) (lf 121510062301325)) (node (lf 1076488969238724782) (lf 1103509463463952426) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 152835740327954) (lf 1008922873824018516) (lf 8191210135125922136086) (lf 152835740327954)) (node (lf 66524816023605) (lf 8633941017687197483062) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967038151) (lf 8634112179761805312100) (lf 14967038151) (lf 14967038151)) (node (lf 2056381) (lf 6124949611188743929864) (lf 2056381) (lf 2056381))) (node (node (lf 14966579355) (lf 774704905331245084) (lf 7010528450110397169700) (lf 14966579355)) (node (lf 106115624304800) (lf 918836587021303866) (lf 106115624304800) (lf 106115624304800)) (node (lf 8265145767599913156766) (lf 134699570102284) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3309863) (lf 8191093033839028895752) (lf 3309863) (lf 3309863))) (node (node (lf 127005875364007) (lf 8043600165833586163756) (lf 7305766433879904206896) (lf 127005875364007)) (node (lf 57729796874309) (lf 8486421118188385828936) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 1103472079396962336) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 7231790286609372577804) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1161964990027153412) (lf 3482023) (lf 720652909951582220) (lf 1161964990027153412)) (node (lf 1342104577746755618) (lf 900814490990870572) (lf 1071965570347876408) (lf 1342104577746755618)) (node (lf 14027399305) (lf 8486529204579442917448) (lf 14027399305) (lf 14027399305)) (node (lf 13282196226605860044872) (lf 1130534359092019232) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1302663) (lf 981886982408585274) (lf 882786895388934164) (lf 1302663)) (node (lf 12148170915) (lf 9150548929844295155764) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297862) (lf 9150593984532266614870) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 134704133701688) (lf 2007219) (lf 2007219))) (node (node (lf 1319049) (lf 1035947770123173978) (lf 8191102050933888303130) (lf 1319049)) (node (lf 9224227823600260169882) (lf 9150539923744552026166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843401) (lf 1103458883646619656) (lf 1843401) (lf 1843401)) (node (lf 991297) (lf 8191020976244990836744) (lf 991297) (lf 991297))) (node (node (lf 2617548835) (lf 8486403079600620503068) (lf 855775192826708006) (lf 2617548835)) (node (lf 46734412161093) (lf 9150593969139103825978) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024067) (lf 1130514567077117972) (lf 6913024067) (lf 6913024067)) (node (lf 3211577) (lf 792708304966385672) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 8781415867995595816972) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 8191291225207982391364) (lf 26941055082509)) (node (lf 129207314784459) (lf 963882477960216652) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098538) (lf 1103509463061299236) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 663601) (lf 1035933476740448320) (lf 8560181044298291658772) (lf 663601)) (node (lf 99517816152213) (lf 9150620987438333214772) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8486511200076538052698) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1103509465208782916) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 1035953267949748324) (lf 8560226083593100328986) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 1026920778115612726) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 1130500272620437512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 5903651732698609958920) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 8486484144393913319452) (lf 8560199068592405823526) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 9150503900445091135552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727339044) (lf 1103486372377247766) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260743) (lf 8191210127429340741640) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 1008900883859898412) (lf 7674737324360576057356) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 9150638997438796218412) (lf 8781695125257353756746) (lf 8707655931444491223180)) (node (lf 1495237412451287052) (lf 9150548947436481200212) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 1130534359494672422) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182981046450943836164) (lf 1117002668079775816) (lf 7305658333195195957270) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 8633913996089433210934) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531270608053633044) (lf 8634103170363527299168) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577650871) (lf 1130531063778312272) (lf 16577650871) (lf 16577650871))) (node (node (lf 6936696433977169445004) (lf 136348770959472) (lf 8560145022098342395936) (lf 6936696433977169445004)) (node (lf 35738356228145) (lf 8412580091001303466042) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825498701915) (lf 1103512759717183496) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 7453205256490795139080) (lf 3195163) (lf 3195163))) (node (node (lf 8412526040113556504708) (lf 1053928083168247836) (lf 8560172049193664806954) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 9150611986836148224064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 56631493189671) (lf 1103475377529241626) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 8781587002582412951560) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1663115) (lf 954863185621057590) (lf 8781343814799604269076) (lf 1663115)) (node (lf 7583703085) (lf 8633913994989921583156) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 1035944470984310868) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210993) (lf 138000520904752) (lf 7584210993) (lf 7584210993))) (node (node (lf 12282159251) (lf 116557561593940) (lf 7674737329858134196246) (lf 12282159251)) (node (lf 1405189058732695604) (lf 7527172402059630149686) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 122609976631495) (lf 1053967664647323748) (lf 122609976631495) (lf 122609976631495)) (node (lf 1941725) (lf 7010393326728413020168) (lf 1941725) (lf 1941725))) (node (node (lf 8191210140627843104918) (lf 810733702350274588) (lf 936838887815708708) (lf 8191210140627843104918)) (node (lf 1597507) (lf 954865384040333370) (lf 1597507) (lf 1597507)) (node (lf 1004422578034032798) (lf 1103490769752735756) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244331) (lf 7010510420318724866056) (lf 3244331) (lf 3244331))) (node (node (lf 15637733541) (lf 819749697698054188) (lf 891817184522125368) (lf 15637733541)) (node (lf 12101532530700077023300) (lf 954873079682203720) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8781695141208057757862) (lf 1130496975696117792) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424613) (lf 8191020978444014092300) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 7453205258689818394636) (lf 1335429)) (node (lf 102816082649251) (lf 954857686519414828) (lf 999913472794427448) (lf 102816082649251)) (node (lf 50032947060803) (lf 1026930674659786824) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712016103) (lf 1103478676735262756) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695903) (lf 1035930178205564986) (lf 1044916484390191124) (lf 1695903)) (node (lf 12282388627) (lf 9150566944242804670516) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1026938371241181270) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 138004279394360) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 119856096591962) (lf 8560054946807259938842) (lf 50031738707987)) (node (lf 12685107357) (lf 9150548930943806783542) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 1130485978969063432) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 5903633718300100444168) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 8486421093999130017820) (lf 936839987327336486) (lf 11208532131)) (node (lf 55531042086981) (lf 8634112156672061128762) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 1130531059751780372) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 7674638242969750470664) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 900805696441352220) (lf 8781442889593360089100) (lf 4630585349)) (node (lf 97318390292645) (lf 8634085127377715462188) (lf 7674755370644922777670) (lf 97318390292645)) (node (lf 129207314768067) (lf 981896877409255500) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444023324234498218) (lf 134701314932774) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 8781587009179482718228) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 1053941277307781172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698586323) (lf 8634103167064992415834) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 1130517868967493702) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 125353654730852) (lf 7674593220167616217120) (lf 15944730714125)) (node (lf 106115691405495) (lf 1035927977370370102) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305051) (lf 1130507969201946632) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 7010456377123196321800) (lf 3326217) (lf 3326217))) (node (node (lf 11611185315) (lf 1008892085954936860) (lf 8781587019075087368230) (lf 11611185315)) (node (lf 47833655337027) (lf 8265105220901695832128) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307766132933) (lf 1130512368188047382) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457353) (lf 8191237149027105013768) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7231862348606289805445) (lf 94567329038380) (lf 6124994653782087483412) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 1116987274044571692) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323595) (lf 8412724220483030745172) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648379043718709350) (lf 1130507971483648042) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 10537312389) (lf 1008918476045942860) (lf 792716001547780118) (lf 10537312389)) (node (lf 1107989974220161190) (lf 7379562420672666271798) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14295802005) (lf 1035951067114553440) (lf 14295802005) (lf 14295802005)) (node (lf 1693419988264484920) (lf 1130534363252768862) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 8117414155484147122316) (lf 136348771008632) (lf 7674737335355692335136) (lf 8117414155484147122316)) (node (lf 4362592305) (lf 9150449853951027707962) (lf 4362592305) (lf 4362592305)) (node (lf 1576329145188302934) (lf 1130485979237498892) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3244321) (lf 8781370829800298774536) (lf 3244321) (lf 3244321))) (node (node (lf 1324114369164140578) (lf 6715425585324827770924) (lf 855780690384846896) (lf 1324114369164140578)) (node (lf 8486466157489704943750) (lf 9150620994035402981440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1130507970409906202) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 5682263784414951669772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 42334217805837) (lf 1008906381418037302) (lf 7010483405318030360596) (lf 42334217805837)) (node (lf 106114751783085) (lf 7896071253637961613364) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 1117009263874408532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488242360368) (lf 1103490772168654896) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 118209782145171) (lf 1008923973335646294) (lf 6051252716781923729434) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 8265042165009354391606) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711868629) (lf 125352782200932) (lf 16711868629) (lf 16711868629)) (node (lf 8523800671) (lf 7674476113383164837896) (lf 8523800671) (lf 8523800671))) (node (node (lf 10805829789) (lf 7896026204447548293148) (lf 7305793448880598712356) (lf 10805829789)) (node (lf 13356277955) (lf 9150548933142830039098) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 1130517865075179532) (lf 15101321425) (lf 15101321425)) (node (lf 3440941) (lf 7674593206973476683784) (lf 3440941) (lf 3440941))) (node (node (lf 11879620745) (lf 7896044227642150830124) (lf 1044939574134423608) (lf 11879620745)) (node (lf 12101532530700077006856) (lf 8265105225299742343240) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 1103486373048336416) (lf 1908841) (lf 1908841)) (node (lf 3359079) (lf 5903633720499123699724) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 7231862344203410636812) (lf 1335431)) (node (lf 8633859947400709554314) (lf 8412679162496524402732) (lf 1071984262045827128) (lf 8633859947400709554314)) (node (lf 1486246156249423938) (lf 9150639012831959007304) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 15638241481) (lf 1103486373316771876) (lf 15638241481) (lf 15638241481))) (node (node (lf 270349) (lf 1116994971498381370) (lf 8560145015501272629268) (lf 270349)) (node (lf 1482805) (lf 9150593965840568942644) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 1035945570495938646) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 1130514569895690302) (lf 1859795) (lf 1859795))) (node (node (lf 120407194837147) (lf 1053965467436007520) (lf 936833390257569818) (lf 120407194837147)) (node (lf 12685058221) (lf 8634058111277509328950) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224275530) (lf 1130491476527284232) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3252619) (lf 7010438362724686807048) (lf 3252619) (lf 3252619))) (node (node (lf 11476983971) (lf 7896161312436369653788) (lf 8191210143922015158310) (lf 11476983971)) (node (lf 125907840344261) (lf 9150639005135377612858) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 1130491477466808342) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 891787497708126216) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 1116978478823964700) (lf 909804095509299212) (lf 4630683653)) (node (lf 97318390243469) (lf 8634103141776224976940) (lf 8560226107782356140102) (lf 97318390243469)) (node (lf 8634058123378647646346) (lf 8486529206778466173004) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726117) (lf 1103489671985922086) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 1008916276754251848) (lf 693636809745448982) (lf 12013723795)) (node (lf 34638441930775) (lf 7084387493895012302902) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 1035947769519194202) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1130534361642156102) (lf 7986798679) (lf 7986798679))) (node (node (lf 86322065875085) (lf 126453166243942) (lf 882793492458700832) (lf 86322065875085)) (node (lf 106115691372703) (lf 9150639002936354357302) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 1103492968507588616) (lf 15101305037) (lf 15101305037)) (node (lf 3293461) (lf 8191047997842755108872) (lf 3293461) (lf 3293461))) (node (node (lf 12148121765) (lf 1026906484464451612) (lf 8781442906086034505770) (lf 12148121765)) (node (lf 1468229559387750471) (lf 8634058116775067467840) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9003056068993060733092) (lf 1130525562327777302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293515) (lf 8191246156226359771144) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 837768496066019380) (lf 7674521155976508391444) (lf 1630343)) (node (lf 11745452199) (lf 7896026217641687826484) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 9150593983432754987092) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 1130512369530224682) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295670933) (lf 1035940073810214988) (lf 936831191234314262) (lf 14295670933)) (node (lf 9076653868811560468630) (lf 8043645207327418089526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 1053965466563592288) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 5534653800828964536328) (lf 2056411) (lf 2056411))) (node (node (lf 12819112095) (lf 7822194192156302082076) (lf 8560226086891635212320) (lf 12819112095)) (node (lf 106115691421857) (lf 8043699252721969889338) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025162959) (lf 1130494775330652172) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 7231862342004387381256) (lf 3162407) (lf 3162407))) (node (node (lf 15503515811) (lf 810742498443296812) (lf 936845484885475376) (lf 15503515811)) (node (lf 40136939708425) (lf 1116998268758130752) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 1130517866014703642) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 6272559594774731063308) (lf 3490139) (lf 3490139)))) (node (node (node (lf 774704907278172292) (lf 100064618741814) (lf 8191075026037589147668) (lf 774704907278172292)) (node (lf 1466419) (lf 9150485879449511854132) (lf 1466419) (lf 1466419)) (node (lf 14966989007) (lf 8634058128869695373398) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 1130517867491098672) (lf 811091) (lf 811091))) (node (node (lf 10134659209) (lf 1035945571099918422) (lf 7231844337501482516506) (lf 10134659209)) (node (lf 105016045559979) (lf 8486421108292781178934) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843415) (lf 1053968765098475622) (lf 1843415) (lf 1843415)) (node (lf 69826438225983) (lf 5534689829625983565832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15100813471) (lf 819740902544556060) (lf 8560181053094384680996) (lf 15100813471)) (node (lf 13624729795) (lf 8486484160886587736122) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1130485979774369812) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391797) (lf 765686707202113544) (lf 3391797) (lf 3391797))) (node (node (lf 96768164659336) (lf 9150422824656682041388) (lf 936856480001851448) (lf 96768164659336)) (node (lf 110514274869385) (lf 8265123239698251857992) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 1103490771094913056) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359083) (lf 6125012663782550487052) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286739) (lf 3285391) (lf 6051252709085342334988) (lf 286739)) (node (lf 1400875) (lf 864785693971841068) (lf 936857579513495608) (lf 1400875)) (node (lf 14027399365) (lf 1008916275210747976) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 1130525562998865952) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 864793392365174842) (lf 765693304271880212) (lf 1302667)) (node (lf 3959840787) (lf 954862085505450036) (lf 3959840787) (lf 3959840787)) (node (lf 14966972615) (lf 8486511197877514797142) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 134703328297016) (lf 2056437) (lf 2056437))) (node (node (lf 10805747849) (lf 117656804900950) (lf 747682204297248794) (lf 10805747849)) (node (lf 9224227824150620029082) (lf 7896161326730020814902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711852233) (lf 128651317084266) (lf 16711852233) (lf 16711852233)) (node (lf 1040449) (lf 7231790284410349322248) (lf 1040449) (lf 1040449))) (node (node (lf 15101075617) (lf 9150449837458353291292) (lf 792724797640802342) (lf 15101075617)) (node (lf 8338874188302428700867) (lf 8486511182484352008250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 1130500273425743892) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 8191120055436793167880) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3187075) (lf 765688906225369100) (lf 1335443)) (node (lf 26941055131685) (lf 8486484153190006341676) (lf 8560181070686570725444) (lf 26941055131685)) (node (lf 129206509478091) (lf 954875278705459276) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076801067) (lf 1103496268921569316) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 663561) (lf 963875882702389312) (lf 7453376399873705295892) (lf 663561)) (node (lf 1387137825643986964) (lf 1026919679543509044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159329751244) (lf 117656200806486) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007269) (lf 1103490773510832196) (lf 2007269) (lf 2007269))) (node (node (lf 8043492070650799079562) (lf 123154363039840) (lf 7674728324857902694426) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 9150593966940080570422) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 1103475376321282056) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 8191029983444245594120) (lf 3449251) (lf 3449251))) (node (node (lf 29140078338083) (lf 8634040082585348653084) (lf 7674737338654227218470) (lf 29140078338083)) (node (lf 8412670172896167502018) (lf 900825486107148352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139264581) (lf 1130496975025029142) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162439) (lf 1071931485487300616) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 963864887586111532) (lf 7231979437793722482700) (lf 13221568645)) (node (lf 130303739076749) (lf 9150620983040286703660) (lf 8560226109981379395658) (lf 130303739076749)) (node (lf 42336231399437) (lf 112158642667596) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 1130525563401519142) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 1035937874786959432) (lf 7231862349700968775702) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 8264979114614571089974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 186922681647172) (lf 119855224062042) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130743) (lf 1130534361910591562) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914654638221) (lf 1117021359777448042) (lf 1044923081459957792) (lf 103914654638221)) (node (lf 864796144030826654) (lf 7896071256936496496698) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8265136760400524181660) (lf 1130525561388253192) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293463) (lf 720650710928326664) (lf 3293463) (lf 3293463))) (node (node (lf 15369281669) (lf 1035913684658733084) (lf 1044928579018096682) (lf 15369281669)) (node (lf 127007486173379) (lf 1008911878103760960) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029942616103) (lf 1130491477735243802) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 8560199052099731406856) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155211) (lf 864791193341919286) (lf 7010456383720266088468) (lf 1155211)) (node (lf 16040583343) (lf 9150404814656219037748) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323533) (lf 8634112170965712289876) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211049) (lf 1130531061228175402) (lf 7584211049) (lf 7584211049))) (node (node (lf 152837887811602) (lf 1008922874092453972) (lf 8560145016600784257046) (lf 152837887811602)) (node (lf 1405158271937331252) (lf 864791191529979958) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16577716439) (lf 1035953266137808996) (lf 16577716439) (lf 16577716439)) (node (lf 2007277) (lf 6272523563778688778248) (lf 2007277) (lf 2007277))) (node (node (lf 12819095703) (lf 774704906270769180) (lf 8781415881189735350308) (lf 12819095703)) (node (lf 869299194305052832) (lf 8265096210403906191418) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1008928926708973726) (lf 137998104985612) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326247) (lf 8781388844198808289288) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 7674728336952530599984) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 918844282663174216) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 1130493677161185312) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309923) (lf 7305577262904345001996) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 7010483400919983849484) (lf 1106053)) (node (lf 1342130966025822242) (lf 9150485875051465343020) (lf 936859778536783928) (lf 1342130966025822242)) (node (lf 128107132035209) (lf 8634103157169387765832) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835916005) (lf 1103473179177041956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 981886982677020730) (lf 891794094777892884) (lf 1433735)) (node (lf 12148170899) (lf 963869284760207412) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1008923972731666518) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 138002668585016) (lf 2056439) (lf 2056439))) (node (node (lf 87970997764232) (lf 1053962168901124186) (lf 6494019610548032061466) (lf 87970997764232)) (node (lf 12953559227) (lf 8043744286519220420662) (lf 12953559227) (lf 12953559227)) (node (lf 2040033) (lf 1130480481410842632) (lf 2040033) (lf 2040033)) (node (lf 925793) (lf 8559955857719852957704) (lf 925793) (lf 925793))) (node (node (lf 2885984291) (lf 900805694897848348) (lf 882796790993584166) (lf 2885984291)) (node (lf 55530505183301) (lf 1008908579568877626) (lf 55530505183301) (lf 55530505183301)) (node (lf 106993846205060452603936802) (lf 1103496267847827476) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3277113) (lf 7010555456314998652936) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3383707) (lf 792710503989641228) (lf 1089541)) (node (lf 1351106279510458404) (lf 981879285223211052) (lf 8560226106682844512324) (lf 1351106279510458404)) (node (lf 120410416439491) (lf 9150548943038434689100) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630361895557480490) (lf 1130534359360454692) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 1053947875249963072) (lf 8781541973183208931348) (lf 1204243)) (node (lf 1098981675319574692) (lf 1035926878798266420) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167571) (lf 8634085152666482901082) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 1130534361507938372) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 125353386180708) (lf 7674584212968361459744) (lf 1286173)) (node (lf 1432179870104240182) (lf 9150611981338590085174) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 9224371956933029609626) (lf 134699301666824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 6125012661583527231496) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275589) (lf 8634058096983858167836) (lf 8781559997477323096102) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 954868681635692608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134550210374361710628) (lf 1130507970141470742) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293511) (lf 7305793433487435923464) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 1026915282369413164) (lf 8560181039900245147660) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1053936879261270060) (lf 8560289163674697580624) (lf 8707709976289488486540)) (node (lf 1495239061920055308) (lf 963886876946251860) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574827) (lf 1130500274902138922) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10537312403) (lf 109960223506504) (lf 8191102048734865047574) (lf 10537312403)) (node (lf 135802505322647) (lf 837769593765707830) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681532436) (lf 1026943867859796064) (lf 186922681532436) (lf 186922681532436)) (node (lf 1117028512710705334) (lf 1130534362313244752) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8117288054694580748428) (lf 9060728944) (lf 7305793446681575456800) (lf 8117288054694580748428)) (node (lf 35738356228129) (lf 8486367067296275890234) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825498701911) (lf 1130534357481406472) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 7674566185375712411656) (lf 3244315) (lf 3244315))) (node (node (lf 1368103) (lf 1116978477548830748) (lf 8560181056392919564330) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1026926276613275712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 65428391780391) (lf 1130496975293464602) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359063) (lf 8560289124092278980616) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155085) (lf 963870384875814966) (lf 6051252713483388846100) (lf 1155085)) (node (lf 7583834161) (lf 837768494254080052) (lf 7583834161) (lf 7583834161)) (node (lf 8117504253868195217548) (lf 1053958868554301524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856716849) (lf 1130507971886301232) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224791) (lf 1117009265149542484) (lf 8191246163922941165590) (lf 12282224791)) (node (lf 1531963) (lf 7822320307239519846454) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9150639028225121796196) (lf 122609976533143) (lf 122609976533143)) (node (lf 1941693) (lf 7231754255613330292744) (lf 1941693) (lf 1941693))) (node (node (lf 1318945) (lf 6863008536317934354460) (lf 999889283538419748) (lf 1318945)) (node (lf 4765294659) (lf 8043744288718243676218) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 7231871349203642138632) (lf 3260715) (lf 3260715))) (node (node (lf 11879637129) (lf 9150404810258172526636) (lf 909831583300042808) (lf 11879637129)) (node (lf 12101424440460528091144) (lf 9150539933640156676168) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076843046387410583718) (lf 1130500274231050272) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457381) (lf 8559955859918876213260) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 7674566187574735667212) (lf 1597573)) (node (lf 129205167022243) (lf 9150539918246993887276) (lf 1044949469739221048) (lf 129205167022243)) (node (lf 58829979623499) (lf 1035937872975020104) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257865) (lf 1130500274499485732) (lf 15638257865) (lf 15638257865))) (node (node (lf 1695919) (lf 1053944576446644282) (lf 1071938082557067284) (lf 1695919)) (node (lf 12550824099) (lf 8486511179185817124916) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 8634112172065223917654) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056419) (lf 138004682096696) (lf 2056419) (lf 2056419))) (node (node (lf 1270046982634954770) (lf 1026943869403299936) (lf 8781415875692177211418) (lf 1270046982634954770)) (node (lf 12953559221) (lf 963870384271835190) (lf 12953559221) (lf 12953559221)) (node (lf 52232909905947) (lf 1103466580228128776) (lf 52232909905947) (lf 52232909905947)) (node (lf 3187075) (lf 6124994647185017716744) (lf 3187075) (lf 3187075))) (node (node (lf 11476967587) (lf 8633995046589074866204) (lf 999890383050047526) (lf 11476967587)) (node (lf 125907571876035) (lf 1035930176393625658) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 1130534358286712852) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 8781442887394336833544) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 1008892087766876188) (lf 855760899175546892) (lf 1409392645)) (node (lf 97318390292621) (lf 1008900882047959084) (lf 8560199086184591867974) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 8486511192379956658252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234301610) (lf 137999849816102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 105562445430848) (lf 8560289130689348747284) (lf 10134659219)) (node (lf 1098981675319459988) (lf 1116991671688364084) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14295916739) (lf 9150612001129799385178) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1130525565549002822) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888187405) (lf 1053968765702455398) (lf 8560036935707285307424) (lf 18143888187405)) (node (lf 106115691405487) (lf 9150620988537844842550) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 1103489669972656136) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 7231817306008113594376) (lf 3178773) (lf 3178773))) (node (node (lf 12148056227) (lf 9150593952646429409308) (lf 8560289140584953397286) (lf 12148056227)) (node (lf 56630687899719) (lf 963875880890449984) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 1130514567211335702) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 8560172030501967134728) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 675621311724306452) (lf 1122439)) (node (lf 11879702695) (lf 7379517383576880857140) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 8486511196778003169364) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994831) (lf 1103489672254357546) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12147990677) (lf 1026932874287022156) (lf 8191147084731138834454) (lf 12147990677)) (node (lf 1107989974220161174) (lf 7527136373262611120182) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002017000365523092) (lf 1035951068054077536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130793) (lf 1103512766159634536) (lf 16712130793) (lf 16712130793))) (node (node (lf 8117414157133615890572) (lf 6715389547731715719196) (lf 8560181050895361425440) (lf 8117414157133615890572)) (node (lf 4362592289) (lf 864793391492759610) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195735) (lf 1130488178260787212) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293473) (lf 6272631650169745866760) (lf 3293473) (lf 3293473))) (node (node (lf 161635054829607) (lf 8043591158634331406380) (lf 882802288551723056) (lf 161635054829607)) (node (lf 1646665) (lf 1053947873438023744) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 1130511268944838682) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 5903624713299868942348) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112710479093893) (lf 1026920779659116598) (lf 7231844334202947633172) (lf 112710479093893)) (node (lf 12953460911) (lf 8486367063997741006900) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898083468) (lf 116556689178708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 1130512369932877872) (lf 974947) (lf 974947))) (node (node (lf 118209782210711) (lf 1008923973604081750) (lf 6125039693076896153626) (lf 118209782210711)) (node (lf 1414164371814629402) (lf 9150485880549023481910) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1761493) (lf 1117018060370149476) (lf 1761493) (lf 1761493)) (node (lf 8523735135) (lf 8190984947447971807240) (lf 8523735135) (lf 8523735135))) (node (node (lf 106113677910173) (lf 8486322014807327686684) (lf 7674728330355460833316) (lf 106113677910173)) (node (lf 13624713411) (lf 963872583295090746) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 1130525561656688652) (lf 15101321377) (lf 15101321377)) (node (lf 3457325) (lf 8191102041038283653128) (lf 3457325) (lf 3457325))) (node (node (lf 15637815461) (lf 8043618180232095678508) (lf 1071961172301299768) (lf 15637815461)) (node (lf 114912455614661) (lf 963880278936961096) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454243941) (lf 1130507970812559392) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408231) (lf 6272568601973985820684) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 7674584201973245181964) (lf 1597575)) (node (lf 8633913991695816810634) (lf 8634040091381441675308) (lf 8191246185913173721150) (lf 8633913991695816810634)) (node (lf 1486246157188956235) (lf 1117002666804641864) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16712016073) (lf 1130507971080994852) (lf 16712016073) (lf 16712016073))) (node (node (lf 401421) (lf 102263642112058) (lf 7305793440084505690132) (lf 401421)) (node (lf 31339638579237) (lf 1008905281033994292) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 1053959968065929302) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 1130517868430622782) (lf 1859763) (lf 1859763))) (node (node (lf 102814874558611) (lf 123154362925152) (lf 999883785980280858) (lf 102814874558611)) (node (lf 12685058205) (lf 981884782781349942) (lf 12685058205) (lf 12685058205)) (node (lf 1558297154224275482) (lf 1103472077786349576) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260675) (lf 7231799291609604079624) (lf 3260675) (lf 3260675))) (node (node (lf 12013887651) (lf 8486457122796149047324) (lf 8560145025396877279270) (lf 12013887651)) (node (lf 125908377215173) (lf 1053944575842664506) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442819) (lf 1103472078725873686) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 909801896486043656) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 85771236130844) (lf 936825693676175372) (lf 4630814725)) (node (lf 130304007577765) (lf 1026915280557473836) (lf 8781587036667273412678) (lf 130304007577765)) (node (lf 8634058124478159274122) (lf 9150611993433217990732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 1130512369261789222) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161207443) (lf 1008916277022687304) (lf 8191048005539336503318) (lf 14161207443)) (node (lf 31339772698647) (lf 7379535399074901999670) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 1053962167089184858) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1130517869235929162) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914386186389) (lf 1117019160754192486) (lf 891800691847659552) (lf 103914386186389)) (node (lf 7084410014100092207262) (lf 1053942376819408950) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101304989) (lf 1130514566271811592) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 8559982879317617229832) (lf 3162391) (lf 3162391))) (node (node (lf 11611185285) (lf 9150611967044938924060) (lf 882798990016839722) (lf 11611185285)) (node (lf 1468229559387742274) (lf 981890280339488832) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9003074083391570215076) (lf 1103509462121775126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 8560181037701221892104) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 900818890580885556) (lf 8559964871516177481748) (lf 1122313)) (node (lf 12819226795) (lf 8264961099116549947444) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301381) (lf 1008922873220038740) (lf 121510062301381) (lf 121510062301381)) (node (lf 1076488969238724782) (lf 1130514568553513002) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822230220957683957892) (lf 112159515082828) (lf 999881586957025302) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 8265006136212335362102) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672326) (lf 1117015860944175200) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056379) (lf 5682227753418909384712) (lf 2056379) (lf 2056379))) (node (node (lf 14966595743) (lf 7895981168451274506268) (lf 8781587015776552484896) (lf 14966595743)) (node (lf 106115691323553) (lf 8265060181606887161914) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245099727) (lf 1130496974353940492) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211559) (lf 7305649318299359805448) (lf 3211559) (lf 3211559))) (node (node (lf 12282355879) (lf 810742499382820908) (lf 999895880608186416) (lf 12282355879)) (node (lf 57729796874311) (lf 105561572900928) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 1130525562596212762) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 6493920523659648335884) (lf 3244383) (lf 3244383)))) (node (node (node (lf 918820095354028164) (lf 100064887177270) (lf 8560009907512451268628) (lf 918820095354028164)) (node (lf 3691421747) (lf 918833287546896436) (lf 3691421747) (lf 3691421747)) (node (lf 16040730831) (lf 981902374027870294) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 1130525564072607792) (lf 811059) (lf 811059))) (node (node (lf 1237141) (lf 117656804786262) (lf 7305631313796454940698) (lf 1237141)) (node (lf 105015911276715) (lf 8633995060882726027318) (lf 105015911276715) (lf 105015911276715)) (node (lf 1761481) (lf 1117019159479058534) (lf 1761481) (lf 1761481)) (node (lf 14093884494345342271550) (lf 5682263782215928414216) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123708011454623) (lf 8043618171436002656284) (lf 765703199876530214) (lf 123708011454623)) (node (lf 14161600707) (lf 8634058113476532584506) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 1130488178797658132) (lf 15101206689) (lf 15101206689)) (node (lf 3424565) (lf 7010528434717234380808) (lf 3424565) (lf 3424565))) (node (node (lf 127555161342116) (lf 837764097147093036) (lf 999906875724562488) (lf 127555161342116)) (node (lf 14027399367) (lf 8634058121173113978952) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243913) (lf 1130512368859136032) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391851) (lf 693631312187310092) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p36912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c6e1851706920b640f18a2710b20dac0f88a2b0bee3b6242ccdc30a2e1b740d4884910961a64347835f1d0602b476792751daa026423d87599d7a13c426e8a188a2f1b740d48263067639344f282bf1d2d06a636e81a910b2259c28b826304b20cec7268e8313e202b40548ecf1c1a49d476a8e970eb20afc6e149678352216436f8341068a282404b82591d064a4474b83591c1a259c0798a2492cf1b7c4ff885b25ea378c08989670dba13642b68ed50a96060c51c52918dbe06a442c834504c60d04940c69b0d1e0b6292fc82f101d216636e86db0d321a3c0b5816702c63b546e18de30a323b1c95092e31d79145e36f81a910b621649738a3f0d361a3c97d835f1d2e383428b83490132497c16c92f51bc602ac76792fd08f24a4476a525f8d0e078c0f88a491db217e49404517a5ce28fc36d8a4f0b0e1b7c4ff86f51cd205ac0b38163067a3b546e18de313e2146428b82f3058218ac92f92c110014bee74192fb02ba02a470652fb9d0602b4767885b10b21b9436e86990d1e0dac93a8ed5013211ec75e8d971b864b8e27884dd14491bd636f86db043701ac97d41a98dea06a497f86dd25c63b5410d92fd80b2365c1af8e0d25fa026423e930181563b3a97ece0d0dca1b8c03380691af6054c6f1813310654b8e37a81a900b24bfc3ac8d9706be383404e80ab1af63b3c03392f50132378c23c92918a323b1a6cbc6e51d060dac50dc0a50202353a3acc6dd0db6022404b825925ea3a0c6f18519015a027c3ac8ec693eb115c21d46f583524bfc36f8341068a0ae4166825904be39347418e69032207443ae87170ef21bd23acc43b1d9e115c6bd46f58e0e1c0c13841a9a5fe1b7c36e8dc30dea3b540d48345012e097c2b68e6909b227d4174c0af016a4b8a0d4c6f51daa1b740d4821b84b23a0c05480ad1c1a49d476741a986961bd476a8dc325fe4b9c51f86df0dba1b6c34d868f06920ae474b82d900b6076c10d8e690eb2378c05a80e503520db41748ec700da4a42174c6db0832214c50d41a98e821c6c38c80b5035200bc006818f1c5e012c0f58d7b0136353a0d4c34b0e7e1d0438b871b0f161c6497e81cd05d2365c71781a900194bf61a5829d05cd365e0e682e9035e38ba50dc3731d7a121c04c42e98e020ba23acce970dca1b7c36e869b0d0e01a40968013015e02e46cb82b1039a0394717873f05421c5c3c582e68deb370c97f92e70dca1b7c36e869b0d0e154437a85191bc601a409692fd0026009c05780b91cd2365c50d8349057203ac74b82b10e7e073438b8e2f0eb2063c150803b0361286e03486dd0dbe04a412c8e830152383404f813b1af527d636f8341068a0ae413180eb1c9a204e3a3819103a21c9e39287648deb15342a8854925fe4b9c51f86e30dbe1b7436d86990d1e3b1c03692a125fa13c47348a1b13ea287c2c3862b10021c9c40986f51bc604a40968029087e025c23c8345030a160237ac51705e61bd492f52ff8dca1b8c36e86db0d321a3c043809502d6059c0b1815d1daa378c70685510a9a14649778ec7254210ec278895f1436054c22b85808fff20ac3ff52f58dbe1b7497a52fd8dbe1b6c97dc25f043d4be60c881d0a5ef13a42b652f5817604b2979c18100f94bc60fb836a92c3378c70692ef0dca1b8c36e851912c204640a981510ea20124040872108821eec20d837101563abc2318ecea5df04bc09881331b2e35ec976c04900f94bae75e92a11d8d4ba636f808d011e0d22973d2e110171a3c343861b0db11ca6394880aa5c30d0c97052e586d60d121a1c70106854b8e96f8de2a5c329543818a50a5bf1b7c36e92dd80d204b21a1c70914a50d061a1809306814b6e36f86db04ce199496cc09506894b369668792a5af03cc16c477d90561df2969c6ab25a54b5635e83b709bd4b4e14482b0a5a30c5406b92ce8f0f20bc3c352cf8d4a0a2c15852cd905e1dea965c4b109914b2640986828f8f20843e352c785ee4b163ee87e50f354b0e3e187d5905e1f52960c82110254afe26f92bd8f861f3e41787cea5771b7c1838309052e0872520c2a50e571e0c39587cb099128fe5208703147d1dfe410877ea5731b0427052b78966147a95ac4fb0ad949a634b868924d14ace18d86f2a563097c10c52af84ba0872956c63f0a7210b423652ab895e131a954c01300520ea2953c307253a4a96035819704be0872951c19704720862276c4ef09da0312950c06d09020df421f529f8d560c5c157430b8dbe0c4c185529d8dbe0c2a94dc3190de54a663d69297900e1d1294ac31105160aba0cdc08b012200b20ccc19903361a8a949c05d09020f32948c483087d4a3e2458098a51b14f4239528b88fa057c2b252898a2a49d493b5287811a0622942c6df17494a0e504831316ad4a0634786d914a949fe2bc927d88fa12a293dc6db0dbe2e7a93cc25b0cc515f62be86f2a4ef34fc28c8d468acf11ec02e83f706ea0f3a2b1c567012a158a937c47b24dd49d60af857908fa15a2939c05708f6100c1e7527188f6100c1e6526f880612a2936c54506421bca935c6990d1649a618d92678a8a1bca932c19d04311fae41587eaa4c714f43795261882e148292fc5870d05497624f8098905b20bc416525b896e12e4016522185060c9c17a521fa442487c2e8919ca4b3067412e81e6a4af152c92ac4b30a39) (ReplayFast.packedGroup 6 0x19c4ff875f0eca1c6c392841f0f5e39fc23e86dd13ea39e42b684ef09b239dc2e88373077d27fe0b39315057204044ff530d9c66059c98c8e4f03224bd46e8805900ce1b7c36e8d2d0146029c6f78e7d24ea07f41018e7f0096107c38d875f262a074c15c85c30ba20d2473b8097080213ac1e9441f80ce1dac3db930d13ea39e43148519041e107c1128441010127d603386dd0db627d26becd7d0ec54c7e3908e3326224c7c98c8e4f032236a4736931d057e04ec0e88dd126471d8c05a8d7ca64308245cb531f8e42057498ec6e50dbe1a6c34782d906d60d0298dc37309ba0efa277c6dd09dd4c6603386e50dbe1b6c34d868f04be087c11d834506920b641b5810103f94c5e0138222a62b1b7c36d81d125f2062c727825f04454c4e09d8dee89df13bc2b653119ac6027404d8def261f0434696530d88f211ec73c8e770c520dcc28c8420a5eb01a497a530786e61072976c6db148a4c34525472183524c1c3908a1b04c6016c36f92e302ba0d141a4834b05720b340f192ed013e4c3c1138d5b03d60294687530f9aaa1b7436d86990d1e4c3c0568d7524ea35dc04c847908f635c46b784f10c52137450f530f8db6216c429865310a14bb69768d62a61b194c52952ed9b5239b404d8d2d03d64bb470b92df144e04e405792ff1b0d4bb60f5810725d94b8e98692e31ac54c3604f9304a6174a8475b53078e42286c37a93071abd4c2605780b510b2373a983c09f1c9d4c160548d58a60718a474552fd80da11e404c52e3813a37ba4ecc6df0db62b3c4f6820916751c864ec872102ba07ac97192ef8152029468e52e990361d0a5e9c6db17be2f5c3298bd29afb4a5c072472184c62764033873900b606a437286df068a0d2404c836b059a04ec3904a2b89ba31f2390c2b90dba1b6c5158dd11c9e36a405a8721254211ec2438e791cfa39fc3148519197e19a40f68e808e4339dc0f581ed1a5a3a042e283e301ca1cfc3a287170e421cb43d6800580c200141dd4a2b945611ec0f589de9457029436e81eb03da078c68c8d3b13be352c23c92890cd6171465d49df815a02946a149d984c6019c39c805b03521b9437086df0d361a64343824b25d228ac1a2834906960ae416682af06d6026409d8145018a4bf497789d913be0a846d58e6d2606374a4efc69b0d3203146c38d7d260635fa4ecc6db13be276c0f1865313b14c0e03386990d2e02d405680a5260a4bfc74793031a614c1603386990d2e34446c89303808211e423d80810336118c1c352fd8dca1b84125836b028a0d2c97692fd25dd4bb66e88e171b5239b46c380b525fd0516033814525d94bfe15082e701ca39cc3c552fd80ce089c0c0807d00824bee0528d28a5df1b94370824b00ce1a6c34c8e171b42372470980b525de020403e8441028a03140cd836d0846039471287410c521c6c3db841ca5df01040528d209ce7209c39f4a2b82ba28ac70b80a91bcd28ae0d4826300ce1ce4515815d02c605ac37286e104961b7436d86970d0e4bbc6f78dd11cfe028c6968041010202ac73e845708c639e42df8e730c52146465a81f30b523a02977c1a904c6019c39c8a2b02ba058c0b580950dca1b84125822700ce1b7436d80a9015a4bbc70289f51c0128ae0ae8a2a8ea3201c3a852ef8dba1b6c3148a290152371c28c8e06a5d31b9413186df03b64b9e1a0834902ba0daa971cdef014634b2940ce791d5f02a47004a2b9bda02a472747398dbe1b6c94041a98dca1b8436f86db03523abc03387390a2e098c515824b250306741114a2b8a2e365c5158e0c8a2f06a428b8e830dbe4b040b3928104f20d02960c2590dbe09e41a2413b8276289a39cceaf035208f474187392582043470652c19d5e06a411e80a91d054a46413875c9d5f06a450d8d971c1a02746bd4e2f90521d3250dc6e50dc21b7c36d824f04a601ac12f82e89433094c174c197044506a637a8e691432365c74181a9045235ec03382271c5e012c03e813b1bc604bc17447a7904e1e9a174ca191b2e3a0c36e80ad1d9e49d476a82e91436370a6cbc15d0dbe0964517c35f0689286e50d8e8285d3152450c815d03521bd473486dd0db61a6434780e105d228bc07287410e361d3408b81190412146476392a11d7a13c426e89a71946060c2a68c88945f28640ae8e970dbe0ae415f834904c6393250cce0d145e021c0b5816702c63b546e18de3143202d404e80a3015635ec6a78ecf00820204220845708c63b1c757851906e2046420d8751100e1eea517ca2f1c1a1b94371809d014635ec6a7806700824bd403e8a3f81fa0542517c9ff1c1a1b9436f869b0d1e0b64131834506d628ae05181ef1a9d289e36f86dd144b01a40944a19a5de04cc0338d7a93ff1b9436f834112cf0d2412c836a92c31a6c347805900b60b64974485982c64b7a424c1d10eb31d1440387628e7302946a7420b90521ce20d4c6dd035228bc3ac820b0e0e28023acc6dd10961b6c34c868f02d6059c0b1815d1daa370c6f180b512c23b1c95087588417082c12c8e830a2f02a470680a5021a353a105c6dd0352212c28b92f51bc61bd473486df13ee1b6c514820b10920d2415c82cd1c9a07443af871b0e9a1edc6cb809906be383404e80a301564bbc6bd8d4f1d9e046402084790012020476384410835145e0d492e7147e1b9436f86dd0d36)) (q (ReplayFast.packedGroup 6 0x1da4052809f1a7e35c40fc824b26591da634b868f0bd64c14762471b905e1e4a28dc5c70ba23aea136c721047609b4347869b0dbe0b641a0426d84761c84136851b0ed2369a28dc26d05e608ec20f872103521b7436d86970d1e146c95085f30e3638c43b4c25f04de4c723a6c09506911c6e36d86dd25421a6c34782d90e36097c72e8e530ba20afc599471b8db61b74950806d0dbe1a643478349012a05ac21f84f10056088c72e8e630ba2137464b451b9cbe097c1378eae84db0bcc11d841f0e424c74137808904da36dc7208e8b03220afc97c875f0e361dac1078225044e08a47128d851ae109b6390823b263a1a3c10382f30352107c36e86db0d2e4a842f9851b04da4a243b4426d8d1e1a5c36d86dd254217cc36d874d04da36d23a6c68f0d360b644ed86db057e3a24136c5d119f209b4990451b8d1e1a6c16c86db13b636843a6851b057e3a526e0c6dd0db601b4950843b1ade115c75a4da18dba1b6c7208e4b254219ac71f85c519f12f4e36d8bd117a619445ed474d8db61a5c34785eb1b82146e33585c719f10bce3a681a90476107c39086df0d361a3c16c931d06820574137808904be146c6d3809f1aaa04ec6cc82f3044a089c6d08d8580964bca179c62905e64c8228dc72104764c7420f851b014a04346984d5b815a3a3a28dc72104764c74137825f0d1e1a6c16c815d02de1d340d48413083e1b7436d82bf014a4c946ad8d290c52027c58e8d0f0276346428d89de9ab74c74137825f0dbe1a3c34d82d906820d2c37286e10db607e4125932d020e3614314809f13d6089c6ad4d85a612384c97f8d84a65b06044b453258d2e1a3c2f589db0c52399c982c66b0b8e2cd24edc6db167e2cec3288b328e9b06a411d841f0e421b6c34786870e9a38c4314931d1c6e1da40528d2503f2392c36c866b0da634123b4ce371c621b9437086db0d361a1c1258e1103fa0abc11389db0542041c6c1474d84be09bc0548dea84df1b7c34d868f02ba0b641a4423b8e421b7c36d823b04dd172e72085d11d6109be20f87210b9609bc32ace41015a027c2e7ce4513ea3572137c26f0b96107c98281a90ba23ac40d485d1083e173c4fa809f1add173e20f80ad1d69172e992816725ea09bc20f872103521b7436d86290b96372c2e385d11bc237642778ddf0b9e089c1148dc91aae012c32a8cbf1a0e15442758c9e8cab019c11286e50db619bc328826b1bba2f6c200847b0e9a12a22e7c16725ea171c6f081910dbe1b6c10787690ed61c5c38d87790ebe4be415c8341069609c432880a5149e195468c45cb83524c940b3826f083e1c842e786290dba1b6c9968e4709de38fc2e28e4b0cda18a4999932f0e2e1de413887070b954cbe3b4820f031e4cba999c227265f3844944c1f9014a34922e7c1a9264a18a4209816704de107c2e8932f05e6089497a86dd0db602a405680a5013e09b42e79331251232fa998ceb509de3b22944d2e50a35173e6b784ef1aed172e36d8d068a374a2468e42f38b8e172c2e781910c521b9437086df0dba1b6c10787690ed61c5c38d87790ebe4be415c8341069609c43288a4f198649ec12581c10a360bcc0d28cf10b5a497e341925f0fd14cbe0d493250c521b7436d932d8a324c9e37b8cc2a64b4c9420f52fb809601f2137c41f0e4209bc97d5325815202946f692ed820234a2972ca3f12d108ee035825f043e088c11d81b503fe19560b386e50dc21b7c0fc824b0202097c972426f82ce4bb427792f50352107c3908655260a18a49908dcb04de391a990c19113fe2ef6107875f152320a43b5426f83521c8420f92ed02ce19549828629040e1b9437086dd0db61a5c3478519197228a42f58615049606f46608cbf03f22a4436e86db121e059c02c80a504de277c6988bbd08f60b8404c833b16394c1636d86dd254202a40528e01100b040469f465584da19523a6c07d0e3b06141b5465589de4bd43a686290caa201438e8761260a27fc72353058dba1b6c65f89ff0a32372a3a6c229044e089436d86dd254235c47208e2513fe012c3af87610e361c743a688050caa082498244ef890e13ba982c0670db61b7495092f51bb601f40978117015202cc70081451b194bb620f87210d2e1a3c2f9932525da09b436f86db264233e2976d305264a1c840b392f50352107c9768dcb032227fc3af871b0ed6083c3148ddb13ea4c560568ddca5db1b943709325040e4bb412587210d1e1a5c2f981a9083e4c9c98a866f0cd63b340fc89dea657193c65e531582ce4bd498a8a3f13bd4ca60568ebea64f1b943709325040e4bb412593050e421a3c34b85f302ce4bd40d4841f13ea4ca49959315147e4c9a995c66b1d8a07e499353298db618a43368cf8a64f029469f52ed8e421a3c34b85f325da06a2982d3250e421a3c34b85f30352107c50d8103260a08a4976c6db1486292432792eca64b1c8420f92fb820a4bec11dc6df0db601ac12f821f0476286a4b4c067008201f24b1c96312d206b44dd531f8c9e271a98cc6df0db62e643278b94a62b1b7c36e8cbb172e044c4e14a3f8dca1b8c0808a3e93eb11e44fa423b80ce1b7c36d825f043e08ec0fe47ab90361eaa988c7650fc21eba986c18b044527fe0c881d2883f1c840d48e3326224c7c0b393191c9e4c3420f8e7d015604046f7441f808206440b392f51ba2) (q (ReplayFast.packedGroup 6 0x1b6c36f878906920b640f181e912d7197411d47899b321b7434d868f0db605ac0ae8ddf1b8e1e2458e82d903c60cf40f492db04751e262a880e90e8a201c3b192f90146372c0f58d18858b0a04151428785820a1c6ea822514f225ac72a42c1850e0a143cb88210f120ae4141933525ea4cfc6d793491d0a0b0499782c4a6930ae499f92f51b5e4d1e15f8e849baf028c6fb4a7980d21b6c36f8dd6858b0ae499f8e3b058a29e470f81eb03d234d40528e6e94f34bd415c933f00d2089436d86df14f24b7c0498159043e3954113822b1cde35a40f79333021d29e634d86e50d0e069415782b9267e01a4112868f0db61b7c01380b90442362472a82a1044e29e473782e303e24d1636c8ab2a687056409d8d68a67f1b7c984933b82c60d2299ac2b9050e1b7c6ea93090692059c6cc9335057e374a99acdd505724c2436f834902ba371c1a086e51b960dac4ecc1ef05f3028c68c4287844a1b9436d86df064a2764143832d064e25245ed82f91b9e087c12a836285f31b6c4a482250dbe4bd417c8dd78442087c013809325bd0be66d382bd1ca50a1e4ec83250dca1b7434d868f0db61b7c17c8329050e01a497a82d7265a2b92143c2250db61b7c6e78dd700d60a1a17cc9d9064a089436d86df12920be497a8dcf1bae0a1e0c58220850b0a1c19289d905f60a1414182811bae4bd417c832925ea01a437286870dba1a6c34786db0dbe0b5c5728a6306ca0ac40ac80b90259375e11286dd0db61b7c6e7806b0442087c00a802b032e067404b8255087e37246e58dd11bb608b40e88d570eca02043f084410f7a10741b88dd708c64c524ecc32513b24cd499d8329267d4d060528dd0a67f2a84372869b0d1e1b6c99f81e905aa372c57292f906ca1d943f08747020604243928d98a67f2a8437286870d361a3c36d836315ca0b540f181ed17a21b646f08bd90bfa2f5a554c5f917b12a8611286e50d0e1a6c34b868f0dc21b6c6e48227045637446ab82af267e0b540f181f10db237842dd8d7f15422aa42fc8ab29aff374c11286e50db606b41508bc91afe05141b2533f9ba61b9436d8ae514c60d9415081451afd4cee19286db167e4cec6e482271ba21b94343869b0d2e1a3c37086db05aa0abc0f8933d956a16ec0d68cf0a6770c94372869b0d1e1b6c16a8dd303d237441b1834d17b54cd64ec86db065a0c9c5ed933526730c9437283631ba607a415d8dcaa66b1a1c34d86970dc21b6c6e4929f156a06b467885bb0c36374c1708d0893b30c9436d89d9065a0c9c5ed932f80d21b9436e86df265b0d940ac818102512766192896ba5ea0be4112869b0d1e0b5c38189d88e7f056409d42f98d361a3c36d82d7167d0a1e37286870d361a3c36d82f705f20a1c14182810e7e2cfc55a82b1055e25ac3b592f505ad25ae34d868f0dbe3754984896b1a324cb41a2816705b21de40f4872092d74c2411286e50d361a3c36f81eb03ea0b646e8816704520d146ab814506d51cfe997933525ce346498482250e7e365c6e882291aae4ce44b4473f8dca1b8c343869b0db61cfc0a882b112d21da44b5473f9b8e374c99d81671b32039439f8745104e201c3c5876305ce4be41ac8dcb03de374299dd3090dca1a6c34786df06920d141b581ef01fa0b6299cc6df02ba06041a25335844a375469a93371ad24bd46d793331b12039439f8745104e201c39b8763266a4be401d8e3b03d6387a99bc22b0452387c0fa8e6ea65f4cbc6ea80a31bee056409d809b1ad14bd60b092f4a66b01a436e86df26663624065812f0256004c03e533380d21b7436f80b9027a04aa997c6df26124b9c996834502ba4cba996d32d06be4cbe0518dc6a65b08946e88229044e355c6e4804b00ce4bce37292f306d54b9e98486e50dc61b7436f806902c61dac0948c97068a4b9c03793258302055a984c26704b208ea973c16325ea1dac37286870d361a3c36d86df25ce09dc1a482b105b2078c558865d15524c1632881a8a5cf058c3728d6302760daa64bc16325ea1a6c34786db0dbe09a411d82670692325c16c528985060cb417b527788fe198275dcdcf0c52376a757d2771a313a5636d8d5b891619824efc2690dca1b7c11d826725ce1bd46ad82690476099c4b0869b0d1e1b6c15c82d902ce277c6d0c4890cc1277e97a809f015a3684744808b090a11fc24589df1c8a35d46ee8ec91d7e3ad497c804101020dcc28c876508821f843de841a9d131b6c3304da19abe39840338d8588fe02626b3c48b0ad1356e134823b04ce1b9436d86df0ef20dac0ae8349192f078c32e47798dbe0d040f192da8ed702e442c47698ed21dac6a981311aad1dae09b81331afd1da66c08dc7026a3562397c0950cc11c9607280b5016235fa32ac6dd0db6397c9508e5c883f06442e881d885e7206c3b04271814a027c687426d90361cba11dc721083e0bcc32a826d047606a420f87210dbe1b7436d869b0d2e1a3c16c931d068209bc044809704be1da4950843f0be60db41bb82711b6a36cc6d385d113fe1d9439287af07760f740868d1484e309c404f8d6713ea356a138c6db0dba4a841a582bf04e239742e887179672193c59a42718dbe4be43ae87170ef202b404f8dc10ba22ce4565864f041209c23b4c72104764c74137825f0dbe1a3c34d82d906820bcc0d4841f0dca1b846db8e8b057e) (ReplayFast.packedGroup 6 0x37da50fc96b1cde056409d809f1ad128161118e5492d74bd4372896b140a1a6c34782d692d71a6c34782d70f130d2c36d86df0f110a1609486db0dbe37541428a1f06961e263c4896b24f5287e37282c1025237541428a0586c627e636d86df143d0a1614281290d361a3c0ef82d493d702a46e349d98cde2e6a39cc191177a4be2142c12905820a1439c89d91b951ce66ea89eb0dca1b6c36f87391452078c51a89f9149e0ca41b18a04946b37446ea86e50d0e1a3c37086db049607b40e08dd306c61b646f0834d17922aa45e84a299ba2375437286db0dbe374c1b1834d143f1e245a849d9858204a437281cf06c627624f5c6e50dc21b6c0358067049e214a4ecc2c11ba204a46ea86db0dbe27645a8834d1ba527660948dd50d361a3c16a87888f271b6c36f92f903a24c346e7412985821b6c36f9309047604a4397834482530b040948dd113be286c033823b26121b944b0836b02ba026423f931485f31d840e84129a6121b9436e86df00d204a2160c2850d361a3c36d86df05824c2417c879325ea4cfc0b1834505b209e40f18a4b0cba4c145214793850a0be416093090dba1b6c36f879306820d2413c816b1452377c2a8854d143e13f451a4793850a0be416093090d0e1a3c36d879304f21bd45258dcf13b207c40f186d91bc2290c2fe8a4c93b31b6c6e593210b86194432e85168f270a1416093090d361a3c36f834502ce0b646cb89d91b8d0be616093090d0e1a6c34b868f0dc21b6c36f8a4f04f2341c1a0834502c6059c51e82d885830b04343869b0d2e1a3c37086db05f237543c982790f1227ac1948d0705aa28f60f481f103c637842dd8cfd0bee33c24f5c2c105f237543c982790f1209cc34d868f13d6078c16a49eb8db619745e98de28f270be46ea82c10d0e1a6c34b868f0dc21b6c527832d13d6292c16a81e903e2078c6f085bb148617dc51e47898db61e24193832d17b51e2636d8b3f06522b9217cd2f500d21b9436e86df265a1a6c34782d705821a1c34b86e10db60be45728bd717b60cb46d78e85057e38ec0f481f10db216ec7518bd90c062f2217cc69b0d1e0b5c16086db05f20ca41938b3e85f31a6c34782d705821a1c36d8daf05f227ac3c481f703821b647518b2b167a180c59d47898dba1b6c58e8e850dca1a1c34d82af1c3e298c150829f05ca0bdc59e87930a1220bc58487798f864b2a17cce850dca1a1c34d868f0db60afc16f82e31c7607a40f882af26890b0637286870d361a3c36d86df24f627e413c827316a20b0417c92f505ae2b341958daf1d0a0afc16f8e3b14da07a415747578bd636842f742f99baa1de46e942c18dbe1b6c5cd927b06820d1404a816302ce19840d487570ca2078c5ca42858d361a3c36d86df050a49ec17c930905824bd499f82d903c62e6c5ca865d26090b0617c9309044a1bd416086df050a373c3c48dcb0eae06440b3821106921db415c8a7990361d8497c47898dca1a1c34d86970dc21b6c36f81e903e2372415785bb0f1229b23abcd991ba61a6c34786db0dbe372c16c82bf15990be6160828505f21d5a4b5c32b15991d5e6ea86db0dbe226411286e50d0e1a6c6e9877916a209dc10f8dcf12d64ce415d8dc9055e372c115875714da35fc6ab496b8db6089436f88991baa374c3bc8b5104ee087c6e7869b0d1e2b3455081e905a91de693d86e50d0e1a6c34786db0dbe0cac56682d503d207c415786d914da0b945ce42f9a4f61b94343869b0d1e1b6c36f92f505ae2b3417c8b51065636bc74282df05c60afc5368b9d1c760abc0f686d885f31b6c36f88990dba1b9499642c1850a0b043bc82f88f1306b45c84779844a29e497a927b0dca1a6c34786db0dbe0d8c16b8b51159a0cac7378e551d0a0d6411493431bed0be614282c10dca1b6c36f8dd51ba2374c1b1834d16a10b0611286f50582373c6e88227045237246ab804b04764c2434d868f0dbe0be41a083450ef21d760b382d885f31b6c36f889925e50b0698486db0dbe226437286dd0253058c0948345050f06041b542858dca1a1c34d868f0db60a143c9882f0ee60a1c98482c125ea4cfc3b582d90562078c4b580690dba1b7c0b18129267e078c9848c970ed61b9437186870d2e1b8436d8d9703d207c40f781570b76197403781a905f24b9c3ae81ad19ca1944676475d9bce028c69042f98db62ad467881ad04650b0636d82f91292089414386f51b9e4c2436f82c11b2e05746e88345044e08a40c08dc925f6355a160c6db05f20b0459f8225050e1bd46e78dd326121a6c34786df0f12372c16c92f902ce1d741a2882706961e2c17592db8e12341a3c4c6e50d0e1a6c34b86e10db61e240f481f11b920abc99e47898dca08ec1b587788eaf1a1c34b86e1034a089c2dd81f11ba10be611282870dea373c6e9930905820be4113822b1ba2355c6cb8dc70f121d5c3f0876525f227646e547579b2e371c6cc80670d361a3c36f87470eae1c94024807d025e1c140b9834b01460d0468c81ef05b11e2637a8dcf0dbe059c1a48345059a0d2c6e592f90eba209c3c5870105d50be611282870dea373c98482c10dbe37243c4816706920d141668dcb25f21d943f087bd25b60d7c0fa82f91b8d4b6e11286f51b9e2584984823b1ba208a46ab80670096020404c8441090a12246ed93071bb11e26984869b0d1e)))) (q (q (ReplayFast.packedGroup 6 0x33043038cb485d3028c04d8d59014e38144fa8e0102da2cac6f693351c1a18a436e86db0dbe37dc17482f106e22dfc6fd841508c62d8a515c0a3013635640538e0513ea38040b68b2b1bda4cd470686290dba1a3c36d869907660dcc174832502ce05ac97d8d9d09e2146451542e98146026c6ac80a71c0a27d4700816d165637b499a8e0d0c5202946f78df705d20bc470381691b3a02d43b881e91bcd1dc6019818f0ee208423c9c7931d394d666e18ea5016a0bc408d52e785e21b6c36f92e6a6af36f428c8db6a5d73b5428c86dd0db64baa9a8c6dd0db63a6c75092a10a323a729a7c6550a32398a99ec6291d392dde34c85490d1e0ecc27886dd0dbe2e0c5bb851909ba36da993c16d16561cfc991c1291d76378a985c629084126c636e86fd0a3226c297dd3511d42057470352e78c521be45cf527b89ba1bf45bb4dd79d4205a46d74db393ea3a720b6c09501261b6c330816c977f024c04386db0dbe062c0c8934e95874c2c760482b8dba395472f86fd0a3232f2174c6dd0db61b7c1748df6878b18a45bf416d82da056c0b383c50e7e024c36e86db0dbe028c052809b014e371c6fb8e071c1a37bc6ac8e05179227d46f682e99c020bc4314851916fd05b60b6809305d2369c052809b1bae36a2174c16d012a024c36d927b02da36941e28dbd0e7e366436e86db05d236dc28c87938c524c9a174c2e9012a021c36e86db254210fc6da836d06ee17446d983dd07761ebc3f0876503a50f160b6816902be4b9a174c093010e1b6c36f818b0322088c6d3416d8d361a3c07080a3177e0f14415832505860b743c980a501362b0c161832501c21cfc049816d05d239fc6bb8bc9156a204c73142e9816a0b0c04a8093010e1b6c36f932305e24bec0eb81d10b86062c0c6866504460ba47098e691abe1bf4531817715d54bee36e87650ec21f8440d87470f3e03ac198854f0aa22b740bf8b1895870b0c97d87938e7e025404980870db62b0c3c9876110361e7c19886fd0cc2378a991c6dd0dbe4cf4562482b8e7e4c8c6ea80a31bee2efc070869b0d1e0b74049935110564d2a9aac0930cc14d4e3148e54a647024c07080a3177e09bc39f8dc726460afc6f9534f844637b21e2c0a301c21cfc04983c526a24d3c6ea826f1b8d4d460af816b1bed4d3e04980e101460f149a5834b177e1a6c347934f05ba37dc415d34726a1204641588110d054d4650280b50dba1b6c0e887650fc21d1c07584dd1d364a8474e8519163e029c2a78e9f0afe2c629a7cbbf0146038404986df04de0d0415c9323a6464c329a5cea104de381a1e2cbbf0146038439f869b0d1e0c9416e8789078a2b0c97d934b269b029473f534b8586025404986db0dbe4d2c569934d0fc21d940eb85c30ca6199476a534d8e8e2ad29a5c09305e2398c5e49343813635da97dc2c302be02d436e80a71c0a15d42b184d901d61d14403876326192b0e6ef815f1b8d0f1616192fb064a038439f809501261a3c36d86df0d3215240b6934326961bf4194854d0aa2378c5638ac30cca13c42ea83c50afe378455f83eb1bb94d2e39f934d09ba4d2c6ec534d8a9203843478699162e4d2c27842f990360be29a5c73f012a029c6ee93498afe4d161ff84a8a6870c94070873f0a9205b497d933d0652044c0ba897ca67b1b7c569854d02fa2b1a5dfc0a301c21cfc04a8093010e1b7434d868f0db61b7c34c8dcb1bd609bc0af82dd1c76391c5df93050a323904950843f1c7e13c401584dd044638c41788ac306562dda982c6dd0dbe4bec193832b17052efe04980950db64cf49824add8dba1b7c56e8bbf065a2d2299ec0a31bd6057c723809301c209bc71d873f1b961b7c37e933d1c620bc40bd8b56a67b028c6f5815f1c8e024c070826f1c761bf434d868f05ba1cfc6e58095010e1b7436d86df044600ac21f8e410a322c7c99cc2bd1c6d4cd604a80931d114c163308e4c9b430bc41974a058126021c36d86df03160644502473f9b421cfc5958159262a026c982532f9ab24ccc6c05305822204a40ac809501261b6c05180a71c0a35644fa93051c014cb63148ec0a60b18a49825315814637b26d0c15925ea4b9c0ac805f1b42028c9778deea61b024c04386db0dbe4be40e8930d1bd936866d081590126028c04d8d5926662f246c08ded260f02c46be92f8a60b198470652fb8dba1b7c58f832915891e8640387a0a5e737b45848de69b4336840ac92f525cf028c6ce527b8cc2370a6ebcbc91aa936860ac81630586375a6bfce6f058636a267ec6df04b24cea64bc0b505e20b0c08b8ab525d21d3a5edc78916a10ba636d86df1c2e393c03582e897a72f4c6f14b09832e2c225e9c2f11cd11ec63d187b09793019c36d86df046e087a5dec25b0cc11cfe051809b1bd61cfc6ae4b91816602c46e592f51b491c9636e86df0e4a039403480af02552cf672782f11cdd2cae0358a4296131b6c36f806b046a0882572c70119e91d5e34b868f0db61d5a55ac0b501c92aa6259854b0a3d2a8637286e10db61b7c129825114db09541114a438db61b7c521479590561e52531c067047a4bea527cd971ba1290e0ce825d04451dc63b8800d147b1f843914a35802601040ab812a8faf20ac3eb4a1f9baa4bd46d747c590561f124b5c28105490a1614082f682530b04094828512d639bc50f8a298152) (ReplayFast.packedGroup 6 0x11cc5b04b63a6322e5a5b0c6db0dbe2d8c5b2865316c1370617c816d0dba1a6c34786db0dbe0c9405180a50136029c9b7936d05e24dcc033936726e24d8c6e0933124ea38046ff8deb09de1db416e8d9d1c1a4dde16193758c522b32998d371064a152434d868f0db61b7c75f933126ba391416e82c30eda2b343148ecea6e311f42438eb4a6cf0be4051809b014e4dcc03380a526de4db4178816d0dba4d9c2b4936326e227d42bb8e04a6c7016c9b1536785f2120c9b353738dba35d493a8d58a6e30ecc36e86970d1e1b6c36f876d0be6173c93a8e011c1a37ac31485548b9f3afc76786290b9d4dbe36e8def24ea39f29b6c6dd26d649d46f684151ab14dae6ba84151cc14da673484151af54d9e053809b014a0be423e8ecd1d7e39f46ba841525ce39822e7c3b30d2e1a3c36d86df0b9e39129b2c06d0dba1b6c21f801f26c7095c04c536189ca3ac29afc35316a131f636d8c7ca6bb4cc46dd535b890e122c75e534d891631f2766c47d09163b3a705c6dd090e13942b64db38aea15a263ec2650cc1225e245876d8db62ef217cc2f918fa1db23efc65317351db63ef82f91daa05b434b868f0db61b7c76080a3014a026c0538e071cfe35dc7648d9700ce3a8420a8e630c520bc444b876d04ae026423d8eb703e217a47698cb58b8a2e523b6c6db0dbe2e7c0528e7f013635dc20a8e631daa391c0c882110eda206c3b089ff17ff19445cd4bc99c8e3b5434b868f0db61b7c75b85cf8be615562e88b94882b09545e442f98fbe05b417c84150aaa173c051809b014e2ffc13193430e41173e17885cf04ae382a2e7c05b0db61b74950806d02da029404d80a7013232d423c86fd1cfa173c053816d00da016c04c84790db61b749508eb5014a39f42e281f11d99173e34b868f0dbe4d6a2aac41505f21f7c2aa85cf014a026c0538bff04b236ca2e7c6dd0db6025c34792a10d2e17cc36f82f10136029c6e08cb50dfa2e642e885ce8aab0be40b685550146029404d80a717fe36cc9a1d33d1b2e381299ec06d0dba1b6c99e45558fbe1a3c36d86dd05f24a8434b85f3082a1b7c17893430dfa15529a1c09b014e32d299ec4791cb3396421f4ea58db6193c3289319022627022ecc1a91d49105617c84150bb20954705c0a5014e36ce9a489f51cf9176605385d8882b0be4036816d0db61b7c052809b014e1054111801d013211e473e8bc91ae915565cf8b990c9a2e8a17cc5190aaa4cf428c855505f2095c6d942f98fbe146476386fd1c16397c1788e4103220be4199c2bb1d150be619982f90f3d382e2aa851904aa36ca2aac7df0a323b1c0b693430aaa382c44fce5f0dbe0bc437e88a1113e02622aac7df0a323b1c9a18e5f0aaa11ec05180a51c0239e46cb8e9d05e21bf49a69326a6b72e649acc1f10bd14d3636d86df173e1a5c3478ba303e219342f48b98a64f3b1c34b868f0dbe4c9a9a1c519014a026c73c8bc91ae14cf69848e9ca64f17cc2e58b989d133afc37186df0b0238042b88b8e98fb029c76489f526851f7e3ef8c7d04b64d3263ece8918fa1f7e99387df04b6146499e89f52693029404d8d62a67b096c6d953278fbe096c05380a51cf949ee36d86df00d6088c00e927a8fbf1b6c93b87dea4f701ac04c45558a321552744c47f1d11396600f80989c173a746fdc0a31c02365c6d9c0a51cf131f60538ec88fbf1b6c28c85550ee31214330473f84ce19822ecc09b082915560538ebe85d30984330416d8db6024c04a873f0136029c0b68d571bba27d4330932682db029c04d809501261b7436d86df05d205740af87711b8231f4744816d0aaa3a847608ed505e20f122aac16d18fa026c05380950ee23704174815d0dba1b6c36f855516fe2e0c2ec86fd2679176663e86df0dba15545c18093012a029c74482e91d9e17645b7854f0afe2de22eccc7d05d2056c0ae816d0126025474493590e9e206c3a18dc3016a1364073455585d2057404a80a70ee205b41788e9f26923a6a0b6c093012a05b405387711d1231f4174815f02ba2cac04686dd1caa39747318e691cc21bf42aa83ff18020f341e983750bb239641f48e668aab024c04a816d1d122cac73482e902ba39540af8e630dfa056c6d380b518fa13642aa87df10361d0c0734c7d8ee20ba404a809b014e370463e8ebf26923ac263ec77105d2057c28c8eb7014e057c7648b77812a4d22515c57f09511dc6174815f02ba056c053809b02da2cac36e868f0db61b7c34c83b309e24cd43b88a2b18fa0bc45bf8b6f1706320c31486fd16ee36cc6de4c839daa13746e14c7d8d321a3c1d984f10dba1b6c7508daf1d4a3a7c6b484dd13ea4cf463e4a2b8d321a3c1d984f10dba39546d38e631cd2137437e8c828ee34cd434c82e902be1a3c0ad83b309e20574053809b014a05b4595841514562ffc1788db316ee14643b88e7e9b6732d46d98d7713ea3b226d9c6df24f532d66bd89f51d9d2dde7638ec10dfa2dda3b8c16d1656026c05382e902be10540ae8bff05e2056c51580b5266a0dcc28c8ed50c521dc40f48e2a97ff3a8474f8d690a3236ca515d3571aaa27d46dd44159cc6357c730851913ea397a174c0a701360294051816d16561a1c36e86970d1e1b8436d8def1bda356470289f51c024cd47068629145637fc174832525f614641ff8bff03d207c470586d90b76)) (q (ReplayFast.packedGroup 6 0x201c3b18b430c9a076299ec16d05f204a431480a3013637b409d8d5ea65b0be40b68dd91d7601749be4ecd96f61b740b68ecd265715b427e85689d9b2dec17c816d0dba1b6c766806d087e00a496f809b111a27d46ab4ecd8d1e37fc34b83b30be62dec17c812902da1a6c34c8ecd25ea290c16e84f104aa39dc93d86290b963b046db86fd265949ee0b680a3013649ea766c68f0d2e0ecc2f982f902da378c6e58ddf1d761bf42e8806b04aa250404c4a438dba1b7c5214ebb85f24c8a5bdc2f9025205b436e86db012e029c7668b2b16f64e3c9c6862926da3ac423d8ebe96f7025c0488dff16563aec97a86dd0dbe022c0b6812d004e2dec34b868f07664d6275dc2f9025205b46ee8de3267a3aea766c2f9014e3b3404b808b025205b436e86db0dbe4cac9c79365025a009c111938d0c524dac9b6d2a1267a3ad29b5c88d08f63ac29b2cddd08f63762766c09701160be4094816d0dba1b6c36f847d1d9a120c6ee8ebf025a18a401382231cc14cae3478dff0d2e0ecc2f980a7012e0be40b6869926564cf47678ddd1c8a3b242e892f50dfa36ec278932d89ba3272995c2f91bfe025c045812902da1b7434d868f0db61b7c99592f5025a0b7401382230146026c73b927b0c52380409d8d709cef1a3c34b83b30be6398c75b8e76a6570be40948de31d76105404d8d56a5e7370c9798e4ca62f18a46d352f38586039293dce0d027635ea75bce690ba238c273bce691c62369c714c6fd05862ce26ffc79311192e5e37186dd0dc201a4033806d1aae11cc4698dda96f71a6c34782d703cd290e034812d00360262446c2f902da028c04d80a71c0a35d409d8ddc8f4f1e9c396479388fe1db23b0c2f902da1b7436d86df1baa3954034931702590be60b680a5014e1e4c17c93491cfa019c11d826708fe2e5a17cc793014e026c05182f902da1b7c12c8d9726620d247028e011ab20ae4033841512c202646f6847b08fe37fc0d4930b0f72206c3a1876125e637ac1668ab51b391e4e05380a501460be47148a430f264dbc9ca8e7e8f27290c0b682f9014a026c0538e2924f61b7434b868f0db61e4c02d8257267a22342ec8eb71d3a11ec9c9862903e23a8c2f485c5197122360b682f9014a026c0538e2924f61e4c12b933d14861b7436d86df05e22dfc447936308fa22349c8932c911b05b417c80a50136029c714927b0f261b7c36e888f26c611ec34386970d1e1b840f481f10b763b642f486d916f62df42fc8b808f27290c0b682f9014a026c0538e2924f6028c36e86db111a4d9c6b485d91d4227d43c94e679c76176436e86970d1e1b6c2f98e9b1707174465c488d82da1b7c36e82f914860bc4447888d014e38a4052809b24f62e0c04c869b0d1e4daa5c1c6df0dba2e0c36d8b7f0d361a5c347847b0be62df43298e4d05aa4e7474b4a4385f202940538e2901461b7436d8e6726de39bc7418e7f0dfa330c9b980a51cce38a405380a326de0be40b6809b24f64d240338e4f14864e6473b847b1bde1a5c34785eb080228aa733c16d05f2029404d80a71c5249ec05186970d1e4da49b68dc12656016c59582571cc64cf49c5847b26e207c473385e90b8a20aa995c09b1aba028c053936d1c524da40b682f90dba1a6c347932b26ca4de402e93850dfa245404c936b84ee0b5456e53658dba1a5c34783b30ba217cc4868cbd0dfa4e12995c16d05f2029404d80a71c5249ec34b868f08f617cc9bd85d10dba1b6c995527b8dba1a5c34786db0dbe39f474f8ecf26d60bc49c88b7f17063b2431486531d7e2df4950848326ca17ca714ce2908fe1db405282f91cde1b9493d9304a74338bc3d4527b82da38a423f876d014a49ec73782f10dbe0be436e934900ce223404c8265273f1a6c34782d49c53029c04d80a501460be437286870dba1a6c36f8e7d1d3e38149b582f1273e07a471482af1d1e29a415081091b214e7e74f86dd0d361a3c36f8e4505aa3a3c9cec2bb15894e6e1a98b48a60b0d8c56ed30515b92b0e36e86db158549ee727826124f54cae9958cba90230bc41618ac48fef174c40887f6a6574cac65c539987661a3c34b85f30dba39bc7198e831cfe4e5e37e85d1197932ee36e86db198e32fc3298cbaa72b39bc9c88e82a6cb4d9475f4eb79d3e176499e8eb701314e2e36e8e691caa1bf448a8098a6e34dc49c5938d271e4e4c9c883c4a7273a7c23d8e9aa7231b7436f82f10dfa2e0a9c7d38b1d9e11ec75e538d9cc211ec72e538b88fe122475a5389891611fc76453878e1e331a75bd3531d390f1636e86db0dbe3adc7318ed525420bc41e28ec091a71114469530b86e64c2a5b7c6dd0dbe2e0c5bc854f16dd4bce0b682590dbe0d2415c8d9703a24be40c692f2a6a71b7436d806b26a6243a9c1c5d91c761b7434b868f0db60ecc2f99382a70b4df473149b1826626c29c1c5d1197232f43278cbaa7030bc437d8b82a6ff1ea43dbc8290f6d4df60358255013110ee036843aa6f70be49bcc6dd0d2e1a3c36d8eb71d7a17cc37e8cc326e732f43268cc69abb38c420a8d5c9b8335a420a8e5485f305b417c8dc10146029404d80a726ce4dbc9b982591b2e019c702847d172d4d9e36e8e9f24ea37da9a1c2cd06914cc612c9342a6331b7436d8bff80da10fa5cbc96101312d965b18bff173d2d8e36f8b6296c31b8c370806f088a) (q (ReplayFast.packedGroup 6 0x4c8c51f8a79005e3a7471d85d91b5e18a49a380b507661b7436d8b1d26a2121c2b684d9102603aa017c69b0d1e0b7436e86db0dbe0bc40178e411b6e3b1c0c880b505862b4c56686fd0ca63b040ec84870ada1d9426c87e10e8e03aa017c69b0d1e0b741d9802f163e0b0c9738dc2878b01c41e293910b9d01c628c93570586391a017c2f10dba1b6c36f8865158a2b3428c8a430c52106405a8e4d1daa4d6c0c8856d09b203ac3a28743100e206c38f876f0e9e00341068117005e01c4112812f00fa35ea53cca3f0eae1a6c347848d05ba1a5c36d85f314f23a7471d8e9b0bb236bc2e88629172b4d1c5994a798d1e1d5c34b85f3147e4c8c34d848d05ba1b7c1788a791c8236dc76385cb05862b2a53cca3f0eae4c8c34d868f091a0b741788a4f14f21a3c34b85f30aaa2dbe99c8da48aab1b6c36f82c31b6a370c5218554963f4b9c7264a798d1e1a5c2f986db0dbe2b3456586291c9a3af42e481fb1db1293e0b686db0dbe349468a93771a9d201653c8804947f1d5c991869b0d1e123416e816d0dba34a472a8e311b4e39a405a82c310220ecc44c84870ada13640758745100e1d8c0fa8e1311a706340e8489f83f617aa44cc6dd1cc64d3c43dc6fd163d204673486970d1e39742f98eb70ec31be459c47578d361a3c24682dd02da1b8c370825b0f261d5c0948dd51bb634646e58d991bba015c1618811091202640338761172d20466e58d9905861a3c34c88971bb213c46ef84dd0df62c5a3abc48d0eae204402e83b30912382c3c9825b0d361a3c16e86e30dba1b8404c806708e621ec74e93511d3e234c6b4487b8dba1b6c36f82f110ca223c44c888b26ae105c1618e4090231a6c34782dd0dba1a6444b84f1100a204474e8e3b1d363a846d784dd0a324d1c5874811912e1db43c982f1021a2042435cda5057636aa408c6990d1e13c4371858110d62044976486b8dba1b7c5628b6f1c8e0b0c6de48118a324bca402c69b0d1e0b740b686dd0dbe349468a8d351d5e20423abc79304b61a6c34782dd02da1b8c36e86e10db634a472a8e5f1c62369c02b82c30eae122404c806710f621c43b0c473082e21aa3abcda70dba1a3c34c88971cba13c473184dd0a322c3a246c7610eae4c8c40281010ec21d5c991848d172a13bc1d9880500b21b7436d889f1d3a37dc9a885d926a618a404c8a3f149e26bc0998d6892ff15c4657489f89de0ecc991897f25ce3804561889f149e02746b8497f85e213bc1d980590dba1b7c70692eb111e026451f8a4f12fe04cc6bd4b7d9daa1b8c5be4b9f84ee02625cac8050dba2e5474e8e9b2706146497b8ea0972b1a3c34b85f305e22e547208eb11d8e17445b14b958dba4bdc53cc2f10db61b7c53c8629173e1bf45e44a798d1e1a5c2f98ebd1daa14640fd8a7896fb16045be8ece891b1d5c3b08805020212325bfc62916c9173e72682bb1d2d12363b08757100a123427785cf1d3a3b1c17886f9264d173e34787570d2e1d84402848d09de17cc23e85490db61b7c2e78e3b1d3617642e886291cce2e540898a3f1381173e07082f116fe173c9ae4b7fa5ce02ac706448d891a0ecc23d8b7f1d3a3b0476382f10dfa3a225bfc6e30b022dfc7508ebba5ce3b525bfc6dd0db614649b88b7d1bee17642b88629195d2df636e86df05e24e445bc85711c191236246848f03f62df474e8ec11d8e0bc437e932696fb2df47508ed505e218a45e44b7d8d1e1a5c2f9851926e229e473386290bb129e636e86df05e24e445be8e4d0b923b62402c16d0dba1a5c34786db0dbe349469a8d3f1a9e0bc43148b7f1d5e13bc2f985551a751d5e3b6825b02da1a5c34786db091220143ab8d18900b122c75d816d100a4c540808d46900b05b4402479f94f21e7a98acebb0ec20434989c51902da1b7436f93811a693aee3c98ebb1bba02ac6e34ebb8eda1e4c3b0848b1d9a4bb475d92f39c0e02ac9c452ed9d7e02ac7004ecd9d3e02ac6fb4ebb8a321b7436f9380911b05b468e80ab1a851d8644687609bf719a459a482b9cd21a5c3478e5d0be63adc415488d82da4bb23b0c76102da34a46e780591bda223404e8d5f00ce0264527ca3f04e625a2446cded1cd21a5c34780ab1cc24e3423e847b1d6e398c2f9882a8ec31db412d816d1a521a5c34786db09121d5e0fd85ef0cb91cee15c8add0666146472382bb1d210cce1998e40887f1d5c32e42f9900e1cea0b6c2f9087e05b405180a7149e4cc43b042f9887e0be40948ebb165622346fd8a4f0ec2365c3c993150c5206a275dc43f0d361a3c52792f50ec233f616c8cfc949f0294051843f05f2293c6e34dff891631f25bdc4dd162d290e98b8dc28cab39e472786291d0510fe32a843f0ec305b405180a526264d2232ac43f05f24d0221fc2f9025205b436e86db0dbe37fc32a8dd50bb201a409680290ec218a474e843f08f222323b0c6550ec2095472a46559bfe05b45bd86551656095c5218ebb00da4d8a32acb7b05f205b436e86db0dbe3b3432a806d254210fc6ec8029025919567668dff16f60be4094816d0dba1a6c34786df265a01a497a812d14860b7405782550caa15b4979933d0c524d8299ed33d1cbd4bce6e18e691c9a0b0c40992f2a4f71d8c97c465584aa1b7436f806902da04b405792f505f204a493d933d0caa2b0c7208db703221bf416180e50e8a) (ReplayFast.packedGroup 6 0x7ec2f584e507a50ff63148bda878b1d0c34b868f0db61b7c0fd85eb0eae0bc45bf86970d1e17ac37086e30dbe39346e18ed905862b2c2aa8acf08da17fc1fe8abe80e31a6c34780f105ba201428d83b3005e024c04386970db61b7c1e28207082a088c01580710b9e1da60fd85eb24e5173e0b686dd1a4a34546a78eaf1a8e0b0c43d407187661a5c347848d03f617ac03843c58b9e0bc41e287688b9f39a47188da705862262078c8050a3600bc0ad81690b9e1cec2018095011a1a5c34780f103f617ac1e947698dba1b6c36f8acd158a18a4975473b82da1b943718d4f1d5e351c68e93911a5210540a989b11a1d173e017816902b6201428d83b30dca1b8c370939f0b9e1054239815306ca1cec3b445cf8b9e3aec28c939116f9201699a802e8ed32b742aa811312dd1d5e0af87179cc202ac6f645cf8dc6160436e86df1cc237b49a78e630ae22c64659832d16f1172e371858102da1b7436f8eaf1a8e350c68e857116f1155636e86db0dbe2b3456284171581146e01780950eda146c74e8e3b0bb23a6c50283730ba215546d780b50b9618a472a8dc11612387c01c800d0e3220a43d4931b013a4bea2e5c5551b5e1a6c34782dd1c7602543b685d91d36174434b85f30db62e522aace3b012a1db42ec8e9b0ba21a3c34b85f30dca1b8c36e80e102b6375c6fb85191cce18a472a8dc1082a04cc0a989ac8a371a3c01780950eda1a5c2f9869b0db6146c7208ec70b961c5c04a876d1d8e172c34786970be61b9437186dd02b605a476086fd264e32f417881131cbe271c20a81528a3700bc04a876d0d1e1a5c2f986e50dc61a6c40882dd0b9e057c3ab8555040e10540a9851b0ed237ac04e8d5c8ed30b0c6ce809d1aa9146e0b688050a3638fc69285c503f6392a28dc8050ed207ec28d48058dba1b7c5658b1b022625da3b4c16d1a76343c68e85d1026625da2aac68f0d2e17cc36d86df0e861da40fd85551c7e38c472582f10c5232d23abc68f0d2e17cc0b686e50dc61b7436f8d4f1c9a370c75e81fb05863b642e48acb16362f4c089841502a625da2e7c69b0d1e204416e802f012a1db404980870db61b7c402881b0b9e07ec3ab821e90231a3c01780950eda1a5c2f986e50d36056c0b4881b03f60b541b28add0a32391c74882bb163d1c5e16e8db705861c5c5994555858615541788da68ed31b6c36f88110ec30bc49ba474382da34a41788a4e8b9f20ac731402f82da1b8c37086db0dbe00bc035841504aa088c00e87430b9e37546ed8d191b96378c6ab80990ec20ecc705897103f6227c9b28ddf08e6378422286fd0b8e31023b0c02f00d61b7c36d8255044600742e780990e86378c6e58ddb1baa1054371869b0d2e1a3c37085f31bb217443b082dd1b320b0c57e8b3908e61bf423e8dde8ec31a3c3a186970be6173c6f18dcb1bb6375436f802f0db601ac12a8223003a1054371869b0dc228fc53c82d51ba611cc15d8afe8b9f1d0c36f802f0db601ac12a8223003a05b42e78d350bb202643b083b31c1607ec44f935127263a8c3348cba8ec300bc10385cf1b822c2470f80391c761d0c2ec8e9d0dbe1b6c03582550446062c74d83730ba21d846d780b5001a1c6441487a92636028404e93671d411d860b681051a69173e3a186df005e1b6c03582550446007420a82070d361a3c3b083b31c1625c4246876905ba227c0fd80711d8a39047638ebf158619a42e386fd1a0101c637086e308e6173c57c8afb00e20b0c65d8e450cd2392a57dcafd13b6194c3268b4295f339341618af8913f1a5c347889e95f31b74767936925d6111457d497188f602623b4c02f0ec2382c20a86e50dc61a6c34782d501fa04040aa83650ed21cec4b747618e861b7c01786db00d60954111801d0d361a5c34785f312e20b7457c8a79161e39046db8ec70b960b0c3b04b0f8dc21b8c20a84730d1e1a5c2f98207161e2bfc5b786e10dc611cc1618dbb1aaa36d42228b610ba20cb46204aff882a081c36d8afd1792357457f8e4495fb1b7436d8afd16352f2636d85d11d6a35bc57fc44515fe194c5824afd9666105c57e4b0f9d9e02849b44af98d361a3c4b882dd0e861a5c2f98af91c8236dc76385cb1c523b0257cc6df005e1b6c03582550446007420a821f0e862be434781fb12e21a6c16e8757961e01c43ab4b978e12331a587c68f0d2e17cc36e8b0f1c9a38fc7238e4b0a32171458d4b0f8d321a3c27886dd163e2c6c587851b19063af258fc5191daa146c3b04af9891a29e440d49718dbe00bc36d806b04aa088c00e8415147e29e4082848c92df1b7c4be896f065225c253cc47d013128fe3a1810510371a3c34b85f302da1b746928d4f1a763abc9cb8d468e8700bc20a816d0dc61a6c34786e10d321e4c239881b091612243a18ddf1bb237546ed8d191b9637746ab8105088a0b746cc84f10586137457c4743805e206c244848b0dc21b8c20a879308e6081c0b686dd0d1e1a643a18d351d3a3a7c6e08ea11d36041422285191b5e13c426e8c2a90371b6c12a86608e871e4c0178415091a04143a1876f9d7e02846b84743912e1a3c34d82dd082a1e4c36f86db00d6095410f87430a321d5e13c8adc8e873b240508d768b9f1b8437184730dba1b7c9ab8dbb1aaa11145ae8c35065a2bea246c16d1a860284687402f8d361a3c24682dd0eae))))) (q (q (q (ReplayFast.packedGroup 6 0x39540a28e6f03e607ac36c83631d0a387c12582af044e0d5428c8ea11bfe19aa1aac9d7145a0b94500414582da0d5a038c07102de00bc59586e50d0e1a6c34786e1028a0d5417883c503e607ac36c836304961da43378dff0caa040416b83fd0ec1195636d86df1d021954741936f0cd22e6a3b4c6df1cf23a2c3b48e248cdf1a6c3728687055e0bc436e86df0cde1e2428c89f70eda089c70d47898dbe3a447158769869a089c4f9466f9cfe39b428c876c878b0d54178814500e200bc595816d0dca1b7436f8d2d078a19bc1b18d31069a2d223b0c6df1d2e370c1a682bd157919be0b68dff1d5d0f160b68d2d1a7e1b746a7881b24ea21ea1aac02f16560f140384145805e051433781ef02da34fc9738d4e828b00bc0b68355005e01c433781ef02891d0e01583ae828b0bc43b4816d0dca1a1c34d868f0ec2019c0f48d310db20abc0a287430edb1b7436f8b4917020b9453441458d361b9434381e9055e05b46988d2100ce1b7436f933504f24d8c0a2848b1a223abc1508a688ed3095c36d85d70cb91d860b687931a861b8c36e86e10dbe343c239844511162d743a1ceaf02be122c9b1466f805e2cac0b681ef1a5101c60178b2b00e219bc74e8e550e8619ae2ec86290bb22cac72a8e6f02da34d437286e10db607cc0f58ea31c3e092c335822714951d0e36d826524ee37dc37283670dc61b7474f8c7d0916160475085190ae232cc3838bba8cdf1b940388367005e2cac36d86df0cde39e47008e5f06a60bc45ab8b510eda37fc4088ec68e7703b4062466f805e01c437283670cde2cac0f586e50dc2092c97189690dca1b8c08581508e5f02a404e8d628cdf2cac0b68d2d0e8637fc3974071805e05b41ab802f02da0d54038802f03de19ba37cd3011c1919be595816d1a9e4b9c6944071805e095c36d8d5b00e1172e2e58e05014235622e5c0ab013a35d2038c02f02da01c41abc1ef1a6901c6017816d00e20d560f78d3e80e300bc03881ef0e7501c60178b2b0f2607bc0b68d2905e2172a017c02f00e205b40868d18805f01c401789eb1ba101c6038835502da043469a435580e200bc1a8ca291cdd01c6038802f0dba0d5c3b492750d361a3c3b0878906a20b541aa88990cde1be472248998dbe2d4c5ef832d15cd1be64fc866f0c9e3a3c15d8aea86a31d8434d868f1c660b5473682bb06a21be22aac55506522c121fec6db0dbe0bc41fe47df8db61b7c44c832d0fbe2d8a44ccb350ca6276a43dc16d0db61b7c6948d4305e218a44ec4805890e17ca3c4ce83015a3b3a3b4c071005e1a6c34787890ed239e47638ec10dfa0b547458333069a2baa3b4c78906ae01c4017869b0d1e201443d87691c8e0b54748834d05761be240dc16d1a523abc9c88d46900b1da476a4789805e1d8637283628eaf193465e43c582da04346944357805e4a044028093010e1b94017836700e21a6c34786db0dbe206c0b482dd15ba1d8410f875706ae37ac7068d9d05861be43c4841711320f14569435781521a6c34782dd1c663a0c6bf83570df1226656e8113065225bc03d8b048ec31a6c34782dd0dca0d9c36d86df113202a46f58ded1c1a3674161876091331b6c36f8655167a2f6a415c6291da920160178805250120463278b52900b00bc36e8805102202a4995847d015a381237cc6f915d520460178810900b1b743b48e7f265637bc23e80ab1cf91d5e03586e50dc21b6c36f8a19043d1cbe0b686db0dbe353c6948d1d0c520bc49af4071805e1b6c36f807100d60984111801d0e5e02643ab847f265239e2397c6db00e209843974757805e1b6c038806b04c21b7c111801d0132122c40287570a3202b49c440718db601c428dc09526a901c601780710a3605b40868d3e8a37397c1788e790dca1b741b38e0106a6146c3b6c6dd0dbe2d245ab8ec10aa215345a384fd169501c6017807110561db408686dd24ea05b49898d4690f705b4987476d8dba49d43b6482b80e211fc36e8db3103700bc40288118eae14640548e06900b1da473f474382da1b7436f8d291a5a347475782f1273501c60178071021a1d0a3b6ce630ed314643abc6e50d361a3c16a93048e8700bc078451b89164caa078c0f11cfa02a470240f1815a02ac6f7407182da350c0568d2c805f05b401780711a3203c499184151aae02740868dc681e302543b64071805e024c043816d0d2e1a3c36d86df0a3601c469a880501e239546e08223005607ec2f5927301423a7a078c071100a17640178e3b1d3a05b469a851b0d361a5c34786db0c5203c416e8daf03f617ac75185c7172903c62ec8e3b02da34d41d986dd0d2e1a3c36d816926a207ec2f58ea30b8e32e2038c51b005e024c043816d0d361a5c34786db0dbe20140388d3f1c823b1c07882dd1b6e0b0c3a18e5f044600ac0fd85eb1d8a49cc2e38dfb1d7d1d0e76386db0dbe0bc45698acd078b193c56740f1900a01c4763802f0dca1b8c0ad8169273e380476086fd01e20bc472f84151ae2054c099833306ca25ba078c6df06662b4a038c8050a3600bc04980870d2e1a3c36d86df00e2057c0788415044600ac1e2876902da34742e7c09d1a1d0f1636f802f01261b6c04380f1044600ac20a868f100a146c04a808d0d2e12340fd85eb080a0f3a078c02f00e21a6c34780f105ba201428d8095011a1a5c3a183c50806) (ReplayFast.packedGroup 6 0x1a5c34786db008604ec58e8cc3044e07ec3308cbf0bd60b040d4422782da345469882bf1a4904ee0218129005e096436f80710692059c0b593570a32391c7488e6302730afc4098ab4808700bc12c86df00e20d240b58167012a0c9436d8043027619849914043805e365c03882590dbe0d2402180950dba1a5c34786db027104ee28c934b07fa1e4c0558ec8827307ec330813a80e300bc12c869b0d1e1b7c16c8167068a04b4038802f0d1e1a6c16c81671b2e1b943718697044e054c09c812904e213bc44b85f303521b7436d82dd06661b6c08989cd1d4a2722199c6db0dbe2d92138c12904b21b7434b868f0db607d40fd843f0bd606a4138851905bb330c65d82c18ca232e2138ce471cc635dc7158ed30456171c99042278d1e1a6c16c92e5005e059c9604139805e1a3c34d82d902ce25846cb82590dca1b8c36e86970dc2054c09c84ef112e17cc0d493230c5238c46f68d5f1cba04cc2e88839135a29e420b8473132904e6371802f1b2e1b7c12c868f0d360b640b383450dc204e46e38ddf1b9e4c8c6ab879308e637742c08571088a2d7c1048279142104e60178d97027237b431485170f26172a0a2c7a30f7d04e6017807104b21a3c36e8697027207ec21f813b8bd606a465d864f0ead04e628c809d1aed01c636f802f04b21a3c34d82d902ce0d14038812d84f21bd2038c02f1b2e0964347869b05b2059c4b08043025a019c038813914f2223209cc02f035205b46928d9704b21b7434b868f0db63abc09c89711a7617cc5c1413982da351c68e86e30dba1b6c6a1858112fd04b60178d9702da347468c82590dca1b8c37086db02a6343c09681331d5e20ec53c8d4308e611144cb412d82da347409486e50dc61b7436d81531a1e04cc4d740f1904e1d2a021c16d082900be0178139008639e4078813b1c0103c60218139015239e2021c02f0272010c0868270808704e41a8802f02720b04088869b0d1e4bd416b81290dca0d8c3708043165607ac12583c501e202a46f98de71bda0d3415e822713c103c636f8def1cda393c15e8554808700bc34d868f25ea0b5c09c86e506c60b041ab814503f2010c0b283c501e2042c0548deb1b024c340588d7c81e337bc7368e7f069e1bec5754043a5ea04440948355008601a437286e30d0e1b7434d86970dc21b7c513812d004e02e40ab82b100f607342dc846301e104ee0ac813b013e35c20a2c6e506ce4bd434d868f05ba04440948add08320f142e781451bde37ac6f382c3177e4c343b287e10e46027c99780b10665051697a872f266605122e7c3c500d21b7436f812d015e02e42e78deb1bce3604161818d007607460e88655801a28f43b245cf8dba1b7c034812d01724bd40a2c0a91c66361c70b8d7f031a21240a243c5a5ea36740548da8858305b469692ef04e3056409d816d04e234b20a2c0b101c904e601792f5022201a40b686dd0d361a3c36f814516560b040f481ef05ae34d469f8d151a5234c469085cf0c520af40ac813b1a9e289c09683c5027202bc1a592ff1a21173e0a28b2b02da34fc20acd2900e218a46a743fd9056398a199c03b0019051601792f5022201a40b686e50d0e1b7434d868f0dbe0b740a281590276289c0968139004e0ff41998a1f1a6a38ec6b48d891caa07d499b8e850562387c55082bf08290cce03486dd0dbe0564096802707fa289c09d811102524bd40868332882b0a844ea43fd8db61b7c53643c5822204a437186e10f2611cc3b783fd15b90d5e1e2886a8667060456e816d0dc61b846928d3f1a2a34a416184170c520d5c6a7879308e5051601781110252051474e8df70666081c04e8dc08667395431485d90f263b320a2c02f00d21b9437186dd0db61b7c0a28333082a095411180270256042c0ab435586aa2b72199c02f25ea1a6c34782dd028a195437281f506ca0ccc34b868f028a07ec2f5869b0dca1a1c0fa82af022204a42e780650cd639047638e8b1c4a363476287170542171c557466b8b9e4bd4088812900d21b9437186dd0dbe290c33783c50cd61be40ab807b04f6024c04b812d095200a4057857524e6039440987608df34bd403486dd0dbe289c095872502ca00a43a29273100e49ec3b045cf8dca1b8499980b904a24b7c049827a86671b94017811125ea04a437085cf04a24ccc37c8e011d1638946db83331b1a0d3c3b4c0b125fd010e02180690dca1b8c36e86df14691d8673b8e5c8e2f193c3ef466f95ba290c20b866f06ad1be638b86290df119be1618e310c52393232ac02f028a096c0fd843e8b9f1b941b2802f02224bd434d868f05ba04a436f85cf1c02397c74583330aab0d3c2aa45cf95ba4bd408881290dc61b8420b87170b9e0f141ab8473266619ac97c87650fc21952335c3c51bd6360c71b8e1117220d3c97f46558e8e03940588d81015636422e7c6df1b4a36746d5834f0576155655e820913c110fe36d843e86ab105c1aa83c506ad0ff620b8356878b0af41618e3686af155456b43559b4a36746d5834f05762b5a0a2c111025205b469f8d1d00e2353c3148d29082a173a038c793111900be0b686e50dc200bc59580711baa34646e7932304ca05146e881eb1d2a0d8c6e98dc90496377c1a682270df628220a2c071005e05b40f78d1880e300bc595816d0dca1a1c36e869b0d1e1b840388d351d3a)) (q (ReplayFast.packedGroup 6 0x6041b24d4b80ce01a437686ef02a603ec0aa4d4780ce01a407f8103029934ee010808701f2140444e84fd1a75350e378836a9a7f1c2444d4d3b8e16224269ad067026e4002698c13102663f8a696c04d010134a633b867d09bd34960cf81a10d453486040832100fd34761b983bf26fe108268cc237010134560ae80989a2312241e94d0f88f6129267ec255046a330e0cb8218997f05746414c118c0e180c60b45fd8bfa18042fc8c10997b1c243808c20997732e465d87030e0e2f7265dcd0b0e222f8265cc7090e021c345ef48d78b0e16c245cccb911720e4446b4cb9872a0e344604cb58a32106a657c6290839320e12c833e98fb01ac12f8098988318fc31a4c35816202d47ea4c2b81824b725edcf2b0c523c8a5e9c05300592f262e283ba82c3058405d80f8977f13945ddc48707a50df6240837c972b0c0c38b4243848602025c8c2090c9e472a5c1c33505220c125c0c54500f6055a5bfc25906912df62c285ac96df12bc264476f8ede1fa25b2c0d705612d8e25d852c96c302e40924b5d84be0d1a1bec37d079d0ec633f85b0874f0e9c00b83b096af013422d8b5186ee0ea25a4c6910b752d1e3c282a2967b1a7c2df4b2b85164a7258fc7c50fd616ac33e84c6963b1b342784b1b862e071415b4b19862e1bca587c28905652c261d185be95ff4b344b54afd8b2618ca57dc18506c92be629c842d0a552bae29d8add824614b2566c59700592b2e3ec87c709912b162cb859500592b0e18986f282f305e404c4ac186a21e6255fc5930b752af614082fa955f065c10e4aa184f20d8a536c5870c5d29a62588520949f097c181933a9497151418d809900ce054a521c5390a6128fe1ba83f9079928f6026807e946b029c04d80a5206528a626e931b253203aa513c5990c65287e29f8156943328647a6809b20292866051809d1de52846020807e8abf157c25d852a9413058405d8124940b191c23a4a018b3219824fcc2bd01c927de060828b024927ce25d85350aae14aa4f5c4e901f1209e31e882693c3049451280c30a550f162d083c48bb7176c2f086a293b7150c379424184f6090437949d982a21514040438187020dfc35149d78afe12aa4eac2c3260d0d861b086f28fdb090c3f649b18fb214724d7c54502a1265e1a8822e9043096413d41d5904207524cac289055d25fe387894c92ef01640b3809892e3096c13d496f8c7e18e24b0c5930b71225e1a28347062a225a44fc2bb00e1226612c823d04f5045e1788116912f0a4494e488d86720262445c25902d629e243dc16b105121ae33186611093166431c483b86de0ee205bc0b701f10f560b3805907a920e61bd83ac905f0afc55a482b89161fea414c267251d209e2c9863890434c441de481b8b3217ba40cc2bf156a205e3ac81d6902b121c1e6424d849a4be2409c28105e920461d686432519203e23d83cc8e3f039c94b871e901b11ec251480786ea0ea2401c6a50de51ff626e80ea8ff7099c33147f98aea12a23fac2f90e3d06660cc81cc8fdf12241ba83ce8fdb119c040424d8ec61d5c1734249849a1bbc12443fb86ea0fec1d64147828e01f23f3c5b707591ed63da874a8fcb118c04047e386ea0eb23f0c641049d0dee1bd83790d45091e025824708d60202122c24704890cce23586f285b712a419984a485a70b4c34a82da8fbf075c3eed31107751f4e36f92a68f9701744b8416d82da3aba3e0c82125911e9641087ec8e2b209c38a47858f4a1e123dfc7e50fb91ed63f287d28f471f943e5479f901a200a3c9c80d0ff11e4640687c08f1f20343da4789901a1fba391c82f0e451dde41787fc8edf20bc3fa476d8f461f8a2c7c7e10b1d1d963f087fa8ec31f843c8475b8fc21d6a3abc8070f1d1c6641487188d072064341474b902e1a0a3a2c8150d051c8e40786828b1f1f9c2c7400d8e46003238fc71f00191c6638c800c8e2b1c54006472f86224b3a392c06b255d1c5e03592b08df701ac95146f980ba49c221bc06d086d021603380848103019c04045bb8d4e16ea159c6ab05650ad635582b4887301b421c443d80da10f231ac6db0c69079e02d81e6844701ac111421980d6086210ec06b0439087e035821e8deb01ac932422180d60882183c6df060d14b636e852c8c731b6c31c452f8dba14ba298c6dd0a6114ae36e852a879f01741e740f980b203e203fc06700fd01f6033807c8107019c04145b98d4e16e22e0c6a70b8116f635385bc8b7f1a9c2df44d78d52135a31bc6db0c6d18ee36d863a8c671b6c31942b18d560ac215bc6ab056d0abe35582ae8db31a9436c430d8dbe0c32184c6df06110c1636f8304824f01a4093412580d20492095c069025514ce36e853287a301741e843d380ba0f4a1e6c05d0799010e20980428d0f1aac94a466f86fa4a4a335c05b24b1173e0b68d468b9705b46a1457d82da34fa2aac16d1a75145e0b68d3089df05b4696443f82da349220cc16d1a2110560b68d1887fb05b46a54245848a1bca1eac2671b090f162cf802c86af18fc37943558f020d4640687768667119c2be414f8c861bca0a6c14f0de2053216ec31d0583191c12542718af24a2a113c3d7145504ee02e83d4825b15a42b584bb0a6101c63cf8da0808700bc34d868f00864bd467e4043805e1b7c0388341025a00bc12c86df00e20d240b380950dba) (q (ReplayFast.packedGroup 6 0x21a4048808d00b2015c15f856b1e4d378e2808de29bdb228c7cd4de39bc637ae048808d00ae007c007856b11463ed26f3c5391631378e01a8091011a017402b83d90ad63ef26f0c05d1bc20f841f3909e9bc3017402b8f0907b23c1a43ec49710f9377e02e80571bba49041f58fbc9bbb0f841ef8fce9b9f19143794dcb8d8e373a5bec89116f92806048808d0d8a15aa4a0c5ef140217c2436c091011e017402d85c30cc61cce39991b7235217148dc47338e6649042e392428e6717242e89252806b220c36b86d10122023c046805d00b6016402b801f001e144428485010ad6372c25492151f9248ec43682d305b2186c14883ad068a48b41a5803507ba0bac39980609107376c4a088730e0a220a4a0c08d012214042b58ddd0db21b0c6ef8de1076e25026f0c511119d377e483870511e925064a087051235233e46787051179377602e805b00b2482487782bf2351376e36386d897030c845c04dd98a76048c0a84dd7863e499a6eac53b0de5374e6a3896a9ba334ec4b54b3d8c8a072459e82ae9b9f016c02c828905b137362c885ee9147186c1d648798722468243bc8bd0e26228a3dac6bd0f6a4b52436c86910de21b41db861510f121b6436886900ba007c007861b10ee0eb41c892229b97016c02c8dc92362485415f90f29b9302442544dc78d3a1a840d14dc3831a074a6e0c19b079d36f632b85990bd136ee13193429b6f0ddc21b4db5816604d408c45278a4e4b726d9c31524cd36be28c811a9b5702d40754da1816227e26bac257046e067410e4d4f827e2d820bcc179123934fe3cf87da97070c3c5c145a78ef61e1439188250b4e1b525c8c6df061e1bca5a8c391168f161c2d549298cf219ec520491d8a7e1602485c38f0c0e16aa480c15d18f906a636d81a904ce197247bc6ef0dda23b60a98151009202021d0c5bb0b72014c5a84397872e0e8401648e7809a0212424c06d00d6212246acf6b231e0f748c848cba2fe464c314919a91232d1c3f9483380ce01ac32281c904a10926033806b04f206f412445d78bae20cc69f889c90eb019c03481810299213686a918705864752419c5d70a1e2244387889a8baf20cc28785d6902301b4033802500222044237466d81160224036806b0d221b0c6c645d79066358c43a8da71aea27cc0458089010e01ac42b883d109a14f44a685d7122634d46c3834912aa19845c889468baf215c4a6853d1ac620f4141808900d6008c03481131196251c104911121760afc15e91052226079c46a91150bae07c488b866d221d23560358069041237343388667221e1e641ad85870de6190c49948cb8a7a215c0368067002201ac0118069104e18fc6c38933251a18e435484a10b321bcc466893f0c420c5c2fd8861039a06b4881484d93e60224043806d00ce01ac03488e100ea21341048947104e232c48981131ffe3fcc15e83492001232e49988e10112021c0338025002234d447783af069225541ca832d208d21364f98089010e019c03590271fee0af41a490289067369c4bf850110662132438c0c70991213647b870f120120fe03680690a7614ba419c8330636022404383491a9d20de36186d89067136443a89f301160224043802300d220dc2b288330d86079c1a488cb109a22fc1968871022620fa45fd1f321ca0afc8ce48338a1220ca426d11f217e0afc886483393e621d441b88330db2213426c808b010e159445f88cb9196242c2a889289197152c3878910917f27cc033806b10aa232c45f9183045208ac8c481f722c5232e03590d3045208ac86b81f7219122fe03582bf238a08a411591df03ee45ba42ad0411ff20afc811484d8112008c30a81e69067136404580870aca0a0c034884d1066211442581130962152c88f851f217e0af496348379aea022c043806d00d220dc096852e906f136443f8d3510ea1b041418067004a004403586ed0a7236a41d48855117e213441b88e711aa0e3403a84af1b4240ac104891c90ab14e469a84d910fe36a4387885511da232c46f4da98c3e1b62465c08b00ce009400884a30752232c1c6849100e6412243fc08b010e01b403486930ad614ca43acda910ea1c3c43f4da99b4e143c4404da78e021c244a84da5830e0daa6c3c06d00d6209c0338025002218fc6c34b91865a2e426d0c06d00d6209c31c89190b060e546cec74b1b331e8c2634d978f461d2a6c8c54508e53636331863a9b1341cc83281331fc1361e23a847309420eb26c1c7890f0136060e082489aff09fc1524d638636019c0348d629afb41bc0998fd89af709a419283669aef161c2d64d758112021c0368349005d35c638489309ac714fc0c281529ab7105c28e4d3580da01a429b8d349a8f1e0c3d18b6e9a771e143e64d35896a14c24f9c089010e34ec6a38d5b1ac60d24010808701f2019c0348501107a27cc8008d3501f6027487d4d35820634d26b7c5490a3d27ce010808701f201b4089891313e625fa6b4c8b50e0e25526b1cd5b1a76008404380f90a02358a3ccc20905f618b43cf879892ff25fc4924d6391020cb44aa4d5f8f1216aa6aec79f0c59245619688b690e3245419688709a6b019c0348d319a6234d26adc021010e03e427e870b0e122482698cd3120ea04d48074d359a6a43ea399c7610e652c663558b189ab3064438a4d57895211ca6aac31b1a9f) (ReplayFast.packedGroup 6 0x1746a7890907ae24340539206918b007c007807f075204bc6f142db918a024400782db08c634826f7c3d7121937b66f683e707d248f26f6d22307d6489a6f5c3e91d4d378e26280cc9bc3134c1d44ddf8a7211ca6ecc13f018e016402b810e8f6b12bc3da4dc983221c626a7c05700ba3e723fcc0ab1f75091634e84d6829300d412288ea827f02440a483d709521fe409f805d00ae3e747cd83d91f41240e7a48f4f07b23d2a460c8c11f5e3eec1f28fbe918323e47db83d91f9505260a487f9027e017402b8f9d1f363d1c1ec857f1f4105263fc813f07ae017402b85171a5e3c0c7ce8f9b07b23e842bd809d1dd6353c4608149063a240a6a7c6f30122119c2524a0180b2015c78f892b87b23c9247cc3df11f1248e32186209207006c00788838a0a037a3fcc90307ce1fe409f83d700ba236c441890d8afe3722481c7f9027e01748fc47f987c20f743fc813f07ae024402e890d1206236a486c05921b11db62bf913c8aa702947ef44598ca2174a09fc3d700ba007c00785530eda0ea4231813f08b240ea479c7cd0f0a0aa222cc05700ba026c7ce413f8aa60f5c00f800f0eda0ea42288d4f08b2015c28b88c50ff2152402c890d1e063c6c7cf84dd1b921bcc09f84fd1e6614bc28c88f2921b1fe42a983d7012201641f1890d21c2240e26e890309512436491855307ae007c007876d075211441d68d4f08b2015c28b88c50ff2152402c8dc912061bcc1db84dd027e436c85e852f0a32184c486490389fa143c48149238aa60f5c02b809100b212a42bf810e8edb154c1eb809109aa1db451590728edb016402b816f021d154e02e80570aa61354781892b211d154e02b855321223e8408488c88aa71fe46ec83d708b2015c2a483e11e0604247a385710b02015c28b80591e36137450088c511ea1bcc09f85011e66248c05a80e70e021d243b685529bb3017484781091213015c02e8f9d1107028c89f445980ae145c1eb88c50ff2017400f800f0dda134c1d4853d08be14e422c88831bbe37648479207240a446c28c8109121215c489f4ddf80ae145c376801f001e134c1d488c50a72220c22c845f0a7a3e847818f9f1e66146408489090ae23d1a6ecc0570a2e1bb41eb801f001e134c1d488c50a72220c22c854508be1bc43fc854900ba016400d83e107c6424486e920f223a485c06f84dd0a321f9c15788f30d421a542784dd79d660f9c7534dcb835a0aa46c1cd830b65353e0488461094934a6223841a9183003c460493b80ae34a427748c5803e003c35486a707591fe646280570ff224ec2ba8fa292771fe402b8fa3118a1fe402b8577127602ac7a34d298122016c02b801f2632010e021857c92771fe402b8fa0920f3f0c2238ef48ff323143fc89070aea15dc051893a9403007c00783ad0c860ea249dc05d126f450c1f0913e925f453c1f09150920f028c0849144918b231401a88eb92461c2448f47f991d6017402b8f090ff2029c85447f991d6017485583d701221fe2475c90707ae23ac6e4892b87c24242475c90707c224ac2ba857711d524ae858857f014641f2483c0571e05240e4818701120d23162b788c491f30f6c7d948c5918a0f5c04884a911f123fe2c885ba91fb1aac6eb48f980ae09147d045f18f6e1d7a2f6c5f10d2217b2475c0a320f5231612283d7012223142549090918b042446248e991d20fa41ee920a91d347e41f1920091b7481c467c3dd23f9231612288c51193028c8a147e7803e003c3f348c587ae3722460c14900f904fe046801b001e04fc6a7831101bd22ee8e0822923b122e645c90ff026a404a45cc13702624012458c42d0c65091624b8035048922ae9bf841a91470dcc20d4883811a006c0938db325b921f643e8f011db604cc77f487d90fa3b8409a8f2c90fb04dc0988ede90d306b42d942458e16252a01ac035110621a4122850907ae017402b801f001e21f47ce88a310bd21f61eb8057003e003c1f083d91bd921de42f8f9c848b21a444185f5006a185430d824510ee1424280887d092e239447a8917123612bc1c887d18b0a4b542d587eb0fa121f600f800f07ae0eb402e805b00b223ac497893b11fe0e441db90e9057e468243bc87d10e5091628085091106186c30a88690dae016c02c82d904fa091447288f5122e246c2578876848b00d412288690e2622ac24b88b090ef16143da486d80ba015c7ce83df1f4921a6122851110ed132e18a8dd8848b142401a82450db21b0c5008ddf10da144446242458c3618542808245018e187c26588c1125623e443488e88997187c26588c9048a1404063861f0996247c00f800f075a17d4475803509220e4426787c90f861e243e788b90b0a16aa45cc8fd11b612bc96a8391006a123c048808d00ae16ac5a88d29126e0f8495685651f69132e01a82450c3e031c2fa870f117a239448b8501072223d425784cb0f921f0c3c487cf0b5634a41f08dea848b187c1228035003e003c46788a31bc121a625792d5257a2dba122c035014e091242fc3e107ce47e241ac2b703ee0d8a122c61f0d4a0244046805900ae007c0078de3117614040878181106a032442f8dcb062e0ac415b86a10d3627dc122861b10d20eb47d18f9b1e66159445c8135148614e4775845d0de50916048808d00b6015c0078f771e5e159409a8ee500fe01f429c824490d3)))) (q (q (ReplayFast.packedGroup 6 0xe445a88d999b321fc27fbc6f10a7e049c94e4ff3895e32027c6c38d0979397e2cb8e5e9eb312c41c884c69b671b7c6d94aa7954e3af2795c05307593c6e1ca8b1e9e0f1a1434485e89e03081c53649838a1e260a77fc7650f5d3b6606487f311ad3b561488b83066a1b1c39282d49da71b1c16a4ecf84fe1afc3914bdf8b16194c5ef4acd8b8216ec1d28acc9d9b09fc1514901862a14e4212812317b214b434e86a10fa60c1c2df825f08b608740a9801d12013b2636582d89d8f06942dd4e338d963b1a718c6a5172138ae13f82df0545387e13f82e105452f6629d83151c3d0a961528bd90f0538a62c586530c55113603a844c954f1c2c71943838e022a9a07dce291c5638c4392806d07060c540918153012e0254217819b0a5a055495d819f0d2603ec0c082d9068d38ee3858e3a9d7f0c3c1488335060d38a601380291c511fce3f887f30f0a1e8c75f82a69d8f078c2f74ec588f21602760c1c104953afe34084cc97b31e8c2674bc197b21c2c5e04ebd95761c1454e4ebba0da42040998ff09d6f11e421c4ac38dbe2b0a75ac47909513a0618c8e809d632ffc23c8476983b180c3028c1c9d5f0b845964ea58632200a3d2c8010f4a2d1a751d2c505f53a860898abc9d3f3a74381870118e93a7663b870918f12ece5d987030e0a316a5d9cc770e1e317a12ecbb30e0e09725d9cbb30e1a31e274dce911d2b338c381870119bd338e7488ce10e12338a748c7050e1e1c2c6854cdd99ba3a2e382870f1a0d3a167428e8995361c0c54f4e858e0a1c3c55c4cdb99b62f1e385870d0e022f1a66dccdb0e0e1c4c6714cdb97c21c145e24bd997b21c4c66d4e838e1a2f5a740c27904a505d60ba80989cff4b344094e7d8f461fc273cc5910c2617a273bc81f0efa1f141528681099139be92b92c316dd39b613c81c104a5319e637865118cd39a60bd83649ccf193c3298cd494d3193c3298c68897b12c453492c3098d03d625e80f51639398e2a888be9cc31a143794e458c9a31b25efc3b70ba52f0e5e187110e2639125e1cbdf0e0a1c0c5e14bdf97be1c3c5e34e5f832e16fa72ec0c916dd39561c892aa83970e940e585be9c9f273c0648c749297252c38187011a09252e96d8d088e7b1cf44a787011295393638087091571392e72087030e122aea723ccd10e06333a5e0c70d1781391667087071785337666e870319b123ce47984ce84bb1c045d8419d833a09741114e4195721c0455b4e3f9c123b442b88eca9c771c044dc4e338e022a7a712c70518331c3c4e84b7d8bee2df24f5c16913d5116635b84589823123c60c482980ce20a247cc3e311f1204629e88108bf317e46084dbb8a7638925b2c31f16c9361e29e8d8690ff1b1443f493b82ce36ea137c6dd0dbe04ac01486db144a02545ff8163005d023e36d808f00b2015c00f86dd01222ffc49d805b005e09bc9774e0d8516383257ec63d15f9149e0b285268483097c1204833863a20ca37ac25d0de938c6715808095bb012c0e64383887610e4015838315ba0882715c015002e38a610e809708713896091852e9c3f048c29686a12539386e24582610131385e24384e5147d384e0c2891c9c230a4416a4e0d86220c12705c2bf11a5381e34f85ee9c0b164c31e85ba9c030afc058881701c937fe35082d89bf70a2c18883069bef122c0b585689be706440ec404f809e037a6f7d213243a18a48e34de3872a235a6f0c6bd0d661ae46814ce98c0a17fc3048ce898330f846f64235a53a08d43e94c0d8bee18143018c188bfb304c2fe8c0c8a4f030c293482980ae20a225ac4b50a5937662ce802c967b0dd44074a0186e2110c20d495386920d1c187929c8e4b06743924909863a2cf232ec63f0b3e10ac31942d18bda17a416886c901f106560ca81e68cb7196c04b865c91d3013403e48db8ba2074a462c54502ad21be02c8a0107ba0f84875486d8a82135a3f3c4b1098d1db63af81d28e7b1c2438189528df70edc48d44d38aea14542b24361813a3d3a17ec4f10a250b6e2bd86f284830bf437d420b9e92027477741b3813640420a4c57b095104fe04d9016819b04fc02b81b31bc63e8443680ad1f1a09041b0805703660f5c09f80591e3602c46f18fa112120f647cd814909ba02b47c682db0e82082c6ec886d00b63dac06687e71eb2063438c83731f3e116c0508eea819b015c02c8f1b0162016c7b5808d098a0334097850503120d7c27b82d31f320b0c437436180ae06cc1eb813f00b23c6c0588de31f4224241ec8f9b015a3e3416d8741041637644368d2f0a2e007c00783a90756131426985b50b6e0d847ac803b019a04bc2829286829337640d980571bc605247d042db9bb206cc02b89091bc63e8409f80591e3602c448681499f4615dc0a44241807607dc7ac41b392120f5c048805d07c20f8c04d80a3036623a490b9043228e118c2bf84a28367028c052809b12120f841ee80570a2e0f5c0d991dd23ae40bc16d91388367028c04d890907ba0f5c04881b3094a12a412084630ed909062bf900c83670f5c02e890907c2236c04d903f1bc204fc02c90dd0162028c49b805b232a3a3401880570a2e023c0fb916d031a06cc2358361048106ce00f800f0756020446285a5044a1cf43ad81b29bc3007c00784691bc1378e6f78dd89a9f486c90886292389243626e80e69213) (q (ReplayFast.packedGroup 6 0x331a594c4b1095e31fa3edc0fb030a0c543ed401d824600747234aeb84b20d1a54ac4b10b3b161c2ce4a6d997212f2516c801055d281e3868709140d265e3848c6e8e970e5459444bd897a34fc34680fb0a7e0c5436f918901f613f4148868d04fa1a8407d853f062a1b7c65d81850de63a7c3ec894b01f6061429f83150b0e37646ab8de3153e1c8c3a587c30f7e132406388c502a2119c0888d6f1c251f6618a812321b214c225ec7d9097921c652881ad156d1f6627e80fa8f83308c3818c1e8eeb39f43f344bd932e2bac65d87c10fb212f46508c431a12330425783950aa2131c3e187d50a3e044472344bd81f6061429f83150b0e1dd45b28871097a0e545168c811b322a52438c315186630bc5408a9f0aa21ae44388b030fb70cd41b247758eea33223ecc0fb132e2bac65d8185062a14fc0918d188f83265c5758cbb189a31c461485871c8e04440918c53153e105c93087d90fb61e7c536820717062c343e08b651509391e07d81850a7e0c5468cd00f253a054c00a8d1906d5366625781ad1b31265e69f894b197637647238a9f132e3a263818ca4932f161c07d81850a7e0c5435c85511d3e1c0c5288b651c9606b44388b4117063afc19a820702220d9c28f8269132e1f6a438c7c104fe1f643a5851f0f4604444384e47803a378e3818cc49bb303ec6548c791a1612bc8b1850d1845355e35c86bb162934fe28780fa97d307dc36c401d862a048c183833706720c5486a80fb0246403c00e8099084a15646dd491d83062472594c39117d12bae07d83150a7e1b7c3248802953f12c42598c4c9473127404c49b19a7e498233dc67b0b59169e2cd8dd88b3b1ad42d341dd8b3a07742f748318732135a400c1b7038600b23e9c6cb03c6166c1e085ee8f4b0d1c13382630bd915ce2b98e2681f703ec74a80fb1d211dd625e8c488d071e946ab45a784fe0b843918d9d0b4e207415185a90da908563418e4681f7085407d8e47042a03ec341c7050e1e33d210ac5090a023a2c5e18ed5042a1a0c8c18e8919ba2ecc877858709621dd43818c3919162c9420b89b08eeb161c6478a39165230ec36081ad04fe497c6f14683a08e08567458bc31daa0c542a28cdd1766161c10a90ef09624b44742818106ca0dac19282690d061c0c51b8c8b164a06b436085510f821dd43ec8831045e147431486fe8d07323c51c8b29153e1b040d6827f0eea1a0c119878500de0a9c0638156842b0c542a28bb319ba3a2c5e1812315d612b4349869d0d42435418387d3253a403c19c82070e4a08542128dbb090e122c2f98e671aae20043e3818110e321c40a84e8b8a12140474551a9872a0e445f34e8b97863b54968870f0e0a3a147458ca718ee2d0c13f85870d8212bc6ce83910a2230828cec38d255643cc22749b18aa226c273ece7d11ad36666cc8de2a3131924379504781f6411a8c1c6a501f614ec3248b90a2ff365c26651638c0a2d424d8c7c113612a7e5948c8f22c62a7a03bc077118939660368e58a22b0e446ce4e679cce4454670516389661f0613f86c10f8144e60888150a22717d441b50fb8a9a153c63f4d578b0e18b2575c123062a290c57584251aae15aa86cc45d02a53c062668e7d168d112e20b844a897b105c1ca87e7097a1f24088879f1e024a72823c28b0d4a0c5436f82af056219243e981410de538a61ca87e719bf39f42d940fb9d36337c5d990470246044428880fb17b2337487d87d90fb61f1c3cf861b21de1b6436187e71c524362823c51117b2337c18a861b1cbe411a87dd0ef222643943818c389c531c0c71450ef99661c0c6584a4184fe12c45204b5d8926112a07dccdf17662f6407d8e9b0a221c3c3828c47198e3a2c87d8c2091ef1af430cc4af1b3903ee74d8315024614ec07d8d5711ee18645ae86a10a62120c280856a8c33186487748f79d3614ec36f83151006048c0c088f6a22f07142de50ef9bb63a6a823d047201e1f4c00a802b075216f272fc6950db12d7694e8b5d060d186618a812319be3a6c30c82911cbe16d447b810921dd38a66588c3919aa105c71451158c9a335a889cc3b21ca32ca887c2550609443624184389cbf4a74183825f1cbd44161c692aa81f7048c29d80fb0a5d1fd63fa80caa20716442de50ef862a43ba87fc81f0da943ee258838d0922105c263844b21e71e443e450efa08e1f4c80785bf002a1bb40408154a1cb12c49304e5f9cbe087486dc01500560ea27c6c4171f19436661d838d1815435e1cd85be95b30b9456c50478d3e165c8074d57810e411a539c06700da022c6ab4a5b950a29cc1718a5a842b00740d18215013143560348023201d434e35786b50d622ce2864c58b0c9a18b2863c5ef0bd2078433050bf82ba054214cc54d0ca6105c9254297860e0c240358297053200b285dc06900ce0552758ceb108e9420612a821c99c70ddc21c4cdf99be14246714cdf8e061c14380850919bd41f606c9324a0eb1b2c0f185910c2617aa708c3351c21419e2f785eb20cb12241e65047812605ac95d4bd98d4e190c6d949018c2a20da07dc53b17b203ec3218900a06745d426e90c6981f0ddc21e48919122180c3048c0e912333b43038c1a8cf719ec448502b8cfe0a9a811c04900f9405609e84d6a01f4a74183825f0439401636486a29cbf397c10e500185220c327fcc4af16a3) (ReplayFast.packedGroup 6 0x54291cc1371ffd3ff609b81311ff946368f685c923191f7e2e487de913f0d3c44f51af84c2088a8d6c47b07a546960f181fea1fb43f48d692370ba2493287ed0fd234a17148d750fd8b92171c91c5003a00604d40989010a007400c09b90fca0d741ac7f35063a0c63f6a40dc6611036198a838d069026641da835d079026641aa831d063026641c27ffd00d02623ffa964c93310ae06b443052c78e024b1638489d0a58302d407352bd8636054a95dcd2504314ac60b1830313c14abe7de85191f7142de85b84dd21594ab623c84a4a54f01d442b43f787ee2cf2951c37307754a5604a84a499c711e467142f785060bda874c1650249383616683689bcf00ac014829b06f5172e38189d2866701343f2807d0102172c18d8332931b263430289c28a6f18f429b4dc98b22379a3b6cdc90ed92a8618c8aa095af10b45214a71861e2234706937d06c529665388ad705ca2962538c2e305c229c233dc0c91afd037606e82b68cef19dc33d474380a61d0c0e64ed5a1d23b54745529380a607325a4c1c51cbe0abc3778b48a51f411c01680d1056148be18882b4a35707142c890f1855e1bbc2dd50e98b360f242f743858d3a14b429883852219433e36d863f100543360bd833d06d12d265a486d89cdf0c5c4ca4de78c2616ea6ccc31717ab07144ca4b37886a14aa4dac703136919ae480861b1bb619ac0ff4b1d8dba379a579c053236d2bc622b84a6957f4b1428f4aad8ba2171c9054aa9966e2f5416f8aac945f0564092492782ba28ba48fcaef15e62bc47378af487730dcc1dc4119816604620d0c21f04320684319435d86ba1bca48dc40d122f15d474a42e98c620ba247ac63d0c3a2afa29bc5930c6912d629b84b491d71f143d9461f8c3e376a472c6170bd922f60c687dc90f3044c5544873895e137a437c3dd245d1bee2a192b289eb0af415d90ce801f003c47544dba322116626e9196806b1a7c34882d8803f0a04391400f8a2222f400f800f0a0223d200fc45900ba016c02c80571e2e43341f184f521a1003e45e8459006a017402d84dd0a12003c6cc861b12364a3c8d5400f91ca22f402e805b003e003c48b83ad10f1116601a854900ba016c02c86fb10de21cc3638ddb05b2247c2fa86150c36187c350827d1236245c45e8b1d0b0a23d435e83b709b61d143c98459124d21be37d82bf019a144445e46fb8a2243a404884a9117a007c007886f0a1214041d688f51b321bea874d0e900ba01648788511120222f448d928f8bfe247a874c09100ba016402b801f001e186c30f84f5117a12a48768f2107ce43a428483ac89eb024430f84a9117a185448d861b003e003c43783b7075a13d447a4d998b22017402d8d988cab063432a88d29cdb0c647364a0580f6281273ec31f1cf91f4e30b87d28397191c0e54b098c862c22414c16b105146e62008d0e9a7f14ec69f4471862246e2237c4710dda11ba946c2bb11a51f762e887dd11b54a2e2cd83cca50f1fac2d95281863a06f4157527b819225aa93ac051075109d6129825104ea088a939c06700da11d2938c0ed05b1499e0f582d8a4cb1a4c34a80c4a4c304340ab455f8a76157a92cc5c10b7616541d44ad995b2296a92bc14d02c2043a925c69f0d220b5a3ecc6af0fb1178e2f186a2a4870c6c0c28a1ea42715642c0455f9b0614c42af81650131314e36585ee97c3314c5f0521182ba0532358cde10d6108be104822ea3ef45c4821822b238d277e2c582810c3113be4ef84ee862b1b7c18a8ca0a3e70edc65451e98f0a209436a516b8dfa45aa8f3c06900d64a728dbc06d236d34fe0908d3ea3bf095410f51d784aa096c31a51d584aa08628e5c20905e947060cb8220a3730a2c158485982c64b72047c08f02a6055c034885901721dac028802f236f0ddc01651b1887a16541bb85bea31302c4073518384be088a107c629041d216601580270dba4b7442c8095263200ba86cc69d0a611f666f087d88f6b162c3da4ff384ce1992723d0d914a9314e5d2832716892d567ca91e707ba47a249bc9371e8d2a7e54f8ff318a5047608e852c8eef391c5aa462d8eee18b2875c375208d27ae4f5810ea1c70b6405f86a2a1b334241048ba4a1ab0f7c1f58f9c9b3b0a046ce5047851a0a3c0164ed585263b523f2c04d0fc9403e25d8d829dab0a540164e9588fa128a64bd1232392466c8fb8c9721c52d565aa832d15d131ee2578c7a9d2312cc2a892d49d171b3496b4d9180f63642741c0f305a539f606b82b69c8f0cac1948ad09bc714ec08e85309bb3190436d86f29aaf1abc6ab4d998c1e1b0c2f74a058a8a28126c1c53b0a5535be140827f158d34fe260852c8d631ac464e4d198e022e8a660c6a70c820c8436d8ca18a7e1bca446c33711192b6656c86d105c2296a64dc4550de5320636485ea98ff2fdc3818bfa98872abc7064c339b060a8a617d0eb1e3e0f84874490b8b0e242a5c1c6af0d66329a5b2c6af0d6a2d0a54ac16102a129b63848e828fb71c24558462f840e18ba3ecc6b7193518be209862e8b3b0dd41e8401d803a141407d44bd8bf633fa00ec01d097a1b444a5401d897a1c243808a6d003a1f6c5a1401d897a1b4474f87090e0203ec53681850a7e0c5436f801d0d421a3414586f3157219242ce87d90962331a00ec4bd0da23a7c384870114da2d9400e8ab9152a))) (q (ReplayFast.packedGroup 6 0xa5c1a247a5803201a479c80671de2021c035929d05221e9414bcd63107a04cc0c38f4a803301a479c806b1f02006401280111f520a5c178889c936f231c8898849128e01ac7c0806d1f7218a47e0808b011221aa463c8c7136e288649985f7129927164aa89330aaa022c043806d004a00440348925138a04b42b485391a6a23841d788ef072a3eba4e2c0691e7201b47de92af0a9e244c48284bb0a6526de2fa86d901160224011866d0d8e19940f38fc10b8e3dc2463c93f125a14444638605127922663218acc8ed31a4434a90f08747190c2dc42458a820e8c1228b088e2700a425f8a4321d214aa339c4250ab214aa275c06b00da209a16bc2d707f71a943548e9e85af13ac3b483fb05ca0b8416b86731c020b5c3b483fb05c213ac33987130e122c4a389c4eb05ae1da41fd82e1019219cc98986eb05ae0d9419a84eb04f20c943b482a107f60b843398269018e1ba40ab924d00de04443848a2111322dca339c0c709fa2c1c2b9c70b0e122c92275c2d70dd60dac3b483fb05ca0b8415080c71c021bac1b586a70d1a13f427f84eb1d162bdc59781e31c5a385471386730bf22f2a275c70b15bd0fee3b482a105ae031c37486a70dd61a9435486e70d560fec275836b17722f345d884fd01922f144c3815709fe2ea41c8857300961c4c7558b57075a00ac56e8d91074d1c4e37586a506d62ea424b8bdc8ae715cc6f244eb8ed20a8435286a909d6313435486a509fa317427f8bef18ea4b9c24b8ecb03ee389a275c26907f61da415082d7018e1ba434286eb0d4a032438981e903ea043c2758ad91772055c926836504f201bc0888161064a288c7088b75113308cc560828489d7031c0fa810f03ee07a437486a70d121a1437586a50d521aac27e84ff09d613a42f7889902ae08f40258add00560eb44db8e3f151630224dbc6a70d4a26dc6098ce919e526de3528c0d183e0e4454788f91f5d226635289bf136e26444e285fb1c7d1c4e3b482a105ae1c4a1fdc2d70ed20fec15087139bca02ac71343fb87f61bac16b80c70dd21c4c544815706961a1434681e911320b52544c0c7160e2b621fdc7130ed20a8416b86a515de2c9c1fd84ff0a1a4b8a1fdc0c70dd21a9c37586a50d522cbc6268c9315b22fe40ab83910096323455283eb07c22a246cf83591bf20fec6fe4d9f8d4e1aa473883fb1ce93236342868d020a499a597c6850d1a4b5c07981eb021d2c9e70a83591bc91c4e3b482df0d4a2c5427e8713164d1da635286ab0ed22a3427e86ab0d4a3af2583c6850d1a4b5c07981ef021d2bde342868d25ae03cc0f9810e95df380c1ac8e7a95ab1a9c34486850d4a18840f885f2951735245458eca8ed31da427e86a50d562a9a3b4c6ab0ed12a3e1eb8a8e954b346c1ac8d2a953b060c66d4a8f87d20fac1f18eab25fe3aca544c3e107ce2a7216bc10d05ae29f653e8e7b014e34aa53ec0ad262a350252bc6a50d5225ce0c385128ed31c0454742d785ae13fc53e82a10ed2040c15c931914ae07a46cf82bd1c391da64b9876914fa0a84342868d020604345838a8903d20b6435386a515ee2cbc3028b40953b4c0475c4a8b87c23ae24b9c76905ae29f415082e105ca2a2c0fa81ef12e638b2545c769160e29f417282e105ae0a844b981e91513347c0538e2692e71a3435486ab15123a2c5778ad5030225ca544c6a70d0a1a34303860925ae2cb253eca7d0da61da4765810d151529f63b482d70d4a1aac55b8a891d9613fc53e849709fa2a72544c6a50d4e1aac552860509fe29f216bc2d70ed204345448b079d962a2e0538d4895131aac3528a8d0d4e2a243018a8a85af1a9416b8ad91b5a060c64642d785ca1aa458382d706be38063848bb685af1a14346810305ad36b60c08ad88ed31da46d6835f0206380415086850d1a1a9435481f703e2367c16c8e0f160e0afc58a4e018d0a1a3435286ab151a29d417181f105b229726d6c76902061a1434686ab05ae38046d68a5c9c031a3434282d70d4a1aa45838b151b5b07c452b4b0785c20b945838adb019206044ba4da38be618823b4c1f10d1a3a2c0fb81fb0d4e1a9427f81032632295c990834b0c42170c6d68e011c1e1da46d14e0183ae1d8c94b8da11a26029c6dc4dad9c7238046d64a57a62238e415f8dac92e7295c0648972a64313f4977531982ba0d7c575531783f6347a988c2bd0576368a646d31119194c5605380a51cf5064e0c6819305454c4e38489a8a6231c4c5dc530f8cfe0a8a986c70318b54ab622b92aca4bf497c2d553078e0631e24dac9b513714c163528e9aa6033ab497fc05325d94bee5d88709175d1e9e3d38060a5ef118c51e52f58b0a3b3a979c0c9150126fe35386a50d562a9406489bea5df1a9466d4ad98d4a1aac9774a5b95b2296c58682df17614bbe54686a50d5231344d5c0c913551f8e35386a91d56350475980470fc54bb635386a90fc54bae3818cf6a5cf1a9c35286a918ca31d43028beea5cb1c445e652e38e26323217dc28104120bea870d19921c20b0c8fa49db8d520c844ed52db8c2e08025e8c1c10c8a16ea5a7c42d1b75280e5018bd104122d3a968c6ed0dde054a967c5350a7e049a95fc041010148e695584af257d0bd6196828305e9356e2598d5aa1f3122c39f4fffa4723ffc09a90f8a59b190c2e044a18942336a926c6eb0dd2) (q (ReplayFast.packedGroup 6 0x17d427887a50b222f4442187bb0b2213ac0458089010e01ac03485070611210e2c8884317a2175a421c59117a21eee044827a8f4b0064278806700d601a42fa87a5106619147368bd10d3e1a4418587ba8f4b02242fa87a504f51eee36c8089010e0cfc01181e7110222d4430889d127e0b7c193918c8f4b01ac0348a8906b6175c3d2929c89e30224043806b00d217d427889530f4b1a5436c877f929a1c0c4aa475b917640ea338c8b920d5141e4a98695218d13c600c84f10a0e19c438388850eb604b442d475b864e13ac4a4806700d60824910902923761e5c116877f22ca38ac0e288628ce304b428385f50eb6210444d826b0eb621944f98b4910ba0b7c04480230db2213436181e68a0f17d43ad85070ce2221a3adc06b00d21d4672f830c8ce3141c27588af10ce04b442182091166245403586712375141e033806b0612175c3228319049d13c65448d68825b019c0358d8080e7462c2e491ea80330064039812c89ab022404384d4825b04b44998065119a18144a644d58bae0cfa14cc6951c0d06c603680690d2606c443f412d8116021c036806909aa1a4c362812d0eb615ac0d8c5350a6104b626a806d0d2601a4299808900461b0c0f3806b010e1a544a9866d1512143c0448011004617d414c812d0dde191c13d84f103fd04b6033801100d6008c09686f1036207d412784f1839a042c15841b18112019c03581b103fd0a6632d829889ab17d436c4073875e01ca14cc4d5053223642fb88de853301b427889511242251414c891089e317dc381893489ab24f43818942825b01b40338473081a29ca039c5f5126625342fb893f0d96078c3a84019803204b40398a21075f17d46ed40738bea376c49f4019825a006403985c912861724381893c80e7022404586630112008c0f3806d1ee6019c772806b031e3dec2e289390c6e190431f885100e62372168cbdb1e310b261ed8f6e852f022c044806d00d636320c7cf690c523dea096c089010e01ac034818f025a1a543658952825b063c044808700d601a42fa8751025a17a434f84d4825b17d43a8812d0a0e0b44070818f0032022c044808700da0044035802310d61cfc32082970d420b2427883af06910a5e044808700d60a5a3a8c08b011225021d7c31112024b240e6890509ba3d9214bc06909a904b60c7806d00d217d43a8812d0a661a4c36c897e825b063c3a885f5075e1b7400c808b010e01b4034812d0ad614e43648297094e23e436c88cc8ea30224043806d00d601a42fa85350a621a4c34e86a10bde13560f18952875f34d40368025002201ac03483af148614e4349869d0a5e17a44b790f885a3063c2e180190116021c0368067004a004403485f505a2135476e8f230a0e145469a87510ad614d429886930d3a17a43d28f1f075e361c87c47a586e60f6c22388ab07751d4669a851500da3c8c1b980671dba0094008806909b212ec1df8a430f520ebc3db8d291e3d141e00c808b010e009400885690ada1d6c27984f90aea0eb447c88cc89ab063c2fa84e90116021c036802100d203e42b5856d059a14d486c8c5285a3063c036806b00d217d41688f311f063c647c385190ea10b460c7806d00ce01a42fa84d50ea20b447798edf0a323bda168c5f5031e1d44043806d00420b447e2850701f214044aa854d09fa2492283c08b011217d43dd42d18bea063c3a88019010e0084283841705a203e436582cd18a6166436c894685a31d4416888490c82352c48092a710791d46044808700da008403580690ea2254c07c85010d4214cc489475180da01a436582cd18a61a7429986d91225141e00c8373031e170c04380210a0e1d4420d87b90f560bcc1df83bb09b20f6c07c82b9059a37cc7b7475186e6170c043802100d217d43d287b9083a188c16880f90ea21d9c3d883bb07b63cdc28c8fb485a30dcc2e1808b0112021c010806b00d213641df87af0e4e1d444a9869f0cc20b42283c01906e6063c2e18087004201a42838a8f07ae0eec3d787270ea213fc07c4a8f831e170c00c8087004a00840088069075a2a3c3d787270ea213dc07c4a8f86e6170c0458089010e00842fa83bf09b203e43ddc6cb059a25023d2c373010e008403487ab05e60efc26c80f90ea30ae41668df31e5e14647bb450786e60094008841b0f721eac1dd83d7075a34d4284891289ab170c00c806d00ce009400880690bea3c4c76e8f271e4614641b9850708361ee43dd87ab0ea20eec6da83d707b63bf478f84d50759141e793806d1e4601a4789851900ce3b7401280110882111c78f850707561e94489450780da3c8c0338edd004a004422084471e3e0eac28383ae831f444c0c7475b8116021c95a85688363094413d418f92aa0064036806700d601a42fa8a8f10c237ec44e8aa5110227cc1968f1d1dda3eac79a8f7f1f3202d415f83731eda2b047ad8039031e08ac006875b03612b060358f7f00ce3bb40f481bd1f1e08a442b4aa58bea2a92547ca8f154b1b2c4e24a8f91022a3c54488b4951f0cac16f8f9895130c2455085d6861301ac0348308938b078c2f7869f05a90c261878308936f15d493e431180d601a41888b2a918f4c6c9d08dae8f4b01b4034852f052f022c01280110a6a34d429c84a7075e104200cc8c7222601a479c80671de2022404385f5136e1bbc00c89c50f4a) (ReplayFast.packedGroup 6 0x222240bc25b1b0900163b392910f621cb400247df83f607bc2f646f983e23f6a2a9c2c3102d07563938df28017002c0b4cfeb01d3029c055887e801703a40b48fdf00163b6c2a98fdb03ea3f847ec928d1fc6059c7058fd282b313f425440e980163b6c0868fd70aa63f6c04a8d531aa21d8c94b87570f4207543ef8fd31fc2056441782bf1fda3f5407280e902c602bc26c84dd1fc60b4c7f3834f065e0f4c37c833105ce0bbc015837f0dfa0a7414d85db1fe11f7e005885c83ab002c2068eda82d3002c76d810d01523f5a0acc16b02d23f8a005c00b1fc6057445a400b80163f4c0ad88b48017154c7ed82c30016056445a415f83ee3f62005c7470e4e154c7ed82c300163fbc46980a51fb207dc7ef400b8aa63f6c0518fd702b63f4c0af8fed02ba3f8c0058b771fcd002e16185c907c613743ef800b03a9088e6928222916f114425248b581463f5a454c0a9014a21fe43f8fd682d305a40b28fd3186a27e22a9c55311523b6a2a9c0a31fae056c2a98fd282b3056c0ac88b51fa50ef626e83bc914f102c51545538aa605744538fd68aa722a42a948a5914a3f5a2a9cedb1fc622cc7eb88b700663f640f48552916f056461a8095014e3fac7f089f9252e1cc41138060914f229c45948b5956a3f52459c0a31db522be15e8fe08f4f17141f187a7077922b60b380f8915707c47ef48a9821a3f5c453c1ef114b02a47ef48a183de0da240bc81701d1227612b82591fb63f8c0c882c303b307643ac8daa91370ffc7f541d38c46088a073c0090016039c3ac81d2800f1eb43d792970e4e039c00381d2912b015c04c489386f62f4a447cfed09ba22260828fd2910f040c7e9488583f63f7a305c60b077522062e481d290ff043476d460b9dfe182a433c5c506e618a49858d1d0f7213743d58fd317920f8c42e486583f617b2179c5d10f560bcc1dd800b11b5218e2288ce290bb041476d485b91b63f9a42bcaff0509214603e8476909b3ffc6c4432b96622f3c1938b9286530ca4570832d16990ca6195832915911dde3bb8be0823b14ec08e484b80a2037a424c04d25d9210e54583df07d634e227ac4f5117d1eee52f89e7035a2c8228ec4b1159614723d2c0c102491e661f083d91f6d1dce28785010ac51d460f3872b802a1b0e01583ac8cdb162c08987988c5b12c4285c72b054d13c60f18202875f0e241d140199b4e00621a3c0c91d750c2e385891884d71c3438488b280330064135897e8033022c01280190a2214041e6426b8032022c012877f09f6142c1e64249861e479a096c18706c901ce323926c803301cc1d78019068e01cc135893f116a36645104019868e0064135807306960ebc02f85f5025a07141858204825b09ac510893e80e709ac1a383110bea01cc44e88951692224c2fd8511111101ce1a381b104d6006402f812d116a01cc45641b1862209242eb412d81120d1c1a5826b0046079c00c805f0bea080410181bd04f501ce044808706220cfc01181e7011601b403580690bea080431681bd09e21b64362866d036215b433290fd00e6487c28c812d109509ae2fa883704d518b6316891510cd18b636183271109135634a869f0bd109ae2fa801900be0d1c316831104d609246b4426b9102227404480670bae215c26a88b5064e253413d826b013640c2316c311113a0a240f192810bda314c101820110ae192c2c1859904d206944a3822f041218b43b9444f80ea113a1a3c019068e1dfa383c08b011201b4033806b00d2358c18d818125a20dac13c85d701f621ac31b46c386520cac43244f1a24a172488443478bea13c40448087068e0d1438386c30d8e27144598511115a17fc45246c3916e0d1c4438089010e0d14045802313e6219c36c832d0d861b140d881e70ada229c73188a88e0f1c1c2fa84f1068e1e9443143478112021c03580691bb60d1c3a847a58bea13c40448087068a1e9436389c512a214444a185ff11a11e964508067110a0c9c16f809b206d197e2fa83e31bd913c6044808700d601a46ed86d915121a544a943559afa4182184d00721ea04d4837422d86aa08ba00cc3090bea376c00c412d911e082448740738f76171c2e29180803300643d2812d09d6251c42b822d116a197c42184f1127e006427589470f4a0c24045806b00d240047f989550ca601cc135894c8cbf08b445a80190f4a04b442b84f1127e13ac4a3808b0112019c035865f129a193413591bd206a3e5c11581eb22d108b600c87a5025a215c278893f09d6251c184808b011201ac0348ebf113a08241168f810b8a197c7c5422d80321e94096885709d6251c18480691d7e227410484f1127e022c044806700d621240f5865f129a19348de902d045a459a424c0190f4a04b442b84eb128e0c240348ebf1087227410484f1127e0064275894701160224035865f129a19343ddc7bb23a11e962788309003213ac045808900d601a42fa87a51bb63afc13c8947127e227432f894d10ae08243268f8b23a207bc3ddc5c923091e962788309061600621cfc5c91f810c2e2fa8ddb127e13ac4a3808b0112019c010801100d601a432f827b129a20cc3228bd1061607042ff864d10c2227412885c1119a1bc4190839d073e0e1441e80df11de244c064811320d90c2e035806905220c2a283c135201113c618480190bea164471943098032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbc002801b1fe102fe20488b681233f9c0008169000a3fc47f7800b00123b6c1b980a31fae089c00dc8bd02bd002e7f3801b0002025c048808b1fde002476d800b03ee07c47ec8fdb1b861d9c3d880a31fae029c7f58a7908f23fb47f4931b110d006e000801b1fb602fc7f385d11fe200140b440bf817e00047f785c301d23fac23d83ff2372159c8d684a906fa11d427d8922817f000400d8fdb01ca025c05f816881cb05a400d8fdb00023fbc0028ff1029217442008fe680e301740388098817f170c7f7800b000a3fc42e88fe708f61f2c2008071804a0f3a00dc85d0003002476d85df0001002605f8fef003204347eb8057001622a47ef81f503de3f647f08fdb01d23fac40b8ff10b8e370c3b187a1001211ec3e5840304b212a47f182bb069e0cc437e85751fd900264548fdf03ea3f640f78fdb001602fc7f7801900ae03a47f588171fe2171c6e187630f423f840868fd700361f7c004937d112a3f7412c827304ee3f8c15d834f00e20cbc1988fd505de1bf409292dd14063fb429d81570a521bbc31b40099fce22a47ef81f51fb207bc7ed800b017e3fbc00c805701d23fac40b8ff10b8e370c3b387b108f23fa41b983bb07ae0022062c065136d02fe45488848177164c2df405b88fe229a002c0050275001e254857f116900167f7847f081612a42bf8fd703f622ca000c01901d23fac005805f017e1f2c7f383e31fa6000426e8fed14f23f8402d8fdb0b920afc00281d680033f4c00c80e91fd6002c02f80bf0f963f9c1f180011fda29e402d8fdb0b92039c00383ba80033f4c00c80e91fd6002c02f80bf0f963f9c1f1800101760ef402d85c91fb500061f187ad0f624a5c39a890d0002018205fcedb01463f5c4548fdf01d23fac04b825b04ae09547f88fdb1fba171c4ff87670f6202fc7f380af06e60dbc7f48fe508a215fc20384a2817f3b6c4328fd311523f7c12b8fdb04b23f8c161825b1fe2171c12a8fdd13fe4a443968763252e03a47f5855301ca1364000806107ae0fa459e8fe48177002c0748feb003222a47ef88171fe21f2c04c8fe708f202bc1b98fe8815f0f8c5e4401b817e3fb400d8097018a046c7ed80bf1fda08447f380bb1fa602bc07488a91fd63f7c24f825b04aa03ac7f88fdd0e8e17440ea40c582363f6c05f8fed04223f9c00584d901d222a400d8feb1fbe025c2ba849f04b609542b28ff11fba17446f985f10189046e08d8257027503160628fd504223f9c28a852926163fa208dc0bf1fda006e00d8021001603a404c847d1fd502fe0628fd5018603041088fe701763f4c0138d531aa2137408d8fdb017e098c0e982b903ce17747f888a91fbe07a40f881ef1fb23fbc76d80330f4d074e08d8fdb017e098c1088fe71152179c1328fdf03a63fc205fc11b1fb608447f3801b0042002c7f180bf01d222a47f58fdf102e095c7f8826503a7171442e411b91523f7c1088fe702363fc42e8830d04223f9c05d8fd3015e095412c8fdd1fc60b0c0e987fc823722a408d8fde818b04ec0628ff10237096c2f340c58276135404b82111fce03147ed85d101763f4c057800b04aa09647ee8fe30322227417882c303b2136420f8fed0ebe03a47178feb09a6046a26ac2111fce03147ed85d1061b02ec7e98265057e3f82132c2111fce02ec7e980af0036008400580e901323fac23e84791fda28a47f440c584223f9c05d8fd3015e006c01080270016031407488a91fd63f7c12b9363102e29e40f384791fe23fb415c81f11fd23fbc2e28a28818b03147f788a9115503160888211017617d406282650bcd031693284d50bd21a740624211861a08447ed81e10036008400580e9013211ec7f54211804202ec7e9821105863f8c276800b0f9605a2276c2590275127e05d8fd300360084005849e861b00a418683cf01d2226a24fc88b1fc64d8c1618fda84230844186c47b02d1084609d80bb1fa602bc01485e304ae09547ed8fdd01d23fac1ff83cd079e13642e180eb03a71d646f940bf817622bc7e940bb817e02ec7f8825b027722a47ef40bb817e22a47ef825504ae3f747ed81d30ebe02ec2e189fe8177074c3af80bf11523f7c12b8fdb04aa3f740c8885b017e22a47ef82571fb602ec7ea80e91fd609647f182551fba0bc405e830d012e00a409d83cf09da10047f68fef0dfa171c5cc41d381763f5405f88a91fbe09647f182551fba0bc412b8fdb0322025c0578029152238bc108811b0c4618a428a8bff1fd102fe00d8021001602640e980bb017e03a42f38feb08fa11e4299849f10cb3b6c2efc0a30bbd127e7ea80e91fd611e47f4847d1fda146423d8ff1021a3f5c0a680a91fbe21940868fd701523f7c7ed80e91fd611ec7f385d1135a05c40fa8cad1fb2127c00445e78036008400580e9013211fc7f545df82063f5a0e9c0ed017e02f40138d531aa2079c0e98fe70bbe179c35141d39aa2354c05f80bd004e079c2ee8ff10b8602ec7ea85e310fe3b6c057802701d202947f58fdf08f211f40f88fe91fda3fbc1b9851907c60eec43387a91fba38bc3db8daf08420bbc0e9487f876604343ef88a48bc7006c010800b013117762ee85e283b313742e881d890bb07c47f743bf8ba20eea004cfdb031a3f9c46d87630ece4a5c3d8800910fe223a004c5d1077e002442e8fed10ff26dc0b4485d921a) (ReplayFast.packedGroup 6 0x470c08b8c8323e1051e02c8317063a424401e8471009a282488e80b3053a0aac146916d0076032c39b80f1028e40fc4b48fa1014a47748ea91c3022e47c40b38c82828f04040264059a12200f4238804d1412447402c829d25a60adc15889f3051e051c8ee8a6319fa07a481f91c3232a00dc09a8191063e0db4400431f81661fd2080c09d0136450c0808fa0828f0adc50d8247063d0136193804d056e06f4123404d809a4774193803d063a25a4060c0a51f41013619380c121ba00f4238909114c645b415b82b3161e1bbc18e8317028e1a7c146804d23aa47f42df91c3197e47c419485a913aa485c0f89194864f030401e8471212240fc38a916d056e0acc587831d062e0a3c1468a2f223a04d418f91dd23aa470c115895712b2256c1938cbf23e11c5684880c121ba11c418f91dd19fa07a48e19195124e27548f8431f813e40fa060d14301820be604e903e8183030418e803d12d2043a123c03d019b012c03e40c1a28600f415b809d207e012c0de807c811b05340ab853b10b1015e3d280c1011a14e43899046807b00f408680cc807b015c39b831f056e06f40979091053a3a3c8a180a31f42283495f810521ba02c4065803d23fa091c47e405785f2450c02b80a31f41015e948831f056e06f40e282b1051e1a54238805703d607e45069195242e019c95f880109aa470c4ff85c30db2019400542f9a5220c7c15b81c3037a0ac414784712122033402b810103d607e450690dd232a485c03392bf0162200426a836d2386064438a8881007a280a066c31f05620a3c15b812f08e2424414e8fa10062040c86e80b101961cdc17c873100c2029404d80cd23ba40fc67e81e900ce470c8ca880106da3562510c31d143706f415b4a0da07e0c7c15b81f51417027c8ee4a03a40e01748fe48a5914e22924fcc6950d3e17aa4f3c47311d211b24ecc07b0c8e3ac2315c4b3022618aa4e2d2ab11d60fb239dc2950e7526c618c850109fa336a4d6c711171525fe014801701bd258632c8a2685ef044c2588abf05ed06fe0da81bf00592546954884a929318144e749479ba24b2a4a2ca5915022eb416f8b02865734ec153432986520caa111c6950d1a1a6c3508222928702f445649418bfa14c249fc6ed0c650306060812a927b142449cc5051d351abe35a86af162d24d66ab86c11689234643f88d08f330f7c3cc471388521c4a46ec6132355023e36f808e803b169400e433f8d122372166c2cd067d0f2636483c89063150441844ef943613ba339c5350ce5249e12c8926924b11e457842e9890a0ba208cc13102311ac636886b0924718f44b049218c362d2248ac6db0d1e1a5c32d85ef09121b74950873f005d157e25d855e92270a548714275863209d2047c6e5011d244629a8ff68d631abc358490f97e630042a78bfc920b19bc59e8472916f11e445b48e586b61bca46fc6931bfd21de43b920691bb1a4434f86970aa5234e0a18dde91a303ec3238db28fb71f6c54c870f156123362c88dcd269a17a2459c8b31ca922ee06391388c3b1644584439d8c3a0e7245cc1e305a522d63238ac28fb71f6c2878ab289a706e426948b39abe1f22458c645063209e476048af8192133a361c6c3039922ae663811313a108a68e490450452478a454c8a914f62adc1718a64915322a457382e5168122a616f82e117b9229e4538cff0ca63412453c64f0ca233ea452cd031a16193468448a188fe12a23acc2bf1b421d6446945618ac2047244ec6390c660984331489b8b22401244bc281054d223e30d8dda911307f4443c26303cd2216506850f11091db60c8876c910b1c3c505462b882e26c4315487f8c7e36ca05dc63d0175219e25d8af890cb06b43f5877d205616b242ec1ad0fd61df442dd30f0b591e8608d85ea8e8f1e843a347fd8c0a180c61147ada3522fb41c78c268f4f1b4474d47a18e7a24044154767813a026c7a2474782d6099c245887b18fa01a444b92bd1ac614ec6b3472d850230ca37cc31706c90e761ce92cc80bb017487545fd824a04ac0b2852a8bf33ecc2228fb08be30e041e645e7804e00ac86d88990759178e0288838867f059c131833e8bbf054c02481508bbb0824864456b91420b4a2b3c0b9024d15969c38cb28aa70e041e84529983226e225ec7031875002e0058ce9097a181c3008ce6897b33a425e8cf289f7156c08e44ed80ca185c10244e58c7e22c225ec5a519d212f226ac02b04320884130865c89a72b142de449f8c82084c1898250883f0c7482382b488170c5c15b440986420542201c1e311c90f262cd83c90bd10bc68fa91c705e24482200c6ef06c50f3e2a58ca6877b32c487d8cc686cf0c3c1b2434581921472197c6a71b9d0c3618d8afa84e7376c76981f106c5099632384a4844f1394243815e84231b7c984834483b3082417a41d582222af20e9c9d9029905a654a810e82bf05ac2b541498c82084c31c413b885a25ba08dc69f0d220b52075c64503823722074c2671a29039e22d8c0e81cb0c6c1b340bf82c64842048c31725a5006e1b88cae801717f42fc8c0d183d002632d8663090a18e2003c28b245d00161ba83cc800322a40b48fdf000a00047f780091db611ec2008006800b00047f786f900023fbc0b4800b1fce002476d80911fd202fc7f283dd1fce00047f7800b02d202447f480bf1fca)) (q (ReplayFast.packedGroup 6 0x1b4c5a1827f054a031c696924297fb18244a888e70da2392c3808a53188e274403a80c900012fee13f850a97f3024c19c8c4297eb0a042854bf38a6a25025f0d27b0192351a5eec70117ba30543048cf497bb180c3038c20979f3abc5514bb182120d925a7c6d10a2528fe1cd83a282eb05d40ab47a18b2237341ba90668ad715ac08744f982220bea240c7090f4e2f3c2408b4f0bea164c5e88e050da232ec31e8593030e1e841b38cc3176112065a785f5124618f427c86cb03c6120451f8dcc97b71b4474f4bd38a7e4aca5e7cbcf0f4e1c0468086010a1a30825e7cb4f003217d436581e320ea373428d848901321cfc12d85f503c60b4c08284f0979b392c6cc8cba89f31c2427c4bc584f21c72366c645253513e63d38b4f0d9a2d5c300870109f23082590c1c7037200b2366c5f50d9a078c6e683cb20ea00647418b210e7e071c7024bb1801214da466c8ff0dda440c70285811c2e23322adc55b0b012eb60be810e97530cf407782d28a97152c66b4189812a06225d3c5350de52e7e009808097330c6c83e4b938bbe020495e4561897615820bbc17706c92e360d086368a63250405c853096fb14ac37486a296ef040c16c4b758bda17ac243928a96e7018c1004b578e0234025a7c7a70ffb2b9430386d10a1a1ff23d0c33b04ee2cf21b3c33506cd079619d81e506d21b2c12c825b0f410a5614a9270969b1c243868bca95cb1c2457244338ab214ac3398e13085e10cc75b4b49867a0262285c4af0192142a59ec18706d11536487854d0aa22fd259bc32100f615140a94b2f8e0a301a3fec7010ff92cae65e87c08ffb30543fe8c20964f0e9c1c346598cae196404c44818cae36f42408a2695df2bbc5134add8502082456e46fb8d521bea56ec4170966044c7518520920f0f1431d444395ba241c22284432071241e8fd8449207917e62fc8907088611247794adda07e483c22391fc957f4b7495e472d835a1cb20bcc321157d05760438093012a058c0ae8add02f2119c96844d782c642fa007c00f09ad0b3600782cc8983003c26041bf801e06fa20fc00f083d179e00785e682f3003c0bc45a7801e169a590c00f1da92c3e00792fc9127003c4494af3801e2bca40bc00f102d03a600780e8958b003c5624b09801e2e7a538c00f14e12c1e007928e82eb003c0ba455f801e157a581c00f236d2236007888c95ff003c8234a39801e28e244cc00f11310e5e00783969497003c525487b801e21ea445c00f11150266007809895f7003c92e402d801e00b257bd09f2146137482c4af585164a02578c8b510fe0072577c66f0be52b9e85b905e95c327842974adf801e384c40b871c95bb003c04a929502f12b6678d90fe959b191c7524acb8b16365a564c31b0a8a433a558c31904f22ac45104ab5862e09e40de8ab49583061c2c04abf8c8e01ec1284ab594420814559c10706d52ac6084836a955b48c491585192251021604288e7009602ea552caa506062b5a552c63f085a04ec31b859910552a5657c8b4f0d3a2a5254cc1ad16f92a5629c842d02764ac4297474b97de1d2c6094a8f801e130459b802c878b003c1e24a8989ba15c45fa4a2d801e28b2269c00f09a5045e08f811695030c0c51245f98bf23bba53dc3dd234529e618b812c94e7190c4a74a658c7e253e29e8b188e3b0c6c38e473d895e1382007c73d001e1c3c382894e94bf0f748aa468384121a0a52cc3910b0a22ca30cc5850c3108ce03a82328e7b143c39e44378a2a10da521c7c90bee16146af4a2fa0ae423c26e909294530af415d90d0828f051c8cf4a1b8b0a17dc2d5486f8bde002a3ccc7991f9621bc91e425f8c6618e413092ba8447097c1114a0d812e0d223cccc110f323efa505cb8d0e122e2a501c6910b790d568a380a31f490c26184835493e724742894891912233bc60e8d0486130c2409b81311ff509d6319827493ab1bac1b5498780ea00024c1c14d01f64b724bec64311fd0cae45780c9065525864b08ba70e122ea24b0c70d0e22307a4add04d246a111c911401b8f6e006a4abc9570e0625666d3894c92af369c4aa4927a28a4104099911e84d709ac6b44911979a1c4467946af8d661aba26bd25b09ad23f667b870319e522063808709188d130626088808813060c29f8408910312fc01648018dda16023fac31906d51f862c9873792c2227238ac9850e121c3c4c1898688d311a451e4329999e32442a78cf4864f0edc33843138dfa329a109c31304261f8218fc9110b01086e37a821b05a90b360358e1a8567058c18087a485572f9461283911879091e57a8b23076e2c42120c095095106462a6854b17f5056e91991cd0c5248aa0a3c2bf21cd045e067814c820325f4381897881e3487455691988197167c21a863a817b274c38189ce80b33294026c703195100f629a85590a5d00de848829d08e200f40268a09223a02cc02c831d062e02f415c8b0f048e40fc01b813501961cdc0789291022e090416681012385045e09a80b323e2045c8e18cfd1415040697c9194817b016418b831d007a11c40268a09223a0a748488101017a0acc123903f026a00dc05980cb0e6e03c404f91dd19fa06448e18167022e47c2080c059062e00f4238804d1412447484881010262450c0ad818909fa03e2080c059063a01340a382b3048e040481f419199fa) (q (ReplayFast.packedGroup 6 0x4832048c46108be200a01bc317006e39bc04883551bb500de01b8127106e183c2fa828b0e1e08fa145caf1131d049e01b8127136908fe38189b8824f196c01b8317024e39a45d886f906c61cbc15b810319fa07a44c28683124e325a093c65b006e0c5c49b86df0e5e0a2c343833901a20424085836b046a293c09381f7047e249c43c4937941a1d3434184a9124e486c90c84971316153c4c949278c9a4c7a341c9a90d060f3e2a789d0806f240401b43bd980e316c3ba8cce8443322c6708551077904d687d83cf077900de18b865b0442399c49380371cd22ec41b1872f056e425c5318985208a04d48914927862e1b6434a82b10212042c43cd14910bf028c7d340378442196c18b80370e5e1a1c1aac10925e100de733874d07a648341aa80370a4b1c0c6054037806e2aa4254810b24320f847d3403782f604240868a711f4e0f8401b435599aa322c1db8c0684430c5c11086df0e5e0a2c34380d10212042c5d8836b067208d4527812703ee1c3c11fc317142624841b5865b06aa14943378803047e192422a8a8086ab37bc1aa8d4f065217ec24dc7051a010d565df927d058d088618b822110f21d3418b89dd159e2ac403e84a909362b6a110ca0d062e088434a86d7253e0ac4084810b17620dac4ee874d0952298c1e98355124e0b1c610854f17ed088636c8921044120d642f83d91f35088632d8317159e06c45588a2d0056088449b8bb1106924de5588a13159e0c5c03e8a0d13ba1d341e984a9126e2b6a509c705184124de55885f5062e24dc1af8a13142a2d4438284af194d28563828cf49427285463b8a6904511d3604b874c941b0c5c3da887997620d8c15882b70d2a2fa23dac16b141a057a341c979131e26a44e1898113420a0c3da466d85620adc350827d0d3e0694299838707121a0c3ba866d17091dd65a8877518f51a0e5098c550d062d9a3f4cb470fd21f5443c8b2916a121e66258b6b10f2314249bc36b124e07ec2b8893695b700dc56d810922852bc64de89a91ff2268256dd11d026640fa554c3170df20dac238c471056e2774531884c95030b1c1aa4a6594ca18142ff8ce494e3283425446c19202143c2fa8501062e04241b581f7253e265413e8a651676327c67c8ced18de1b042c28391095e497a532c70f191231646698a59199929861c88cdf1ca928fe602870f183527de66c87051a0d27165df83869067485c7d083e923f90e6e2ff8493071a271218ec6dd147d072e18e81cb1066072448482af01b60e6a20fc2e515b50ad6035806704a1072e0e48647056a072c34f90d68397072441982b5083e1a7c0e5498593ee261251fc6450d4e3752510c6dd1ba9267e0e28686933b3e7c7d386291ef926264ce899f076e26224f2c50d19790e6e1cd8afe93c7278c96589e484af095c0f3455b8a6a156a49ac54515e1226635989348bcf008c2f342ff85fe2262502c6db14c9250e0b18a808e2714e4389408f8dc6023a17fc595147d088e17f822290630b2c4a144b7896e20c2188c31114e1179e00a85e691bb2984554462f82f218bc50245ab871616242d54769a402482c1ec921689db184c88142dd8c8616ea083d28114422bd40de827905ba067411181fd020e0da206ec0dd072f32e453787a683c348c492083dd1f9d03763688bd70c2616440e2911711fe1bbc3218bd501ba1a1c3b482b7072e49d41ba8e791b9a0784276851b069229e474d44ed8c2637340f08e79178e49dc08488cc872f237430981c511fe1bbc5ea84ed072e02240d8827a97bb477c0ff4bd7927a1c243d384fd039e1b442868701197a252c74f8ca71ff233d22f1cdc70059001e14586ab1072178c0e18006945b2bfc51641178302045a5d5c1850a7e490c05c92bc96af05a42a28b5682d30c6c0c0816896af06040409256945b2c1c0138a2c96a705ac5bf43978d3e0a341478397222d2b8e11e8080959f070c06d840a839f073c3d34a77a55626a2537c31904f23692518c64f19d526ce13f8ace918f02d4463466d936628c46668cab0cda332a283d0631ffa141c87b41cf8a1a073a530ca6105c20b8c53b4a6195c60b945304a0782d60d924eec2b302c626165b082b092c334b40ab455b82fe156a2d8c67d0b6123e613f82e101920a92455c38d0555073e65e86010c12073c5ab47878e022d0a369c8ab1745073e3d38505039d197e3ed89dd14de076455c42fd8cbe23e47d783e51f750b1e86a8fa107c6481a0e7cbdd01d62f6c0e786d112c21c245fe8bdd038a073c5fe8bdd09021c2c1638c06839f2ff45ee81c5039e17d45ee8bfd0c12440c47f864321b61c343698a071cfa2eac5eb88e7130a01d4343822116a6082481341cf97fa073c5ee81c51cf9073e5fe8bdd038a2f745fe870b039e120416341cf8c12120459281c5039d0b1e2fa9103062e164400c8687055e0adc3b4805100ba29e46d285e904ee0a6628d8348839f17d447f864322064aa486d86ed07121ad418b85910da2006434382af056e1da4350827d018e01442678b0300ba1f0c29885e905321e1c0e78bb1064a37dc16380e105f92ff665c8cbd17fa06945ee859109021b442fa86091c961c0474d86d316863b343c187a318124aac606c4fd194d30261c4838d0746311a5feccbd17ba17d488188ff0c8618245fe85f511fe190c881838909021b4472587011d36) (ReplayFast.packedGroup 6 0x406a3ccc0070a251dc62cd85ed0ee20e1a3c9c3810bdd178617e866f0bc21dd6214826e8c1f11ec25445f7862e001c2e780370bee001c3078731830e3a6a307c279159e01f40f881fb06960a7418b929f0d0e144c53c89dd1062172c27745f7800e07dc2f8c3170b9f369428943818702066c2f841bb95e60ddc0dd83ac8a9b3d847b386291ead0dee7af8f6307b23d7214cc37b1ee9099e1338298832315344878191181510be5f88c1517d638a460043bd8e061c3c605437b9ede0f647b84311856220c408742af855e0f9c1f091a0855f29ec8d342899dde3bd41ec8ef080af0a243638b76800f0c5c02b86d90d2a0abc158800703ea2aca0c7c18f1ee508d6101888706c5001e18b8057156a1b6434a82af03860ac403e81b70d221a4c6ed81b11242001c480850f021228b407f8bb106d6221c9528277046a46b425582410952108c4a983870ace118458e4235846a026c05380a3202d08d61a5829d006e0bb43c592910f1a1edc18b82af254a0dac158865b06f608d45fc83110ace1454217826f077a167423785f917ce2f942fb8be2877b0db41c383a70882106c87e8f7313fe3e0a1bdc34b053a0c5c4ee84ee80af0d7402b81078a1e0ef202bc007006e015c1a5829d159e0bb43ab873101360184019837b00fe041c03e437b814e28d40fb901e80af24041a58037062e0a745678ab105da01f402b929f132a0adc146810901fe2ec444382b309dd015e3c58e73159e0c5c558807d03ee07b41b583630212040c39789dd06f6028402b40078a1e001a17ec2fd0f31172e176878b2522028c04d90071fea382c804457d985e151e1f383dd21d913be176878b1ce6126209ac88906c5015e04f8f94800f001c4908901069600dc18b829d159e0bb43c6878b0f6e39cc02b8ddb0db22ad40d8865b0d261a3c34a869100fa28b494f82b10212042c5d8836b04b24a9409a8241235a2c3c1c34135885204d433788c0826b0db423785cb1006151c28a81348853026c21483e707d6412a214d05107d2412209ac26f0bf204d420d83e51f61015e02b835d862e07e4048c10b056d015e18b8acf12422404558807d077a015c324809103ee07c494f8995056e1a8434d869f051a06c408480ff1762200c58382b30a8e10a4337857c81232b3c18b8ab100fa2404355836b06c6042408184ef06ba1cbc15892d3146a151c2eb89dd0d421a7c1468aff110e0dec214866f01420242214c9c50a650ef618b8241077a07dc4ca8687056e2dfc5d843bd84820c5c1b5836302121cbc9698a7080af2b3c18b8ab100fa11bc036866f145a10a421183bd03ee07c494f8687056e015c08480ff0afb1a0c24cc37b082b027430743bd80da0c5c1b5836302f6040c44689851cb228d4131809101420dee76e8ee5105e3b7a048cb55013e3bd2003c9010b3a24841d3834b006e0a74567810705da01f41d6878d0f1600ac1b683770f6e39cc0038090826b3f347e186291f09024608383171242240436c865b0d1e1a54158810902162ec41b58259043a0244220813501360dec1f583e320990dee1aa83e120a104d613781350a2a106c50c41358ac60dec09a8fbd1bba3f221bdc5ff0c0a332c3828cea84df3f1c7c486291fa1001e18b800703f604341b5400792420e9c13786e30a72117c2fa8921159e0eb4012802b074e041c18b807d1202167435586d706f6001c1448057077909be4908acf075a0ddc1b68317074e110424c846124fa200c2e7826f082a32d42be449992422b3c1d68377062e0e9c083807d08e61b842fa83790052009401589010b3a1aac36b837b000e0a2402b8941077b0ef415b810901fe2ec444384990d07026c051901707c2404a24cc60f09322bc409a85631e7a04cc77b4499893219b604e8ef48c1f3c547a1882f1e590ef64908acf075a00941d380570bea0ddc0838317120216741c481a5055a158c3078af1077a1fa450a460f8c1e1934387866c8c1f1c3c62b87751995172e324807d08dd11c692991d30c5249221aad245246e18a48e7432f8e063122163c833058e0fac1f28f9a858f3e941f392008517324c65b855119ed09f66528cc50aa2342a119c2c7046509d643b8835119e3e82128ca13180d08fe3878c8e84673e9490b83e124150886327864d193904d609a8220845f322c0e5c705194d07263878c86824f1c0c5a2404d8e06325201bc0370a1e2cac01b81270a1e08bc11f85910b96143c53c83171b4a09a40c38471018e036c085851714e64c1c0e482330099072603f8317121219140e481cb21b61a1c8d78250846712bc26487c906a209d434381a50e0631241198a5484eb13243e483510e06312452a8e4700ea08c211fce9f047e458c975423f895e0132117c187114a196c8a4822f1636042c42f422f8016188490e41278a1e29e419283171b4a061c60f89cf129a329463a8471095e031c06880db0216132428b87c90f861e241a88793105a1c6c68586b9024e08fc679822f0c96146c40b90f90dfe16042a88535198908be4a685a7062e36946858269030e072c52882751cde0d9c0d2822f174109d65288b4103b2267c5d041cb862e242432281c903960cbc1d4837708d2436c3438274847f0e4411f88d704fa069494f4127994a342c35c8c1f114a196c67f8fa717be0edc1f48126806f00dc289423f8b0e4452093d2030b3a)))) (q (q (ReplayFast.packedGroup 6 0x19bc0744107824e2d02048c3811ed5017615f8c2f0a8e24ac7904007862e001c02e809081a309e41b5405d800e07d418b805d0b9d032e06585c70b924832065d1910b8a466a02bc2af1ee217147bd400780ae39bc94f828d062e001c2f889010269001e56780571cde06c494f8aff051a0a3c34f86870816001c13c827723aa057c06880cb04020c440f38b2b0212144c5028a79037a4a540b582fd0b0219bc2f286ed144d032e0038acf00ae4a7c147828d0d0e09e48ea815f0196188403e869f0d2a1a842058e6f021203fc289810714f1057e05d8b03104d041e13c91d5140a07c436d834b0d560a743098b2b01a22dfc94a816b0b021bb412f866f04ea0934144809d1205032e02b840b01fe04240f88279159e01f4343929f051a475473781b115fe0a3c34f86a1000e0a7408389011242143c37c82b30446032c068838708621fea068c3a7160625ba065c6d1018e0d2c32e863b01960e9c209843102be0344442891f032221540db85cb05860afc79341b7a2de08ac8e240d184ea1a0c176826f0511015e0db831700ae03446d281bb0a2506f62cf8263110e026432c83c7086217a432e8693164d06ee6ed890104690376252847f161e022c48340d1838a037413b81e900ae06dc5678007062e1aac2898973140a29e416483a701a20ab407f81bb036228b459583c5037a002c0e182fd0cde2eec688893f0b01070e1e284a5235a245c2bd929508fe10c40f08a8f0ace18ec1688cfd05de070c1558fbf1e523f1c7e88f3f0ba2231a0e1c3dd0146455a0dec3c50db61e4c34981bd05fa19bc2ed83c70c76223467e41bd894a4a543e5847f0bd906ee13b81e9037a06dc567831706ce2ea416c88df1d921c5c3488297145a0264218838701d3344431d40dd83d2298c02b81bd036e071456780070c460c5c1a5829d0da2376c480850f0db206c434986950d2228b4158836d018e04245d880ff04a206ec06e81c3074e110431f865d163a21ec0c880e90136028c80c41c388de0e1c5dd8d110c6618ec3768b950a5a064416385f91f463c9c0e18f76858f029c051915a81bb0c9406e41bb800e143c18b8acf00ae376c0d88a2d04a21b6434a82b101fe2ec408480290d22240436881e914c606f40db81c506960a7416383a70376167431f8b1d12de08cc4a1868309dd0b1e17e82c70cde3444176863b0f162e5473984290931094625588a10cb9015e18b81f71b4a015c28940e99f8a3e8c20e82ed0ec21ef206ec413086a10c40c8891f111a09443818b5b13262fc417b8c0080af001c18b8acf03ee0c7c0f68057036228b42cf8029037a01f41b18901020e36942fa81b7038a0424158872f0d42088c38b80dd074e06ec4b740dd862e0d8c003859f036207140d28387086a10ac21880e901ba0944381842e81bb063c51a80dd013e0a221c0d19107c246521aec0090c690986130821886ab0d2493c80090b3e066a1a4c6350c6e01b41e2431f862e0daa188c6d90d2a4a7a028c05107590b9e2f28d1085a3454c0518fb685930c5c188836485873d0c7b88f171eea2a247bb42af8b8e0e7a155cf7905923dc214cc09b01464032126c18f049a0afc2be426f8f1639cc20a424d831e093404d80a32015088e3a683d283870afc57640dd9f223e547c98f971dd211242e882aa81b713d445f90df0586465a02ec31706ba1b6408586950561001e003850f01b5001e28980dd000e20dc490805c831f0abc14c40dd800e0374287894a81bb0c5c06e82b7000e144c49086c1147d0376003831703ee369466e40db800e252a02eca3f14ca27da01bc74d0951001e0038037062e0244368831703ea173a01bc007062e017494f8995051a00dc06e8205040209dc0f34037800e1b443988007006e0c5c02e82b701b64a7c34d8687132a0a745a78da514f229cc12c8831044601fc06e81f103860d2c1a482670e9a156c1e9843b197a1a0c0c7854d031a0b444ce82bf05ce09343c58f8b1f024a4446d41c384b24a541a4405d838a01720adc1870f4d017600386d112e606f40db81c3000e073c01b83fd034a1b4418b85131b4a29e45318311254a0ab4068805d074e06ec4a7853d08c2160487c87e880bb0c5c368851314f20c440688da504ee03740e780370d5601740ad8cbc83670b6c51c864882b70ff4367865b07020bf416d864908aa09bc0ad83dd06a9017618b86d10a2629e40e7803707fa0cf432d81b3063e192458c853500ba0bf43378774863f20442378b07084602620d9cb0f0fd101760e78701085d00de36880dd0c41001e18b8037056e042c18b8037056e042418b8037132a001c3438b2b056e036c94f828d0bee0814100827704f21c940f3807d0a2606c434f869514f21d3413390c70cde01743f4831f03663d547a286291e9906ce1f481b2863f028c04e8a191df618a47734037838a0c5c0e181b7037a1e646d28a79030e07d40f48311254a0ab40c385f7000e00dc00588a50cb645840518fd0806f0c5c1a58037030e29e418880ff01a2369413b807d053a001c2fb8771004a166c2f0831f078e0dd444689dd09de028c04d901107d22caa18fc5ed18a649dc28d826721f20c7a2f0c5f7000e1784595477183360f3439f85ec8bc30ff413b86ab0b361e4c2f083a706ea253c29e85ed08c243e42c045e18d2617843b892770cde1fa6137809b0146) (ReplayFast.packedGroup 6 0x2a521d4c02309a50e1604b87e08173055c05c88588703358c29f843307010d6e0c38366864f03246e5431d872a16ca16cc06900da14ba167d2bf029907f6259801e82bf025c96c4093812632e20adc50d0f4d024e04987a681eb19444e640938a1a00d636880351d35023e2a18b98806b141401a4055973e07f201ac09304f2024c0af808f006a1b2c30981e309da01543d040358da200d40af8093011e09dc74d81851ac60c341b3833d01320b2c0ad855d1c2611e423d855f01ea21620adc18506ce056a165c1850a7e0c6c5c9415b8d621b443808709179a252c74f8b2b110234046538ba3071a277a01ac6d1006a3a6a02ac6cb0c26078c83a82771b9a0f2c330403580aa00d209ac7010da20b6202ac15f011e1b2c04981870c2641d413b9277119900d62b9809304f21e9c0478093063a061c1ad833d02be056c09a8535006a07bc0f885bd064e2d841c2403582be056c14681350a6a024c18e808f006a01544bf80ff11be108a01ac1fb020a00d42de41358da21c24380894b1d3e2cac4408cc70da63e3202ac09302b60c74047818706b613f404186a70da2043c02a8a0901da0b2c16783a90dc2154c3848701165604d44e843a98b7e369c562435b86ca1bbc2df85c103e2046a18ec7a7030e024c146895102b6023c1d4835b0ad6282414684fd01060c721d4c08f051a13f4954815b01060d9419e812506390c9e100893b021d0c762ce89510e021c246808ca7258a0c9c61042d98e12392c74f859b13a1056e047815b06cd024e04780930587184c8d240938ae6024a133c10b0585092e19a918281271e9c38e809283fb061429f8bab157d024e18e809302be023c2df869f0d22165c13381fd0632092c0ce918305a907f6047815f04ce07f427e86d10e121c045e6894b068622044e88ba3198e2b7465341fd811e024c2e0815f0b7e1a7c34882670b2a1a7429a83850846282416c81f303f9099e187833506c5024e38e80930c8a099a049c093063b1bbc6d240938da20a34047815f09fa0c7435390db2552024c380812b0b3a239c4a8818703fa011c92c92c50e1207cc2838671129622046538d011746331c2e885cd0c55024e148830f17223afc04992ce863b0a344a8808f0d4e0a5c187831d008e07f60c381fc863b4aa486d83a916060de45f941fd83fa3834087415f82be1e9a144c31b1441057e282863d0db61a9c5e980bb02be09e4133c319147a094a0afc63d0db61a9c5e98593017613ac04788f51b924aa413390db03be057c10c828904ee011c0fe426797223afc1b3817f259d023e146808f0487090c1708e4c811f023c121c7090f0d023e3688e9b0af614fc353808f0c8a090c18e8cb923624a6c5c8802f04ce08ee13c823a863b023c660857a84870c74047c5050af6174c65c818509ea1ad436a881f0fae1f1429f808f0e1232e418d86d117b61c044a588810b96331a047c4f5051a1ad436a85d30af632e418d8185011e090c29f881f0e121e5432f87950efa35fc0638151022234649448abd1a0e082452945d38c7a15ec35386db17a632e22e7ccc70fce31da18ec57b06420c72121c0fb030a14fc18d812325a2177c121871c8b97439445d92ca811f06143538bd30d2e16fc696808e8b3703244948e770da915f630891028af71e9c2868573051a1c243808c77188e27445a18ab918420e3447c45738da224e22b3c54925a9156e38086d516860b8455c454d9816124c61d45478e161c242b982e11535052621684e50a72052444e848b012a2b82144d2a921b60ea426082888a6310b4272889d0a3711fc4f344fb98d2312c1db8bec89eb17d470281ce89df30a403a8a1685db25a417644998b322bba21dc04b15c510e63848b9a886b0ab490044318826209a217c71115d110ae2a289d885a31af41684429a3e6308a1d2c3a50b7d108e2988439221a02545b0852c85a30edc16842ad855a1d2a0afc219012e057a0efc1db03be0862111c2231889105680190710001102e2458580873f122c44e4387920624bc1f38a5e8127024c10e836c870313ec04c436d860a058c94e433f86fa1fbc31940e9867e03a21acc09703cd0d5e245856c863f2084887827a831f0ab40c7860111550c468a591e506b247b2147c28f0b650bb637886ef08ee11d41208b0e85b73ad423a42d18b0a174c3b785ac856f0adc5348c668593167c26a8250858f49dc20842c3a57e498215bcc771c8a31ca0c7c6010c0e318202ec27500ba063a159c50f17850abe63a864f18f10ab615682af18c90a3e46b8890851b0a3414782b18a1e32ea12bc20504ae0802130c63f12de098431942af871a0e4461f42ad871e0e4461441e183c231b2155c6db06ad0a5e36e8ba6851f2f0c146c0070a1a0a32101d0810e4a080a146c0070a223a6a10cc21906b90a2621a8bf284df09dc0bf809884c71b6c32d823b03ee07d41fe425f8c3e3a6a128c42b12dd09363268a3084470e5463a41e18e0a315a0e2c4830c7506f61ec9232800f06f427e8006838718a482241bd9d36140400341bb87ba45ea0dbc2db095506c628c8fc6832345741f09156826b19c443e83dd2006000409a813320d1057e6db889c826b41dc1ee907881af00a41d6400781ae04d40038317056e07d414340d781ae001a0aec16b02b904d6003818101ae0b22003c93d000d049e94a80dc81d3)) (q (ReplayFast.packedGroup 6 0x1fda1e1c7d90e0629446528ab719fe341463a8ba10b16082425782811aba1d120eec6430a7a061c1b3859303ba14c40ef8ba90785100e161850f007a23f2172caa305ca2f2a1aec59306b910063cf85dc8587100c74d40f78d96184c2c8907503c6314c24482c304ee2c2433080f70f42248a161c1e30b221b2c353861320ea24544898c5309120b0c5908375124616e439f8400829f15140a74219a1b60862219c36502060b4a201c03d111e08521cfc65119e10b6e01e821485a32c0c23942c785b612aa07bc33d01ee0b4a158d03322f10a465d287031741034618c80d084e7109c28d8b8c849f0a4419a830f04e5092e1278253032e092a12fc6ef06d507961af92131611077631f8427093a279a0bbc31b067a05da0b2c78910d104961c88a1a807b00f403380210022008c034828d0866169412f81dd0a1e358c5378187107a4b240e688830611013e287826a807b077427e8433127a077412f803d14de143c2868433051a013c2d2800b1c962cac16381ad0ce62984744404f8b4a002c63c8c6b18ea2fbc32882d0807b13f436581e3052a2ea42d28165030e0d9c2878e9f007a17d40f28099009e127429e858109162dd2027c5f5030e29bc14685a5074e0ab40d981250562020c20a804f16e6037a01ec50f0b4a078c5d481650d96100c01e8a9f073e1f04211cb5112950f0e29e8187161215b459e8581067628e21cfc63f0cb2126201ec18706ce078c5d486cb052a05941e18125007a0e7a1e1c1870e3a0c3418d85e904ee2c242d38a390786384c87c880488071b2c0f18295175216940b2850f030e0d9c14682ad036604941cf803d153e0f0c7258b2b12963fe44d58f008787166432b85f30932121c23d8800807b14d42ac8ec500790e7e5d48b09167a0cec04c41b394de06cc02a42d198d62a1450b82d118990b1e5078a2314b2291a158c9491321097e15881dd84be108a0b2c065051a1b2c0f1839f09e2167c30b8ba904ee2c240b283c303ba100c94982c68ce7308c6548d030bf62982211c4230a023a6a292c31b030217a2211c6730cbe149438784230ce31c0c66b45258cbe2f0c292867315420cd4146867119aa322c54d8c071716161425786bd07223672338c65f0ce63a6c6ed85f50ce2126a32fc93d176518ae3828c768a4b24f414686731766144c6ed85f50cee18ac32f84238a4a108c3818c8e8c5728dc6458a9b0c56301a33bc70f0cee19c650983910ce119de5228c99182e18ac55542d1835a0b42339c9011d3519c638787050b0a30844598ca68cbf300c54b8c87146618ae0d68a608acf12bc2b346078cde241423a455ba2ea45dc1f0837a859b1d8c3ab82ea82cb16642ad413b95f2139409d8ad702ca0b32214c4291a0513c630b84f08c0318fc57c842d052d17c60f18ec888670a3421945d38e12173674f89d1194e2fd45d1455b8d96078c30b86590bd5151e2138b8c88670e5c24085730f4e143427e87010da2392c1a186d1035a1c2474f8b2b14c2329a0d9c31b1b4a09dc04c84fd0a7e0c3436e84330ab21a2c349869d097e384c2698601093a11e40d982670c761bd438b81971b4608021e2c3b309c50e7e36581e3052a1f4c0df859e86af004401283ad24e50b8602383ac80ef0eb4028807685b3037465c4297873e18ca0e2cbc701bb0a3406e411d8a7634fc16c40dd81ba181c4f287a681bb0d8c06e8bc50a8d03761b185470a7e0c6c08e826709fa1434186871d04b2358c0c081690596033c06a81631612293c301801d01ba0f14709887b0389047608e85050a8d04762a38363061a358c0c28545063617a427e811d003a18ac19c8297078a17c41ab84d2823b151c2e9836309fa1abc2868cbd0e3a0c340c285450636180c26b815d018e0474384855b103e1f1417085cc8c57047c0678150823b2dfc935816b0239151e2a385d28c07259c1b242e18f8a0b8443289e28c030f3440784871c2517e62a2846b202917de3478e608be319746208217005917a606a80768ba71b4474d8a6f1c9a174c40f885d0685174e38086d50d6a174c4f845db84f20a1e18d8286879725ac45d828480ab0b2c02a92dc86c70a3412185da84df0c3c339888d06ca09bc1b142978c7e0c3c0c3829706ca1a2c1e545e1a04a174482745db8bc2176c30187010e1633822f2c1ad17f517862ed860713c9176e14686d11d36141409a45d3835a19da2e6ca931eb22a0a2e5c281136517068f48ecc864726c4191441f872a1332171c2e305c2107a171ca7505c62972193ccb9064e1e9a2cfc1e30b810c9e049850d15ca141419385cb14de167a2e5ca6f0105167e04983a70e021c24440834313a21eb42cf45c180ca4b6a2dec97f07a1167e0d6807520390c9e1938e6f1c990c9e04987fd0a0a0c9a2cbc06509490c9e14683270126165c193838305c229bc3848b0b160225e44f68395019206b43f988688b2f1c245e74383851a3932193c09307060c9c3848596864f024c1c18a6f0e121c0463b8c4713a2294c1ca832687070a341c1870916ca2a0c56c8a7e8b2f318c2cd89bc8b2b0a3409a43a9802a0ea21c2c63d070915ee26c889884a3167c12843fd8db6084404a86df0682078c7f9872103de07c41fe81cf0d1e1b6419288a50bb105d685d817483330a340cc456b8dba2df2269cd6315bd108e3028a5885b30b6454743cb954a) (q (ReplayFast.packedGroup 6 0xcc05780ef1f3a121c08d806900ce021c6b192bd0a7615a2077c0af0066060403285d301de08666aa817390521d1a077c06503de07ec0c0831b04f209dc0b984871aaa05ac038c071161227e4034870701de17c20b9d207241619a490640af806602bc0018373029605cc0f2c3b303ca07ec0f781f5019645c48cc88bd243907967d385c50ba23e940f88f6a82e74a8c3d7872701563e840f781f5232a370c8b6414b8302355409ac87b00ce1d1a097c82b1aa900ce05580af03ca0dcc1de8065000604d404a848b1f9a08643aa84ff069604bc0b9856f00ca00840c082790066043c792809d029604f609e8ef484331eac1798bc91eea07c47e5414b81aa019401087070236060479d814b257a14ec2b1414b9a820c6c13c82770296020419982ab0822087c0f88f8502723dd209ac0210e0e04d20f2c0210e0e0ef4032811b00061fe208dc1810636121c08d41b389d200ca09ac181016f0c6c08d40af800604cc1de806501563f0a001c133030204d4001403381f202dc0098b568007028c04d80a722b2405c0338b09090e122c8aa915f06e602bc3d8873500c2000c01987dd225e07a489a40af877e02bc89a81f122b904d60c0831b140d04ce0c0831b00da120c08dca07161103f628a856281df03f44d780fd059d02f6034808b1496129a02ac0ef06760a3419a850f14de061c02a8023002201b46b184eb039a02f408d8b8d0c7e0c9c3bf411b89d6022c0368067004a0044035802124f221ac2cf863f07561294193844311c102f6045806d00d6097c4358b8c80ab061c53780ef067a0cec19a826300aa097c6a18b8d017a21ec2c040bd971a11fc04c405584c6143c077833d06760a3419a80211612141402a881708f628e457d8afd036602f43658599058502f61d3800b0c4204d421a405581de141419e8b0904c6061c537850f06760a3419a802100aa2e3432c848b05e2134c286853d0a6a020c512811b00160d7431080bd224204cc821411b870a086202ac0ef0a0a0cf40c38a6f0a1e0a3419a86ed0c7a18fc0f2850d00aa046a131c18701de0cf419d840b0dda097c1318b08881703bc19e840b030e350c19d8b0f0b02120c04c440b830e29bc28780ef067a0cec146833516122c3c2828483084e1214709850d0236164c83a83a103ee086208dc021074e046c15681df890204d208dc02123fa02ac89e40bd801604d405e40ef866a2a840968187167a1bbc37882770236077c0778b0905e22e34131cb0f04c50bc640b840a82370a340108069004601ac008806700da00642758639039a046c0f882f123ee21020efc33505a6492c45c81de866b0c3c19a812d049e3a6a0cbc923032d17a64fa816c877b2cac2e9850f0779177610485d59cfe25aa2e9cb2b1842143c59745cd8c361b622d3c27f065516362c8861305ba024a10fc0fb043d15b6033806d08e515367cf85319f461464799451b80422372226c44d07b60fa47a54197832e0a340e641498a7218fc0a48530870b209c1c28cc289e319bc8d6859d08d913060d684c0873b1a9c1ce44c1851a299a24ec5d51a210c061808c2a8933029c8a1446f88a6326a226d14f07c63d2206bc01301ad0e76321926286bb18840059146868f40ec77583e1207d0c2e23f866285b70e74049426ba3822f720eec63d06b902263e585f2809f4b1c05e403d804e004c0e64021851a008401e804f03b900f601081dd05b6223c1354021811213f401e802103c61b2c3098dcd03ba022404580250a1a0f3201ec1dd0042240401e8d7112650226185802103ba13ac83a808b01121982185c02112020c2a010c1dd093213ac2378d63030e11342828da70042004406f808b01121994033806910c2255447788a7068e20f224cc46f14de0774226802500420044011803d125a0734427850d118637043108499076e13f447d44998032019c03591cf209e08ac8be446f889a3a6a185c1dd007a0c2c499444d83ba022c0368067004a00840088023007a1b1c287888f1b5214042848919125a230c6e088fb075a24c42548497076e11bc4ad88d883bb0a340ee4403864a00ba1e1c6a7029d0b96381854c83bb0b9428781dd073729bc65d42e59d36223c0ee803d05b6143c537829f853e2d3497242c383c617ca14fc2e519e5098e241858083bb077465c839a83bb0b0c27e82c30a1a0f0c161818706ce0e6c24080f703ba1c74186817704ee098c0498055038e06e4260838084c72c2413b831b0d4e190c0a78a3924d2098c70985bb090607c40fd804283bb0b0c1cd83c303ba024c0d2818706ce14143688bcd0e02174a0eec2c3078603dc0ee839b0a0a061c1b386b10da22f3438087091d3e17344a589d11a02329c2578e5d053e2b2a1e1c03d15ca0e6a025c07d0026012c17f42198b26086405d439b87360f0c4478cba878700f41cd89110a1e0b0a1cdc2c309fa0e6a197c32f18890e6e1cd850d05850e6e161834b0572143c0c382eb06ce1e343db84030d4e03dc282839b0786108636d863d17a50e6e287850501ee061c1b384990736307c5288ca5156e273c6858cff188a31d45d086b9076e0e348828281247223dc3e485510b1616343c8842108990e6e3818c231952340c63c8c4908520e6a24cc50f030e0d9c0ee83c3914a0f0c4528d0b18462aec6548d0318f22e9468484291bc217fc25782810b16) (ReplayFast.packedGroup 6 0x4654138851511461ee41368060828b03f40a291328267046c84190cb0162464407e91330882047c8ca8133231e04f446a81d3232e051623e8579094d050e0cd883a827b03f408691328267047c8ca844101fa44cc20389d6823f03f409e913281fb04cc0eb814f028e03f40978e351c6e11ec0ac880f06fe005c014847b0232047c23286f3028617f4561807c823f11ec08c880d00fe3484650411988ce099404040fd825e464c08f918f06e203f408d9083220e146408c874f0ea64ba40a28cb50882111c81080a31ed6041450892bf219610240b992c0828f464408f918f01fa046c84180a301523dac8c3810503f6432c8cc80b107b6074a08fc11f07ae38d471b80a9013a028c8c390211ed601042318d210fda06da08fc11f014604147b5411f823e101c04e902108c6064463f84fd095503f68cb8147232203f40aa919501220f7c0a5919882ab465c10889b681fb465c09980fd042211f42ba84a308c6053a07ec211025e464c0a3919106e6463c07e83bb02aa04cc05180a9230e22840f240fd843208440979193028e46441b987a901fa05562ba813281fb1edc097919302aa465423e84a3088203f420d41558f6e055210cc147232204bc8c9811b2106136427483b90336432a108c13303af103408f415581fa28020a3c133090e15d49a2412f825e44cc0a7815508ae4654097814682ab04bc89981550265066e94c918882ab04bc0aa9132825f04bc81081d708f2115c0cd41d7827a46520eac51517fd04be086812e83a7243426e87490f6220ea0deca2b226506ce24884950ba5066e2bf84a68323136486583f72322246c22c4173901a3a5426d415588f2028c2cb8f6a829f0274810414b83f602b48c34147815644ca09ec0a7021a3daa09ac0a7232904ce0559194825f026c7b5412188c6026c810411f81463daa08dc10b1ed60424051913281df36546c986f281d710b431f84e50c020a5c44e868b0a5e11fc46982aa81cf08b416240d982aa081c0ea40bd8c8a1a6436d868f0d2e1a6c36e86e501d607045e8865b010e02f401780e708a2094c0fd848c817b1a6c34786df047608441a083fd0eb902de3538420815f081c2188520811f340c3818cfe810f1a9c2df86e10d4501c60108a5a80cb25ec0648b0c807700841718a8d162a0b7c5dc403589a20eb2019c021179e33ca001c18104ee000c1eb803300ca00ec0fd803509323d1a01ac18104ee000c1eb803300421c1c08d803b03f6019401a9155014e3d2a01ac03b03f6060413c831b06ca05ac01081b3021e036400183d704ee00cc383811b026a2b540328387026607dc03883e122be00d42a2809b0666405a038c03b03f6060413c831b06ca05ac01081b3021e0364383800307ae09dc019811b026a2b540328387026607c402181f71eaa3d347a08f431e2a00d41b9818d11b617442208545029e1d7c40c88e500a21edc796846b005610747708b950c521d9a01dc065030201c401d914680e309dc0c0800307ae00cc03280710236052c18d808f010e0f8c1ef8f4e810f45541f58f4a807709dc0c0800307ae00cc03280710236052c0c88f5303de07d4082810b007644dc89890c520fe1d648a64071830200643838021228d019613b8181026601940fd81ef00e2021c057848b025e05cc40d8b090d920c343498de30ac502be0c080650636023e1b2803b84ee000c0c083d70066018c0fd8071010e07d413c81330fbe023c04a81ef015e02dc05e82ff25be0c6c08588c50a8a041407784cb06061dcc005811f0de63ae46c98ec31b7e38b47248e651dae0dcc2e880b100761db208fc3d700161b9c235863f126a047c57288a4823f49140de925081df025496f827725ba149c1c0855f0e9a376c28985f90df502f618d810b030209dc13c813300060f5c03181fb03ea01c43ef808f012a00cc05780b7118a047c09080bd08d6190c1b2874d0ee600840058768817b0c6c13b82790266000c1eb806303f607d403887df011e02540c081ef015e02dc08f80bd06c9030e8708a29028d02f62a2831b0bee0a545bf40b78216060418d8267257e1bb437186e90a8614fc291925906ca0c0405b80270052047c0618b8d0b461a8c2738562816f02344c183030c6d02be0c0831b0216074a047c181016e021e085887480e3000c1eb81ef03f609dc0c0831b04f2121c6aa816b02e601c2032c1811aaa04d4032811b1ac6089a032c2770302000c1eb8033010e08cc0fb8275026609e403280af1a5a023c01a40af810e000c13b818107ae00cc1198ad51aaa09d428b854511ca11ac04e8346806b0e9c30d85b51b9200d457e88a4810f35540b58279004206cc051834b0302000c13b83d700663554010870710f605ac584810f010e036406a80cf04f202ac7e68fbb1a8202bc05e8f7503e20bf42f38257033624041e485130a7e0ccc33640bd8ba2206404e813d1e7502be7dd802103d207dc7ba8fcb0bda172415f8b3503ae18241664087814602ac7924065a4323e9c1f0920c806711f4019830d0951000e0c0831b04ee000c1b2803382d6222c6b180bc800704cc0c080030066021c01083bd0e0e019408d8f4f1e9a3d2c1b9814b1eaa02bc7a981f703e23d0445e8f42815f19a45e485c50c161ebc06e87650c19021e019800303023d1c8a1806503f6174c8a3866904324522019c0030302))))) (q (q (q (ReplayFast.packedGroup 6 0xad2012c06f07720ef41d486e90dce01b41ab860700320f6c012435787721a9c35286a9055a01ac01082b585b22b92035ce1904563942012c06d07720ef41ee8023045639940fd8d2680474c5c71640199c4608ac72d401187721a9c35486ab004601ac008802500ce0eb415a81cd00320d5c0368d6a86af0ee435486a70dce1ba41ab83bd0d4a0ab438088f1071a238a036ce210456395a00cc2b50d520ee435386e700d61a24036863900320ef41d4884f10a6211c7fc8844856b0ea404583b9004a0f3435486a70dce1ba41ab8019077a1bac15a84a503ee07d454543bf974a2e843278b9c8743025404b86890dce205c1d043bb857a4ae21dcc50d26090ebe0538d2e81131ba435386a90dce02240458357094902263448685102e02221d5c6a50cb6229476b43a98d4a0e9627e8e9a873f0e7c329864d19e90936672824d19cd03d607a89c8873f0e7c67643a1961e18ca1c3c3eb1d550dee6918d390ba23532078c0f122e50d3e0e3837a869b33cc4e788710a15018652192aa80b7016c030431183f60da205cc31b01724af20f2c003050d015e02b81e4859f0c44167834d069e44ea02dc05b0b8e17148d343859e223c1437e8f0c839307241c2808e8393143c0e48c98870b1c2464c4381964216320a9d2fb02a62eba1bdc3a5012504ce3be896b018e15143ca831b073a490c0c2845b08060f2a05ec53d017a04ca1bcc70116d90dc63688e9b09fa1c24240802117061b5209dc37113f6143c09d437193fa1c244fd435d8d121a9c6d143598b221a9c365861106b200641b8835d0b721b840f189131b9a0f0459043718afa0d761fc835c86b31844010835d07fe0d6490b435d8b2218447194359804210140538fa48617196c185847f116e1cda057c71b0faa044c0578abc86a7032431643478c260e821a0c8ad021d0cf6382827c86671c0c13e4317851a143c742427d972e33242878564832f065c55741e59ef23efc2e88fd082a7143c0f240e5853e0e4403840d382a62e847098185063614fc28284fd0a1a31d40728ca50ba6034c6628a9f018e287c0a8831702222e44353827d19e6147c9618e5482a714142868153000e39020a9ce13030a0c6c29f8c7501a6031c50f8151022213f42868ca50ba64ab4257831706660a143cb879b0f8e1efc8828c4524d6360c0a94333864a355218bc06f091e119c8ce8c4481a731d4069830c81cb048c07240d389fa32942578e131ac6034c5d08339066e28e457d8c450ba644143e187d5178a2c3c1658dbb0222054e662827d0a3d034e0698e410a1a001a069c0d30a0a31d2069c0d3053a0c940a98cc525961f0c3e6871b0f0a204c44b8bc510e229446798209016e34120a9c2ef1c26061418d80e502c6180a072c53f02a614bc28692ac81a7384c0c2853f129a008406984f318ea251c662900f0ac22d8c23c811110ae0c9458480e481a700844b587830f461dec38d87d5062e0c340c28503194a384c18d853f129a0c9419e833b050a204c51c8111040e31140a885df096a034c0938cc504fa356c6824317994a2dbc63a4303939e272c32789d2860301ec92142ff818e036217ec1cf0da90bce8f7914106a6476a178c45701010b9604b854685c70cec5a4426b8e4a09aa0ddc55b06f60f9c0dd42df8c821b6c4ed412189d60482151c2a31d090b3e8ec91ed06a644fa166cd570af632a2161ca2301ba287203fc07d00fe26c4160428f8e1e0b9213ac70f19a109c623084aa84db0f441e9802b06b1099638289c7019231b2131c705191508ee13c8a3a8467014c0cc422d8f8a2c7c95589a4844f023c01080dd0a3508664f480dd13dd084e3ed81cf1aed0846015865d2101079638780fc83af09fc54c4149889a052201ac3790069074e010894483830c5c6d241bd804e0ea20dbc5a5051d063e1eb818e833700845e74191842607dc24f41798b3603f20b9c27911620704335413b8e1e04965058125135a2d2a092c50116e21444284813b16b203f436b861502e62e1c3e487890c362e140928b8a82772dc428480fd0a22001c5358b591bb620dc36c8ac7170e1a4c348813b0f86395488292ab170a0ebc5af413b971e2dc407e84af16b21f3c7678e910b0a162c5bc8b85171204ec5e88e050c7a0e841c241738a222d6407e8e550b9a2e120acc159131a26ea0acc5fb0bfe26f20aac5e120a5053e6a4814b9d720f747564149a2ae454c1ee8f5281d703ac0a4414789de01d49794145804e4202032c06514cd03c68b5916e8197032c07841438d4e226a09ec6b9095e45fa09ac28d1c9504660a985df023104ce35386cc825f008445440d98a8a0c8403d80d902f10486011806b002201b40e686410c71047e01580170399046e5a18b390c9a2cfa07ed30d18bd02462b8887280c346cc92885d12479016e8da85c9247d00c602d813d1ed600c41ff813480b7047c8ca805b01fa06f202dc13d1ed600c423d8134806303f48998103027a432c8c8812f2326046c84180610062066c1dc403180c2046c8418f6b006204cc86580b1025e464c8c8837301fa44cc1eb809107c6466402d89b7232e243438f874103161edc20e86231196029404d9187204208dc840406180c23dac865919109ba465c09a81210289018608d90831ed600c409990cb016204bc8c9919101fa44cc8c788d503a6050c8cb84d9014e) (ReplayFast.packedGroup 6 0x46b400b85c30082343468f8d371a7a0204220814703e212746918d4d0422370c693801b0ebd051e1dc83bd07521a9c34486850d1a1a9435486ab0d1635242d485130aea15ac6a28d2f051603be304819a80830ee41d4803f07ee0ef435286a90082144c2bf80ef07d2028c70440ef8d520ea41dc86a50a2615fc077404187520ee48d685c3101e005c23d86e90dce07c48dc860f0c0e01f400880a3028e09dc1868185161225dc0b18040828f1a1434686eb0d4a0c7c4108cb905aa1ddc0c18df4808337c46f48d9b1032371201fc03900220ee41de86a70dd61aa40208ad504b6205c4b8847f114205fc94a836524ee25dc0b5888d02c6043c1648051007e35b468683dd1ad500fe35386a9252a0b2402883bd0d124ab4130818b007e34e405ac0a31bf900fe0a38d1f1a6e35146898d1706de00fc05a822a828f0f74077c0a31bf1010602087e50113053c02ec05d1bd634e202ec3db07c634da020cd791ada0f8c686403987721a9c34486850d4a07ec0f780330bde00e4020800b1af1010602082f080731a1434485ef07721a9c352800b07720ea437486eb0d4a1aa43738e2d1af2392475c8ec30fca06341b98ead007e09ba019c1ef03f600441dc83a90d121a1437586e7101e19bc23d91ad005617ac12d8971114204b4435888d23a9008e00c822507720ea437486e7004600cc02e81fb03de4afc01c8ecb00d70ee435386890d0a1a94437405d80660064011822507720ef40358d411d660f8c76581f100ba3a32019c019004608941dc83bd006601ac42182250032008c01985f503e20ebc02ec6a907520ee43528513044a0064011806b077a1ba435386ab00420224811807d11d2004c0dd80ef1582160414f810306c6017426040ef8aee27aa044c2250032008c03583b9077a0ea435386890d0a1a9435486ab123a15240f2897100e20a7c01d85f3095e0e443e8822680d70ee41d486e90dce19bc424846d0102020c00b881507720ea435286a913e500ce1dc83a90dd21b9c4b492bf006600e6337884908d900ce0f781fb07721a9c34486850d4a17bc019800b1d7100ce0fd83b9077a0ea437486eb0d4a1aa437386ab07be3a4c289810b123a03bc0f282d7004b0edc28d402387720ef41d486e90d4e1aa43738d73004635ac1d3860708e635b41bb83e1075a011c686402387720ef41f283e71af207ec6864019803201bc11283b9077a0ea437486a70d521b9c0118033004a00e430383a700d601dc1c38d3680ef0fa41f28d4080d71a9c35483b90dd20ea4373806f044a00640118033004a00e430383a70cde17d412a83bd0d121a1437586a503de01ac0c782ad20ce0c9c08583c702e901ae11286e90dd61a9435486ab1d563aa4222826702160c9c4cc81471b1500e62fa83bd0dd21a9c35486e71d660f941f58ea700d634e2012c5f507720ef435386890d0a1a940b280251d4e0fa403b8d388067008c037803904f6059475c8033071202220b2c25500220ee41d486e90dce0592044c25507720ea437486a70d4a1b9c0f8862101124a54303847505d22b5213dc25500220ee41d486e90dce07ec75c81658c0e4a543e54039804601bc1dc83bd07521ba435386eb0d4a1aa437380391d963ae430383a71d5a0f9c1568d4904ce0c9a01cc02300de0ee41d486e90d4e1a9435486e70d5607ec01c847702ca35046978d3708920ab40e98327043b144c0f2891c82cb09541dc83bd07521ba434486a50d521b9c6eb866f093a18cc840802b102a09ec09bcac10a2500e603783b907521ba435386a90dce0e9c303809b1a71008e04d80228067095400883b90dd21a9c37586a90dce05940128eac80470ecc03783b907521ba437586a50d521b9c0198137004600e410e8d49004a07bc7568e4906de0634137c513021615d408280ef1da236fc058822b89ba1c7a10ec25500220ee437486a70dd61aa437381fb02cb09ec56a881708fe228494a812d05d225dc19c8475175a13540284137876609541dc83bd0dd21a9c35486e7026e07ec6a083d91a6e0e9c2398377075a005410e863115a904de1de86e90d4e1aa43738ecb1a920f640358eac806701bc1dc83bd0dd21a9c35486e70bea0f6c1ef80331d563504035c3a701ae179c02382d080670ee41de83db0bea0ecc03783a90dd21a9c34486850dd61a9435486ab004a34dc71081ef0a26042c2bf85ef1c7a362c0ab8df90b9204dc4b1402584aa00441dc86a70d121bac35486e7074e179c22891d5043a18cc1d0881712e22284446817f06c9006603783b9077a0ea437486a70d121a1435286a90dce00941d38607003200cc2fa83e300d601de0f7886e80d7349c1158d1e806701bc012806b00da1a9435386ab00ee33dc381803280ef008403681650dd20ee41d486e70d4e1aa41d3860700221a3437586a50d160d5c03b83c106da0c14575826f0a250f061dc86a70d52035c1d383bd0dd21a2c3898941075a218c212804715162ef456a40778d4e1aa41dc83a70dd21bac37383c108e60ddc1d680770a4a060c97743c187721ba434588b7136e14aa1abc6a50d520ea454f83b9077a1a9421183fa82cb1ba41dc83a90dce1a9c35483a707121a2437586a50d56475c31a82510c7210b4242805108262a7c0ba835707f6131c3e481651c950d5e35386a50d52319465b828b137e1472036c0210d4e)) (q (ReplayFast.packedGroup 6 0xe341de403f807e2f1465d403f807e0c6c65d403f8232008447e850d197600fc0364119804232ec044c1830a1a180c186853f012a05ac0b180890232384a107c69b0db6008410d8e528267191c29e813283af26c4093417da3fe47ec28c9118806b00d40be41d39e6e14647d8415982b20ef20e2c9a512ea075c4af419b976e0714287819a838b1c3c5da41bb858a25ac0d282fe83372edc3848bb8800b00141194199800a11ba0c7c0051bb10636002855283170014155417f800a2f4a0bec005033105e6002887e82eb001445a4165800a23920a7c0051125052e0028de6828f001441c4137800a0c52099c005253504be0028b90824f001437940f7800a1a8a077c00511a102e61c68b5c810f32e415a80b900e60a3418d80930a8a190c27a86d10e021c247258e9b17b20f0c2fb926924d62d945d1869b010e1b54099881e81cb2a1c4d18ea116d902e615a809309ea01cc14686d10172091430e80c721a61b5440f877d0e021c247258d7f168502e615a84f500e6165205ac6d10e162a9c0bc8e3a813f14e40054089800a2e445e9871d06360c340c282890172180c5a9933f0016135c2c0810b0bd101de12485d680e70a3412140718a0a0712037c09704e501b6002831b0e3a0c3427e853f03ca099c12c8ac1059605a499f8a4f01aa033c5e981270c9101ae002818506320c040398b370ed60d92032c31b10160f0a02ec64f0fb501062ff83bc807f001449a403b8a060ef201cc3910c0a1cb2019c493077900961c883bc80470c9416a401b86b203da005c333001500661ca85b1083d002e00c800b19890066287833d21dd002e380827c800b002c086800513aa008a005c00b000a29f2008c2af18e1002e00580111a6e00140528e708023101c00880051a561a9c35483a708c6027c68640118d4e1aa40088407074d00460028463013602946b0400b8d4e1a9435486ab0036002c00c8010803700143758da52609006614f8071072212841de40118d4e1a9435486ab053e01c41ca81d28017001473580a51a5d001637486a70dce1aac1d483b9077a004400d800b04b600642fa8025007212248328005006634dc03b87cb252a181c100823d023d00ce1d4800b077200e4244866f04b61ba4373803b0066165c303823710d500ee1dc81f500720ea40058489000a19bc1d9801900360ef437486a70d4a1aa437386ab08da00ec3f18e271d1a16a407782ac80770ee41d4800b007207d42448005004a006400883bd0dd21a9435483e51c7a388474385130216043408285811b1636c443d87591d3100e601280190bea01aa012c0190016006c1dc83bd07521a9c35482e703de34e402e83df074e350423188a10afe343404e8d1a803300640f88019003607bc6a44019801600641dc83bd07521a9c35286ab0072344401f8eb91d260084012827905860edc1138a3a804b0ee41de83a90d4a1aac012803a807f0ee435386a50c4100e6005801b003200441dc83a90dd21a9c35286a9007207ec6978d23004200fc13c8219057e0aec6898d3307aa21ec09b403f8042006c1dc83bd0d4e1a9435486ab025e0a7c03883911a6e035c384842f0042006c1d482bf0576344c4568d328073002c12d801b00220ee41de83a90d4e1a2434286a50d521aac2f790671a923924244802906ea22547568e93007209e407240399d260084005801907521a9c37586a512e208640bd82bf06ca22b46df400b8082006c1dc83bd0d52002c0f881e903de00e46a48d2f00ba00842f38256801701041dc83a90d4e1a2435286e7007e07ec032866f0c66002c1d5806d1d25019602083b90d4e1a94005803f03f6010400c86a70d4a1aac75c8ed71c923a4c2e8851b044e08ea01fc03f003601b4697403f8082006c1dc83a90dd21a94373808f007e13c41bd4041803600641dc83a90dd21a1435286e70b8601040fb81f103f634bc1ae8d4d1a3e348c337818d1b8634f43af8a91041e349c036803f0c0e212411b846d0422203a020c6890d0a17ac01c8f06807f006c1dc86a70d4a1aa401f40398dce1a241d483b90cde18cc00d86e90d4e1a9435481ef03d235346a48d1f039e00e4303803f874e0ab469b4039839e006c1d483b90cde34f435386a5109235d469b8d270b5218a4677401b803609e4011c6a51975006e00d83b907521b9c33786e90046181c424846d101e01bc35386ab023e0102011c3b900361a9c35483a7004646e401c86a70d520ee400d802323720ea40fb86a5055a0c9c10e8cb88073029c75540238d4e1aa41dc83a70036017c1de8d0f00460fac03b8eaa8047029c765401b80220ee400d802300722b5440b88a102fa02d201cc023014e3aca011c01b03e20ee41de83a90d4e1a9435486ab07c20f740118eab1d1a390c06b80210a2600fc07c8db9057e00e452b810903060a7c6c7836300c900fe0be80398146380a011c3b9077a0f741f0801b03ee17d400882690d4e1a9435486ab15aa192c40b9295013600fc13c8023053e04bc0388675163e2022011ce8708c6359200dc05f07720ef435386a900360e9c0118a8b08c6026c6bc40238d4e1aa41dc83a7077a0fac1f18eb308c6026c6b6401b80be01740a5401987720ef41d486a70d121a1435486ab044a006408f81f51e5607dc0f4906707a2022200cc22507720ea400c8023007200fc407866f07ee) (q (ReplayFast.packedGroup 6 0x3c1974133801e10a2098c00f052104be0078870824b003c727411d801e088a08ac00f250903ce00782ea81db003c65240eb801e3112072c00f139d03760078a5081b3003c52a40b9801e342a05ac00f189102ce0078ba48163003c6544093801e2d12043c00f174101fe0078ad080f7003c55d405d801e2d0201cc00f13a50076007801d17b223f2008c94b1db20e4428683bc8007003c146805d04f201fc03d88fd035a3a6c008850d077a0e440db87f10f4622bc1818003007e00740698039077d01ee007894b010e342c37b88a50c9641d45a086bb051a017413f8e9b030e004403d861304f201fc13484fd194a12bc5b787c90f860d443e7872310e6189c1d982310bda1f7c3928766810f1c0c0078e9b002201ec452864b20ea184c146805d1a12003c3278b4504fe13f428682cd19520ef42578b6f0f921f0c3e687910e461e1431282a7017206944be8c4880ff003c5288a4d0c9e295202cc00f00b101ee00788a50c9641d42c88613051a017413c80c701920c0c18d818100f6071c0fa81e919022d5a03dc61311fe13b4376864312c101760078abb00ba390203cc161106222b40b3814512a501c60b2882080470e7c126400f8ae60e5c3d38701001e073c038838300461b443848cbb06b6021c5a18b65034a1702007c07117b6003c1c180230da218f43848cbb00f204bc1ad80c90a6a2d0c520800a80f31b443848cbb016e2742038c70900e2021c0d2838300462d945a18e1f0f0a209417e800f17462f6c1c18023197202dc4e88be1181901c65ed800f0706008c1b8881f103a1df43e287cf0e122e8c140927b058a27440d282db0b1a0ef4680807901760e2427e85cf194e159c038407994a61e543688d0723960c941868cba80e714f40c5400f801e2b92038cd3f107e14fc31e8593069e047401581b9070203ac04940458a7a04ba01dca77134100a6433800a80470084039400f801e008416c400f801e037402283270052176c011402980e200a2011c029001e0114193854301ba0c841b8881f0fd6063c011802914da1e9c485803a808b069402280dd00520b7c0d2802300520d8c2408371103e1fac2d9838f077a140c1b1848106e2207c3f585ad0cfe1df414682a2808b0a340e782d906e2207c3f5877d042100a616c8bdb06e2207c3f58481001e037465c8023063a06942ed832680472204007c6d11976003c36f821a801f003c29c86dd01ba191c0eb8029004608743848c9e8053008c00785390dba0e0c14e82d906e2207c3ff87eb090203743238587168e35dc1c481a50c5e1c3409383190646066a011c701001e037401185390dba191c112870d0e16049409381332505008e16c8371103e1f140ad83bd1caa1acc00785390dba0e0c3be87eb103a120406e8647050225ac06380230b0e2d1c3868723071212b443681270632054a011c2d906e2207c0ad83bd0f8a39540078539043a037432386dd0da21c34093831902a614145e0400f843a0e0c16c8371103e1f5c3ca877d103a0ae422080dd0016008c0dd800f03fa12cc2c385890e021c344e68113050a1484198841d0f6e1e72007c38305b20dc440f877d00461e5406e81bb0016003c27b870913520b641c18371103e1e540898285064a037427b8aa10e1a066a007c2d906e2207c3be8383004625ac063800f0f8a056c1de800b1eb216943808c4f01e6060c087402380461c2c2828124801f042c007402385b20dc440f87c502b60ef40058f5906f1003e00782d902b60e0c10e8023005203742d28013075a10ac14e81de801f0b640118013004e0dc440f848101ba191c00784b9071204349438b81034a03b439d8a2502c60b4c0f781f30409008e02f800b02b60ef416c837110461e3c40f87eb090216940228389008e2d1c943807900560eb427b83f1070606bc10e815b077a0b6406e843903b60a4c0d28371103e1e543be881d01b225ac03d81a30b061a440fe89a70226008c142407b83b60ae41038abd0166044c4d383b50caa00c203cc2d909020dc440f87eb168e1f140ad83bd00163d6410e80dd132e0dc4411878f0902191c2a084b7005a0fd4247856c808b0b641b8881f0f8a056c1de800b1eb208741c1877d0fd6120406e864700f2069402281b51aee0b140078b6880f3037405a807b0256037416c82b909020dc440f877d0706056c1de821d00f6089c03c87c500163d6432386d100fe06740ff80b10526169408285f10c4102c6103800b053a0dc440f8795001e039203fc2d902b6037403d807906e2207c3e283bd1eb20e0c3be87eb09020ae43238225058201fc378813103e600c40c980b1237e421c888838b07260742058c73925f22d1c3af85ab07262a4438c820d12d604540588105217904c684a912103fe078c0ed810d09e2003c8a3920b02622622113c1ef03f600c48b89201212a44840c981af0716074605981d0816b0e0c14e82d90902089c2a2853d0a8202d2113c0dd02b608743238e8105b20dc440f87c5077a002c7ac86d11d6212dc12e400f8a8249cc00740e58e02039210ec6d1043a32ea102c20523c204340549146843b1b6c10dc0dd02661e9a10cc31b0a8a062a06ec0dd0685084e295800a81bb32e406e848100420dc440f885d070507f635981fc8423216c109418389fa0ad42408021030613dc14680b483071b440c08a9c8233) (ReplayFast.packedGroup 6 0x252c104800b0baa0c941b2400b8636008404440079976190c0228087017a03741468e41005e3a7c072800b00421434003806b0ef1001e65d818700ba039406e8e9f017213f4003400b8c86011404380bd01ba14f4017896b0ef61c6c01c80ed00d600a40d181bb129613e4005406b8e3612c408980af020d00e60178dd2803b00641468e410a7a32ec74f816509fa00740728039010e01140ba863f025e004201cc01d01da39041408a6f02b500760b28e41005e01ac18d801d001e061410c80dd025e021c4a5820901ce35ec2ea4019851a32ec74d8a6f19763a6c08e867f0cfa390400c802f1d3e03ac01c81a5054e1e0c3d1824b099900e67208cbb0072023c2c5894b016e02ec47a808501c500e665d8e4112b2372427686ef025a00e4696850d01a6038e4a880e2823b390465d8e9b030e047465d80b901d63a7c27e802f01da143408c813c823b0a0413f808706ce017200cccbb1d3600bc74f80eb02ca04740a3828d1c8204bc00c87f30761051e65d8a6f1d35050e2df80bb0b0616444a587450802023a014c5930db6073c014882704c20a5c0cf814282574aac4758126803b05e400e4127840a010412140d986360362090c08302fa08942a640a583060442029c0830a9a089c01ad2092236146490240059bb616dc01a8615000900d6029828d0c8e142436140059bb616dc02980210a2e1b1c002869f028d00160108ddb0b6e07b40c7828d0a2e1b1c0028121006a06d40c88127029e2bcc2ed90cd159a1e9414b809f014a153201ac0530d8e00d2093c005067e0a3409080211bb607b40c78517036a06440df8af30732094411c81270a8a027c22f884b0256057a052c09b014a40ba0afc50f0042227414b815f0312070a002cddb0b6e07b401085170d8e0704350800505660c640c58432838721340418715059e0bcc11385308383376c2db80530042145c36381478a12051a0d5c1c90aa2152a0d3c1a7043a08c47d041a7849a3e920c1c1831f36089c8fc4183846608947ce41438346050a00cc395054e1fcc3c187a3003105ae08c844e818f031c74e4169a25a493c28c924682a33c2c859821d215104de29885191ea23e1c7bb889f1f5904967e185191f91048e8ad91590a324402088d1fd1f4208ac903410785f6252a07ac2052471038e07580e5024a261c06e40b383d244340db800a805b009c01585a1005900fe74d8137016632ec19a803e805b00b410b83490c72121421b40b3816618fc00e40d9836e049a059c5db1975020e12d920e80f7048c0db81da80db03d44e0403f94de1434036403990f605ac0c3803908fa120c14681e500f602cc01f860280f7025c37786f1061e068431b89e70e9a252c04181510042409c0e1903c807305ac171888d16fe0a1c1928549007206ec083804f02620bdc13e40398a920c940b58b7f0382041c03d803901621414006407b820e4b84017850500f63a7a059c50f0dbe0c3c1ad895710f622340e384830aba143c14685051c9602cc13f81068167143c0f2854901c6036401c8e9d06a60d140d680b302c9038e146850f03ca1524381804f1d3e03b40ad834501670e7457e8145082e252a01fc02102d2392a003c131065a001c0178153035e01ec2a485811c9600fc13d84c5095e142c26481310e0606943e1815b0e361c8c94482f503b2160c08882071296076c31e80bb049214dc1a3830a80f7054c02c87031c9612bc2e580870992056c3e1882d0e361bfc17a81d90c96081c0c1400d82a603640598e9d050612bc65d802f051a143403d84c90a161f0c3e681ad0356069c38d87cf0e461e1427084df1afe038c1028237077600348e5858e82a30544027427d89e63a7a13dc70301d909ce4f3801706ee21420b4c325005e0d6c02a894b25c217740984151a5c201d40a24129a156428c11990b080cf086c1089091235a423a017c50f051a392c01780670192013a063c07b019200e2033c5051d3d00be06392430bb614fc0c281e50b020c6c0a8802f09fa05a2017c1110db61a3c09489f5005e4cfc19d802100ce49dc9818e9682d3031c921853f030a07942c085db0a0a05fc23392bf02d200840bb80550e3a134c287800310f105a606392430a7e06140f285810bb605fc23392bf02d106c67e781b11e7d09be133915522ba08747a7426784ce089c1188f5284cf3d2c111915684bb3c5411390c284b7485428c911c84ab06b4970424d844e485a125c50d0231092604f81cf03b509161f783bc84870fb41de423d87e60ef211dc3f5077908de1da83bc84670f641de423187be0ef2115c3dd0779089e1f083bc844b0f9c1de422387d60ef210ec3e30779086e1f283bc84230f6c1de420f87d20ef2106c497077908161db83bc83ff18141de41fd8a2a130a0f4c5150879078e28a8a2483bf145496e412b8a2a04aa005c52d0015076e297800a83af14cc00541d1884a002a0e7c42d0015071e2ac800a8377155c00541238246002a0dcc4bf001506de29d800a835f14d400541a38976002a0cec6dd001501be31f806e80cf1b7c107404b80ce012a0cdc63f05c9064e20788a0831f1b1c14a418b8632092a025c04b0105060e29b894a829305241de407f8536168c07b403f850209fc03f400f801e00fa0b2c00f11f9041e007810682b7003c1a640d3801e034a0a9c00f0599023e007808e828b)))) (q (q (ReplayFast.packedGroup 6 0x1cac42580f92526079c01880cb109a271c4b180f0806300241a5802d02b2030c080402d861234c4283928d05761d8c3ab80f2802f000c480828d127a1b5c30d814b01ae1cac016807e802b12a400484ab0026117c00a802108a2118c120847d13c2076c14c854c802b000c6ed85f5004212ac009845108c6117c1c48241127a123c004805f24de07ec062810b008e01740c9823b0fea12a44f08901111e07cc1d687b300de213401884d5002a08b44ae4013800609042558009002612a404b801706d6180c0fd8dda802f0c641764013800624043078013048212ac00486f108a6027c30181e324fa00840034013848212ac00480130dde1154301927d0042278400381da8027004c16340158eb608a403685d1124e270a009c003048212ac004828d127a119449284a924fa025c23d89e103b605b40038acd0042033403e806f002a004c00b81e70536021c10085a30dae03dc016c50103f9009e146893d002a009c06f402ba11e042489f4029835a291497a89ec80130604004401b8d6e1ae40e44019850209fc5694011927a0782004c01900360214255800306360dac00d802b03ea006421d80850022010c280828d00420d9412c893d120209e40fb81e516ae1b6406786930d220024476933b149e03ec0ee80e90e86052400f80a31f6600e47e54009851a1bb40db8141005a065c2dc8029001218d408f80b2805b24f486d8af3100e09bc05181b1005a08c4022402d81163ef2008c00306360dac00c802b0876006c0fa836504b224f4480827903ee376c36c81a70d221b14021802d100e0042016c0a5032e19bc1e98d110c7603ec3a6402b86360dac13c800300320c6c1b2836b04b200ac95f810b143e055c0a680bf120207ec37681b700d202646ed80630e9a293c08b80fb005a0d52029c00314061b62015c003003624f4480802b0c36223c024c2570bce06f2015c0490036006404284ab06360d941b5802b127a0e9c029806500e2028c89e4071844a0162032cf47013a3baa02cc8c91f41014e00181e50a0200845ab80ff00a6016403280a3027d01961b08ef480b30084042828d044a086c0508ee11dc63be477b8edd03e215c477282bf0f75014e02980a70415014e7d980a322a1012600d801906360d9401580438006004c18d83650a020354087808d049e22b2015c003010234b400980170092240404284ab00560084052850107a100ae00185010681006e28880028033000c28880030bb62b242a2831b06d60d94146893d0a1e14940f28065015e0254120816309ae4af4085801b003207dc0e6811f0e56010a00cc00303ca0c6c1b280af02c6151495e801b09ae042c2878241012a01644808ac906d624f400c81f1110e00ac2f3804383aa00a200dc545033a036422e81da8033000c2a2831b06ca02bc26b810b02c64af44808501012a0f4c287824103ca176c1b5801b08b6117400c8071035606a421f85d10aa9006e001854506360d9405784d70216058c95e89010a0202541e98ac902ce143c12081e506d609642ed821f0086014c401846b0032024c00d80a3024502be001850f01de016418d86028127024c05381d281270894119808b9f72146479c40598006079418d836506d609642ed8ac90a1e087c07785250a8a00843638ddb02ee07dc0f881fb052a145c40180930116077c968805908d61174090408b8116074410981b90bc5024e18d836b02ee0d9412c8a4b00d20262047c07b0216041457b82a1056102264808002810f000c2e6861b0d220e8a042c50f000501ee18b800280e7153c07a406b9e06089c847405d8a02000a02cd2d108ce12aa02ac0030d1e1b62027c9bd12da1cb44c0403d804e00f412b403f91120da201cc2111f75007e00f8223043608c47d7401f803e3edc1198fbe806b48f41158fca805300a401a8039007e083c022c1251e7500fe9148519224d00e6111821b03a500d601a822304363ed201acfc9041e48b2014c1b1155a08940b4401f844a089c9134007800e05f200ed27d1776029200dcf851eea3c9409c8f3a803300647da8fc904663ef200cc019044a089c9124019a45a08ac91d40119f3a069c9058223240d003e1e880a4801b1c14598400b83922c8c2a78b38800f15341158034800724e409a8e9b0736002c0038703022a32ec0018e9f009e04c4970830f001a02d41ce807302ca06b4008400d800e3a7c381839b074a02c425792e10006013c65d802f0a1a00cc26490f302d5002e74d84fd0016001c65d8e9b0e0629bc9708003053a031c0278e9f050202c428592cb035a1f0c03581648017001c65d8e9b00161c0c53792e1030e00840498003053a031c0278e9f05020bbc0d784fd0a1a02c40a9800d095e152428584c90b0206940d687c90f86123c0b2878f0f22007c2c1816b016a190c0a18dc90b760e2409985f50485002e003870300060a7474f8e9b009e031c93d87830f4613f45b78058800732ec2ed8cbb0636001c0058e9b005e02dc6b18da5025a079448e894b09fa143413b8003064a123c93b85d902fe0e740ae8b0f1d3e051438181190162133c09587c9011e1e4400d844b00f60222005c00b1d3600fc0b28cbb0636001c017800f05521434044878103fe01543c48d771295002e12a8164800f3a6c00c8cbb005e0a34720801d017a190c06e8045010e001c05b831b030a) (q (ReplayFast.packedGroup 6 0x224004807b001603f44da80170c3617343568015002600bc26787c30f9e00d408780e1006e0cac0d28048806f0014042808900f61a0413f8b11048e138a01ac003127a140406880170c360054009800901120a344bf83d10156099a017c08900120a3449e83890436089400f85bd1e1d005600180d1002e186c042893d01fa002c2808005011200241468015004225fc01383d104ae069401583890232021c2558c371872010401a402b8006002404289b5127a03f40058501000a022403d84cf06561f2413f878f16222c8c0938b24802f000c042893d01fa140404480168043000c08784190a02022400e815121663c2c2ce820f21410076001800501a21b6434a80770a0205840428089051a001c12084ab061e0c1c19b80f903320dac03c83d515fa00f200ac0030a02042c0018085127a03f40688089002a186c00bc0170041005602f80d1010a022400e87c9002a1e3c0108c8b19aa00bc102838904890076042893d01fa002c26784c907120094257802f19090056042893d01fa002c04487c90f1e19c402090b3047608f42558389004a08140438c848027000c0858501000a24f4042807b0026005436c8691003a00bc1c4802b041a00cc07e84cf0f9a1e1401b85bb034a07d4153836b061e35ba01bc643097900ae00185010216041400780130112005400e802f0b3a00240688969000202140158c8b19aa081404e90788057000c009801d005e0e2436c8691000a002403d893d036600ac58989a9189630b4018c27f0c863b1c195402f80061b6434880530b7207d412f402b800606cc009801d0db21ab43488005127a02241c4859d004613ec6138b0b20b6190c15f85bb03d64212011c023040a126a011d2390ae241e200ec0030db21ab4068893d010a022400e802300420e240e5802b18c6339c19480f480570014004807b127a1c145298b4318ee27440d685a68047034400e80210396285400186d90d5a24f43158b6f004a1f0c85290770f9e08c40484021800a0214004807b127a03f44da8b25199e322c2f28a36803b24f40428089041a03f400bc70319ae3344647802500c10056001848f001203444b48105000a021436b861b03f60c440f9836b1a86097c98e830f002a11dc1478003001203444b4848f03f6097c6a180050dae186c188810503e64c741b5830f002a11dc04285010f6a02243a683d30216003c009812903f224f419487ad20ee023c2b88c8a802b0a3449e814b05c1003e00780150027004c00540158006003c0858501011241cc00a909503f602a4845401580ce08c4846859d211d003e0018105021614040428089001e001c8d6830f06d649f40fd81ef1142032c0e48a2f127a0224004807b04ca002a007c00901a225a417c9142800b000c0048021049e187c0038017001e00148a1805912d20be2002c003000a187c12780070042005c74785010d8e02140448009021a05ec00e811107a20df40c6837f0f4a020c0eb400f8006005c30f824f000e00840688279021a03048ee40058006187c12780070042005c747888f001224f41d3800f06322b3406882790c8e11a4086800504a5003e00a800f0e1e002a00ac0030c3e093c0038021002e1404044859d240e0e240078ddb0bea223c004807b051a24f427d80c90029005e001800f0016187c009c20d002500560278964801f000c007861f049e001c6ed80212122005484682251e0607ec056908a802b000c30f824f000e008400790910a02223c6ed8089001224f42ce83a700d604340fd82e101a2350c12f8272801f000c30f824f000e223c0108009051a24f44bf805100061444280808900120a3449e897f0216003a009c7050023002403d893d18ee03244e8400b805e002403d893d01fa03244da4007801200442bf927f09520434084847b0016001c78690ab045600e4851400b802215fc004807b0cbe032471289b4800f000c008857f095211fc23d810902060434280927f000e3c0c0108037002d001e00180150026186c008857f021a042420c84a908fe12ac480893d00f608ac0058021000e425c0cd82b700460a9447981ad050204ea005c003002a08ac009861b002215fc2548097001204240818501120224f401b800b006200ac84c8039a5ee026c000403180f609fc49e82a5176500ae15e82bb20b21d4482a400b848e002c3828205162d005600180110afe12a423f847b0212040c255890102de00ac82d90af004200dc550909b03361bf415e811a8027000c008857f095211fc23c847b0212040c0868501095649fc4808ddb006e2a840cd826b0026005400b803100820874005905b057a426a018d0b9213a2b9c11086fd1945005e7848efd070a3c1415e8b7a802b005400b821d1e220e142e28d00802f42e484e8ae7062500568539089213642bc31486fd1a0d004e781908f043a4252003c003002215fc004927f095212ac120847b08f22b3422f809f03c6001a008c08500060024255824100260e24138845f08c6114400a8603006e1b9418c836924fa183c25488a113c2025c03781a11202076c00b86d90d2200c42dd819503ea004402b873321fa146401c821d2216171c895403981360552008c0030db21b1435681c9035612cc00892390fce1f0c3ea87cf24aa4adc270813701c2087406d8471166500c600186d90d8a0024146893d01ae) (ReplayFast.packedGroup 5 0x1c3c00a400f80060014004807b0c36021c029899b18622c140d28bfa801b24f40428bb2800f24f40428bb30006005428080890012001c00686d90d5a003c38789c3135201cc4e8400f80060054003800d0db21ab42808005011201ec195827f0e1e2d0c59a807316250036001800500f617d430d800f01920cac3f9867f04fe16bc006400f8006186c2fa8501127a0224004870f1386004c01d4007800600540688501000a24f4044800900f60a34003800f0bea186c4b18013099e4aac01d82a10389004e3e487c30f121e3c3e78013095e1af4102824309be08341e740139352286c4d2400f8006001c0d280850112002403d86d90d22003c15084cf002e1f24013878f00be042c009824504760ecc0ac85bb00a6381412f82710cb607bc02d90b50cce270a007c00300aa14040028089127a003c013820104ae007413685e70149001e0d2807b0192001c007801b002e009a00dc00300f6032400382a50d0222bc3e687850cf61f0c00a80d1000a022430d870f00522cb2003c00300f622bc3e4878f0f86032400a80d10a0200140448021003e19e4356801b0db21734003820d005233d2003c5f5034a005411d805f0046001c0b890c0800f000c2808005010a03fc0b090a1082a001c255846708ca38c2011c00301a21404002808900120a3449e834b01ae1cac425803f021e07c40b088ad11d200b2010c00300f603240d28015010a0384010802f0db21a44013810b004616ec029827102e241ea011c00300f622bc3e48789002a03442808089004600d2013c00501120024087802704ad00d60e481cb14360132017c00301c201ec45787c90e521e3c3c481a5002a03442808005011200242fa861b0476017c0878027007e09a401181c90396286c33a86511929008e3e18005010a022403d84af042a1c3c0144021800601ec0d2801501a20014044800900260834087802704ae186c3828a53035a33d200fc00300f622bc3e187cf002a140449e808900120a3400f802100260834087897f07a209742b8873d03950086001807b019206940428009051a24f401786d90d2200842dd80530c8609c44a8905c8043000c03d88af0f861f3c00a80d10a02008c257802109c500be001807b115e1f0c3e787c90f1e005406885010bea186c017401f800601ec45787c30f9e1f243c780c9034a0054068850101fe005c2fa861b003e00be121802100471c3c0e54021811201ec25784e1040a153c52481ad19d5007e001807b115e1f0c3e780c9002a1404044820d0396008c25783c4802f000c07f81050a020014044893d0402095c010826d0bce007a00ac00301a21404002893d010a))) (q (ReplayFast.packedGroup 3 0x1e2450d8127041a3342007c003001a1404002808900f62d0c6808cf5194e09fc35f80250c3100360018005001201ec30d85cd0d2200341c4800f002227445a18031188d00460018501011200342ce861b000e0424042870f0016335c6478041040a42b2007c0030a020224006859d0712186c003810d000a24f422090db04ae069400780330e1e00aa007c085088212ac0038109021a338400881b302a1003600185cd0d221a540b9861b000e04342808005010a0224004807b037a014c00789230b72069408c82030dde08d41af830500320cac29440078006140400a80070712003408c802500261c140078cf48027) (q (ReplayFast.packedGroup 2 0x44382800b136a2c9451b800104fe01d42858c39034a0b72008c08504c5003e0018501010a003c117800f001a12bc3828005010a022403d800b199e2c9466a84c925ea1f0a007c703001b000c2808085001a003c00980150022009413a4015810a08fa008d2ab00221f22009c08501121c3c66b40118f1e) (ReplayFast.packedGroup 1 0x10566000a000c0030a22021449e8bb3001a1c0c001800f0b9a1a4430d8173000e0024025800d02121404002808500f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36912 : (runProg 6 (evenMask 217) (s36912,get4 s36912 0) p36912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h64 h76 h84 h92 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s36912 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,Z6923,(R u1 Z5 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5239,(R Z7746 u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1850,(R Z5686 u127 127),Z1850,Z1850⟩,⟨Z2674,Z6328,Z2674,Z2674⟩⟩,⟨⟨(R Z296 u72 72),Z4364,Z7081,(R Z296 u72 72)⟩,⟨(R u57 Z1242 57),Z5371,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),Z5794,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6528,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4612 u120 120),Z7302,(R u76 Z577 76)⟩,⟨Z1485,(R Z5461 u120 120),Z1485,Z1485⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5867 u120 120) u127 127),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6733,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4976 u120 120),Z7571,(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),Z5564,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u128 128),Z6112,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3568,Z6822,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R Z6961 u92 92),(R u65 Z28 65)⟩,⟨Z1074,(R Z5282 u120 120),Z7795,Z1074⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5706 u120 120) u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R Z2713 u120 120),Z6370,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u8 (R u7 Z338 7) 8),(R Z4420 u127 127),Z7147,(R u8 (R u7 Z338 7) 8)⟩,⟨Z1302,Z5404,Z1302,Z1302⟩,⟨Z2067,Z5812,Z2067,Z2067⟩,⟨(R u121 Z2963 121),Z6592,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,(R Z4664 u120 120),(R Z7360 u92 92),Z632⟩,⟨(R u126 Z1546 126),Z5488,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5976,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3324,Z6757,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z856 65),(R Z5018 u120 120),Z7605,(R u65 Z856 65)⟩,⟨Z1754,(R Z5584 u120 120),Z1754,Z1754⟩,⟨(R u121 Z2551 121),Z6180,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,(R Z6843 u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4200,(R Z6998 u92 92),(R u65 Z62 65)⟩,⟨Z1116,(R Z5302 u127 127),Z7830,Z1116⟩,⟨Z1924,(R Z5746 u127 127),Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z6428,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4490,Z7194,(R u65 Z430 65)⟩,⟨Z1351,Z5420,Z1351,Z1351⟩,⟨(R u121 Z2128 121),Z5833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z6664,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z685,(R Z4706 u127 127),(R Z7447 u92 92),Z685⟩,⟨(R Z1601 u127 127),(R Z5506 u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2391 126),Z6010,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,Z6779,Z3424,Z3424⟩⟩,⟨⟨(R u84 Z903 84),Z5047,(R Z7645 u92 92),(R u84 Z903 84)⟩,⟨Z1794,Z5634,Z1794,Z1794⟩,⟨Z2612,Z6228,Z2612,Z2612⟩,⟨Z3675,Z6868,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z4308,Z7054,(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1171 71),Z5322,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1962,Z5774,Z1962,Z1962⟩,⟨(R (R Z2875 u120 120) u127 127),Z6476,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z493,Z4548,(R Z7255 u92 92),Z493⟩,⟨Z1398,Z5437,Z1398,Z1398⟩,⟨(R Z2212 u44 44),(R (R Z5851 u120 120) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3197 126),Z6716,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4929,Z7488,(R u71 Z742 71)⟩,⟨Z1646,Z5537,Z1646,Z1646⟩,⟨Z2440,Z6058,Z2440,Z2440⟩,⟨Z3501,Z6800,Z3501,Z3501⟩⟩,⟨⟨(R u84 Z950 84),Z5209,(R Z7695 u92 92),(R u84 Z950 84)⟩,⟨Z1825,(R Z5652 u127 127),Z1825,Z1825⟩,⟨Z2656,Z6288,Z2656,Z2656⟩,⟨Z3756,(R Z6891 u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,Z6933,(R u1 Z16 1)⟩,⟨Z1032,(R Z5246 u127 127),(R Z7751 u92 92),Z1032⟩,⟨Z1856,Z5691,Z1856,Z1856⟩,⟨Z2683,Z6342,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z325 71),Z4376,Z7111,(R u71 Z325 71)⟩,⟨(R u121 Z1265 121),Z5384,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2022 71),Z5798,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),(R Z6544 u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4622,Z7323,(R u108 (R u76 Z585 76) 108)⟩,⟨Z1497,Z5469,Z1497,Z1497⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5871 u127 127),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6741,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z808 u72 72),Z4992,Z7585,(R Z808 u72 72)⟩,⟨Z1712,Z5568,Z1712,Z1712⟩,⟨(R u57 Z2515 57),Z6136,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,Z6827,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z6973,(R u65 Z32 65)⟩,⟨Z1079,Z5288,Z7803,Z1079⟩,⟨Z1902,Z5715,Z1902,Z1902⟩,⟨Z2735,Z6384,Z2735,Z2735⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z4440,Z7153,(R u8 (R u7 Z342 7) 8)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5408,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5816 u127 127),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6606,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z649,(R Z4672 u127 127),Z7375,Z649⟩,⟨Z1557,(R Z5493 u127 127),Z1557,Z1557⟩,⟨Z2336,Z5984,Z2336,Z2336⟩,⟨Z3335,Z6762,Z3335,Z3335⟩⟩,⟨⟨Z873,(R Z5026 u120 120),Z7615,Z873⟩,⟨Z1760,Z5596,Z1760,Z1760⟩,⟨Z2576,Z6192,Z2576,Z2576⟩,⟨Z3644,Z6849,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4222,Z7011,(R u65 Z66 65)⟩,⟨Z1123,(R Z5306 u127 127),Z7840,Z1123⟩,⟨Z1937,(R Z5752 u127 127),Z1937,Z1937⟩,⟨(R Z2821 u120 120),Z6442,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z459,(R Z4502 u120 120),Z7212,Z459⟩,⟨Z1378,Z5425,Z1378,Z1378⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5837 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6680,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z695,(R Z4720 u127 127),(R Z7452 u92 92),Z695⟩,⟨(R Z1605 u127 127),Z5513,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2401,Z6022,Z2401,Z2401⟩,⟨Z3430,Z6785,Z3430,Z3430⟩⟩,⟨⟨Z908,(R Z5051 u120 120),(R Z7651 u92 92),Z908⟩,⟨Z1805,Z5639,Z1805,Z1805⟩,⟨Z2623,Z6240,Z2623,Z2623⟩,⟨Z3712,Z6875,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4322,Z7060,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z5332,Z1182,Z1182⟩,⟨Z1968,(R Z5780 u120 120),Z1968,Z1968⟩,⟨Z2884,Z6492,Z2884,Z2884⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4566,Z7265,(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R Z1416 u20 20),Z5441,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u108 Z2222 108),Z5855,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3205 126),Z6720,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4947,Z7521,(R u71 Z749 71)⟩,⟨(R (R Z1657 u92 92) u128 128),Z5547,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R Z2451 u127 127),Z6068,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3517,Z6806,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z997 84),Z5216,Z7713,(R u84 Z997 84)⟩,⟨Z1834,Z5661,Z1834,Z1834⟩,⟨Z2660,Z6298,Z2660,Z2660⟩,⟨Z3775,Z6895,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z6938,(R u65 Z20 65)⟩,⟨(R (R Z1049 u5 5) u23 23),Z5261,(R Z7756 u92 92),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1867,(R Z5695 u120 120),Z1867,Z1867⟩,⟨Z2695,Z6352,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z329 71),Z4396,(R Z7132 u92 92),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),Z5393,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2041,(R Z5804 u120 120),Z2041,Z2041⟩,⟨(R u121 Z2955 121),(R Z6560 u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4640 u120 120),(R Z7333 u92 92),Z599⟩,⟨(R u126 Z1533 126),Z5474,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5960,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6747,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),Z5000,(R Z7590 u92 92),(R u1 Z823 1)⟩,⟨Z1726,Z5573,Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6152,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3586,Z6831,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,Z6983,(R u1 Z37 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5292,Z7815,(R (R Z1100 u30 30) u54 54)⟩,⟨Z1909,(R Z5724 u127 127),Z1909,Z1909⟩,⟨Z2761,Z6404,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R Z4458 u120 120),Z7164,(R u1 Z389 1)⟩,⟨(R Z1337 u92 92),(R Z5412 u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u57 Z2089 57),(R Z5820 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6632,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R Z4684 u120 120),Z7409,Z653⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z5498 u127 127),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2346,(R Z5992 u92 92),Z2346,Z2346⟩,⟨Z3355,Z6767,Z3355,Z3355⟩⟩,⟨⟨(R Z885 u20 20),(R Z5035 u127 127),Z7624,(R Z885 u20 20)⟩,⟨Z1764,Z5615,Z1764,Z1764⟩,⟨(R (R Z2585 u54 54) u58 58),Z6202,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3651,Z6857,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,Z7029,(R u65 Z70 65)⟩,⟨Z1127,(R Z5310 u120 120),Z7848,Z1127⟩,⟨Z1951,(R Z5765 u120 120),Z1951,Z1951⟩,⟨Z2830,(R Z6454 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u76 Z469 76),(R Z4512 u127 127),Z7225,(R u76 Z469 76)⟩,⟨Z1387,Z5429,Z1387,Z1387⟩,⟨(R u108 Z2164 108),(R Z5842 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,Z6702,Z3071,Z3071⟩⟩,⟨⟨Z701,(R (R Z4728 u120 120) u127 127),Z7463,Z701⟩,⟨(R u64 Z1613 64),Z5517,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2413,Z6030,Z2413,Z2413⟩,⟨Z3446,Z6790,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5055 u120 120) u127 127),Z7672,(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1815,Z5643,Z1815,Z1815⟩,⟨Z2632,Z6252,Z2632,Z2632⟩,⟨Z3718,Z6883,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z4340,Z7069,(R u8 Z259 8)⟩,⟨(R (R Z1204 u20 20) u23 23),Z5341,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z1973,Z5784,Z1973,Z1973⟩,⟨(R u64 Z2896 64),Z6502,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4588 u127 127),Z7276,(R u76 Z526 76)⟩,⟨Z1461,Z5445,Z1461,Z1461⟩,⟨Z2241,(R Z5859 u127 127),Z2241,Z2241⟩,⟨(R u126 Z3209 126),Z6724,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u8 Z773 8),Z4953,(R Z7529 u92 92),(R u8 Z773 8)⟩,⟨(R u1 Z1666 1),Z5552,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6080,Z2463,Z2463⟩,⟨Z3524,Z6811,Z3524,Z3524⟩⟩,⟨⟨(R u84 Z1003 84),(R Z5221 u127 127),(R Z7736 u92 92),(R u84 Z1003 84)⟩,⟨(R Z1842 u44 44),(R Z5671 u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2664,(R Z6310 u92 92),Z2664,Z2664⟩,⟨Z3782,Z6900,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,Z6943,(R u65 Z24 65)⟩,⟨Z1070,Z5277,(R Z7762 u92 92),Z1070⟩,⟨Z1888,Z5700,Z1888,Z1888⟩,⟨Z2706,(R Z6362 u92 92),Z2706,Z2706⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4408,Z7137,(R (R u71 Z333 71) u72 72)⟩,⟨(R u121 Z1280 121),Z5399,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u8 Z2049 8),(R Z5808 u120 120),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u121 Z2959 121),Z6570,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4652,(R Z7354 u92 92),(R (R Z621 u5 5) u15 15)⟩,⟨(R u126 Z1541 126),Z5481,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z5968,Z2310,Z2310⟩,⟨Z3319,Z6752,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),Z5010,(R Z7595 u92 92),(R u65 Z845 65)⟩,⟨Z1743,(R Z5580 u127 127),Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z6172,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,(R Z6839 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4104,(R Z6993 u92 92),(R u1 Z41 1)⟩,⟨Z1107,(R Z5297 u127 127),Z7822,Z1107⟩,⟨Z1920,(R Z5735 u120 120),Z1920,Z1920⟩,⟨Z2770,Z6414,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z418 65),Z4470,Z7172,(R u65 Z418 65)⟩,⟨Z1341,(R (R Z5416 u120 120) u127 127),Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z5828,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z6646,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z679,Z4696,(R Z7434 u92 92),Z679⟩,⟨Z1582,(R Z5502 u127 127),Z1582,Z1582⟩,⟨(R u126 Z2382 126),Z6002,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,Z6772,Z3413,Z3413⟩⟩,⟨⟨(R u84 Z894 84),(R Z5041 u127 127),Z7631,(R u84 Z894 84)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5623,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2607,Z6214,Z2607,Z2607⟩,⟨Z3665,Z6863,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4250 u127 127),Z7045,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),Z5316,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1955,Z5770,Z1955,Z1955⟩,⟨Z2864,Z6464,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z479 76),Z4532,(R Z7249 u92 92),(R u76 Z479 76)⟩,⟨(R Z1391 u92 92),Z5433,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2189,(R Z5847 u120 120),Z2189,Z2189⟩,⟨(R (R Z3119 u92 92) u128 128),Z6712,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4923,Z7474,(R u71 Z733 71)⟩,⟨Z1623,Z5525,Z1623,Z1623⟩,⟨Z2429,Z6044,Z2429,Z2429⟩,⟨Z3488,(R Z6796 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5203,(R Z7690 u92 92),(R (R Z943 u3 3) u23 23)⟩,⟨Z1819,Z5648,Z1819,Z1819⟩,⟨Z2649,Z6268,Z2649,Z2649⟩,⟨Z3737,Z6887,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z292,Z4350,Z7075,Z292⟩,⟨(R u84 Z1219 84),Z5348,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R Z5788 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z6512,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z545,Z4598,(R Z7297 u92 92),Z545⟩,⟨(R (R Z1471 u30 30) u61 61),Z5455,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2273 108),(R Z5863 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u64 Z3220 64),Z6729,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z788,(R Z4963 u120 120),Z7543,Z788⟩,⟨(R u65 Z1694 65),Z5559,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6094,Z2489,Z2489⟩,⟨Z3545,Z6816,Z3545,Z3545⟩⟩,⟨⟨(R u84 Z1012 84),Z5231,(R Z7741 u92 92),(R u84 Z1012 84)⟩,⟨(R u108 Z1846 108),Z5678,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2668,Z6318,Z2668,Z2668⟩,⟨Z3789,Z6914,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,Z6924,(R u1 Z6 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5242,(R Z7747 u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1851,Z5688,Z1851,Z1851⟩,⟨Z2677,Z6330,Z2677,Z2677⟩⟩,⟨⟨(R Z297 u72 72),(R Z4366 u127 127),(R Z7097 u92 92),(R Z297 u72 72)⟩,⟨(R u57 Z1248 57),(R Z5379 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),(R Z5795 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6532,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4614,Z7318,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1487,Z5462,Z1487,Z1487⟩,⟨(R u108 Z2279 108),(R Z5868 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6738 u92 92),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u76 Z797 76),Z4984,Z7575,(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),(R Z5565 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6120,Z2507,Z2507⟩,⟨Z3569,Z6823,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,Z6968,(R u65 Z29 65)⟩,⟨Z1075,Z5283,Z7798,Z1075⟩,⟨Z1898,(R Z5707 u127 127),Z1898,Z1898⟩,⟨Z2719,Z6374,Z2719,Z2719⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),Z4422,Z7149,(R u8 (R u7 Z339 7) 8)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5405 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2078 u72 72),(R Z5813 u127 127),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u121 Z2964 121),Z6596,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z635,Z4666,(R Z7361 u92 92),Z635⟩,⟨Z1547,Z5489,Z1547,Z1547⟩,⟨Z2325,Z5978,Z2325,Z2325⟩,⟨Z3325,Z6758,Z3325,Z3325⟩⟩,⟨⟨Z859,(R Z5020 u127 127),Z7607,Z859⟩,⟨Z1755,(R (R Z5585 u120 120) u127 127),Z1755,Z1755⟩,⟨Z2556,Z6182,Z2556,Z2556⟩,⟨Z3613,(R Z6845 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4204,(R Z6999 u92 92),(R u65 Z63 65)⟩,⟨Z1118,Z5303,Z7831,Z1118⟩,⟨Z1925,Z5748,Z1925,Z1925⟩,⟨(R u126 Z2815 126),Z6430,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4492,Z7195,(R u65 Z431 65)⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨Z2131,(R Z5834 u127 127),Z2131,Z2131⟩,⟨(R u121 Z3046 121),Z6666,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z686,(R Z4708 u127 127),(R Z7448 u92 92),Z686⟩,⟨(R Z1602 u127 127),(R (R Z5507 u120 120) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2393 126),Z6012,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z6780,Z3425,Z3425⟩⟩,⟨⟨(R u84 Z904 84),(R Z5048 u120 120),(R Z7647 u92 92),(R u84 Z904 84)⟩,⟨Z1797,(R Z5635 u120 120),Z1797,Z1797⟩,⟨Z2613,Z6232,Z2613,Z2613⟩,⟨Z3707,Z6869,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4312 u127 127),Z7055,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u71 Z1172 71),Z5323,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,(R Z5776 u120 120),Z1963,Z1963⟩,⟨(R (R Z2876 u120 120) u127 127),Z6484,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z509,(R Z4552 u127 127),(R Z7256 u92 92),Z509⟩,⟨Z1401,Z5438,Z1401,Z1401⟩,⟨(R Z2213 u44 44),(R Z5852 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3198 126),Z6717,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4932,Z7498,(R u71 Z745 71)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5538,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R Z2448 u127 127),Z6060,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3503,Z6801,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z952 84),Z5212,(R Z7696 u92 92),(R u84 Z952 84)⟩,⟨Z1828,Z5657,Z1828,Z1828⟩,⟨Z2657,Z6292,Z2657,Z2657⟩,⟨Z3757,Z6892,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z6934,(R u1 Z17 1)⟩,⟨Z1041,Z5251,(R Z7752 u92 92),Z1041⟩,⟨(R u108 Z1861 108),(R Z5692 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2689 u20 20),Z6344,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z326 71),Z4380,(R Z7118 u92 92),(R u71 Z326 71)⟩,⟨(R u121 Z1268 121),(R Z5387 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2023 71),(R Z5799 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),(R Z6548 u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4624,Z7325,(R u108 (R u76 Z587 76) 108)⟩,⟨Z1498,(R Z5470 u120 120),Z1498,Z1498⟩,⟨(R u108 Z2285 108),(R (R Z5872 u120 120) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6743,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z811,Z4993,Z7587,Z811⟩,⟨Z1715,(R Z5569 u120 120),Z1715,Z1715⟩,⟨(R u57 Z2518 57),Z6138,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3581,Z6828,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z6974,(R u65 Z33 65)⟩,⟨Z1082,(R Z5289 u120 120),Z7806,Z1082⟩,⟨Z1903,Z5717,Z1903,Z1903⟩,⟨(R (R Z2740 u54 54) u61 61),Z6392,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z4442,Z7155,(R u8 (R u7 Z343 7) 8)⟩,⟨Z1319,(R Z5409 u120 120),Z1319,Z1319⟩,⟨(R (R Z2082 u72 72) u120 120),Z5817,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6610,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z650,Z4674,Z7382,Z650⟩,⟨Z1560,Z5495,Z1560,Z1560⟩,⟨Z2342,Z5986,Z2342,Z2342⟩,⟨Z3337,Z6763,Z3337,Z3337⟩⟩,⟨⟨Z881,Z5027,Z7616,Z881⟩,⟨Z1761,(R Z5605 u120 120),Z1761,Z1761⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6196 u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3645,Z6850,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4224,Z7014,(R u65 Z67 65)⟩,⟨Z1124,(R Z5307 u120 120),Z7841,Z1124⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5758 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2825,Z6444,Z2825,Z2825⟩⟩,⟨⟨(R Z461 u12 12),(R Z4504 u120 120),(R Z7217 u92 92),(R Z461 u12 12)⟩,⟨Z1379,Z5426,Z1379,Z1379⟩,⟨(R (R Z2160 u44 44) u58 58),Z5838,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3059 121),Z6682,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z696,(R Z4722 u120 120),Z7454,Z696⟩,⟨Z1606,Z5514,Z1606,Z1606⟩,⟨Z2402,Z6024,Z2402,Z2402⟩,⟨Z3441,Z6786,Z3441,Z3441⟩⟩,⟨⟨Z909,Z5052,Z7659,Z909⟩,⟨Z1808,(R Z5640 u120 120),Z1808,Z1808⟩,⟨Z2626,Z6244,Z2626,Z2626⟩,⟨Z3713,Z6876,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4328,Z7061,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,Z5333,Z1197,Z1197⟩,⟨Z1969,Z5781,Z1969,Z1969⟩,⟨Z2885,(R Z6494 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4578 u120 120),Z7267,(R (R Z519 u3 3) u15 15)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5442 u127 127),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u108 Z2224 108),(R Z5856 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3206 126),(R Z6721 u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4948,(R Z7522 u92 92),(R u71 Z751 71)⟩,⟨(R (R Z1658 u92 92) u128 128),(R Z5548 u120 120),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨(R Z2452 u127 127),Z6070,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3519,(R Z6808 u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u84 Z999 84),Z5218,Z7717,(R u84 Z999 84)⟩,⟨Z1837,(R Z5662 u127 127),Z1837,Z1837⟩,⟨Z2661,Z6300,Z2661,Z2661⟩,⟨Z3776,Z6896,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,Z6939,(R u65 Z21 65)⟩,⟨Z1058,Z5270,(R Z7757 u92 92),Z1058⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R u84 Z2696 84),Z6356,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z330 71),Z4400,(R Z7134 u92 92),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5394 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2042,Z5805,Z2042,Z2042⟩,⟨(R u121 Z2956 121),(R Z6562 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,Z4644,Z7334,Z609⟩,⟨(R u126 Z1535 126),(R Z5478 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2289 108),Z5962,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6748,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z5001 u127 127),(R Z7591 u92 92),(R u1 Z825 1)⟩,⟨Z1728,(R Z5576 u127 127),Z1728,Z1728⟩,⟨(R u121 Z2538 121),Z6162,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,Z6832,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,Z6987,(R u1 Z38 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5293,Z7817,(R (R Z1102 u30 30) u54 54)⟩,⟨Z1911,Z5730,Z1911,Z1911⟩,⟨Z2766,Z6408,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z392 1),(R Z4460 u120 120),Z7165,(R u1 Z392 1)⟩,⟨(R Z1338 u92 92),Z5413,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u57 Z2095 57),(R Z5822 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),Z6634,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,Z4688,(R Z7413 u92 92),Z654⟩,⟨(R (R Z1579 u15 15) u23 23),Z5499,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2347,Z5994,Z2347,Z2347⟩,⟨Z3357,(R Z6769 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z887 u20 20),Z5036,Z7625,(R Z887 u20 20)⟩,⟨Z1765,(R Z5616 u127 127),Z1765,Z1765⟩,⟨(R (R Z2586 u54 54) u58 58),Z6204,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3653,Z6858,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,Z7036,(R u65 Z71 65)⟩,⟨Z1128,(R (R Z5311 u120 120) u127 127),Z7852,Z1128⟩,⟨Z1952,Z5766,Z1952,Z1952⟩,⟨Z2836,(R Z6456 u92 92),Z2836,Z2836⟩⟩,⟨⟨Z473,Z4524,Z7235,Z473⟩,⟨(R Z1388 u92 92),(R Z5430 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2173 108),Z5843,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 Z3089 64),Z6704,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z702,(R Z4730 u127 127),Z7466,Z702⟩,⟨Z1614,(R Z5518 u120 120),Z1614,Z1614⟩,⟨(R (R Z2426 u15 15) u39 39),Z6032,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3449,Z6791,Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5056 u127 127),Z7685,(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1816,(R Z5644 u120 120),Z1816,Z1816⟩,⟨Z2634,(R Z6256 u92 92),Z2634,Z2634⟩,⟨Z3722,Z6884,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z4342,(R Z7072 u92 92),(R u8 Z263 8)⟩,⟨(R u84 Z1209 84),Z5342,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1974,(R Z5785 u127 127),Z1974,Z1974⟩,⟨Z2897,Z6504,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z529 76),Z4590,Z7284,(R u76 Z529 76)⟩,⟨Z1464,Z5446,Z1464,Z1464⟩,⟨(R u108 Z2269 108),(R Z5860 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6725,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z781 u12 12) u15 15),Z4954,(R Z7530 u92 92),(R (R Z781 u12 12) u15 15)⟩,⟨(R u1 Z1672 1),(R Z5556 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2474 64),Z6082,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3527,Z6812,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z1006 84),Z5222,(R Z7738 u92 92),(R u84 Z1006 84)⟩,⟨(R Z1843 u44 44),Z5672,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2665,(R Z6312 u92 92),Z2665,Z2665⟩,⟨Z3783,Z6901,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,Z6944,(R u65 Z25 65)⟩,⟨Z1071,Z5278,(R Z7767 u92 92),Z1071⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5702 u120 120),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u84 Z2707 84),(R Z6364 u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R Z4412 u120 120),Z7138,(R u8 (R u7 Z335 7) 8)⟩,⟨Z1282,(R Z5400 u120 120),Z1282,Z1282⟩,⟨(R u8 Z2050 8),Z5809,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u121 Z2960 121),Z6576,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z4654,(R Z7355 u92 92),(R (R Z625 u5 5) u15 15)⟩,⟨(R u126 Z1542 126),Z5483,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2313,Z5970,Z2313,Z2313⟩,⟨Z3320,(R Z6754 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z847 65),(R Z5011 u127 127),(R Z7596 u92 92),(R u65 Z847 65)⟩,⟨Z1744,(R Z5581 u120 120),Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6174,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,(R Z6840 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4108,(R Z6994 u92 92),(R u1 Z43 1)⟩,⟨Z1108,Z5298,Z7824,Z1108⟩,⟨Z1921,(R Z5737 u127 127),Z1921,Z1921⟩,⟨Z2771,Z6416,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z424 65),Z4474,Z7176,(R u65 Z424 65)⟩,⟨Z1346,(R Z5417 u127 127),Z1346,Z1346⟩,⟨(R u121 Z2121 121),(R Z5829 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),Z6648,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z680,(R Z4698 u120 120),Z7437,Z680⟩,⟨Z1584,(R Z5503 u120 120),Z1584,Z1584⟩,⟨(R u126 Z2384 126),Z6004,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z6774,Z3417,Z3417⟩⟩,⟨⟨Z899,Z5042,Z7634,Z899⟩,⟨(R (R Z1788 u3 3) u39 39),Z5625,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2608,Z6216,Z2608,Z2608⟩,⟨Z3666,Z6864,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4252 u127 127),Z7046,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),Z5317,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1957,(R Z5771 u120 120),Z1957,Z1957⟩,⟨(R (R Z2872 u120 120) u127 127),Z6466,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z480 76),Z4534,(R Z7251 u92 92),(R u76 Z480 76)⟩,⟨(R Z1392 u92 92),Z5434,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2202,Z5848,Z2202,Z2202⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6713,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4924,Z7480,(R u71 Z736 71)⟩,⟨Z1634,(R Z5531 u127 127),Z1634,Z1634⟩,⟨Z2431,Z6048,Z2431,Z2431⟩,⟨Z3495,Z6797,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z945 84),Z5204,(R Z7691 u92 92),(R u84 Z945 84)⟩,⟨Z1821,(R Z5649 u127 127),Z1821,Z1821⟩,⟨Z2651,Z6272,Z2651,Z2651⟩,⟨Z3738,Z6888,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z293,Z4356,Z7077,Z293⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5349 u120 120),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u71 Z2010 71),Z5789,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z6514,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4600,Z7298,(R u76 Z573 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5456,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2274 108),Z5864,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 Z3221 64),Z6730,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u76 Z790 76),Z4964,Z7547,(R u76 Z790 76)⟩,⟨(R u65 Z1695 65),Z5560,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2491 108),Z6100,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3563,Z6817,Z3563,Z3563⟩⟩,⟨⟨(R u84 Z1015 84),(R Z5232 u120 120),(R Z7742 u92 92),(R u84 Z1015 84)⟩,⟨Z1847,(R Z5679 u127 127),Z1847,Z1847⟩,⟨Z2669,Z6320,Z2669,Z2669⟩,⟨Z3799,Z6918,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,Z6925,(R u1 Z7 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5243,(R Z7748 u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u108 Z1853 108),Z5689,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2678,Z6332,Z2678,Z2678⟩⟩,⟨⟨Z298,(R Z4368 u127 127),Z7100,Z298⟩,⟨(R u57 Z1253 57),Z5380,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2019 71),Z5796,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),(R Z6536 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4616,Z7320,(R u108 (R u76 Z581 76) 108)⟩,⟨Z1495,(R Z5463 u127 127),Z1495,Z1495⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5869 u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6739,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z800,(R Z4988 u120 120),Z7577,Z800⟩,⟨(R u65 Z1704 65),Z5566,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z6124,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z6824,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,Z6969,(R u65 Z30 65)⟩,⟨Z1076,(R Z5284 u127 127),Z7800,Z1076⟩,⟨Z1899,Z5712,Z1899,Z1899⟩,⟨Z2731,Z6380,Z2731,Z2731⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),Z4424,Z7150,(R u8 (R u7 Z340 7) 8)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5406,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5814 u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6600,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z646,Z4668,Z7363,Z646⟩,⟨Z1553,(R Z5491 u120 120),Z1553,Z1553⟩,⟨Z2330,Z5980,Z2330,Z2330⟩,⟨Z3326,Z6759,Z3326,Z3326⟩⟩,⟨⟨Z864,Z5023,Z7612,Z864⟩,⟨Z1757,(R Z5586 u127 127),Z1757,Z1757⟩,⟨Z2560,Z6184,Z2560,Z2560⟩,⟨Z3620,(R Z6846 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,(R Z7000 u92 92),(R u65 Z64 65)⟩,⟨Z1119,(R Z5304 u120 120),Z7832,Z1119⟩,⟨Z1928,(R Z5750 u120 120),Z1928,Z1928⟩,⟨(R u126 Z2816 126),Z6432,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,Z4494,Z7200,Z436⟩,⟨Z1363,Z5423,Z1363,Z1363⟩,⟨Z2136,(R Z5835 u120 120),Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z6668,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z689,(R Z4712 u120 120),(R Z7450 u92 92),Z689⟩,⟨(R Z1603 u127 127),(R Z5508 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2394 126),Z6018,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,Z6781,Z3427,Z3427⟩⟩,⟨⟨(R u84 Z905 84),Z5049,(R Z7649 u92 92),(R u84 Z905 84)⟩,⟨Z1799,Z5636,Z1799,Z1799⟩,⟨Z2619,Z6234,Z2619,Z2619⟩,⟨Z3708,Z6871,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4316,(R Z7058 u92 92),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u71 Z1174 71),(R Z5324 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,Z5777,Z1965,Z1965⟩,⟨(R Z2877 u127 127),Z6486,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4562,Z7262,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1407,Z5439,Z1407,Z1407⟩,⟨(R u108 Z2220 108),Z5853,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3199 126),Z6718,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4934 u120 120),Z7503,(R u71 Z746 71)⟩,⟨(R (R Z1655 u92 92) u128 128),(R Z5541 u127 127),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨Z2449,(R Z6062 u92 92),Z2449,Z2449⟩,⟨Z3505,Z6803,Z3505,Z3505⟩⟩,⟨⟨Z961,Z5214,Z7698,Z961⟩,⟨Z1830,Z5658,Z1830,Z1830⟩,⟨Z2658,Z6294,Z2658,Z2658⟩,⟨Z3763,Z6893,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3830,(R Z6936 u92 92),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5255 u120 120),(R Z7753 u92 92),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u108 Z1862 108),Z5693,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2691 u20 20),Z6348,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z327 71),Z4390,(R Z7129 u92 92),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),Z5388,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2024,Z5800,Z2024,Z2024⟩,⟨(R u121 Z2953 121),(R Z6550 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4630,Z7329,(R u108 (R u76 Z590 76) 108)⟩,⟨Z1499,Z5471,Z1499,Z1499⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5954,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6745,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4997,(R Z7588 u92 92),(R u1 Z814 1)⟩,⟨Z1723,Z5570,Z1723,Z1723⟩,⟨(R u57 Z2521 57),Z6148,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3582,(R Z6829 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z6981,(R u65 Z34 65)⟩,⟨Z1088,Z5290,Z7809,Z1088⟩,⟨Z1905,(R Z5722 u120 120),Z1905,Z1905⟩,⟨(R (R Z2741 u54 54) u61 61),Z6394,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z4452,Z7156,(R u8 (R u7 Z344 7) 8)⟩,⟨Z1322,Z5410,Z1322,Z1322⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨Z3018,Z6622,Z3018,Z3018⟩⟩,⟨⟨Z651,Z4676,Z7390,Z651⟩,⟨Z1566,(R Z5496 u120 120),Z1566,Z1566⟩,⟨Z2344,Z5988,Z2344,Z2344⟩,⟨Z3351,Z6764,Z3351,Z3351⟩⟩,⟨⟨Z882,Z5031,Z7621,Z882⟩,⟨Z1762,Z5606,Z1762,Z1762⟩,⟨(R (R Z2582 u54 54) u58 58),Z6198,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3647,Z6853,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4228,Z7017,(R u65 Z68 65)⟩,⟨Z1125,Z5308,Z7842,Z1125⟩,⟨(R (R Z1949 u46 46) u54 54),Z5759,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z6448,Z2826,Z2826⟩⟩,⟨⟨(R Z462 u12 12),Z4508,Z7220,(R Z462 u12 12)⟩,⟨Z1384,Z5427,Z1384,Z1384⟩,⟨(R (R Z2161 u46 46) u58 58),Z5839,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6684,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z699,(R Z4724 u120 120),Z7459,Z699⟩,⟨Z1611,Z5515,Z1611,Z1611⟩,⟨Z2404,Z6026,Z2404,Z2404⟩,⟨Z3443,Z6787,Z3443,Z3443⟩⟩,⟨⟨Z915,(R Z5053 u127 127),Z7665,Z915⟩,⟨Z1813,Z5641,Z1813,Z1813⟩,⟨Z2629,Z6246,Z2629,Z2629⟩,⟨Z3715,Z6877,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4330,Z7067,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u8 Z1198 8),Z5336,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z1971,(R Z5782 u127 127),Z1971,Z1971⟩,⟨(R u64 Z2887 64),(R Z6496 u92 92),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4580 u120 120),Z7273,(R u76 Z522 76)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5443,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2226,(R Z5857 u120 120),Z2226,Z2226⟩,⟨(R u126 Z3207 126),Z6722,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z754,(R Z4949 u120 120),(R Z7526 u92 92),Z754⟩,⟨Z1659,(R Z5550 u127 127),Z1659,Z1659⟩,⟨(R Z2453 u127 127),Z6074,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3521,Z6809,Z3521,Z3521⟩⟩,⟨⟨(R u84 Z1000 84),(R Z5219 u120 120),(R Z7734 u92 92),(R u84 Z1000 84)⟩,⟨(R Z1839 u44 44),(R Z5669 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2662,Z6304,Z2662,Z2662⟩,⟨Z3778,Z6898,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,Z6940,(R u65 Z22 65)⟩,⟨Z1060,(R Z5274 u120 120),(R Z7760 u92 92),Z1060⟩,⟨Z1876,(R Z5697 u127 127),Z1876,Z1876⟩,⟨(R u84 Z2701 84),Z6358,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4404,(R Z7135 u92 92),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z5395,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2044,(R Z5806 u127 127),Z2044,Z2044⟩,⟨(R u121 Z2957 121),(R Z6564 u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z618,(R Z4648 u127 127),Z7341,Z618⟩,⟨(R u126 Z1536 126),Z5479,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,Z5964,Z2295,Z2295⟩,⟨Z3317,Z6749,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z5007,(R Z7592 u92 92),(R u65 Z840 65)⟩,⟨Z1729,Z5577,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6164,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z6834,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,Z6991,(R u1 Z39 1)⟩,⟨Z1103,Z5294,Z7818,Z1103⟩,⟨Z1914,(R Z5731 u127 127),Z1914,Z1914⟩,⟨Z2767,(R Z6410 u92 92),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z398 1),Z4464,Z7166,(R u1 Z398 1)⟩,⟨Z1339,(R Z5414 u127 127),Z1339,Z1339⟩,⟨(R u121 Z2115 121),Z5824,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6636,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,(R Z4692 u127 127),Z7418,Z657⟩,⟨Z1580,(R Z5500 u120 120),Z1580,Z1580⟩,⟨(R u126 Z2377 126),Z5996,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,Z6770,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z891 84),(R Z5039 u120 120),Z7626,(R u84 Z891 84)⟩,⟨Z1767,Z5618,Z1767,Z1767⟩,⟨Z2598,Z6208,Z2598,Z2598⟩,⟨Z3656,Z6860,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z87,(R Z4244 u120 120),Z7040,Z87⟩,⟨(R u71 Z1158 71),(R Z5312 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1953,Z5768,Z1953,Z1953⟩,⟨(R (R Z2848 u23 23) u39 39),Z6460,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩⟩,⟨⟨(R u76 Z477 76),Z4528,(R Z7238 u92 92),(R u76 Z477 76)⟩,⟨(R Z1389 u92 92),Z5431,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 Z2177 108),(R Z5844 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6708,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z703,(R Z4732 u127 127),Z7469,Z703⟩,⟨(R u64 Z1615 64),Z5519,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2427 u15 15) u39 39),Z6036,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3471,Z6792,Z3471,Z3471⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5193,(R Z7688 u92 92),(R (R Z941 u3 3) u20 20)⟩,⟨Z1817,Z5645,Z1817,Z1817⟩,⟨Z2645,Z6260,Z2645,Z2645⟩,⟨Z3733,Z6885,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z267,Z4344,Z7073,Z267⟩,⟨Z1210,Z5343,Z1210,Z1210⟩,⟨Z1975,(R Z5786 u120 120),Z1975,Z1975⟩,⟨(R Z2901 u54 54),Z6506,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z535,Z4594,Z7293,Z535⟩,⟨(R (R Z1469 u30 30) u61 61),Z5447,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2271 108),(R (R Z5861 u120 120) u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 Z3217 64),Z6726,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u76 Z785 76),Z4957,Z7539,(R u76 Z785 76)⟩,⟨(R u65 Z1689 65),Z5557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2485 108),Z6084,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3530,Z6813,Z3530,Z3530⟩⟩,⟨⟨(R u84 Z1008 84),Z5226,(R Z7739 u92 92),(R u84 Z1008 84)⟩,⟨(R Z1844 u44 44),Z5673,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2666,Z6314,Z2666,Z2666⟩,⟨Z3784,Z6902,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,Z6951,(R u65 Z26 65)⟩,⟨Z1072,Z5279,(R Z7768 u92 92),Z1072⟩,⟨(R (R Z1894 u5 5) u39 39),Z5703,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u84 Z2708 84),Z6366,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z4416,Z7143,(R u8 (R u7 Z336 7) 8)⟩,⟨Z1288,Z5401,Z1288,Z1288⟩,⟨Z2058,(R Z5810 u127 127),Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z6580,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z629,Z4660,(R Z7357 u92 92),Z629⟩,⟨(R u126 Z1544 126),Z5484,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5972,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3322,Z6755,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z849 65),Z5012,Z7602,(R u65 Z849 65)⟩,⟨Z1750,Z5582,Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z6176,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,(R Z6841 u92 92),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R Z6995 u92 92),(R u1 Z44 1)⟩,⟨Z1114,Z5299,Z7825,Z1114⟩,⟨Z1922,Z5738,Z1922,Z1922⟩,⟨(R u126 Z2803 126),Z6418,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4486,(R Z7178 u92 92),(R u65 Z427 65)⟩,⟨Z1347,Z5418,Z1347,Z1347⟩,⟨(R u121 Z2125 121),(R Z5831 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z6652,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z683,(R Z4700 u120 120),(R Z7445 u92 92),Z683⟩,⟨Z1585,Z5504,Z1585,Z1585⟩,⟨(R u126 Z2388 126),Z6006,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3418,Z6776,Z3418,Z3418⟩⟩,⟨⟨(R u84 Z901 84),(R Z5044 u120 120),Z7642,(R u84 Z901 84)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5628,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2610,Z6224,Z2610,Z2610⟩,⟨Z3668,Z6866,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4260,Z7048,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z5318,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1960,Z5772,Z1960,Z1960⟩,⟨(R (R Z2873 u120 120) u127 127),Z6468,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z482 76),Z4536,(R Z7252 u92 92),(R u76 Z482 76)⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨Z2207,(R Z5849 u127 127),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6714,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4927,Z7481,(R u71 Z739 71)⟩,⟨Z1635,Z5534,Z1635,Z1635⟩,⟨Z2432,Z6052,Z2432,Z2432⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z947 84),(R Z5205 u120 120),(R Z7692 u92 92),(R u84 Z947 84)⟩,⟨Z1822,(R Z5650 u120 120),Z1822,Z1822⟩,⟨Z2652,Z6276,Z2652,Z2652⟩,⟨Z3739,Z6889,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4358 u120 120),Z7079,(R Z294 u72 72)⟩,⟨Z1235,Z5361,Z1235,Z1235⟩,⟨(R u71 Z2012 71),Z5792,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z6516,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4602,Z7299,(R u76 Z574 76)⟩,⟨Z1475,Z5459,Z1475,Z1475⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5865 u127 127),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3231,Z6731,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z791 76),(R Z4965 u127 127),Z7550,(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),Z5561,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6104,Z2495,Z2495⟩,⟨Z3564,(R Z6819 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z5233,(R Z7743 u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1848,Z5680,Z1848,Z1848⟩,⟨Z2671,Z6322,Z2671,Z2671⟩,⟨Z3801,Z6919,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z6932,(R u1 Z15 1)⟩,⟨Z1023,(R Z5244 u120 120),(R Z7749 u92 92),Z1023⟩,⟨(R u108 Z1855 108),(R Z5690 u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2680,Z6340,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),Z4372,(R Z7108 u92 92),(R u71 Z324 71)⟩,⟨(R u57 Z1254 57),(R Z5381 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2021 71),Z5797,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),(R Z6538 u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4618 u127 127),(R Z7322 u92 92),(R u76 Z583 76)⟩,⟨Z1496,Z5464,Z1496,Z1496⟩,⟨(R u108 Z2282 108),(R (R Z5870 u120 120) u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6740,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u76 Z803 76),Z4989,(R Z7578 u92 92),(R u76 Z803 76)⟩,⟨Z1706,Z5567,Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z6128,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z6826,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z6972 u92 92),(R u65 Z31 65)⟩,⟨Z1077,Z5287,Z7801,Z1077⟩,⟨Z1900,(R Z5714 u120 120),Z1900,Z1900⟩,⟨Z2732,Z6382,Z2732,Z2732⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z4436,Z7152,(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5407 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z5815 u120 120) u127 127),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6602,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z647,(R Z4670 u127 127),Z7372,Z647⟩,⟨Z1554,Z5492,Z1554,Z1554⟩,⟨Z2334,Z5982,Z2334,Z2334⟩,⟨Z3333,Z6761,Z3333,Z3333⟩⟩,⟨⟨Z869,Z5025,Z7613,Z869⟩,⟨Z1759,(R Z5595 u120 120),Z1759,Z1759⟩,⟨Z2563,Z6188,Z2563,Z2563⟩,⟨Z3642,(R Z6847 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4220,Z7001,(R u65 Z65 65)⟩,⟨Z1121,Z5305,Z7835,Z1121⟩,⟨Z1931,(R (R Z5751 u120 120) u127 127),Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z6440,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,Z4496,Z7207,Z440⟩,⟨Z1367,Z5424,Z1367,Z1367⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5836 u120 120) u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6672,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z692,Z4716,(R Z7451 u92 92),Z692⟩,⟨(R Z1604 u127 127),Z5512,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2396,Z6020,Z2396,Z2396⟩,⟨Z3428,(R Z6783 u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u84 Z906 84),(R Z5050 u127 127),(R Z7650 u92 92),(R u84 Z906 84)⟩,⟨Z1803,(R Z5637 u127 127),Z1803,Z1803⟩,⟨Z2620,Z6236,Z2620,Z2620⟩,⟨Z3710,Z6872,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4320,Z7059,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z5325,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1966,Z5779,Z1966,Z1966⟩,⟨(R u64 Z2883 64),Z6488,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4564,Z7263,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5440 u120 120),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u108 Z2221 108),(R Z5854 u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3204 126),Z6719,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4936 u127 127),Z7511,(R u71 Z748 71)⟩,⟨(R Z1656 u128 128),Z5544,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2450 u127 127),(R Z6064 u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3506,Z6805,Z3506,Z3506⟩⟩,⟨⟨Z969,Z5215,Z7707,Z969⟩,⟨Z1831,(R Z5660 u120 120),Z1831,Z1831⟩,⟨Z2659,Z6296,Z2659,Z2659⟩,⟨Z3773,Z6894,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,Z6937,(R u65 Z19 65)⟩,⟨(R (R Z1046 u5 5) u23 23),Z5256,(R Z7754 u92 92),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1863,Z5694,Z1863,Z1863⟩,⟨Z2694,Z6350,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),Z4392,(R Z7130 u92 92),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R Z5389 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,(R Z5801 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2954 121),(R Z6552 u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4636,Z7332,(R (R u76 Z593 76) u92 92)⟩,⟨(R u126 Z1530 126),Z5473,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5956,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6746,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4999 u120 120),(R Z7589 u92 92),(R u1 Z817 1)⟩,⟨Z1724,(R Z5571 u127 127),Z1724,Z1724⟩,⟨Z2530,Z6150,Z2530,Z2530⟩,⟨Z3585,Z6830,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z6982 u92 92),Z35⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5291 u127 127),Z7810,(R (R Z1098 u30 30) u54 54)⟩,⟨Z1908,Z5723,Z1908,Z1908⟩,⟨(R (R Z2744 u54 54) u61 61),Z6400,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4456,Z7157,Z387⟩,⟨(R Z1336 u92 92),(R Z5411 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u57 Z2086 57),Z5819,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3019 57),Z6628,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z652,(R Z4682 u120 120),Z7406,Z652⟩,⟨(R (R Z1574 u15 15) u23 23),Z5497,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2345,(R Z5990 u92 92),Z2345,Z2345⟩,⟨Z3353,Z6766,Z3353,Z3353⟩⟩,⟨⟨Z884,Z5032,Z7622,Z884⟩,⟨Z1763,(R Z5614 u120 120),Z1763,Z1763⟩,⟨(R Z2584 u58 58),Z6200,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3649,Z6856,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,Z7020,(R u65 Z69 65)⟩,⟨Z1126,(R Z5309 u127 127),Z7846,Z1126⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5760 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2827,Z6452,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z467 76),(R Z4510 u127 127),Z7224,(R u76 Z467 76)⟩,⟨Z1386,(R Z5428 u120 120),Z1386,Z1386⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5840 u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z6688,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z700,(R (R Z4726 u120 120) u127 127),Z7461,Z700⟩,⟨Z1612,Z5516,Z1612,Z1612⟩,⟨Z2407,Z6028,Z2407,Z2407⟩,⟨Z3445,Z6788,Z3445,Z3445⟩⟩,⟨⟨Z917,(R Z5054 u120 120),Z7671,Z917⟩,⟨Z1814,(R Z5642 u127 127),Z1814,Z1814⟩,⟨Z2631,Z6248,Z2631,Z2631⟩,⟨Z3716,Z6881,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z247,Z4334,Z7068,Z247⟩,⟨(R u8 Z1202 8),(R Z5337 u120 120),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z1972,(R Z5783 u120 120),Z1972,Z1972⟩,⟨Z2888,Z6500,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z525 76),Z4584,Z7275,(R u76 Z525 76)⟩,⟨Z1447,Z5444,Z1447,Z1447⟩,⟨Z2233,Z5858,Z2233,Z2233⟩,⟨(R u126 Z3208 126),Z6723,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z758,Z4952,(R Z7528 u92 92),Z758⟩,⟨(R u1 Z1663 1),Z5551,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6076,Z2454,Z2454⟩,⟨Z3522,Z6810,Z3522,Z3522⟩⟩,⟨⟨(R u84 Z1002 84),Z5220,(R Z7735 u92 92),(R u84 Z1002 84)⟩,⟨(R Z1840 u44 44),Z5670,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2663,Z6308,Z2663,Z2663⟩,⟨Z3780,Z6899,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,Z6941,(R u65 Z23 65)⟩,⟨Z1067,Z5275,(R Z7761 u92 92),Z1067⟩,⟨Z1879,(R Z5699 u120 120),Z1879,Z1879⟩,⟨(R u84 Z2702 84),Z6360,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z332 71),Z4406,(R Z7136 u92 92),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),Z5398,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,Z5807,Z2047,Z2047⟩,⟨(R u121 Z2958 121),(R Z6568 u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4650,Z7342,(R (R Z620 u5 5) u15 15)⟩,⟨(R u126 Z1539 126),(R Z5480 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2308,Z5966,Z2308,Z2308⟩,⟨Z3318,Z6751,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z843 65),Z5008,(R Z7594 u92 92),(R u65 Z843 65)⟩,⟨Z1741,(R Z5578 u120 120),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6168,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z6838,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4096,(R Z6992 u92 92),(R u1 Z40 1)⟩,⟨Z1105,(R Z5295 u120 120),Z7821,Z1105⟩,⟨Z1919,Z5733,Z1919,Z1919⟩,⟨Z2769,(R Z6412 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z415 65),(R Z4468 u127 127),Z7170,(R u65 Z415 65)⟩,⟨(R Z1340 u92 92),(R Z5415 u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u121 Z2117 121),Z5826,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6644,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z663,Z4694,Z7421,Z663⟩,⟨Z1581,Z5501,Z1581,Z1581⟩,⟨(R u126 Z2380 126),Z5998,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,Z6771,Z3412,Z3412⟩⟩,⟨⟨(R u84 Z892 84),Z5040,Z7630,(R u84 Z892 84)⟩,⟨Z1773,(R Z5622 u120 120),Z1773,Z1773⟩,⟨Z2602,Z6212,Z2602,Z2602⟩,⟨Z3663,Z6861,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R Z7043 u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z5315,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1954,Z5769,Z1954,Z1954⟩,⟨Z2863,Z6462,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z478 76),Z4530,Z7245,(R u76 Z478 76)⟩,⟨(R Z1390 u92 92),Z5432,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2187,(R Z5846 u127 127),Z2187,Z2187⟩,⟨(R u108 Z3105 108),Z6710,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z704,Z4922,Z7472,Z704⟩,⟨(R u64 Z1616 64),(R Z5520 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2428,Z6040,Z2428,Z2428⟩,⟨Z3473,Z6794,Z3473,Z3473⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5200,(R Z7689 u92 92),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1818,(R Z5647 u120 120),Z1818,Z1818⟩,⟨Z2646,Z6264,Z2646,Z2646⟩,⟨Z3735,Z6886,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z291,Z4346,Z7074,Z291⟩,⟨(R u84 Z1213 84),Z5347,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1976,(R (R Z5787 u120 120) u127 127),Z1976,Z1976⟩,⟨(R u57 Z2939 57),Z6508,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z538,Z4596,Z7294,Z538⟩,⟨(R (R Z1470 u30 30) u61 61),Z5452,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5862 u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u64 Z3219 64),Z6728,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z787,Z4961,Z7541,Z787⟩,⟨(R u65 Z1692 65),(R Z5558 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2487 108),Z6092,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3531,Z6815,Z3531,Z3531⟩⟩,⟨⟨(R u84 Z1009 84),Z5227,(R Z7740 u92 92),(R u84 Z1009 84)⟩,⟨Z1845,(R Z5677 u120 120),Z1845,Z1845⟩,⟨Z2667,Z6316,Z2667,Z2667⟩,⟨Z3786,Z6905,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,Z6954,(R u65 Z27 65)⟩,⟨Z1073,Z5281,Z7779,Z1073⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z5705 u120 120),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u84 Z2712 84),Z6368,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R Z4418 u127 127),Z7145,(R u8 (R u7 Z337 7) 8)⟩,⟨Z1290,(R Z5402 u127 127),Z1290,Z1290⟩,⟨Z2061,(R Z5811 u120 120),Z2061,Z2061⟩,⟨(R u121 Z2962 121),Z6584,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z631,(R Z4662 u120 120),(R Z7359 u92 92),Z631⟩,⟨(R u126 Z1545 126),(R Z5487 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5974,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3323,Z6756,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z854 65),Z5016,Z7603,(R u65 Z854 65)⟩,⟨Z1752,(R Z5583 u127 127),Z1752,Z1752⟩,⟨(R u121 Z2550 121),Z6178,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,(R Z6842 u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u127 127),(R Z6996 u92 92),(R u1 Z45 1)⟩,⟨Z1115,(R Z5300 u120 120),Z7826,Z1115⟩,⟨Z1923,Z5741,Z1923,Z1923⟩,⟨(R u126 Z2806 126),Z6424,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4488,Z7185,(R u65 Z428 65)⟩,⟨Z1349,Z5419,Z1349,Z1349⟩,⟨(R u121 Z2126 121),(R Z5832 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6656,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z684,Z4704,(R Z7446 u92 92),Z684⟩,⟨Z1600,(R Z5505 u127 127),Z1600,Z1600⟩,⟨(R u126 Z2390 126),Z6008,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,Z6777,Z3422,Z3422⟩⟩,⟨⟨(R u84 Z902 84),Z5045,(R Z7644 u92 92),(R u84 Z902 84)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5631 u127 127),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2611,Z6226,Z2611,Z2611⟩,⟨Z3670,Z6867,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z4266,Z7051,Z141⟩,⟨(R u71 Z1169 71),Z5320,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1961,(R Z5773 u127 127),Z1961,Z1961⟩,⟨(R Z2874 u120 120),Z6472,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z491,(R Z4544 u120 120),(R Z7254 u92 92),Z491⟩,⟨Z1395,Z5436,Z1395,Z1395⟩,⟨(R Z2210 u44 44),(R Z5850 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6715,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4928,Z7482,(R u71 Z740 71)⟩,⟨Z1640,Z5535,Z1640,Z1640⟩,⟨Z2438,Z6056,Z2438,Z2438⟩,⟨Z3500,Z6799,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z948 84),(R Z5207 u127 127),(R Z7694 u92 92),(R u84 Z948 84)⟩,⟨Z1824,(R (R Z5651 u120 120) u127 127),Z1824,Z1824⟩,⟨Z2655,Z6284,Z2655,Z2655⟩,⟨Z3753,Z6890,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4360 u120 120),Z7080,(R Z295 u72 72)⟩,⟨(R u57 Z1239 57),(R Z5370 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2013 71),(R Z5793 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z6524,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4610 u120 120),Z7300,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1484,Z5460,Z1484,Z1484⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5866 u120 120),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z3237 u61 61),Z6732,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z794,Z4971,(R Z7568 u92 92),Z794⟩,⟨(R u65 Z1700 65),Z5562,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2498 108),Z6108,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3566,Z6820,Z3566,Z3566⟩⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5234 u127 127),(R Z7745 u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u108 Z1849 108),Z5683,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2672,Z6324,Z2672,Z2672⟩,⟨Z3803,(R Z6922 u92 92),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36912 ok36912)
