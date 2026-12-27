import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s38578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 9445579719443640451084) (lf 57349)) (node (lf 99517145063557) (lf 1144021518340046878) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806492703664705601592) (lf 864790094165835828) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820014244) (lf 1144024264971518024) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9740205143286557491204) (lf 3227973) (lf 8781541969884674048014) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 878304193998700596) (lf 130304007577741) (lf 130304007577741)) (node (lf 745539) (lf 6420223628153316507676) (lf 745539) (lf 745539)) (node (lf 138554371768492) (lf 882803943187972116) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14161240211) (lf 3473785) (lf 8191237158922709663770) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 1026930675532202056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150857) (lf 9371981903129110954012) (lf 14430150857) (lf 14430150857)) (node (lf 1040503) (lf 990899676335603763) (lf 1040503) (lf 1040503))) (node (node (lf 8043618172539944263818) (lf 1035935126880305176) (lf 9445615761434799013924) (lf 8043618172539944263818)) (node (lf 33539064438813) (lf 126453166243942) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232471708) (lf 9298059827641410191404) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2089087) (lf 8117414143935113560072) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3375385) (lf 8781650055176219508748) (lf 1597575)) (node (lf 11342766215) (lf 1008898684836642856) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620096901296) (lf 1116998270368809024) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8121098343) (lf 9298276029010826690656) (lf 8121098343) (lf 8121098343))) (node (node (lf 7379454313395251101828) (lf 3391829) (lf 122055723565076) (lf 7379454313395251101828)) (node (lf 131404458762415) (lf 1116999922052169780) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101141137) (lf 8264916049926136627228) (lf 15101141137) (lf 15101141137)) (node (lf 1144045712696983726) (lf 16577232932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136316053) (lf 125353654517827) (lf 13288996934) (lf 117110136316053)) (node (lf 1564839) (lf 1008922877850550356) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 1035914783230836766) (lf 15101141145) (lf 15101141145)) (node (lf 8523833435) (lf 6051162634893771505672) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230805) (lf 810733704162213916) (lf 990900781484572742) (lf 121506572230805)) (node (lf 106115557187741) (lf 1144050654123114616) (lf 106115557187741) (lf 106115557187741)) (node (lf 1008928926708973726) (lf 9298185928430976794668) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841401) (lf 6051198665889813790732) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 90169483231246) (lf 4630683653)) (node (lf 97318121808009) (lf 837764098019508268) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276696404162) (lf 1117015862554853472) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282196226605658701864) (lf 135802302988339) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 774698310208405636) (lf 3277151) (lf 8191237155624174780436) (lf 774698310208405636)) (node (lf 97318390276241) (lf 102263910432826) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262509879364) (lf 9150422815860589019164) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023651) (lf 14898937907) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 123154967126112) (lf 129755526299716) (lf 14429642899)) (node (lf 8120639529) (lf 1026938375871692886) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 8486403086197690269736) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492573) (lf 5682263782215928414216) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87421577519247) (lf 85769423708188) (lf 8117459212916736180292) (lf 87421577519247)) (node (lf 139100905971869) (lf 774706006990356510) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843421) (lf 1026922977138868282) (lf 1843421) (lf 1843421)) (node (lf 70926621089889) (lf 8707556834106585333772) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1543626759) (lf 3506487) (lf 8707601871202370748430) (lf 1543626759)) (node (lf 1417261) (lf 1144008872681259052) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1144050654458658936) (lf 1646665) (lf 1646665)) (node (lf 62129722662957) (lf 882803942651101196) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 783713206178758790) (lf 3211631) (lf 130852219371546) (lf 783713206178758790)) (node (lf 1466515) (lf 1026926277485690944) (lf 1466515) (lf 1466515)) (node (lf 134705007206597) (lf 954848890426392604) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566517) (lf 882803944261713956) (lf 8389566517) (lf 8389566517))) (node (node (lf 828746454143238280) (lf 878294296514854936) (lf 140753327095916) (lf 828746454143238280)) (node (lf 94905178124558541550665754) (lf 1117015865977405536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 1035920280788975656) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 108860778528776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 954849991749959710) (lf 9445795936206219739228) (lf 1351717)) (node (lf 8523341871) (lf 1134999474738790440) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 9372062987713613070400) (lf 7315693637) (lf 7315693637)) (node (lf 1157564759124213952) (lf 7305649320498383061004) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 8707745985290935238668) (lf 548871)) (node (lf 125906229436549) (lf 810740301231980584) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421873) (lf 1116991673299042356) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 1026937270790029396) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84122371432583) (lf 3162439) (lf 9445795893325266255886) (lf 84122371432583)) (node (lf 130304812884109) (lf 954862086377865268) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794243) (lf 7895963154052764991516) (lf 1794243) (lf 1794243)) (node (lf 69826572574767) (lf 12013748250) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 3219847) (lf 9445795899922336022554) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 109960491827272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950551) (lf 6346436652957855711262) (lf 16711950551) (lf 16711950551)) (node (lf 2089207) (lf 1062957276212330564) (lf 2089207) (lf 2089207))) (node (node (lf 15944730714125) (lf 1116999920173121560) (lf 8707854084876131860516) (lf 15944730714125)) (node (lf 35738221977629) (lf 1135033559263707238) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 8412670155297269645356) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711701987074490430) (lf 8781532959386884407304) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1335443) (lf 3162395) (lf 5682263785514463297550) (lf 1335443)) (node (lf 11745419399) (lf 1035920282600914984) (lf 11745419399) (lf 11745419399)) (node (lf 811075) (lf 963880281084444744) (lf 811075) (lf 811075)) (node (lf 8121016361) (lf 9298194966416557129828) (lf 8121016361) (lf 8121016361))) (node (node (lf 1155211) (lf 3359063) (lf 7231862348601457147924) (lf 1155211)) (node (lf 855780697969049742) (lf 1144021519816441908) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1835152) (lf 7379481341585722294300) (lf 1835152) (lf 1835152)) (node (lf 8657969261) (lf 12616958003) (lf 8657969261) (lf 8657969261))) (node (node (lf 7822122132367603810436) (lf 85771571781660) (lf 15973351534) (lf 7822122132367603810436)) (node (lf 2023591) (lf 1035944475614822484) (lf 2023591) (lf 2023591)) (node (lf 1008923978503880856) (lf 7822194198753371848744) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599003) (lf 7305541231908302716936) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 864776899690758172) (lf 1062970470150537308) (lf 103914386137229)) (node (lf 139100906021045) (lf 702645114417414168) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 1144008871808729132) (lf 1843297) (lf 1843297)) (node (lf 70927023808625) (lf 7305577262904345001996) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11074084997) (lf 3309867) (lf 108861181181966) (lf 11074084997)) (node (lf 828759099802173604) (lf 954870334929666092) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1026937276495052932) (lf 125353990160484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893035) (lf 693629112828510216) (lf 893035) (lf 893035))) (node (node (lf 25840603750407) (lf 3473761) (lf 8781541973183208931348) (lf 25840603750407)) (node (lf 797232803100295312) (lf 1135009370007896122) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804051) (lf 864776897878818844) (lf 14832804051) (lf 14832804051)) (node (lf 2056371) (lf 15838666860) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 126456924602470) (lf 122059079008326) (lf 1253401)) (node (lf 12416622745) (lf 117660831318102) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 8265096200508301541416) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 7231790284410349322248) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218043535) (lf 1134992877333479452) (lf 9445624786226239815748) (lf 122606218043535)) (node (lf 9298023808194401697948) (lf 86871083188254) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 1116994970223247418) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002361) (lf 11812306956) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 999895883829723150) (lf 10134560903)) (node (lf 4094009357) (lf 954870335063883822) (lf 4094009357) (lf 4094009357)) (node (lf 4899512329) (lf 7822284261949826400280) (lf 4899512329) (lf 4899512329)) (node (lf 13429734148749317144620) (lf 1112511163147206668) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956873) (lf 3309935) (lf 9445471640749164757018) (lf 9731956873)) (node (lf 64324987297813) (lf 107215269527616) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 8412679153700431380508) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 103365904662579) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404368998033204142098) (lf 878304192119652376) (lf 990888686051360804) (lf 10404368998033204142098)) (node (lf 1126004373065261234) (lf 1144037463741677664) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218715) (lf 6862999537914772619308) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653501) (lf 130851011411976) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 55528894308389) (lf 1008893187278503966) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 900814493138354220) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 9371900862525073948744) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195139) (lf 8781388846397831544844) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 8191246158425383026700) (lf 1106053)) (node (lf 8412526037914533249156) (lf 864783496760524840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728441) (lf 1026922979286351930) (lf 141300197728441) (lf 141300197728441)) (node (lf 1108016365720846502) (lf 9150621006130030886998) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 84122371432581) (lf 3342663) (lf 7231817312605183361044) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 1008913530995081268) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925259) (lf 756690506821730332) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567638062) (lf 96767358427162) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 108862657576996) (lf 83417800140907063963435012)) (node (lf 1515699) (lf 1135017066589290568) (lf 1515699) (lf 1515699)) (node (lf 16711868569) (lf 7822194193255813709854) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 1153030368271532102) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237069837) (lf 1144021517937393688) (lf 9445732855025110859812) (lf 51129237069837)) (node (lf 68723839311901) (lf 136352529055856) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664186958) (lf 8265105209906579554348) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204578824415) (lf 9445624753240890982408) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 872488965) (lf 3293467) (lf 7305577264003856629774) (lf 872488965)) (node (lf 1384489) (lf 1116985075893731368) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 1117002668415320136) (lf 1859779) (lf 1859779)) (node (lf 7584129065) (lf 1117019159479058534) (lf 7584129065) (lf 7584129065))) (node (node (lf 147336437276676) (lf 3539287) (lf 8707601874500905631764) (lf 147336437276676)) (node (lf 1071961176664227982) (lf 954865384912748602) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 9371729701549977747484) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 16577495108) (lf 1007699) (lf 1007699))) (node (node (lf 7822230220957885309060) (lf 94567664803884) (lf 120958896275516) (lf 7822230220957885309060)) (node (lf 4362543157) (lf 1117009268907638868) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867118911640) (lf 9150359772062875484200) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816699) (lf 8781280757807751200776) (lf 17114816699) (lf 17114816699))) (node (node (lf 846763051944411276) (lf 954848892238331932) (lf 7305793462074738245692) (lf 846763051944411276)) (node (lf 106115557138605) (lf 783712106733486108) (lf 106115557138605) (lf 106115557138605)) (node (lf 193522637217886) (lf 7084387492795500675124) (lf 193522637217886) (lf 193522637217886)) (node (lf 70927023743041) (lf 9445399575458545303564) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 130851414065166) (lf 13221601413)) (node (lf 828759099802157192) (lf 1026927928967725100) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 98531217785703672605851654) (lf 126453501788262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 16577003528) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014783430770703) (lf 3309929) (lf 90170288537626) (lf 1216014783430770703)) (node (lf 1466419) (lf 900825487919087680) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 8265042150715703230492) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056518695862450) (lf 15972884590) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1261038683667218440) (lf 136352529252472) (lf 122060555403356) (lf 1261038683667218440)) (node (lf 16711688377) (lf 1144031962425442390) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 9150548923247225389096) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 8707529810309797806088) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581552459926) (lf 756691608145297438) (lf 9445723865418042146884) (lf 999903581552459926)) (node (lf 4362592315) (lf 810740301567524904) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 1008911877164236864) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969537) (lf 120955675049996) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 9445579720543152078862) (lf 11208351879)) (node (lf 59927477723173) (lf 95666840666158) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646791) (lf 7084261378811794538524) (lf 1646791) (lf 1646791)) (node (lf 139104127639781) (lf 9529876494) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11879456909) (lf 3359091) (lf 999895884635029530) (lf 11879456909)) (node (lf 93091568007182266614972436) (lf 1135014321366990912) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134471) (lf 1008892085954936860) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 120958090969139) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421711769747) (lf 954846693215076376) (lf 7305757420083579682852) (lf 87421711769747)) (node (lf 1548349) (lf 125357412712548) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 7822257251347178405932) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 7231862342004387381256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274414891845003001860) (lf 86870747643934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 1026915282704957484) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 1026930673720262728) (lf 134706081079461) (lf 134706081079461)) (node (lf 3318163) (lf 990888684440748044) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 8707854071681992327180) (lf 1597573)) (node (lf 3154452519) (lf 954855489308098600) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 1135009370343440442) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584145509) (lf 9150621011627589025888) (lf 7584145509) (lf 7584145509))) (node (node (lf 110511187435657) (lf 3260747) (lf 103364025614356) (lf 110511187435657)) (node (lf 11142328850567594819598) (lf 1035935128759353396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302181903) (lf 6862963500321660567580) (lf 5302181903) (lf 5302181903)) (node (lf 139654017663206) (lf 1112511164086730778) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626131) (lf 3383707) (lf 130852890460196) (lf 99516339626131)) (node (lf 2023609) (lf 1144024269602144328) (lf 2023609) (lf 2023609)) (node (lf 16711852233) (lf 9150359766565317345310) (lf 16711852233) (lf 16711852233)) (node (lf 1153058410315284664) (lf 1153057309192093790) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569877) (lf 878294296783290396) (lf 990899681972944964) (lf 51131384569877)) (node (lf 68723570745373) (lf 139646433361987) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862815) (lf 9298167914032467279916) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099733975230) (lf 9445795890026731372552) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 84671925010446) (lf 1409392645)) (node (lf 97318121824421) (lf 1144006673658003496) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953868501719538221060) (lf 1135023663994601556) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121098313) (lf 1144050653250650224) (lf 8121098313) (lf 8121098313))) (node (node (lf 95117487743109) (lf 3293533) (lf 7231970434992514236436) (lf 95117487743109)) (node (lf 106114751783081) (lf 1008913531397734458) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 9297969746852769595420) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 16577511494) (lf 2007267) (lf 2007267))) (node (node (lf 5838725143) (lf 102264246198330) (lf 140750105870396) (lf 5838725143)) (node (lf 4362543145) (lf 1144030866671910996) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 837761897184313384) (lf 6376087579) (lf 6376087579)) (node (lf 2072701) (lf 6051171642093026263048) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 1026906486276390940) (lf 9445615774628938547260) (lf 8117414155484147122316)) (node (lf 139101174472877) (lf 1026906486611935260) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490653) (lf 9371846808334429126708) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590849) (lf 7231817308207136849932) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 7231862345302922264590) (lf 7231862348606289805445)) (node (lf 1342130966160048162) (lf 1116987274916986924) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 963880284776317062) (lf 136349106503792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 882803942382665736) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 3260781) (lf 108861986488346) (lf 6420178585566483398790)) (node (lf 417811) (lf 963875882702389312) (lf 417811) (lf 417811)) (node (lf 14832803989) (lf 9150485866255372320796) (lf 14832803989) (lf 14832803989)) (node (lf 8121131093) (lf 17180917879) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715094446217) (lf 702645114081869848) (lf 129757271130206) (lf 101715094446217)) (node (lf 1531963) (lf 1035951072684589152) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 9298167911833444024360) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768189) (lf 90169080578056) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 303139) (lf 878300893987373086) (lf 8707854103567829532742) (lf 303139)) (node (lf 4228341807) (lf 1026913083681701928) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 1116998268758130752) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 140746884644876) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 8707745986390446866446) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 1135014320159031342) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 9150296715071022415900) (lf 13490495625) (lf 13490495625)) (node (lf 138554371817700) (lf 9932529684) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1812111379) (lf 3252619) (lf 8117414153830718210074) (lf 1812111379)) (node (lf 103915996881045) (lf 954873085252239432) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 9150611967044938924060) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 891816085010481203) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 1008913529116033048) (lf 9445579732637779984420) (lf 102815008776339)) (node (lf 68723839311931) (lf 1135032463510175844) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520916) (lf 9297996777246626889772) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345000124) (lf 891809492369981448) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413499043) (lf 1134993976845107230) (lf 99517413499043) (lf 99517413499043)) (node (lf 9371810785588751483038) (lf 1026916382216585262) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820260004) (lf 1035937872975020104) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3514795) (lf 7231970430594467725324) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 7305793435686459179020) (lf 286725)) (node (lf 125906229469349) (lf 774711504212951080) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441222253865320508) (lf 900818891184865332) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1892455) (lf 9372062992111659581512) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 3260741) (lf 8781641049076476379150) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 864790093830291508) (lf 103915460010125) (lf 103915460010125)) (node (lf 876611) (lf 6862945485923151052828) (lf 876611) (lf 876611)) (node (lf 1957999) (lf 1112496870032703508) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 8191246166121964421146) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1026930679290298440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868629) (lf 1116978477548830748) (lf 16711868629) (lf 16711868629)) (node (lf 974951) (lf 990899682174271556) (lf 974951) (lf 974951))) (node (node (lf 8043618171440365453450) (lf 83572212760600) (lf 8117459195324550135844) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 126456924340326) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 9371846803936382615596) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 7305793433487435923464) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1204363) (lf 3408153) (lf 9445732841830971326476) (lf 1204363)) (node (lf 15503532199) (lf 1008913530189774888) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 1135012668878323776) (lf 565315) (lf 565315)) (node (lf 7584145481) (lf 9372063005305799114848) (lf 7584145481) (lf 7584145481))) (node (node (lf 7379454317793297612932) (lf 3424597) (lf 129752305074196) (lf 7379454317793297612932)) (node (lf 131403519221903) (lf 1135006071473012788) (lf 131403519221903) (lf 131403519221903)) (node (lf 1835208) (lf 774704905331245084) (lf 1835208) (lf 1835208)) (node (lf 7584211053) (lf 1441843) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136348821) (lf 136348770959427) (lf 14765391964) (lf 117110136348821)) (node (lf 1564823) (lf 1026937272601968724) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 9150620975343705309214) (lf 16711950489) (lf 16711950489)) (node (lf 8523833403) (lf 792710509358055432) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386186381) (lf 878300893853155356) (lf 999907980739330118) (lf 103914386186381)) (node (lf 139101174472891) (lf 1144050657881211000) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144037465621479582) (lf 1035922479812231212) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023841393) (lf 792714907673067532) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 11812323342) (lf 4630814725)) (node (lf 101716168319113) (lf 878304193461829676) (lf 101716168319113) (lf 101716168319113)) (node (lf 954873085387358340) (lf 1135030261064368224) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282160192310947151912) (lf 135802974158899) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 774704907479523466) (lf 3318163) (lf 8707745989688981749780) (lf 774704907479523466)) (node (lf 106114751766673) (lf 107214866874426) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308438262509879316) (lf 9297996768450533867548) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023603) (lf 14899634270) (lf 2023603) (lf 2023603))) (node (node (lf 10671546503) (lf 123158389719136) (lf 130855037943876) (lf 10671546503)) (node (lf 8120639513) (lf 1035945571368353878) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 900812291967615016) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492541) (lf 81372987424776) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014032031887) (lf 107212853608476) (lf 8191246189211708604484) (lf 105014032031887)) (node (lf 139100905906333) (lf 963857191340261406) (lf 139100905906333) (lf 139100905906333)) (node (lf 17248821469) (lf 9298185936127558189114) (lf 17248821469) (lf 17248821469)) (node (lf 70926621089857) (lf 8781343810401557757964) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 2617368583) (lf 3522871) (lf 9445471634152094990350) (lf 2617368583)) (node (lf 4094009381) (lf 1144021519279570988) (lf 4094009381) (lf 4094009381)) (node (lf 4899528773) (lf 1144052853481914492) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930605) (lf 1112496869495832588) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724190736521) (lf 3244399) (lf 140747824168986) (lf 79724190736521)) (node (lf 1482805) (lf 1026927930309902400) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 9150539909450900865052) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564565) (lf 891802890870874148) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 774702708119928856) (lf 140753461313646) (lf 1269787)) (node (lf 105016045559963) (lf 1135030260728823904) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492372788973043740) (lf 9150620980841263448104) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 120955406614536) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 29140078370853) (lf 954870333990141982) (lf 9445804952201567518828) (lf 29140078370853)) (node (lf 8523341855) (lf 810742500590780460) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 9372081002112122585152) (lf 7315693605) (lf 7315693605)) (node (lf 1157564758855778496) (lf 8117306059743079727116) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 8781532961585907662860) (lf 286739)) (node (lf 6641602578041397330052) (lf 878300894658461736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744829) (lf 1135006071808557108) (lf 141300197744829) (lf 141300197744829)) (node (lf 127008828350631) (lf 9150611997831264501844) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 92918464454791) (lf 3211591) (lf 84672327663636) (lf 92918464454791)) (node (lf 846773498580074636) (lf 954870335466537012) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925315) (lf 8264898035527627112476) (lf 1925315) (lf 1925315)) (node (lf 69826438291503) (lf 10335739930) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 3375485) (lf 11812503588) (lf 46731190542357)) (node (lf 516153) (lf 109964249923656) (lf 516153) (lf 516153)) (node (lf 15101255833) (lf 8486258965512056012830) (lf 15101255833) (lf 15101255833)) (node (lf 2023655) (lf 1071964475467087940) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025429) (lf 1134990678310223896) (lf 8781641061171104284708) (lf 33537051025429)) (node (lf 68723839311925) (lf 1135033563021803622) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232909938719) (lf 9150539918246993887276) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358985967) (lf 9445615746041636225032) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597587) (lf 3195163) (lf 81373390077966) (lf 1597587)) (node (lf 15503581351) (lf 1035935127954047016) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 1026930675867746376) (lf 1614019) (lf 1614019)) (node (lf 6912811049) (lf 1117018059967430756) (lf 6912811049) (lf 6912811049))) (node (node (lf 1171595) (lf 3408215) (lf 7305649324896429572116) (lf 1171595)) (node (lf 1071961176731410598) (lf 864793392365174842) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15034024080) (lf 8486285986010308657180) (lf 15034024080) (lf 15034024080)) (node (lf 1657395039200723052) (lf 12617932860) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7822230220957885309074) (lf 107212853870620) (lf 17181311104) (lf 7822230220957885309074)) (node (lf 2023575) (lf 116557561593940) (lf 2023575) (lf 2023575)) (node (lf 1117015867253227672) (lf 8412490009113151242280) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980598971) (lf 8117197971152999383048) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572181645) (lf 878307490923020316) (lf 1071977669405294684) (lf 121506572181645)) (node (lf 103916399599773) (lf 900803498022076440) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329693) (lf 9298276000423524368428) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808609) (lf 8117234002149041668108) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 120955809267726) (lf 13221568645)) (node (lf 792726454291169416) (lf 1008900883859898412) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630279) (lf 1117018061578109028) (lf 1630279) (lf 1630279)) (node (lf 909419) (lf 9127223304) (lf 909419) (lf 909419))) (node (node (lf 43433863667727) (lf 3490145) (lf 8707854076080038838292) (lf 43433863667727)) (node (lf 864788446912544912) (lf 1135014320964337722) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916741) (lf 9150449837458353291292) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 16577822828) (lf 1859795) (lf 1859795))) (node (node (lf 1261021641035644936) (lf 9664815216) (lf 129755660517446) (lf 1261021641035644936)) (node (lf 16711622837) (lf 1117010364661170262) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 9298113868637915480104) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 7305577260705321746440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122608365592719) (lf 1135014318951071772) (lf 8191345268403510935620) (lf 122608365592719)) (node (lf 9298023808194401632412) (lf 1116979578671136798) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7181475939) (lf 900825486107148352) (lf 7181475939) (lf 7181475939)) (node (lf 141304359002337) (lf 103363488743436) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 1062946278613024782) (lf 11208302727)) (node (lf 7315365933) (lf 963865987097739310) (lf 7315365933) (lf 7315365933)) (node (lf 13490512069) (lf 9371846792941266337816) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314407980) (lf 1112519959240359948) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11879456911) (lf 3342703) (lf 882802294323183642) (lf 11879456911)) (node (lf 93089501971846011145191444) (lf 1116998270033264704) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672278) (lf 9150548916650155622428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 107764153450564) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404369013426501156891) (lf 864774700667502616) (lf 1062946280089419812) (lf 10404369013426501156891)) (node (lf 9224227824150620029082) (lf 1035953267949748324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977949) (lf 7084360466799689891884) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224522429) (lf 140746616209416) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 55528894341157) (lf 1008913529518686238) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 954857688666898476) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 9371909869724328706120) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227907) (lf 9445471633052583362572) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 8781541968785162420236) (lf 1138821)) (node (lf 8412526040113556504708) (lf 878307491728326696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 1035930178541109306) (lf 141300197728433) (lf 141300197728433)) (node (lf 1108012517094375590) (lf 1117010363386036310) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 92919001325701) (lf 3162443) (lf 8117261028144852451348) (lf 92919001325701)) (node (lf 1433647) (lf 1026919680415924276) (lf 1433647) (lf 1433647)) (node (lf 128657491771530) (lf 9150341751067296202780) (lf 128657491771530) (lf 128657491771530)) (node (lf 110621361574202983892762670) (lf 135801498451994) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 83418980840616371454885892) (lf 3506557) (lf 120957285662756) (lf 83418980840616371454885892)) (node (lf 1564857) (lf 1135017070347386952) (lf 1564857) (lf 1564857)) (node (lf 15101239497) (lf 7895981169550786134046) (lf 15101239497) (lf 15101239497)) (node (lf 17249018101) (lf 1153057307581481030) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384569883) (lf 711654512359882780) (lf 9445795905419894161444) (lf 51131384569883)) (node (lf 33538661785629) (lf 138547794247792) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 8412679162496524402732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140203773386943) (lf 8707854069482969071624) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1409359877) (lf 3326235) (lf 8117234003248553295886) (lf 1409359877)) (node (lf 2751782921) (lf 1116999921246863400) (lf 2751782921) (lf 2751782921)) (node (lf 1613893) (lf 1135017066924834888) (lf 1613893) (lf 1613893)) (node (lf 8121000009) (lf 1135033558256975974) (lf 8121000009) (lf 8121000009))) (node (node (lf 147337511018500) (lf 3178845) (lf 891809493175287828) (lf 147337511018500)) (node (lf 97318524526761) (lf 954870335869190202) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 6862999529118679597084) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 13288128563) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 107213927612460) (lf 122058407919676) (lf 1237015)) (node (lf 3825639465) (lf 1135023663659057236) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 9297933724652820332584) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 9445363544462503018504) (lf 16846250171) (lf 16846250171))) (node (node (lf 990878240020267148) (lf 954870333855924252) (lf 8117450201319434911804) (lf 990878240020267148)) (node (lf 106115557138589) (lf 900805697045331996) (lf 106115557138589) (lf 106115557138589)) (node (lf 193522637217884) (lf 9297996781644673400884) (lf 193522637217884) (lf 193522637217884)) (node (lf 70927023611969) (lf 84671790792716) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 140747018862606) (lf 11074183301)) (node (lf 3959808045) (lf 1035935128222482476) (lf 3959808045) (lf 3959808045)) (node (lf 98531217821732469624815622) (lf 1117019161089736806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943843) (lf 738665109102297096) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105864873598982) (lf 3178861) (lf 11812421658) (lf 9961593105864873598982)) (node (lf 434227) (lf 900827140743299136) (lf 434227) (lf 434227)) (node (lf 117112149942421) (lf 8412616103305648078876) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 16577839214) (lf 2007157) (lf 2007157))) (node (node (lf 1261038683667202056) (lf 138548129915004) (lf 129757136912476) (lf 1261038683667202056)) (node (lf 12416524441) (lf 1144031966183538774) (lf 12416524441) (lf 12416524441)) (node (lf 51133398294557) (lf 8486511172588747358248) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 84671522357256) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581552459918) (lf 774706006654812190) (lf 8781650085962545086532) (lf 999903581552459918)) (node (lf 4362592303) (lf 837761899331797032) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 9150593972437638709312) (lf 15504007331) (lf 15504007331)) (node (lf 141304358772929) (lf 122055186694156) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 7305793436785970806798) (lf 13355835527)) (node (lf 59926403915789) (lf 107214061568046) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 7895918118056491204636) (lf 13490512009) (lf 13490512009)) (node (lf 130307900350637) (lf 12013649934) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 11879456905) (lf 3391859) (lf 1062946279418331162) (lf 11879456905)) (node (lf 103916265447589) (lf 1144019867797536832) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 9150593952646429409308) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 135804585640030) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008792731) (lf 954870333587488792) (lf 8117414159328276348964) (lf 102815008792731)) (node (lf 35738222026805) (lf 1117018061242564708) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 8412553061706957799468) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104127525053) (lf 8117306057544056471560) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274414894044026257412) (lf 107212987826206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 1116987275252531244) (lf 12819226783) (lf 12819226783)) (node (lf 130307497435301) (lf 9150611991234194735176) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326211) (lf 999895883695505420) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 8781641047976964751372) (lf 1138823)) (node (lf 6912548903) (lf 954870334661230632) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231151800) (lf 900825488254632000) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121016421) (lf 1117015860944175200) (lf 8121016421) (lf 8121016421))) (node (node (lf 110512261177481) (lf 3293515) (lf 107762072190996) (lf 110512261177481)) (node (lf 97318524477583) (lf 98965375549492) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449862223) (lf 7084324429206577840156) (lf 7449862223) (lf 7449862223)) (node (lf 131407344877742) (lf 1153006175593095194) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136283283) (lf 3408255) (lf 140748495257636) (lf 117110136283283)) (node (lf 1564851) (lf 963886877818667092) (lf 1564851) (lf 1564851)) (node (lf 14295834777) (lf 9371720695450234617886) (lf 14295834777) (lf 14295834777)) (node (lf 8523849851) (lf 1153057310265835630) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384569869) (lf 774704907143184412) (lf 1062957276011003972) (lf 51131384569869)) (node (lf 95509714816837451367415836) (lf 139651063988336) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699612375) (lf 9371954890327439704108) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881518900173848766) (lf 78074720927756) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 7231817309306648477710) (lf 2483134469)) (node (lf 92919941079177) (lf 1144021519011135528) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940559313576148996) (lf 1008923973939626070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098281) (lf 1144052852273938544) (lf 8121098281) (lf 8121098281))) (node (node (lf 95118293082253) (lf 3342685) (lf 8117414150532183326740) (lf 95118293082253)) (node (lf 97318524493969) (lf 1026922978950807610) (lf 97318524493969) (lf 97318524493969)) (node (lf 8043744303020015894674) (lf 7084387479601361141788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 14764703795) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 107214867136570) (lf 108864805060676) (lf 10268893331)) (node (lf 4362543129) (lf 1008923973604081750) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 9150422822457658785832) (lf 14967087323) (lf 14967087323)) (node (lf 70926889607277) (lf 7231763262812585050120) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 990895282651824268) (lf 1026927927893983260) (lf 8117459208518689669180) (lf 990895282651824268)) (node (lf 139101174472861) (lf 85771571560476) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843423) (lf 1026919678603984948) (lf 1843423) (lf 1843423)) (node (lf 70926889525345) (lf 7305604284502109274124) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1105927) (lf 3359031) (lf 7305649321597894688782) (lf 1105927)) (node (lf 1342130966965370924) (lf 1116999921515298860) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1035937878814244998) (lf 138548129792112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478821) (lf 1153057303420731400) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 711647915559436422) (lf 3309933) (lf 120956614574106) (lf 711647915559436422)) (node (lf 1482931) (lf 963877535526600768) (lf 1482931) (lf 1482931)) (node (lf 16443416773) (lf 9298059818845317169180) (lf 16443416773) (lf 16443416773)) (node (lf 8121131061) (lf 17181892736) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268876937) (lf 878287699444989976) (lf 130856782774366) (lf 10268876937)) (node (lf 4094124059) (lf 123154631360608) (lf 4094124059) (lf 4094124059)) (node (lf 68725718556701) (lf 8486529186987256873000) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 11812274184) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11208532131) (lf 837756401438113822) (lf 8781650087062056714310) (lf 11208532131)) (node (lf 4228341791) (lf 1035920282936459304) (lf 4228341791) (lf 4228341791)) (node (lf 6778806341) (lf 1135012667536048192) (lf 6778806341) (lf 6778806341)) (node (lf 141303956119745) (lf 792723703766220812) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1122313) (lf 3547567) (lf 9445615749340171108366) (lf 1122313)) (node (lf 130304007577765) (lf 1144009972192886830) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 9297870667660967264284) (lf 13490495625) (lf 13490495625)) (node (lf 130307833233580) (lf 12013699092) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10134659219) (lf 3408249) (lf 8707709964190497603610) (lf 10134659219)) (node (lf 134702859460773) (lf 963880280748900424) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 9298185919634883772444) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 990895278289027123) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073901723) (lf 1026904287253135384) (lf 7305793448880598712356) (lf 120409073901723)) (node (lf 33539064504365) (lf 1144039659006836836) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008927827197329564) (lf 9371783753541599313964) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513899808129212) (lf 990888684172312584) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229436579) (lf 1135014319085289502) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 1035923581471342638) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 9150620998433449492552) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3547567) (lf 7305757406889440149516) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 8117450174931155845132) (lf 155655)) (node (lf 125905424130181) (lf 878296496611885096) (lf 125905424130181) (lf 125905424130181)) (node (lf 1441222253865320504) (lf 1026919680751468596) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 6913024071) (lf 9372081006510169096264) (lf 6913024071) (lf 6913024071))) (node (node (lf 9740205152083657170950) (lf 3293509) (lf 9445723835731228196878) (lf 9740205152083657170950)) (node (lf 130304812884133) (lf 878307492533633076) (lf 130304812884133) (lf 130304812884133)) (node (lf 876635) (lf 7379454319987958022172) (lf 876635) (lf 876635)) (node (lf 69826572574823) (lf 891811142442729492) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 3539321) (lf 8707755000186771390490) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1035937874786959432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150809) (lf 1134992876326748188) (lf 14430150809) (lf 14430150809)) (node (lf 974935) (lf 1112510067393658948) (lf 974935) (lf 974935))) (node (node (lf 8043618172539877081226) (lf 107212585173016) (lf 8781541981979301953572) (lf 8043618172539877081226)) (node (lf 68723570860061) (lf 1117019160754192486) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 7896161321232462676012) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747966) (lf 8117450172732132589576) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335435) (lf 3424537) (lf 9445795892225754628108) (lf 1335435)) (node (lf 11745419427) (lf 1026913083346157608) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 1144019868133081152) (lf 581699) (lf 581699)) (node (lf 7584145449) (lf 1035953266137808996) (lf 7584145449) (lf 7584145449))) (node (node (lf 7379454317793767399558) (lf 3490133) (lf 130851816718356) (lf 7379454317793767399558)) (node (lf 131403384938639) (lf 1135014320561684532) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034024080) (lf 9150359765465805717532) (lf 15034024080) (lf 15034024080)) (node (lf 70926084202605) (lf 1466544) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117110136283269) (lf 83572548526104) (lf 14899609694) (lf 117110136283269)) (node (lf 2023615) (lf 1026937276360065108) (lf 2023615) (lf 2023615)) (node (lf 16711753881) (lf 1116979577060458526) (lf 16711753881) (lf 16711753881)) (node (lf 17114833147) (lf 6936606350433440595976) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230797) (lf 837755301926486044) (lf 1062958375522631750) (lf 121506572230797)) (node (lf 103916399665325) (lf 1144052853146370172) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144037465621446814) (lf 9150620983040286703660) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023841377) (lf 6936642381429482881036) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9463472261) (lf 3195179) (lf 103363622961166) (lf 9463472261)) (node (lf 101716705222793) (lf 864785695783780396) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026930679425286276) (lf 1144037460319125600) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 135805658841139) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 3342687) (lf 8781532965983954173972) (lf 774704907278172292)) (node (lf 106114751733905) (lf 1116994971498381370) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308434414017740820) (lf 7822284264148849655836) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056419) (lf 16577708126) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 125353990381668) (lf 140750642741316) (lf 14429708439)) (node (lf 12953526453) (lf 1035945575126450262) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 9150485872852442087464) (lf 16846151899) (lf 16846151899)) (node (lf 70926889361469) (lf 6051198663690790535176) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218076303) (lf 1116978478823964700) (lf 8707755023276515573828) (lf 122606218076303)) (node (lf 7084401006900703232156) (lf 1008893187614048286) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 17248821469) (lf 1035930176393625658) (lf 17248821469) (lf 17248821469)) (node (lf 70926620958785) (lf 9445426597056309575692) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 882802293517877262) (lf 4764852231)) (node (lf 3020201997) (lf 900827139535339566) (lf 3020201997) (lf 3020201997)) (node (lf 40136939708425) (lf 7084252369413516525592) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429613) (lf 1112497969007476748) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316511015053) (lf 3260783) (lf 792723704705744922) (lf 97316511015053)) (node (lf 33538930286613) (lf 1035935129564659776) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206549) (lf 9298113862040845713436) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564533) (lf 990882084149420068) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 810731505138958360) (lf 882802294994272292) (lf 32437673631771)) (node (lf 138001394393243) (lf 1135030264486920288) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 1116985074618597416) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719037) (lf 122054918258696) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 55528357437477) (lf 963857191004717086) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 837764098355052588) (lf 12953575611) (lf 12953575611)) (node (lf 6778560549) (lf 8412670170690432434248) (lf 6778560549) (lf 6778560549)) (node (lf 1157563659344150720) (lf 8191093036038052151308) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 548899) (lf 3260685) (lf 9445615748240659480588) (lf 548899)) (node (lf 8412526040113757855906) (lf 837761898996252712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 864793392700719162) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143297191) (lf 9298185950421209350228) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 92919001325703) (lf 3227975) (lf 6051225691885624573972) (lf 92919001325703)) (node (lf 1062952877965025444) (lf 963869285632622644) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925339) (lf 8412471988117571960860) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567834702) (lf 16577151002) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46732801155093) (lf 3391869) (lf 103365099356196) (lf 46732801155093)) (node (lf 466967) (lf 1117002668079775816) (lf 466967) (lf 466967)) (node (lf 16711868617) (lf 756691606333358110) (lf 16711868617) (lf 16711868617)) (node (lf 2023639) (lf 1112519962998456388) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069845) (lf 1135014318682636312) (lf 9445723847825856102436) (lf 51129237069845)) (node (lf 35738221912093) (lf 1144040762276560998) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364451359) (lf 9298113870836938735660) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358887647) (lf 8707754990291166740488) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3244315) (lf 6051198666989325418510) (lf 1597603)) (node (lf 15503515783) (lf 92368305782824) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 1035937875122503752) (lf 1630403) (lf 1630403)) (node (lf 8121098341) (lf 1135032458745348196) (lf 8121098341) (lf 8121098341))) (node (node (lf 1269899) (lf 3424599) (lf 8117306064141126238228) (lf 1269899)) (node (lf 1071953480082833550) (lf 878307492936286266) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 9150368772665060474908) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 16577429564) (lf 1007733) (lf 1007733))) (node (node (lf 7822230218758660702340) (lf 86871083409438) (lf 107764756545596) (lf 7822230218758660702340)) (node (lf 9076653869361316282518) (lf 116561319690324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117010369560772760) (lf 8486276985408123666472) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816747) (lf 8190984947447971807240) (lf 17114816747) (lf 17114816747))) (node (node (lf 121508719730837) (lf 900805696709787676) (lf 1062971569662165086) (lf 121508719730837)) (node (lf 139100906021037) (lf 756690508969213980) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585337444088922204) (lf 9372062976718496792620) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023808577) (lf 8191020978444014092300) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 122055320911886) (lf 10000375941)) (node (lf 828755251310133384) (lf 1008913530458210348) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 56630687899719) (lf 1135032460087623780) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 12013600776) (lf 16040960235) (lf 16040960235))) (node (node (lf 1216014782356905990) (lf 3514795) (lf 9445723839029763080212) (lf 1216014782356905990)) (node (lf 864788446912512144) (lf 1144016569262653498) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295916693) (lf 9298023790048298139676) (lf 14295916693) (lf 14295916693)) (node (lf 1859763) (lf 15972810803) (lf 1859763) (lf 1859763))) (node (node (lf 1261038683667218452) (lf 13087408240) (lf 130855172161606) (lf 1261038683667218452)) (node (lf 12953526441) (lf 1135024763170685014) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675162) (lf 8486466136592473571368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 8117233999950018412552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 855771350710796430) (lf 1144000076588236828) (lf 8707854102468317904964) (lf 855771350710796430)) (node (lf 9298010295745849426076) (lf 1134993977180651550) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 9150485886046581620800) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002305) (lf 107761535320076) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 7305757407988951777294) (lf 13355786375)) (node (lf 7315234829) (lf 1026916381881040942) (lf 7315234829) (lf 7315234829)) (node (lf 13490512069) (lf 6198817663272125448220) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 1153019920293822476) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 97316510998665) (lf 3457393) (lf 891809493577941018) (lf 97316510998665)) (node (lf 93091568025198314593337380) (lf 1116999922857476160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419007622332438) (lf 9371909845535072895004) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114389) (lf 135802840809540) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426366930962) (lf 878307490654584856) (lf 1071953479344177188) (lf 10404369013426366930962)) (node (lf 1126003273486450842) (lf 1035953271707844708) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733455517) (lf 9297969755648862617644) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 792723703497785352) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88253503491431971867082756) (lf 1026907585788018718) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 963864887921655852) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 9371954905720602493000) (lf 125909316706469) (lf 125909316706469)) (node (lf 3252619) (lf 882802293383659532) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 9445624755439914237964) (lf 1204357)) (node (lf 8412526040113757855876) (lf 900812293779554344) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197695665) (lf 102264245977146) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720617126) (lf 9298185957018279116896) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 110511187370117) (lf 3195211) (lf 90169885884436) (lf 110511187370117)) (node (lf 4228243471) (lf 1026927929504596020) (lf 4228243471) (lf 4228243471)) (node (lf 6375989319) (lf 9297915703657241051164) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 846761396367941658) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840616371656237060) (lf 3539325) (lf 122056797306916) (lf 83418980840616371656237060)) (node (lf 1515687) (lf 1144024265844047944) (lf 1515687) (lf 1515687)) (node (lf 16711950549) (lf 8264916051025648255006) (lf 16711950549) (lf 16711950549)) (node (lf 16712114361) (lf 1112518865097424988) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537050976269) (lf 878288799225069596) (lf 9445804912619148918820) (lf 33537050976269)) (node (lf 68723570810925) (lf 138551552344176) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 9371909854331165917228) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106334) (lf 8781641045777941495816) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 8707529813608332689422) (lf 2483101701)) (node (lf 2751766537) (lf 1134999474403246120) (lf 2751766537) (lf 2751766537)) (node (lf 55531042054213) (lf 1144024266179592264) (lf 55531042054213) (lf 55531042054213)) (node (lf 8120999977) (lf 1144040757645934694) (lf 8120999977) (lf 8120999977))) (node (node (lf 147337511141389) (lf 3195229) (lf 999895884232376340) (lf 147337511141389)) (node (lf 106114751783085) (lf 963872584167505978) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 7084360458003596869660) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 13289021510) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 95667176431662) (lf 129754989428796) (lf 2080579607)) (node (lf 3825639449) (lf 1135023667417153620) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 9371720700947792756776) (lf 6376104027) (lf 6376104027)) (node (lf 16846119099) (lf 5460875831733246869512) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282651873428) (lf 1008892087766876188) (lf 8707746011679214305340) (lf 990895282651873428)) (node (lf 139101174472885) (lf 954848892573876252) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 7822284277342989189172) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590897) (lf 792718206208000012) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 792723703900438542) (lf 13221666949)) (node (lf 7181033507) (lf 94567329038380) (lf 7181033507) (lf 7181033507)) (node (lf 127007083520135) (lf 1135033559599251558) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846282987) (lf 806234502379896840) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938927759) (lf 3195245) (lf 103364428267546) (lf 96217938927759)) (node (lf 483379) (lf 954868683447631936) (lf 483379) (lf 483379)) (node (lf 14832804037) (lf 8486403079600620503068) (lf 14832804037) (lf 14832804037)) (node (lf 8389599349) (lf 17180917811) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 138551552508028) (lf 130856648556636) (lf 10268893333)) (node (lf 16711622825) (lf 1026943869671735392) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 1008898683024703528) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 792718205939564552) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999903581552427150) (lf 783713205909569566) (lf 8781713136357328388164) (lf 999903581552427150)) (node (lf 4362592287) (lf 864783497096069160) (lf 4362592287) (lf 4362592287)) (node (lf 15772442787) (lf 9298167925027583557696) (lf 15772442787) (lf 15772442787)) (node (lf 141304224751841) (lf 129751768203276) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 8117450176030667472910) (lf 13355901063)) (node (lf 59927477723149) (lf 1116999921649516590) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512009) (lf 8264852999531353325596) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 16577052686) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 792713258540826760) (lf 3424627) (lf 1071953478673088538) (lf 792713258540826760)) (node (lf 103916265447573) (lf 1144021520621748288) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038103) (lf 9371954881531346681884) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 882808893070671932) (lf 16980549813) (lf 16980549813))) (node (node (lf 120407194837147) (lf 963853892469833752) (lf 8707709969688055742500) (lf 120407194837147)) (node (lf 35738222026797) (lf 1117018065000661092) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 837764096207568940) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 8707601867903835865096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517145063587) (lf 1116979578335592478) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 1135001673762045996) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 9298185943824139583560) (lf 134705543946405) (lf 134705543946405)) (node (lf 3416479) (lf 1062946278478807052) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 9445723834631716569100) (lf 1204359)) (node (lf 11342766243) (lf 963862688562855976) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231151792) (lf 1026926277821235264) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913040457) (lf 1135030259722092640) (lf 6913040457) (lf 6913040457))) (node (node (lf 110512261243017) (lf 3342667) (lf 108861583835156) (lf 110512261243017)) (node (lf 131403519221927) (lf 107214464221236) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989263) (lf 7379472334386467536924) (lf 6375989263) (lf 6375989263)) (node (lf 139654017663150) (lf 11006271524) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 99516339658901) (lf 3441023) (lf 12617908284) (lf 99516339658901)) (node (lf 1466535) (lf 963886881576763476) (lf 1466535) (lf 1466535)) (node (lf 16711852185) (lf 9371846796239801221150) (lf 16711852185) (lf 16711852185)) (node (lf 8389615723) (lf 5460866824533992112136) (lf 8389615723) (lf 8389615723))) (node (node (lf 86322065875085) (lf 878296495806578716) (lf 1071964475265761348) (lf 86322065875085)) (node (lf 106115557187765) (lf 1135043454868357240) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579551) (lf 8486529189186280128556) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 5682263784414951669772) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 7305604285601620901902) (lf 4630618117)) (node (lf 97318121824393) (lf 810742500255236140) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 1117010364996714582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7583899689) (lf 9372081032898448162936) (lf 7583899689) (lf 7583899689))) (node (node (lf 6346382602072256233604) (lf 3162463) (lf 7305793440084505690132) (lf 6346382602072256233604)) (node (lf 106114751783057) (lf 1026927929907249210) (lf 106114751783057) (lf 106114751783057)) (node (lf 1744981) (lf 7379535384781250838556) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 14765416540) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 107215269789760) (lf 120959433146436) (lf 10671562903)) (node (lf 8120705081) (lf 1008923977362178134) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 9297996775047603634216) (lf 14832853203) (lf 14832853203)) (node (lf 70926889607261) (lf 7305550239107557474312) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1302559) (lf 1035935127148740636) (lf 8781641074365243818044) (lf 1302559)) (node (lf 103915996946589) (lf 1116978479159509020) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821471) (lf 9298023806540972556346) (lf 17248821471) (lf 17248821471)) (node (lf 70926889525313) (lf 8117261023746805940236) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 8117306060842591354894) (lf 1006706695)) (node (lf 1342130966965354530) (lf 1135001673426501676) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8486466154191170060422) (lf 139647641436272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930565189677) (lf 12013633548) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 783705509597364358) (lf 3342701) (lf 122056126218266) (lf 783705509597364358)) (node (lf 1532083) (lf 1008911878976176192) (lf 1532083) (lf 1532083)) (node (lf 14295802005) (lf 9371846795140289593372) (lf 14295802005) (lf 14295802005)) (node (lf 8389566565) (lf 96768029515812) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 711652313336627224) (lf 140752387571806) (lf 12416393365)) (node (lf 4228341787) (lf 123158389456992) (lf 4228341787) (lf 4228341787)) (node (lf 12839492374438441861204) (lf 1026913081534218280) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 103363220307976) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15235063971) (lf 864777999202385950) (lf 8781650099156684619868) (lf 15235063971)) (node (lf 8523341883) (lf 92368641327144) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 1144019866925006912) (lf 59930162520101) (lf 59930162520101)) (node (lf 1157564759124410592) (lf 6936714439023520940044) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 22541666164743) (lf 3178821) (lf 8191246159524894654478) (lf 22541666164743)) (node (lf 103915728511117) (lf 1144021519413788718) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646729) (lf 9371657643955939688476) (lf 1646729) (lf 1646729)) (node (lf 138554371817644) (lf 16577101844) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10403094675) (lf 3424633) (lf 9445579727140221845530) (lf 10403094675)) (node (lf 134702859460757) (lf 1008916277022687304) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 1035913683719208988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040562678857908) (lf 891820490371940420) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6862900449933387776138) (lf 1026927927625547800) (lf 8117450188125295378468) (lf 6862900449933387776138)) (node (lf 33539064504349) (lf 1144039658134208579) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520860) (lf 9298023798844391161900) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9335178535360133824700) (lf 1062946278210371592) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517413531813) (lf 1144001176099864606) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 1116988374764159022) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1099004218327990436) (lf 9371981927318366765128) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3383707) (lf 8117414146134136815628) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 3178765) (lf 8191237151226128269324) (lf 286727)) (node (lf 125906229502117) (lf 878297596123529256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441222253865304120) (lf 98965711093812) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7449927751) (lf 8412724220483030745172) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205152083657170948) (lf 3342661) (lf 8781713106670514438158) (lf 9740205152083657170948)) (node (lf 130303739076749) (lf 900818890849321012) (lf 130303739076749) (lf 130303739076749)) (node (lf 1486246157188972610) (lf 7822176177757792567324) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129856897071) (lf 10335182874) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29139004465171) (lf 3187075) (lf 8191345245313766752282) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 1035937878545055816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255881) (lf 9298275991627431346204) (lf 15101255881) (lf 15101255881)) (node (lf 2040055) (lf 1112511166905303108) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 1116976279800709144) (lf 8191345250811324891172) (lf 1286173)) (node (lf 35738221977645) (lf 1117019164512288870) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690001951) (lf 8265096202707324796972) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634616894) (lf 8707745983091911983112) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597579) (lf 3490073) (lf 9445804899425009385484) (lf 1597579)) (node (lf 15503515811) (lf 1026927928699289640) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 954873081829687368) (lf 680003) (lf 680003)) (node (lf 8121016393) (lf 9150621013826612281444) (lf 8121016393) (lf 8121016393))) (node (node (lf 7379454317793767399556) (lf 3539285) (lf 140747421515796) (lf 7379454317793767399556)) (node (lf 131404458745999) (lf 1144013270727770164) (lf 131404458745999) (lf 131404458745999)) (node (lf 1638544) (lf 9297933718055750565916) (lf 1638544) (lf 1638544)) (node (lf 8657969263) (lf 2023600) (lf 8657969263) (lf 8657969263))) (node (node (lf 6641530511650192507012) (lf 107212585435160) (lf 15839133804) (lf 6641530511650192507012)) (node (lf 1368215) (lf 1035944471856726100) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227720) (lf 6862963506918730334248) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980599019) (lf 7231754255613330292744) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 878304192388087836) (lf 999920075367235676) (lf 121508719730843)) (node (lf 103916399665309) (lf 1144052856904466556) (lf 103916399665309) (lf 103916399665309)) (node (lf 1144036915530088606) (lf 1116987273641852972) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841345) (lf 7231790286609372577804) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 107761669537806) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 878307491996762156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670170696942895236) (lf 1035953268285292644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 666607519627640840) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3375457) (lf 8191246162823429537812) (lf 1171471)) (node (lf 864788446912544936) (lf 1116999922454822970) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12544308438262509764628) (lf 8265006121918684200988) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056403) (lf 15839158380) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 125357412974692) (lf 120959567364166) (lf 14429642887)) (node (lf 12416622761) (lf 117657073221718) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 9371846801737359360040) (lf 14967070875) (lf 14967070875)) (node (lf 68727329366109) (lf 792714907404632072) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122608365592731) (lf 1116999920441557020) (lf 8781541999571487998020) (lf 122608365592731)) (node (lf 9298023808194401697964) (lf 1026907586123563038) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2105569) (lf 9150620990736868098106) (lf 2105569) (lf 2105569)) (node (lf 70926084087873) (lf 90169349013516) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 891809492772634638) (lf 9597689991)) (node (lf 7315234853) (lf 954858787842981934) (lf 7315234853) (lf 7315234853)) (node (lf 4899528713) (lf 7084360455804573614104) (lf 4899528713) (lf 4899528713)) (node (lf 13429788193594314408036) (lf 1112510063635562508) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956877) (lf 3285391) (lf 6936714446720102334490) (lf 9731956877)) (node (lf 33538661720085) (lf 105562445316160) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002017000365523092) (lf 8265105201110486532124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 1062939679261089828) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404224882845128286226) (lf 878300893584719896) (lf 891809494249029668) (lf 10404224882845128286226)) (node (lf 855787295844221082) (lf 1144037459983581280) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890978005) (lf 9150368781461153497132) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224653533) (lf 129751499767816) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 29139809902597) (lf 963877533244899358) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575599) (lf 864785696119324716) (lf 12953575599) (lf 12953575599)) (node (lf 59930162274341) (lf 9298113886230101524552) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162371) (lf 8707601870102859120652) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 8117459182130410602508) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 878304193193394216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 1008908580776837178) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720846534) (lf 1035945569556414550) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 110511187370119) (lf 3293511) (lf 6936669407425293664276) (lf 110511187370119)) (node (lf 1062952877965025420) (lf 1008905281906409524) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794187) (lf 8486258964412544385052) (lf 1794187) (lf 1794187)) (node (lf 110620845065368920025317422) (lf 738675004706947098) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801187861) (lf 3416479) (lf 107763145932836) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 1117002671837872200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 9150341752166807830558) (lf 14430052505) (lf 14430052505)) (node (lf 2039929) (lf 1112510067527876678) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 1143997877564981272) (lf 8781650068370359042084) (lf 33537051025421)) (node (lf 68723839311917) (lf 136348770959472) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 9371900847131911159852) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 8781541966586139164680) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7158066364012550996100) (lf 3277083) (lf 792714907807285262) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 107213658914856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 109960827371592) (lf 1728707) (lf 1728707)) (node (lf 7584129097) (lf 9298276031209849946212) (lf 7584129097) (lf 7584129097))) (node (node (lf 1155085) (lf 3490135) (lf 8191093040436098662420) (lf 1155085)) (node (lf 1071961176731410574) (lf 900822189384204346) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6107603027) (lf 9297942725255005323292) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 13154803780) (lf 958547) (lf 958547))) (node (node (lf 7822230220957683957892) (lf 107213659177000) (lf 108864268189756) (lf 7822230220957683957892)) (node (lf 1515577) (lf 1117009265149542484) (lf 1515577) (lf 1515577)) (node (lf 1117015867253129368) (lf 774711502401011752) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816731) (lf 8707493781512778776584) (lf 17114816731) (lf 17114816731))) (node (node (lf 121508719730829) (lf 900827138327379996) (lf 1071978768916922462) (lf 121508719730829)) (node (lf 139100906021021) (lf 774704907478728732) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337444088922204) (lf 9371846805035894243374) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023743073) (lf 8781316788803793485836) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074117765) (lf 3440943) (lf 129751902421006) (lf 11074117765)) (node (lf 828759099802173576) (lf 1026915282369413164) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98530627489893313900199942) (lf 1144039659342381156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726115) (lf 9127780360) (lf 15906726115) (lf 15906726115))) (node (node (lf 1216014783430647814) (lf 3539297) (lf 9445795896623801139220) (lf 1216014783430647814)) (node (lf 864788446778294416) (lf 1144021520219095098) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 121510330785989) (lf 7822320292945868685340) (lf 121510330785989) (lf 121510330785989)) (node (lf 1728691) (lf 15973376110) (lf 1728691) (lf 1728691))) (node (node (lf 10330428896601853558792) (lf 136349106659448) (lf 140750776959046) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 1135024766928781398) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 963862686750916648) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8191020976244990836744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999886538786652302) (lf 1144021518205829148) (lf 8781641078763290329156) (lf 999886538786652302)) (node (lf 9298023808193998979228) (lf 1144001176435408926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 9371846814931498893376) (lf 15772459235) (lf 15772459235)) (node (lf 141304358969569) (lf 108861046964236) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 8117414147233648443406) (lf 10134610055)) (node (lf 33538124849165) (lf 1035935128356700206) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 6641539521041959993372) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314358828) (lf 1153057303689166860) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731940489) (lf 3482023) (lf 990888685380272154) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 1135012668542779456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038163) (lf 8412724189696705167388) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 108863462883379) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404369013426501148690) (lf 900803497686532120) (lf 7231970443788607258660) (lf 10404369013426501148690)) (node (lf 1126004372998078618) (lf 125353654616164) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766813) (lf 7084387488397454164012) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527037) (lf 6936714436824497684488) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274378863047984037892) (lf 1035914785042776094) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 1008900884195442732) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 8486529204579442917448) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293443) (lf 891809492638416908) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 8191345237617185357836) (lf 1335429)) (node (lf 1368103) (lf 900827139132686376) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 1116994971833925690) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870067985174806694) (lf 1035951067114553440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 92919001391241) (lf 3244363) (lf 11812372500) (lf 92919001391241)) (node (lf 7449468943) (lf 1035926879670681652) (lf 7449468943) (lf 7449468943)) (node (lf 7449731143) (lf 6641602571436743295004) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 882803943590625306) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 3359103) (lf 129753378816036) (lf 99516071190675)) (node (lf 1515671) (lf 1144024264971190339) (lf 1515671) (lf 1515671)) (node (lf 15101239449) (lf 774706004842872862) (lf 15101239449) (lf 15101239449)) (node (lf 17249018041) (lf 1153057309057876060) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237020685) (lf 756690508633669660) (lf 891820490170613828) (lf 51129237020685)) (node (lf 68723570810909) (lf 139647305891952) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025195679) (lf 8412724198492798189612) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881521099734106302) (lf 9445723832432693313544) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 9445399576558056931342) (lf 4630585349)) (node (lf 10920724715757726105608) (lf 1135014319756378152) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940565910847266882) (lf 1008922874427998292) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6778593321) (lf 1135043453861691504) (lf 6778593321) (lf 6778593321))) (node (node (lf 1206988891270258692) (lf 3277149) (lf 1071953478270435348) (lf 1206988891270258692)) (node (lf 97318524526737) (lf 1008908580441292858) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698602707) (lf 810733702350274588) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 13288529990) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 107214464483380) (lf 130854501072956) (lf 5838675991)) (node (lf 8120639541) (lf 1144030862913814612) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 8486340035802906968104) (lf 6241869851) (lf 6241869851)) (node (lf 9372081034554964132026) (lf 78074452492296) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282651873420) (lf 1008913529384468508) (lf 8781532987974186729532) (lf 990895282651873420)) (node (lf 106115557073053) (lf 1008892088102420508) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101321437) (lf 9298023803242437673012) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590881) (lf 6936669403027247153164) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 6936714440123032567822) (lf 13221798021)) (node (lf 1342104577880981538) (lf 107213927350316) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1035945575462789314) (lf 1144040758854008934) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1126030764565946594) (lf 846751500763291656) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 96217938911367) (lf 3244397) (lf 107762474844186) (lf 96217938911367)) (node (lf 417827) (lf 954870336271843392) (lf 417827) (lf 417827)) (node (lf 16443482325) (lf 900805694897848348) (lf 16443482325) (lf 16443482325)) (node (lf 8121131109) (lf 17181335680) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893321) (lf 139651064135806) (lf 140752253354076) (lf 10268893321)) (node (lf 16711622809) (lf 1026943873429831776) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 9150593959243499175976) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 8191047997842755108872) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8191210140077751713934) (lf 810734803673841694) (lf 9445804930211334963268) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 900812294115098664) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 9371954901322555981888) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224751809) (lf 130851279847436) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 8191237152325639897102) (lf 13356032135)) (node (lf 103915728511141) (lf 1135002772938129454) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646789) (lf 8412426952121298173980) (lf 1646789) (lf 1646789)) (node (lf 139104127590573) (lf 882803942785318926) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3539315) (lf 7231970438291049119770) (lf 1204243)) (node (lf 101716973625493) (lf 954873081494143048) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 1026906484464451612) (lf 14430036119) (lf 14430036119)) (node (lf 16443547861) (lf 1112496872717058108) (lf 16443547861) (lf 16443547861))) (node (node (lf 102814874558611) (lf 1008889888743620632) (lf 8781496945983028166692) (lf 102814874558611)) (node (lf 35738222026781) (lf 1135032459752079460) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 9150422824656682041388) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 882802293115224072) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905424130211) (lf 1116999920575774750) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 1144008873016803372) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260036) (lf 9371972920119112007752) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3449251) (lf 1071953477733564428) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 8707863078881247084556) (lf 1335431)) (node (lf 11745435815) (lf 963877533915988008) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231119024) (lf 105562780860480) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040425) (lf 1144037459111051360) (lf 6913040425) (lf 6913040425))) (node (node (lf 7379382255801213173892) (lf 3375445) (lf 120956211920916) (lf 7379382255801213173892)) (node (lf 105015240155279) (lf 1116991672963498036) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731087) (lf 7822194192156302082076) (lf 7449731087) (lf 7449731087)) (node (lf 139654017630382) (lf 12013830180) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 99516071190661) (lf 94567328669740) (lf 13154779204) (lf 99516071190661)) (node (lf 1466519) (lf 1008922874092453972) (lf 1466519) (lf 1466519)) (node (lf 16711950537) (lf 9298185920734395400222) (lf 16711950537) (lf 16711950537)) (node (lf 8389615675) (lf 76974940848136) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 783712106397941788) (lf 1153029268558577732) (lf 103914386186389)) (node (lf 106115557187757) (lf 1135043458626453624) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144037465621479638) (lf 9150611975841031946284) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2105473) (lf 81373255860236) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 9445426598155821203470) (lf 2483200005)) (node (lf 101716705222821) (lf 878300894926897196) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940565910645915652) (lf 1144031962760986710) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8120770601) (lf 135798813253640) (lf 8120770601) (lf 8120770601))) (node (node (lf 702640716170477700) (lf 3211615) (lf 8117450179329202356244) (lf 702640716170477700)) (node (lf 106114751766697) (lf 1035935129162006586) (lf 106114751766697) (lf 106114751766697)) (node (lf 51132995510293) (lf 837755300114546716) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 16577691740) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 116561319952468) (lf 122058944790596) (lf 10671546515)) (node (lf 3825541145) (lf 1026938372113596502) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 8412616109902717845544) (lf 16846135515) (lf 16846135515)) (node (lf 68727732019293) (lf 8707502788712033533960) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52228882915343) (lf 85771236016156) (lf 9445795918614033694780) (lf 52228882915343)) (node (lf 139100905971885) (lf 1134992877669023772) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248821471) (lf 9371846811632964010042) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 8191048000041778364428) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 8191093037137563779086) (lf 4764803079)) (node (lf 1342130966965370914) (lf 1135014320024813612) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1035945575395639430) (lf 1135043455203901560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930661) (lf 16577036300) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 783713206245908618) (lf 3162479) (lf 129752707727386) (lf 783713206245908618)) (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 16443416725) (lf 8412670146501176623132) (lf 16443416725) (lf 16443416725)) (node (lf 8389566549) (lf 846766893926080548) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393353) (lf 756688309610414104) (lf 130857722298476) (lf 12416393353)) (node (lf 8254873627) (lf 1117015862219309152) (lf 8254873627) (lf 8254873627)) (node (lf 12839366271999406669852) (lf 9150611973642008690728) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 107761266884616) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1017911383462019235) (lf 900806796221415454) (lf 8781713149551467921500) (lf 1017911383462019235)) (node (lf 4228243487) (lf 1116985076229275688) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 9298276011418640646208) (lf 7852630117) (lf 7852630117)) (node (lf 1157564759124410560) (lf 7231862344203410636812) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 8707754993589701623822) (lf 40134926082057)) (node (lf 130304812916909) (lf 837768491234181172) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 6346436651858344083484) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 135801498402836) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161191059) (lf 3449251) (lf 7305793443383040573466) (lf 14161191059)) (node (lf 134702322458773) (lf 1008916280780783688) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255893) (lf 9150620974244193681436) (lf 15101255893) (lf 15101255893)) (node (lf 991351) (lf 1112497972765573188) (lf 991351) (lf 991351))) (node (node (lf 8043492070650799079562) (lf 1035911486507892760) (lf 8707745998485074772004) (lf 8043492070650799079562)) (node (lf 68723570860085) (lf 1144039662764933220) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763703452) (lf 7896107278036934131756) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872510601273245884) (lf 1071953477465128968) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125905692598437) (lf 1144001175226966046) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705601592) (lf 837768496401563700) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9003074083391570215076) (lf 1117002666804641864) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178761) (lf 8781496932788888633356) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p38578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cee55187bf15050abe95486eb0dde0abc5468a930a1a18dc54342af804a1bbc00986eb04221bb437492a9091e008c00d8b3b0a1a142428880a30af204b41578b431c8f2c8c31b8af696872d0c0f4897b16ee2c04086855516a301fc7a64b43968625ec31b896e968704348568f450aaa01fc5884b3b8dd24aa45a68b4316761eec5a34b438dd62cfc0f486ed1636009437780130422008c00d85230a3e04b44ba80a315f6043403f8f448c030d4430085030a2a2b6656c8b3b0f8e2d1a300cb4306a2180458d8ad50a122c7c3e38b2a96870d2c1a88a83151a142454788278f8e2a6a300c02300260d2c1ab812d06a24aa400d86e70c022c1408688270a1a14240518e4700fe27be5688afd0f8e2c22413c2d3065e2b6441389ee94d70bbc4bfc8530fea208c0a6460186a20c5418992a9015625fc5a18ad913de180410c8a6b05621a5c5a387b116a12d0e95483510a1a2d0c568863d15cd2d0e009801b06ae14340518509255225fc582810d0dce008c1a5812d065e0c5c18a83130e0e02b4055802716861b1430988d103ae4ab43e387bf155e1c945c952ad95fa4ad44f44aaf8f7e1ecc566872b174925fe557802300260d2c1ab812d062e0c4c05680ab255e075c4bf4b4386260c44056836f0a122c1408686e7065e2d0c5668b670f622d6a566c2d30f662b34413c14d06e6209c17787f910ad2d0e1898311015a0dbc009801b06ae1434051850906961c5438392a9004a1e5c3cc869709de1b442e68211055e1f1c5608a7104321802582c35706a225ac4ba8509156b25dc3e38982955f086c9568601155e27be1898311015a2ad41b787310e562d443d38b4c92ff006c009897f168627bc086850d01462c1495ac07f1e9d4abe011801306960d5c096802700364abc4bf8b43021a143427980a308862c14959c07f1e924ac62318f4aa55f086c9568601155e0c5c1898311091e02b40558ab506de1cc40e685a6955f0c4c18880ad0a1a14243158afd155e1ecc1b7873116294ab61a88ad90a1a18ac56846018dce0b4c1ab871506a20cbc013801307a20dcc187885b0ffa214417782ed021a07840f181e912ea258c4bd850d0a12110c93e86770c014aa651892a9145948560a6830f242a2082479c4ad11e647f2955c82511fe21d2954c707255228842dd92ab14220d4438c86b70dd2497c51a87a314714aae38387bd0f6228d451c86e90e4a1c641898798a5531c1c3e387bb142228d41a892a78dd21c62464c8c911db23bc47652a587d61c9409dc13b0f31298653d8a6104a62b32951c3bb036d4a86364832ca53f1c94368413b891e02b40558027004a006c00985a10276073294ec6f9060d4a4e384896b25261ef4163929713153d3e05680ab1e6a3d3c0df8f40855f004c013844512ee2c7c5aa8a8f15fa10d40f482aea53707342d05299a5321f1c3dd8aeea5332b743de8b62a52f1c943ba827f0ef14a5657587c716bd4a4e4b587bd0f62262c4c7872507ea1e62948cf9f251f064484f528d889a4322945c7bf16b54a263fc8826a50f2e749388ac4a50b16740eb51f785ba47da941c2dd0e121cc4368528185b60c0a183c2db060d49fe05480250026084410783bf051d49f64bb898b0f7e25aa492c07f124949ee0ad80a29feb09941338ff4a3ef1cc48fb4fdba2d609b47ed527984da19243355277923222a293ac7250f2d3dc60548f2104da3dd2157c07f1ee10ab61568321055d207e473881ea4e715040bf477f85ba0da435f832c86030b6c180477b8efe1adc3bd527185ba1cac1b6526f8de21df436285f8a4db0b741b3526b8de61df2934c3d324cf1014187921510e117ee38582270ba61842210c5fb0d72180220ec4210626107270fcdd71c3e1f0c711526586260c8412652639bb238dc3d38e38a4c31bdc2fb525f8fa60fac3cc525d86a6093a92dc04f24814966054804d017d495e20a840d0659234627984588c87221432187f18fe22342060c0a9050e013c0605255a47248f4929c8d724a323e4440524f809a06ac05f524d80a21112427c299061e213c47f885e88b710b422d524b81520144060524997422d7c3d98aeaa48f09e4060425184461852125c24b062a094209dc13d02761684247802ea48b02ac06e524384561734308521b88ce486a920c0a9018148fe4838842a47b108c2f08037087548ee059880b0fda220421d52398bc219a291bc345083548d62b09233901a48c647388b6a45f108c2f3843aa45b108c2f38043087548ae37886d0a45300d411a808290931fc442452278c9a124a912c043084610ec0f99223910a20ee461883aa443193433d48459212211290fc0cf240f481c422521d8a8e124a901c03b240602ca90dc05f010548661a7841e91e71acc455890f11e522264838888a42f0c3c42892159232216a909c241014148464218907100d483e03280cea3f70fdc39291faa41b201c409c9071025482e4838828a41320ac903c9091029481646d88c3101d480e0f79201901620e647c8838a3ff155436f874c9197233446551fd895a13aa8fdc7090b321f2c3cc51f98e16088c19651f787e20dba102c3f10e620daa0fbc1f7040a00ba8fac3d5080947ce384869723e308ac30b51efa3de38c43188d62a3df186430f8d64a3db186430e8dfea3d7088c30851e9817606ea8f3c07508bd4796198837307fd) (ReplayFast.packedGroup 6 0x54254bc8ff10492a361f283668c031804954813b0a262786586896f8c7a2e3a413c0ad01560514942460182762e3c5af86fb05b61eec3d79295173a2e841a283b50e4a0c1426c8778855f04140a6413b82760abc954860106ba2a3c383896f0e320d444138a8292df1ba455187bb153518061ae84e9004e006c28f8459150e18ac54b859d0c6e2a4a2cec7070dd6256418a871886bb1c1c377834b0e3104ee15784e90e0e4aa401380230036004c171835d0e321bac37684490276148c28f812d01461164723859d12f61804580459d8c6e18c4584413b804a0b8c009870706ba1c6437582110dda1ba436992a9055e25bc09d8b330f762caa09dd2a9055e1c1c1ae87190da61bac37486ed004a0b8c009821112de167435b813b16ee1eec5b7413b891e15e427487070c6e27842928b110f4a2c541f5813a93c307a419982e30046004c09689e113161eec4c149e185a61c1409b810d05e242b442885ab0ffa2aba4b7c48f0af2009c009844906660b8c169870500462c7c5aa8b63095a07a431b8afd0a4a04b44bb810d05e242b485488510e7a176c478459d86660b4c2ce896f163e2d545b181e907160bb442987f5104618dc57e852524fa04dc4b8c10d029925be2ce83330f7e2d0c5bb81e912de49f42928637162125be1698137021a25fc178495d921e208a2cec48f0af2009c009844905c6008c56a8add15c22bbc0f4855522fa10d45688525025a49f408690ac86bb4aa417182af0e0a13a4383848f015a02ac011801306220c4c18b83510e2a0d5c2ce851f0a3204b44ae896f15aa2b744b586e7021a04dc4b88aab13c22bcc5468ad50dce2b7424780ad0af22bbc2aa909306ba25d24f0c70507ba25d24b8c0ad06de1cac3988aef0f4a2bca4b7c4e9004e008c24784bb062e0c4c188870512de04dc4b88b1f0dce043455886c513c22adc395928316c61e9c5b349e18dce1c144f04ab1815a0dbc55b89e187a225d2478c7fd11e21aca4b8c137062e0c54189831106661c1427480ad0f8e1ecc4b889e106de2cac09b87050dce04340a68acd10421e643fe8583155f22a48fe49e1826e1c1436289e10c2612b4086844b029a13b44efd277104125c63d980270046123c25d833312e21b144f086e7021a277c9418aae93c32d0c3928b3693bf1efc19982d30dce04340a68acd10421c943fe8b891592216c10d8ab492e31ecc2478333015a0dbc4f085a10f3225c24b7c48f015a02ac558495d855e13a4013848f0b3a146428f835706a20c5c18992a906661c1c05680ab0036257422f896f13be2ac693e89770f66263c546c72525361e624efc31506260c4419982d30e0a02b409b8a8d163e277c5a187b302a22cdc41087250ffa0dbc42d8ab1156b0f441874a8d826e0b4c38280ad095a1b9c086814f1042208c3fe87f51152214c45091fd05de130c1b883730b5649b455b496f8e0a2b5456e896b095a1b9c0868137029e208441187fd0fea22a445091fd0b56130a4aec59d0a32147c1ab871506a20c54954833305c60b4c157870712ba25bc56a896b15c21b9c086813703d2053c17889ef95b2208a4b7cab5026e25ba4b8cb370dce0434566496f92de2d6c3188b5492df0ccc16987c702a22cac5b788230dce04340f487f510a60bc24aec025002625642e6846d0bfa17dc105867725322e4c9458ae6924b0c5418987970d8a18422cec351055e13a438392a90b3a14544f7862b0036009c22c8315124925662e68612924b18f45c086130b9a18dc5b7459d855e13a400d801306ae028c38a835125520b8c38380ab0152008c09685290b3a25ac4b8896f151a25744ac89250b7603d42e089830f624a4c4c74afb90e62b66487885292b32b647a7810f12b202b40548af78b8206ca56cc0ad015216d40d98959021e3d0a546c3170626278605680ab039916760098027088613a400d8459062a0c4c19982d30e0a04dc2ce8af715aa01fc4ef815110421ff442d830f07ae0f441ea8b37156227842cc8a678e621e624efc21b04322c9c53386150d2e2cac3d88b368b3b04dc274801b004e116418b831306661c1405680ab0dce04349598ad10b3a16ec0eb89df07aa25d619982d3046a08cc90b82f092cb1ff442d830e8b3b04dc18b83130e0a02b4055814f1e6a3d0441087fd115247f42c181bf03ae277a157c7072552009c011801b00260abc38c83570696167428a85090a3e04b42218b1b151a25d422c8afb0146180608692b28b3b1c1c157871906a216742868ad88b3b1c1c15787190c020d5c1a892a90036004c051859d0a062b6241fc8ff107d1676383871906960d5c18b8313015a02ac0138023002604b429484430b3a2a3c58f897715fa043409a807f1e922c144f4459d8e0e1c641ab852906960d4418b8313015a02ac59d859d150625943d98135154e4a144eb459d8026009c22180230e0e1c641a58357025a0d4418b8313015a02ac2ce8ad512d62b44086813500fe3d144ee4b0596a2075a2cec013004e110c01187070e320d2c1ab812d062e0c4c05680ab0f8e1ecc58281350b3a27849428b368b3b02b40558135021a167458a89fd00fe3d160eb8f4916a313cc958459d8e4a1e642ce89f09677008c009812d091e02b4055927d0af204d459d8b43021a2d4457789f90f66075c2ce8ba496a31efc2aa8b5115a12d0e59987bf15a9)) (q (ReplayFast.packedGroup 6 0x248c3e087b70f562912546c0ad015245cc87381911fb91a5e34b82b09507008c00987250ef21bcc37a812c948b12445cb8b930ef61c9433d8a3d8de21de2491ca210c762d6a0f3c13b091e008c00981e70af6248c0d6812d16360d1420d83eb12ef25dc4f4cb670f522d6a4bbc7c10f562e5a491c13b03ce123c2bc857b015a02a449181b107760f0c5ce49238276079c24785790af602b40548025002609840d88b3b07760ebc3b9820b12c6248c3e28a8315aa28444b581e3021a4252491c261004a004c105870f0a5614c437f8a21163e25dc5b38ab7151e2b7449186d9104e078c08683d108f627a47b8813512e9280e37a88a886130b6c18441e78276136426a84d703cd258e3d587ad15b9257e05682dd15192406392877691df0b0c4a04841908223bc480491f81520094009828b0cee0842454c2db068a0c120f3c48f015a02a40f381b10afa247c4af87c11536260c45489be92bf02b405481b1151e25dc45489b4923f02b493880a9036202ac16d830506260c5c1a281cd13c226d455b8add13d20ddc0b290d49153042405680a91f3e422c0c7909883cf12f4054802500261fb42bb877303ce257c51089970f8a28441da83b91412280c1058109212a09947cf41e786e20d04454921703ce2a3c4bb8a4b136a0b4c36d810907720bbc56e88530f861fd484d90a3104619240a9807f24a9079e1a08739004a004c3e087ab0f8a29141dc899b12c6247c51e820b0212425484d90a303ce07a4324866b24a610fa522c371015a02ac5418a4515e625ac4d482d30db60eb40848aab05de422c42981650fea277441183f7039a04cc0a65217876a0efc5ceca450f8a292a454c8a9076a2c6e4f08a6b95ba1f0c5ad49e18f8225be3e28ae6915309840128013041622a4491c63508422d52454c7c11536078c31a8421137225ec08490948fdb1fb451087b71469220656c88fa8fef292c3db8a5c8fdb18ec300cb930f6e2d6a09dc0ad0152009400992a90276180454f82d3066629ac2a787ed110217045af88a909b215dc26a81b1173a0dc437087bf15d60edc1d08a5904162b140f1871f05da21543fb89110ea21964332842116e522a64c38a9f091e02b405480250046004c597812d0af204340d883c314b2082c0f19094910329ac3f6848f015a02a444088a90362235e26c8b04915329ac440813b0c022a7c5ce86e125520ccc169848f06e2248c52c81e305da214442b87fd0ff222a4452896f11ae15e24b7c54f015a02ac2da85170a42142c0e78b2f161a2d2c4fa8705095a04e427684630981248e3f683b7027622045ce8a6b15d61efc2e08b5e91034aa409d8601153e29ac3f6833305a615dc59786e711020dc41dd83af07862bac5628a5907a2078c17688530fea21cc1fe4881827629ac3f6857516be180454f80ad015206c4938815d158a22041b98aeb08360fac5c787af1741220609d80ad0fda4aa43008a9f14d602a40d881050aee2cbc373854f06660b4c17788570ff2229426184ad1696143c4f047ed94d6180444087ec91af146c4f048818046004c26c812e83a70fa40e641cf839e0c8c0e947ed827629ac30092a916362a7c4e29217015a422c0548f9f031e4264491848f097a135484d803d12de2c3421c8513110215f43f687390ee6235c85186a924f1485e05680a9004e006c0878109165e261c26a85050a36116458690bb03123f3c2318fcca177435c23190d894d704ec05680a914d6423e0d989c51e832e245a1cb43032e391e0c68fb2971302b40548b8894d704ec9548a6b13c12d4638492a494d704145a892a90276180454f833305a602b405480230026146c2808987024e2d2c0db813706e2391c1dd8b9d0dc229aa723c51324f92d46954813b0c022a7c19980ad0152008c0098b2f1e82423c5ce8b51025a04bc29081b7077649f25a8c0ad015206cc4e2810f1c8e2d42847ca9f165e1b9c16980ad0152008c009908f036606dc082812d06e2148428782ef16be2d2c42b8555095a1fe445284c2a11f2cbc54f802300262714097810f0ab62d427a0d2a902762782593c6c50ee9209e1fb8826959b271454f80ad159a0e5c1be9286959b271454f80ad0152008c0098987024e04247d28825a11e064485d4601959a04ec7a089c5164e2c3430092a9015a02a40d88b3b06e20e9c1d985210a0e2b14575898716960b5419c83d10e0a04dc1fe887110ea1ff43fb885b104a0c3c1198150959b04ec7a089c50c022b340d685c1091e02b42bc9271158a485c93ed295171d485e5af848f015a0d1420d83eb07d22e842d189f50b1244cc1ad90dc959b04ec7a08acd13893d3e37a8778959b02b40548acd036d3d1645883fd10f31fec43c4f4182762c9c5868601165e4aa424780ad0152008c00981871e8204a40ad852116be15ec2ab90db1fa2063c7b19131046a0be48894f41830e04ec5938b0d0c022cbc24780a91e8215ec2bf8521130e042c7a28f9f031e42641df877314b23d3613690a29e8b02b48454f4182762c9c5868601165e391c5a14b51815a02a45a84e47815a02a42ab8b5f0a42261c0858b89a522422a5a8d29121252d0e05680a91fa2427c0c490da9677123c05680a9036606c41e08578964f04ec4b792a89637123c588c5c10af52c162e08578959b0ecc1e08ab595d62e743de8b8e956317342fb4aafa556) (q (ReplayFast.packedGroup 6 0x11f41274a1589921b42508c6c70ef1214e0998853141b1c1c504c355254d27a63cc892313cb0fd434d496f93ca2d6c4b78b8e93cb4a544f287c115b9214e0998a0913d22d7c3d78853174127a6099897713ca1f044f48adc941304cc5ad8b8f0f8a25dc57389e9869a0fac20d49e58f861f145ad49e186420c4c127496392c64922429cb8f252a0d341f58419058a253a38cc70706aa1c623f6c7070e3104ee3e08940826704ec4f287c50f561f043f6885302662b9c5168b9713c2143c5a849e58fda214c099813b144227944f48b510a1e18fc57e49e58276214c535496392c62aaa4e8caa7021e2cda4a9c1991f79247e012801311520c1c1d8820e904f209c5c447ed82761fb4429c133027602b4054891f10a62bda42cc3f112a5214e05680ab0b76073c28585210a2e041408e815b10a61b6436d8a8890a72794009802708861bfc4f08a19142a287450489d1095a04e417787f5115613b423384631ebd0bbe16980ad0152214c45082ef09860dc42a781b68ff71fec42c49e586820cdc50449d785a60bba48fc1330a4204ec48f89a9956e265a48fc1330a4204ec48f89e11519248e38487250f29247e491891f0b822e2248fc133069e247c28b8013004e1484221850b0036116424780ad0046056c09783b512be106c1f583e90b4e26a450a8a1d141a28e44e881650b1e440488184651ead26a601180130266145c09782db069e1bd41da830308360f9c1f58325064210744af80270a42142c00d845902761704248877b0ef209ec3628a610d3a1ea430b86291701263e48788a0923f04ec099891f0a422782491c98f1246265a4d0c57f104d263e099852102762adc491c5c1104f041405680a9168518060c690d683cf15cc0d9415194aa27f2099c13b0c0204cc0a88ba50f6a2e5a0a8c13b02661ea43d08b928267180409d8133131e1ea44c1413383ce170409d81e70c0226a456a8b1f02a22c6c0998923134104ce4d48151163604cc0f38ad50a26284403f8a87124626b20a8c133135218040f3813b0046004c56a81290a26284403f89e4826704ec1a189a903ce008c0098aef15aa04cc08281270252053c1da834509fe106c1f488268267079c4d4813b06862bbc56a80ad01562c6c0a8814f026604d44eb81d31325275e05680ab0036004c5c48f430b6a028c0e78507104d05460f389a902760d0c5778ad50c0202b405589d707d20734099815093af0d0c4eb8b1f939a1ea44df49d78212275c09a815095df04ec4d4860103ce208c3fa88a115de2cec25e802300262b540948b1b163d2cee3d4863b14712c7e36c8a2d163e2a6c4f0854f021a141c26184ad168d2c7e25e89a1124626fa577c9a903ce2bbc58f8ad58aea2b5258fc023002604a44d88b1b151217044914b1b85b60ed41a286f506092bbe508813b03ce144c4f04ad5815a02a49514ab78c7e26b2508c601027628e43d48a2c93cb2c543d48b0893c318ec4f249dd8e1625624d4c60103ce04ec4d489dd1506144c4f087ad147218fc58a49e193c22842541c0ad0152008c0098129025a0f040db49e18a2618fc56849dd9352292c05480ad03661eb47a089cc935302b40558023002616d42ba8571039e04a44b587ad131e273459b8aa313f925ae0118013025202b405581cf13522b544b58aa313b918060f3813b0046004c38486010e4a27842da85750ae2262c92f812915062adc4d48ad5154625aa55bc023002604a43e18983137e2cac551c10b14a9278609d81e70c0216ec4f04a4b815a02a40d98f41135126865448a4b13412786392870924be1e641f883f513c22a3650887c31459278654686f10eea19dc55187c3158227845384aa38c762b9a546c63b0c6a2dba541c9dd0f8627c252ac0ad015640ac85081bf2115216e38485bb0f3118060f3885b0b8218024f0c25314a9216e09d87fd8ffa1ee43da8ae68ffb2e4c3e18aee8c0304ec3fe860114ba1ed452a460187d604ec4f0860110b6291605582bd146b107c18a82a893c304ec4f087b50c7628d24f0c1e713c212845228a2c9497042c5c44a458276279631f8b0893c30fac4a982531271262e05680ab0b32073a4a9c0ad11df0b74398836e8ffb04ec477801300461ff41d883b7024e04ec4a9892313921ed44df495395461ed454d492382122e223fec13b11de1ff448fca350f6a28b2477c98b0f6a260a3fec13b07d623bc91b87fc904f04dc09a89e48ffb216c10c87fd026e04d454187b5168e209c4f848ef81560ad415483150831216e53887b514ed1ff61a0895f0dfe02b40548a4505aa0f64187885b0ffa21440db863b17262a6c4df86d506fe0424177460192a61ed44a541e78276079c49189e10c02292c4f4872514d60ee43bd87790dea23bc48f49e182761f043d58a2d172e04ec4f08600950704dc09a8b4d104e27e24f0c9e102761f0449181e7015a02a401280130e4a29541dc895f0ef62a0c3bc81b9158219dc37a89bf04222dbc54d837d03d22a32555caf30f8a2d9a491c13b124627845354a8f90ea23f647f88fc93c3278409d49238276248c300c6010f6a1f045b14a4595921ed456049238276079c4918261004a004c1dd83b5041629140098023024e2a3c555863b137d2a3e54787c115352aae0f1863b155604244c14aab815a02a4856908d03223e82522c13b14421f04516492384c2) (ReplayFast.packedGroup 6 0x236c33549d1807a2742553c023002a0312544c05509c6110a53dc039016e48143344a779186236a538c48d0b41299e38483f114cd1e66384879886cf0eb4395877686070b741d2830506060d9c02981f901fa00ba535c04b08f6111a51ac355049d288616d811d06920c124c9c2dd13251ff63fe8ab493fb179491249f983b2480a4f8cfc90322448a4e9c5e503e52696408864910de227644e848693270fbc1b3498b87d6106249ac80b0106200e47c8802926324c44d28383133524c61c28399148124b624880ab153e24d44968931055a0f9c49cc2a904561a62498c0ab2086124434e8aa6925b21641f5898b126224b249aca9f126a0fac3e9841f069e0d345444935953e02ac82180ad21a6124449a81bf224a16fc8958a350d3a44a414b8a7b14ee1e8c538493581522a7c05690d31f9224d42db85bf224628844e98191132524d60558a9f015a073c4f889f913fa1e8c2e3912a926302b486980a91f92009400980ab12720d6c0b2911d12520edc1d9893104a6099449a910b14d6082a553c935052e44a246ac90911a904ee3cf813a95472bec4eb44f5815a02ac1f481450399074e24780ad0156168c2cf84f503a52a7e05480ab1537128c2548a8d88fa03d2544c0a90026006c05580f50942028a51ac0ab07ce28d21b0c2d502ca0d82543c2d506c1298618b83130399288605680ab1441295643889179232245a525c539037e05a2522c323083d28e64e680b293b716d40e7487f921221fa4eac88911a5274e20e83b70742274c4ed825313aa0f9c5224a2187d2107c18b81cc9413482c40349d193a202c24f4c4d90af5274621c89cd902221bc443499f884a12640328451019a261e44688f9102d260e90680cc92ef056c04f485591fe21524b7c10d13ad219648c886490a7214c89f496b832242424acc0ad075249c2429c0ad01561fe682381bf21ad1fd64cf89a504a6266a177c1911ea505461118612827704ec09980ad015205444298ae705de145437985170ae213fc5c78983168e0d0c3d68137172e1c943bc83710fea0f0454d86db036604144b747f5a3f627c442c8ac10ae2144c58489bf02ca209c27f801b004e144c22c80ad09ba42ea177c13b0b8202b40548959036625640a881330276214c5738105165602b405481b715060dc41e085230a42142c54d8b8f16122d1c19886e713ae1bfc3d684ad05de215c5cb87f50ff247ec45588a513e225dc23184c492b30544099813b10a62b9c05680270046006c00989bf104e04a429185210a162e3c221845916121eb45cb885923f62b044f881652175214e4298959083a0b144a5495996562b544df80ad0156008c00983b5025e2a6c08788270b6a073c52a89f090a72b544df80230026145c2b889d10a2e15c43798ad5137e124401180130ef21dec364896b1399054609d8133092202ac01380230036004c4298ad502a2145437985170ae2144c27f845912b2261c3bc877b0d8e1b244b5812713d227d61f38a6a92d70d344b5830303fa19ea4f4c0ad24e22b542b886f3004e004c58d84e7159a11143d4867714c1261e56a89870046004c4e8c3b5139b049c41349598e121c941f587790eea29ac93a83b90cf61a6c111895882a304cc429834d02762b54011801302a21c2439283eb24be16d420d841f076a0b14097897f904e24a20a8c13310a60d3409d8ad5092202b401380230036004c506815105b61bd41da8b1b12d649c4181812903fa1484285867b08b2107420d8777057208e419286c50c2629843d4897e82a32b544c380ad0156008c009812f139a16d40e789e90f5227440a849e9815a02ac0e78b2f153e27d40878a54939b008c0098ad5025e209c4c3c9c50f5227324b5c6f1069a0b6c1da82030605214e429813b0266283457587a915e625ac378862d15c125de09c84ad09d925ae3928709141a2bac4b5831306a61e642da8a4b0c722a0c2898ad092d72834575896b0c722b424b5c5130a4225ac2da8a83149525ae28980270046123c28384bb0a421c9438484910f3225dc18d83210da21734510857512d5214e09d8133091e009c01187c310a61c24392885914122b141e889e90a2614842838b2f130e2d2c25d833b026e1c142568a870f3225dc19083f713ea28e435c86f50c262a7c22583731e8a13b2543c0ad015216d4541908e94731c245048987165e1c94248802300261e644bb831306360c8436885cd144215d44e2812915452886392877914421dd24f4c709141225fc11189e8944319ec1429297049127a64bf8b0d0e4a1c2401380230036004c4c589f513d2234422c8799124613fc28584f10636182459789870da21bd454f812d021a29524f4c9590c5e2dca4bfcb0d0c462e124bbc7250e1212444f4496f92fe275a429c7b10f8604cc5068ba0827704cc09d8a0d12dd04ee4298133069a0eec09d86f10fda28845c789bf150e25da510c133069a04ec37887ed10a60eec51c8a8712ee2882543c6f1076a0eec24880ab004e008c00d80130e121c941f5879924ea29ac34d82230b9a256446884f308da2d442fb81270ee6209a535c21f05720aa251cc9b50f82271209dc85302660ee400983b5004a084c1a68a3904920b144a5813b129f1c1c953413b8276253a51cc49106420ca410f82230d3649d44bb92a7171e28865d087af16bd287627985a09433)))) (q (q (ReplayFast.packedGroup 6 0x1e342cf531181f206340b4530f8e6a0daa986c81301994c2e069920704b1196e32d8562a613007404f530783b20962982c87d0a6e217a981c5e125c94c0637b85f8a5ff13cc22b52fd88ca10e297dc85f11a54be612c884b11394bde02880be912f1e1c44b891ca5eb1e743ef52f38c5e18c404152f1852e0962977c53511394bb60ed802ea5d7065c01c80b6a5d3015422452e7890a15822fac5ed0bea1b42972c4bf087d4b8e37592e18b9a17e296fc8c30d1d4b7622a802ea5b714dc7b852d98c0e114296bc45125ab1a3c969c8c3111d4b4607e817ea58300c4058528f80aa138c22452478c92217a91dc05d019947f602e91ed852e033a8f2c05d019d2d4603980e0924b168c48fc73107e20da2122c1bf14960014066423d847a0914196491980e6036a487c05d100e204c067490d819e001c12c464388d2190a484c03d2475241e1a2891e91ff108c96048f983124a3a47bc709124923d605492468873108c21c443d884610f221fc423087d10de21184368877108c21d44eb8e0a13aa46fc70523f91c4637f871089db1c1427647878e021e1a3c4c7010f111e16380878488a710942294451884a1142466c61b23d90bae16982ea85db0b4c17642f185a60bc2227c425089d228e1e891e490f70b745a8486b90f621aa44bc8ff112d217647f885c90df23fc45147f390de1fca425c86f109520f6437883c906721bc419481b90de206a449c9091125003e484800e906f242441b48af919a22ba452c8cd114922f6487890c90cf243c433484d923221323f5c8f90fd5223647c888c90bf241c42f47e7920e1f9a44dc90711bd226648388bc8d6723dc359489791ea1aca243c899090d225644b84869127225424348619136121a42fc893090d0c3e430830e90bb217c18747e990ba0c3a007c7e9001d1fce3f9800e8fdf1fbc00747eb8fd6003a3f3c7e7001d4b3605680ab039d4af621184690bc200dc95e520f8932483a93ac04b088929ae2158a6a82a31c2c0a852738e1249d292fc70924bd493e0569272a4871c2c92142518e1609420c0c0ad030105f6056817c830702b40c14185815a061291ec4692479117e216845e88af10b422b40d981560362070c0ab01c1479e21691e68f2b1c243ca436f85ba0dba1b6c2dd06d91e76384879c8f2f1c243cb417f815a05fa25dc42f0975030e05480c2818b02a406240bd815202f23cdc7090f35040e1708102860b0b6c18246138e16184a8f8c70b23e1185e38586168c1f1c2c30751eb8e1647aa308c70b0c211856385861488bb10b422e4459885a11622ebc4310bad11062158440889310ac22444478856111a222c42b0889077e16f81de81bf02ac06f40db8156036a05fc0a9017d13f638684fc95bb10ac96646c38d862b72544c42b151104ce3cf8132a49b02a492748e788564932472c4bd0af52306348859511ca239c46052cf90fe2002966c05709c217d422452a78a7e4a9a7dec4231f794b2e11885d9041d23a614d832c9187230c4744a7b8c9209b453d52c98f061a4223dc2a30d35110e025842b09aa11ec22152c780a6083a962c42508ca3ef61368fbca58300f413985e7247501a603492c0a58709b405952c180d60cb295fc26d016d4af621d92bba4a619a2402c86f1009029e40480b0814b029400880a6a57310ac26a805708854ade2e284a8a56b1d242b052b380be2b5210ac5bd0fc5083610a8017041903760558071054a0372958c6f10ef94abe1a2834f024d4ab6259854ca553070419652a78a7a1b42952cac10cd9218e187887b10c52d6e3f08b5b0fc520ae484882aa54700a4096529b8856110a942c0ab0a8e071494252999f9644c40c890d4a52f2004404c90910114a560ff824aa52710bc24952918b76128a945c42b00ae11128dcd1b30e8246e2579c0ad15e5081616e8204a50f2b7c57a87ab15d922de45b88e711054a160bf801d01b5441e883901703263efa883c18f0336441a93ec72f0f313d16533869c90873d14421525b8f1e0a9c34e436b85ba0fbc1b55255a4aa066c0c98fb2a4ab3f440c790da966f02a407381c5166d492616e836aa42f1d0c3a49084a2071b445d08431092544063a1874922ad27a62da89e8a17705b4005825ca11f01340ce80fd025d423600f820e9f7b00f42f0923a810f12f42bf4085810e00040424fa1885615e427084cf1749044e089881d91f220727b8c0f902d920a64148f45920e21f2456c8ff11590da616e83689e8302ac03380e901b52c7e3c68b1e974b124c5d0c6550ca61b425cec011003e0a3c1074b97868a105a4aec21105ee0cb2450c95d11412e4e0158492971305240944b678f26168a5b1c6b90d8a1df25afc78d0d392d6e374877c96a31cac1b44b4d88621b425a5c34f082d2d1e2d5856096870d3420c4b3b85ee04b259bc0db002202fa597c0e724b521b6473886c902321bc4084b2b831e02d245ac90911692c7e2de85a295fb14ec3c685b90b452bde05680fd24e52bce07e854702fd2bbe01880b295d71c3438485a695cf1c34384859e95bb0c7436686108487090c0514643806e179411a864308752b56018808295a304a41d9812c905f178c0f9476591ce20ba3acc7590eca1b42566c7170a5d2aae55580b2958b1d2413a819b0cd6481405a4ac194ee22e255bc2e105be00ba55ac0b11557481433548db9186) (q (ReplayFast.packedGroup 6 0x18c431d8df2a98b350c6a2862d1a7d530e40380b2a98310b4a0588d100e603d24c1c05d130552fe0de85a0a97b065ca4a94bba466157aa5cc87f266552de0328450a96b039c05f54b38e560daaa58c09f0142087c0ab54afa4621592076c04501d952b61368ab4a95706bc13e80c2a9530d4c12654a780ca113aa52c7490ac5528e23b94a180a24a6a988c5372621527e45b8562a93b10e4a4dc8b70abd05660ac949985ea049aa4bc64904b9525601c81970161524e0c89491807a02c232dc423007a12fc0cb80b1100e202c406885f24a248c432d843ea49f004400e8541034a060c92780c50afa0fbc1d6887aa91f011405f548d86ba082aa45c22b0c21208609b8335029a2084411927715b213ac35789d6a913151c0c04225805e2adc112832c8e4f1c9c394849287c30f843c252058076178c90247cb8e4a1f2c3ba54878e462a1aa42c6df0ab61d32a41c3b3083552060399244a8ff1c6c3c2547d8dbe0cec1c5896ea8f744f4a3cc741228151de03684590a16027aa3ac3d5080151ce1e08a20a8e31bd4510546f826a25c21b5c17306d551b6a368d451a82186c69f546da8da18d43148deea8db37ec30f8df2951f1ee419e8711151e1002a35c64d0cf951a63928798a8cf03c406154658022116a5a3c535168d50960df8539284a0332a31c53b09255186953875b0af1517e01d945d84e602ca901c2730bc6480aa1cc4252871516e3c6869ea8b30fdc3ce545789764ddaa19c5c32865515625d937891eb013c47a545394e2167c1fb8796a8a3193433c544f90062e229fdd3fb25a15136246867aa89715042bd544980de495aa23c5b92625511602681ab0189510e26484d726f151062a08182a61b4c343ff543f890e48c42ae53778d0219ec3939376a87b1fac405543ba41a47f241ec83d11b950e696c8647283127e613289f8a86f0764a1ac23504ca480aa19c7670af150c601892058cd24814059542f911614dc449532581f24c92a16c0390165090e0ac8242a45f010c421922ea857151c0ea54298c9a1a72a13c87d1711509640d889c95e7071457954138df2504a96fc1d903dd03ee07d832c90c34b7c43052498e564922911d22303dd213e017811904250f661ec884ea6bb125c9ae5423900a020a0e4c1c901b550862e686d0a83f15142a193f2a83b010c2f3843ea837019424c80cca833223444a5417902a21fc91e541589ee11625c4c0370872020425e8b88a79323c49e449e98a7606ac4f45413840e4a02a08d2471165503e3248258a81b060c9d0817ea81701b4216847511a150260d280bea80f4ccc43e94059026500e14b920e85570c9c1555401908610ea9ffc5d108bd4f469e8924ea7fb15f42bd86f30e4e1b423f9c7f3110e10ea1f8c73107e21e5a9fdc3ef03054cce0209332a7f322f43a540ed81da4fde1409240a6170a5c98553f58a9615249f9c5e90bde1b429f8c7ff27df222496c53eda5e2481c90753eb8d1e4fa64618818a7cf11b494d53e5844e174c0ef415f8b6a15e20abc15f02ae0cb29f1c49b10bd23a606d88e924894f861a48304a6f74dec05b53df87da0da29eec43515c54f6e2689378a7b314ec2da857aa7af07240e5832c91d30fcc47453d583424f4e07e8182a7a3070c9e7c49303061ccc1b453cd9002202496053cb84da204405953c992161d2a9e3c80b278b494491e53c383f600ba9e0c86b0d654efe18981d0a77b170c2bc4b3b82ba2cea9ddc64b04b14ee6037807106594aa60e192a8a76f4de4249498f895a13ac261898f11554ed60ae815506594ece0299280a76310b4913527b808e49ea9d7c07706594eb607e804709b2056c09453ab89de12ea9d4c46327294e9e066920d01614e963b684e50afd4e8e326921d815a48729d0c3ef10f54e7e9a986d0a73b17cc99f539b846a486a9ccc4611f794e5e02e8080a72b00f42f09393a6f602c29c8c5ab0ab94e3e42487eea71b0a1c9c5c04f01894e264e692e4903f207c4065387869a0922068c49d037e03429c2c0ad01fa049c9c1c1f5005d4e0609386fb02514dfe1a39280a6fb02cc9bdc9cd08754de632893778c9e1b429bac12702521bec94053738df20c229b8c0f90312292a9b7c4510526180c34d536d84ca4bc29b5c26525d54bc632581d925e14da637a867ea6cf4a9c368865109254d963198c92a6c7176421d5361912622fa9afc42b09254d763258892a62f125c98b535b89e212ea9acc49d23c94d5e1188082a6ab11a4967533b893a4cea9a9c0ff09754d46014820ea3db127c8f6534f8be64a2a963d2c706094d3624c8607052e04c62288987241d04ae098801502554d2e130867aa693098405952cf806208d498c92cf15a94d0e2f885eb26854d1e2a486d0a68b19e4949c76d0eb64a9c94986d0a6874a9c2be857b0eb628529a0c3ed10f54cfe326827b0cf54cf60cb84bf13a14cee0df80cca673118c99a53378ece19e2486c80f100e2124409890ca66b179421d5333897e10e2998c28124954cbe39c8678a65b201c05b532b80ae17cc22453298b9a1842993c7c90ef147f624f91fca5b3125c96c53258a7222744198168a647194432784cb09b61b42990c53702d94c7e443931d902202c298bc5e508c64c5a98dc88910f94c662f2846908754c5e21d860710fa222422840a7814e222a98ac6f30ef14c0e0209302a627) (ReplayFast.packedGroup 6 0x575e55d885916f5575636d82ecaba70d14ae8c6f52501573605480250026084cae68fc6ab9f0e2c55d95b316ed57360128013149e084cae255cb823a06c24d0c48f015a02a408281b1060a26e437a86fb13415726822835b2071571e13280a904ce3f52ae2c26d222d570e36d93aeab83090410755bf84820a421f0c6890f621c8c1f055bda04a099c7f555bb8e3e2a1aadcc3ed0d39032e324826d0166203c4038a77241619b438f86e1150e1d344eb8537262203e4065550b804a004ca8582770425542e05480250026084ca858210ab6f29dc93c55b588d24e4a4c1c983258156ce05683ad24e1096e91f920b04b6095c242800b02d956c645e88faaae3127cab855af8166480690081f2951f1b545474255a87a02ca065c0c901961f9c12a885e8fef0ec41da87f6ab5b265c31d89c489eb02b405581cf091e13d43ec87cd0b3d56ae19382b0ab53123c05680a9036206dc09185788d5f1c8c3c344eb8d5e13aaad3c0ad01520f042ba81b6a79b00c402e93cd010556961a386f904060c1aad1c5d92725568639185890f0d018e318939280c30184031885ca6df0d2c1824a5986961bbc940486d89324dba3fbc7f714b10e6e0c7835b016e0e6c436880cab3f07640f649fd84ca27f2acec49101520d1c0fe829125021be437a8678ab371bec09188a8ab331da433e4b33815a02a40d849b18ee619f2004c009019d250e4a185570ab22cca4a1c9b10aaa27224a0c943128200ba4c5c3510fa2262aa58c3f329614fc607793f0ab2f13642944977808e25daacac6eb0e31292e0df8a4b2412034aac9c3b7083956460d79584ab1f0694062558d8ee21b42ac5c53b0b6e168aac4c19d24b148ee24e923aab0b013cac255878da22e8421894628507013c1419240ab0b0a0c062558386920c02121c0490485560632581d904ca1a3c4758258aae355c4067551989e65462abfc06525b155f615180e52901555629b9554aa2b479410c805d019a00c4040813507be5452abdc48b005d55e61519480aaef1fac423825caaeb056c052530da61a0202ab9c2a3248946d6804826923694236008908caae320644618690aadf007c2fd845aa73700d49cd52d5892e4b54a9d556d9122206c067556b8d1e23ae42588eaaad311ccab3c06d08b555962e6860eaac7203c424936caac309949b6921125d5557e13280b2aabb019c92253f1808a490290dc05f08ce4fc490d555b902a2024a4a55599062555e424825caaab0d6c0c9816caaa70694a475551868e0c02aa7c2f90415553691980b4aa3b192ca8e554b8be217ac36848c181b649140de8293118155163a4864715692e4e056854b06ca2e4a44bc4992a891c8639083e30b1a225a9b7c065102622249b780ceaa930a2406148f581e223d2a3bc5bb09494c7623e804501de51dc98e5547807a10e2aa2c88910260194a5380cd09d252faaa1c5c109455506234805d259d54fe2e0953d88e21292a9dc05f08a154e62db84a491cb061c4725537887222dc2ae5535910a29dc33355338b8e12aa98ec47301de129245dc561263a22eaa98c6cb0d72173422284e6aa5f040425d552d8b7e128aa5dd4bb016d2346216846d11a154ae0399529885a2342a93c40f047e0b3a4b8d4bb0169131e19a8970861b04e446f41538aaa1b7c263414b82a60c340a553af866e1c4203ac075275d4ece09580fd0dde0d2c9d98128a8970694a25435386a6548ca92c327049d548e04b835302c154861228806aa3f07140c2551d8f061a32a8dc1952269546629d859e96870b145a1551784d202caa8ac33f2429544e0c79490aa23063c122444980a21122a87c269016d543602f84650101542e160828e889f125c22755098052005c09652a380a64a8c109550781760a3a6dac4ad098533161f4950298cf0fa40e88317083531966628c65021604246da4c6598ce3192634c42d0925319e633810f18d154160398458931f04e44c75503869e106a5c9cb93030554062368440a9ff220417854fd85861072a7dc80b24a24c660219318a9f3014c0968029042153de1ba8c00a9eb1264a534cc598ca32d40868cc4a47706fc91d54f3832a02c2a78c26f016d53be5d98bb5086a2ee2a76c1ad0255536636c87109ad715c437987749ad316641fb879a9937326c82c85e120c1326e2f285e320f10e4e1c68393070236c264bcd6906fa325c1b98c9a86fb35a41bb837d1ad53516a6c8d450c4235027e0c27b28d535f602e930d010535be134826b1f8135a664c8d69071235ba6b6d4ed1afa35b41b98d78a9db53b46b7837f1ad553b61bc838b1ad153ae2c3898ea8ff0484a3f54e9807a02caa73cbd90c763122a72c76b0b0109169058813093a0912a71c09b0495538602e80651e514e4e01e9392a9bf050401746438846190aa3fc6fb060d246e38d947f0e9a22f448d54dd8ff61acaa63c917118d034e032849901a55316a6394c499fb18a467e54db90ca242aa6cc63b0c4a37eaa6bc6230c7218f46b14a39807a28e421c54d5891a534e38587090d315346032805d1ef1533e02e8082a99b014c093490988462422a65c489091e0c7c03c8ab69b8317842f18ee09b7738b46e0837f1b7553269048a4a81f7014c095812905b603eaa63d4c7299218f43178d5ea993531c6b286371c55531e31c863f0c663572a62d4c5298e37c431a8dfea98f))) (q (ReplayFast.packedGroup 6 0x508c443491d8a6a4f8a483c46725b123b632386a30cd121de0ec920290e711e4253487180ce3d04a58955c90df0eb49a0485981fa05f2426c42d00ee4bb241fc69509251e2638f874c8f0b1b944eb474b815a02a434bd2552531079e05680a903cd0c362c3830c89eb043c2ab8db486bf1bec09093e0865f047459941d38df6048448340cb872a07ac1764061815a01843cf80cb16ee074c1b8927115760d7c527837506f60e045708a9313721f5c197959b28e22dcc48e8b2312f623f41ffc34329b10d7e0e9837101962ddc030879f06be2b843eb8b6f16e60cbc48e88fd0c762894ace95c315250cbe05680cb16ee074c1b89271065e2aea1afc0cb16ee074c1b880ad24e22aec1b98a9306ee26e4a38897b06760d7c5bd83dd00c21e7c5b7840510e2245caed894486bf02b40658b7703a60dc49388abb00c21e7c3e687c915c22dcc1e8874b03af0cf448288790809074e0658b7700c21e7c05581d315c20ffc0eb8b7b10b21f2455d8b7316de0d7c19e887511fa1c4436d863b0c422a4c5128b6b077e088c527825314da0fd434b41d780c2032c5bb83ff0ed2075c55d95b312b2571a0ebc1d315c20f5c03080cb16ee0ffc3b4879f015a02ac1af872310e2219448b94870d5e1e142c1868309ea29b43c4883f13da0fccad581d6907f032c5bb858902ca2d544dc95a72b8d1e2627a8a6d0e4601843cf81d315c20f5c1ff835f10e2245c3c2868310ca521c0658b7701560f0c5b789b90d0a05945b589ed04560fcc15844f58e4601843cf81d315c20f5c1af8871122e1e143448b6e87ff074c57084f507fd1d2e0658b7700c21e7c24887c90e4a2dcc5b7833d0e221b4c36d86d90c762a4c5918a25068e0c14ace84d90cf649aa27ac871122e21d447e80ad01962ddc9388abb07a201843cf95d90ec6170c5aa84f516f61f245b98b6f067a1c4436d86d90c762a4c5918a25068e136418244f580c21e7c35785830b124b344f641d381962ddc03087d90f9a2d545bd874b09ea074c4f6858922651d2e03080cb16ee1f642098a9e87ff02b40658b7724e22aec1afc0610f3e0f441ff835f067a0cec5b983a712f50cbe0658b7700c21e7c3ec87cd09ea2d545bd89ed07ba5682065c0610f3e032c3c48ae10fa21f4c5b98b5516de1b5441f874b122223f44378711275e0cbc1a183410c4218e4549897b144a2dac5808223013a146c287925d16462cfc20989a10aaa36d241fc739019601843c48ae10fa6216455d837106fe0e1454995a913711d2e06580610f122b843e88b730daa2dbc3e98b5510b22aec38f879f015a02a43a6874b0a9e156433189b9149e0edc0db47898196216455d837907a20d7c41f897b06762a3c3c48b72907f0d7c065885915760f441bc83a7151e2dca3c4cb550196216455d83d106f21c7c030879f080221cc45e91ff16461a8628c84a2874f149425140cb81961ce403087e106bf171c0304133a4ee242a065c133019629b2099c3e702660af44a24133892202ac49c82ac81971ce4030892d0826257c55d82530195018624880130036008c0558061026604ec5bb835f16f61e9c3d087a515c22dcc5aa89f5069a0d74291851f0a2a14245368a930fda25ec5808b23025a2cfc22c86b9021a05445b586a10d164a321afc06102660d7c1a683eb083e0184099835f058a25121afc06102762ddc57087bd16dd0186030912a85d304d419d8aaf28e901861d38a4f00c209ec5b789450582542c8678a2480c30e9c527806105d22b84ae68a9306e20e9c527959d237d0ba61d380cb8196293a030c3a7149e018457080cb85862512030c06107a20f5caeb4061874e293c05480611526032c4dc83bd200245e401d81d92b5d053641d8107901e02ca065c0cb00c22a4c1d38a4f020e21d44398a97117a44e41df83a516ee2aec1af948516461bec5478b7306961474281830712f62cfc082833b0299041eaee8944819701841d38a4f015a02a487e90e91f8a09fc01d81d9221207cc41d880f28b901861fd83a7149e248405680a901560b4c19883ff10ea21c442a886501963a6c87e90e91f8a40fc13f803b03b20184884864905d226e43c48b770cda56cc4698abb0fce2a1c08386ad13ad1e2617187390dc20f244eb8359020e55da174c3ab07862aecadd8b7681970cc41ff8873117a21d447e8855074e293c05680a9019640047f582e913720eac1e18abb16ee0d7c370874d13ae153c08281b285d3061c17489d7275e043c0848b73164614744bd42e985c602a400980230db61b9c1748b7316463ec414cc51d024d032e19883ff10ea2a5c42a80cb0312275c36d86e716e62c8c28e850312f62cfc0a6c1370299032e19883ff10e622f443b88ed10e2213448b886510ea20fc42a83a7149e02ac4a282c1056e28945368b6f04321e240659071053209fc35190888f1300c401d823681970a5c49080b7100e09143c48b7b10b22aec06586aaa37f28945b790cf8c760d745b943a784c2124433d8261015a02a401280132bc2573c109820f2bc640948848269225646fc17c90cf031225144dc82bb074e29b41298abaabc702a41368fd8abc309941339024ab9f02a48c9826d1fd557361b995ceab8f293cae395ccabbf1b844eb55dd85820ffc19c8a24abb71c8c1e880ab07c21e145368683056e0ab2aecc0ad015206dc4dc83772531) (q (ReplayFast.packedGroup 6 0x1bc42fe5317881e0b3a972c6a70f06317281fc6a7207d4b6e0cd9392a59f11f476052c785f2083295dc2d505a60b3c946c3a3076a2ffa4bdc04312f50e6e134839aa42309d4aa25205893a509227ac6e709e90e4e24d951c86fb0e4c1be51ed866a51ba874c27324093bee021931692b312644ac40cb8dba032a77cc04129e52cae13a8b2a9a8b535c6a24159808e0562778c31d29953bbe1a294829dd3010c99c4ee588464cf2771c04125c93b7607988729d770cdcaea4e95893252da357c3dd0d5d3a461ee94869d1f150c9d54e57831a4b6a631d2bb087527f61da95d293a70d24a3f40878dea51ca007c00f13fa021c14289d31db9021e00789fd1de21dcc16a82d718c6176433e946b0c8a12340438ecc98c7003c4fe8ef114831dcc34049fd801e0b5416b827f1d761dcc4fe8645091a193476686810bb2021e874803d108e2124928880f087e52440c3808693fb003c0b7c77304fe19f20b6d20902dd03266308c250f72318a007c00f1d763a54777816d019200f474880ad0a8209a49d88e56820f4b1c106400f82da00f4520826104f6003c74a810702da032441d884913fa3b3412ac64b04a927f632689fd1d1e3b8c0a6c0ad0a8231a2007c00f1dca05344fe4e5388c64b62520cebb02da0b4416a8e951ca63acc7748ecd0c9a3f0491094d30eda1d6c2f592a7276202b41b6826914813ba601e82d505ae09a432580b32422097276fc06d08e62822729cebb1d2a05b4064803d05aa0b5c7298ee31d1e02b42a08269276202cc766880f0c96555a74ac16d007a108c16c82d700ca3a5275dc00f1d75394e2f28e529d2b1f9c40395169caf02cc766880f0c96212412a4e53807a09bc72980b284ab0b5416b826904b905b6064800f007a3bec74a80ad0a823ba40b6826104f63b7c12a8ef927623b34901936c84ab05b413082d7007a108c16c825482db3ba40078efb01923a542a080ad007a108c16c82d505ae05b477c93b11d9a192c14b825f108e49443f5805d1cae4a3423091eca59706849d6528d807a10ec2ec85e51dbe4e242fd956882db108c16c82d700ca1f9c3f5887d108e4a342ec816d0876119472b528d85aa0b5c33d92210c8a43a4766520f827a07520b6c42305b20b5c03287e710fa10ec23085c101e612aa064d28d08460b6416a82d7275e524440788071092482c0b3816d0192483a946c18f1d51483e242825e9de3003c77851ed801e550c75d4ec181e6129a73cc849292d274e01e82d705a609944e9814d807a0532729c80f10764a322c9c8d30cd9044e29a8592801f39e429a81131ca6056c23e8047001e4f4404f400f801e3b3424f803d08460b6416b805b0fd6192c44a4e799d82394ca05803d08460b6416b91ed0fd6205c73c51ed80ca3aca73cc00f23da3b32089c1131cf143a614b825e9dcf099497c4e53801e3b3401e842305b20b5c725805d0fd6205c8fe4e498f321a722a9c15d2931003e211800f275e0174725847d0846003c9d7805b0aa64e4c2f28e488aa7003ca48880f1076108c9d7805d00b611842a989fd1c96392674e8ea31413012487449fd807a0b5c16985e504de07ca2a9c00f08464ebc02e8065022639e42308a090aa63a1c0cf8ea8801f044c0c3819b001e118423184691cf2154e50485531c96011c7438ea91d6603f40ac842d2ace056c93d860d013e4e1407982488aa74c84725400f8336061c089803d08460b6416b800f1cf2392400e801100b6509c3f3887d087212f4a1a812902b627f2228c6f90bed003e01e842305b20b5c03284990fce1fac007887d102e222c21c920f08a2154c1498603112a191434d4e49830e282401e842305b20b5ca118ee71ca6392402e92cf284e1f9c7478029100e1ffc43e80b3010610ec13092ca9dcf00f421182d905ae014c4fe805d259e1f9c403887d016610ec91e82610bb2488477349fd85ae0b4c4fe4e5381fa061c01e82d705a64f1ca1389fd93fa394aa13c42305b20b5c02e87e70ffe509a9e3c0fd0336061c01e842305b20b5ca1a954710fa4f1c3f35435897a04bc17c8ea8a8473acc239897727a303cc751532180da3aca504c1912926282499053c780ba392a990c2d905aa4c829d7c2d905ae00f4a1e949093cb279434c5389809257029a0c047085a02b407e956f005d4c3e2e691eaa5db11d493d4113807a0b641699495097e044a966c0532a9d4a6601e938929294a3616b82d3007607ca089c1970226202a472d54711ca5242935c42313a1488e25f941ca42701440624af783422bda901c849020d47fe23c927484ab019412a51bf8b8212928bcc53b02bd4426144924090e303a443850fd8a6a52f2874c0f32425433e2319392a11316a425250718092484a81fc60718a14006077948e9e8320e44234e9b822e00ba5d2c56909252dee0d08b8896ef14849514b738b8212a25b7c1d90bca50d25a6c42f16992dae01b826d278e02ca5aac61f2a752cfe0738b3388e2129a591c01500324f42580c0e52ae52b8623584a6957711dc4734aaf90da1ffa2b3c42b099e159c5d24a978bb24a2a549c4ff08ad2a3e3038c2c90ef08d443b4a87884a14d424a885e94db1a6c34f83f70caa293e2cc8798944b119ca1c49ed81e24cc24dcc17b261d2686084808492f7488c21d495988ca529a4a2c05109aa4a6a49cc49d019924b602680c49243) (ReplayFast.packedGroup 6 0x56ac00f806f12b94e8657b93d5274252c2b2cc4712a852dee07e8b7aacaf171c254565588e2128ab00c2db2c01533601e963105f24b342ec8029087653344438149100a4e5a042c2770109594e02982f92c624b3401481dd24c204bab28c4e9089d3e4623484631f21593e32385e10d46318ab26cb5503364cb2421c8431d65592e238845a85a309dc16856498bce57724e6d2eb139a3b8ab23c2972591591624e885e8cd71d04335564386ba0842b20c277058d121e24392310ac555c63c19570a4731aa491c5305a60a4ccab1fc6470d4a199ab1ec6470d46199a986c05d261958ee384869ea32b1aa43519194abaf0be4aeb56398752060a866c19503364332aebd5d7259958de29d88968cd71a94335550b8d4a542ab1ac195016d58ce5779297272d58c613b92c6a6fb17649be562f8bc2542ab16c26d15dd58ae03a9528ac53191c35192bcac4f127cb12c297121b24340595211833648423c7c2a10f1e1a7a12dc35b031e096c9965623901221fc4724a1589ae2852b10c5c50945587e01e85790afa12f40c393c6ac3b15040d3857ca94f0be4a5354b1834252c2787d4231e1d586e10f8a34a873151ca1c5619835a1602b0bc1a115e558560c79134a9cb06b4a7256138c8e1a8c91c533d807a178499e54a5897e14d4a525611832e1d0455a560f88ca4aca59dc0531675583624a8e70ac1710c40ee802eac130b6c096560784561852b02c4fd0a4d531e2a081848f0f1bc42ff45af8f0e531c2d7560382b613642985601868a0cb2affc5e512f557f64059251266957ee0c490a2abf3126c738555daaba21f2afbc4df05fe04b2560cac10cdd57d699988b72be714dc25f818d0abd57c617b812aabdf468430391aaabdb1c3438485a4abd71ce425e8580abd3076497c48618c962182af3c89311c149ce3e69272abcb0d7c18286f50b01578e1f384188a5f1c1c29755e1846a4b7aaeec43b2bb7494c33655d98c8e2472aebc02929995756323849710bd574e0408083029208c4a7c4e8f899a3a3a5a8c4d916a1561e03781d08ec71d5c3b19586a95f21f491e4883a95e220aae7c73306d957362bc85030fb93a3e07f8e8eab8f200443f9318ab830efc09545d783ba175a335c6470cd5057e29d873902bd56ce097802904254f4e0ce93d2a45f48bca8b42ab86460aaaad7c845281d56ae16d82df042108563c68214a66b010c99a55a9835202f2ad3c63518b1568662c959d8c523142acdc2db05be1af436685f7042155de5d0869caabb1924738554f833e060aaa2c13d0659520e09f9482aa3b06b42bd55178c92099c983550b8c8e318aa76c02904152d4617c94ec854f0a9c5a84e9d838a3a740c254f38c924b7ca6bc83d0cd9532e17c83c6a96f03f40cf8128a96315042bf486794ee19b23f4c8670fd1529e07e819f2999526e2a0818084ab151c12a548fa7fa124aa43c3e9082d520e1f7817903a151fe0ce8858a8e751c42bd8771254d51c62be858109ae4a9a9eac54127a90b2e14f80df07d20b2a47cc8f928e2065c86d547191f2422a9e1c20927854d4600a9350a8df0b6c16f8212a8bb06ec12a81b6a46748cc05b41c980de0722a1ec53703221582a1cc1c5286b038400e8184a84f123433e48e980e223a2a12c29f01bd508e385870d00e6117aa00d4010336065c84c5401a262065484f53e3a26e066c8aa53d1897e526c99953c7816e273421c53bb84ca09a48bb4f578a6e14d47ab5347a66620a498852bb84fe2902946c5e503b225ea759c1d927753a8e33c848d0af139c629c885e810b0be4951820d029208c40424b558a6a192c9f142d99016200c4038889092a2d5495942d1847e0b4216bc2db05ba0f3212bc2e105ba060a06bd11303224342007c00f1ce200f421182d705b2035c13080b3100e1f9c02d880f10920b5412b8293248a03ac7514ea988e2391274ec01d01b539162e384a29c7f03f40cf805305f204ba06bc0d71d451fce2a593468cff123433f40d7801e035c73843cf8c0e4b52179c019005a082a168c2f30419095607e818481af0b440758e3f01ae0f3c16482cb069a0b6416882d7007a108c06f924507d2050c02d8071065a1fac12a8ecc879f0b440758e3f259e00f414987f30bb20f3a721c6f925011fce14f80d701d61a0443d82d51d5209a45f243cf85aa0b5c7668e4b0c96097c234940083ef1adc36285fc81af0b440758e3f259e00f406b9481059208c47668e4b24363aca06bc7f30bb20b440758e3f01560b5416b803d05260a7c25383cf08c2035c9c9843b030e221442481f71d391fce16880eb1c7e4b3c01e944d0d024aec3b78769251a08c4165829b053e391411f87f301ae4f1c25384a90cf6193c8f58e428fe70b4448c87f301b5391650682d3049a0d1c6038c050c5a302271fc2a30c9a11ecab9869d05920b2c06f814307ee0d348fc47f380de38fc19643cf85b20b5c21184a701b6118402d87f283ef391416a82d304060ae449b8bff079e07dc3ae817906dd391695d867d0c8a097a721c45f0a2638fc9bb832d027e12ea71fce3f1c8a486c721528d85aa0b4c94653c78e1a051419653ab878e05cc1e74e418ed251a212ac84704aa3902901c7250f9a1de274ec2d505ae00f474e8ecd0c960994901825ea70b0b24165834d04994b2624d92c8a67b118c21d53398c0e1a9c3c18e34a643))))) (q (q (q (ReplayFast.packedGroup 6 0x599ab5bc187032e062475e96b71d115afe151864d0d355af60d296b69d3b151c74e4aa386e62a8c4514ccd999a0dfc65d56bb834e5adab5cc6e10f115ade2a0825685af06bc3b9828905ad5ad60948349025d5936134964caa9f03f41b2954ea99709dca65564f8ba2184225dc4f10975584e43f8084a7df593cb09800127de234ab59c2512aca17ec10756b181fa06dab57c72b0ef14a86950888ead5b0394ac6c04d2b19105620a87e4a6374c6c48344bb820212eaaf2c3492bc95aae2da84ef28a55aa60188081252e50b22d0c547038a1682b53c7390ac93a8e2e187671d46510c33c56a58ece1a02483c05f120d0e4e4618392ad47151c0e2817ead3703f4aa7568d8a6e289602f8497144958e601a9638acf700d411a921aacd3017c729931b247958fe3a0963eacbf118c7de4b23815650242a081a51645594e13e81a328cd58e613989d58166202c401939a8cd3099c02f864708ce178c35192d913aa19a2b19c6f506115876b33827b2b353ace3038eb2ac2b20f433454f1807653c2773c64b03b23b9a438c47d10e1231641988c4aad71a9c3474eb38c9655ac75955d38c5e18f496f55bf84ce09b47ef55b3947e07a452855598a72062c1ad81d90c96098caac8f70ab5309a4132916e83e70b9c0f9531784fe4c5a900c19505ce480405b558d84fa56a2aaac88510764ebe13392de8aa3154421b48e380864eba470c8e111c621fc446843b00024b62a66c4bf0a6a52729d7c2672c9d384636085fc9c1f21f499a4d4d9a9a383c31d8e10a64310c4245867d264219ea964c2631ff5367635392c89a57367469586291b3d4eb633e86810c9e17f287cc18921f14dd609e937494231aec50850938e1a14aa412c825031e066c8494ec79d8e3b2c196530d84fe59a2950c8c30d19485626c94329087210c99a51758c6210ea882c7732c3943ee3538392a0e31dacb0e4f3f8ebe5632764c18502fe0e841d582ce971343640c4909c96f71afc950439b8eee1ae432b42f784da41c212ed69b1e8507c61348f5c838f5a34825408585f202120b3cd451bfe37e43148d42810b014cad9400583e202140e380048017059c0b5800b090a09720e3c0f31f7a00f405780b31016494421d847d17d25a5ca668b89037656fcaba4005ad3e02140f880051f7a4c3479f40059f7a45d41cd8f671f7a53340298105007a02cc40592510876176440188071112482c4098a39097a108c057805d2c66533cae993af242a0b6c17b9135000a2dec211805d275e3b2c764914b067e071c24e915896f706dc8828471171100160029152873745d47de8f6700a600f4059880b24a210ec2ec8803100e28e425e8fbd00ba574c5bd82e321f644d486f84bd048a45640af839aa1f7585486f4b89976632741608cd70c6232120e3c4710a8e5a0ca9481c700e900160b19555036e03dc0028b88810b07c49d68277010a03cc23e8be8810b5a7c9d6827703e23ef401e8085147243ec79f8f67021658cab18d42b0305546e1de812ca75b07c48bacfbd007a02cc4059251266a445a838c26922e927460328efa83e3274413081f120e24e4c2ec8fbd275a09048468a08a75b179488b50719f7a41c4986d51b214541c67de95fb030e43ec77291531d963b1c86f85412cf60904079847d20e2029400e806b2cbe055a87dcfbd21452396b1b85b7100e21f447244bb899212ea0f8c9d11f7a5a7c0f88f3f9ece00f4058880711124e4c7de93cd0c3e3a548518ee522a659648a541f193a207c4b4f82611f7a00f40c395fb1ece428c772819522a644d47658ec721be15042e080ad0af6587425e84d709921d7c21c86d1169a221c40294cf04623cfc2e784929e7f08349a896389937127c9864a1d8a7628724d0c23f04720cb20f8c9d11f7a07c47b39541222d07c601e8433206a3cfc8308c9b046a4cd49aa9393110a221c003883b100a26840f849d1acf63ef4b51824121f64e4c2ec963113a143ee134843304c2061cb2994cd2c2a4eb487d56a384c25a7cb3d808513a1533689a819b22a527467de8269226902167de803d084653349c980b113a2176440584bd100602147b354cd85f2014c7de803d030e3d9ca66880110fe56ce21d84390bb212f4ad954e589b25392b50c5411623136458856538482594ab4fcfbd209d5a762398ec083db01b4239845882230894114832c80fb07b4002807d02215a6e0ca8f5cad3309a489c55a38d02509cad1857cad2f03ccb4ac47d237d5a4e0c88244ad2301b423a80a30e3214c2b1bc5b72c6d485601e94cf09322564382833f867e01748f280cd043248529cfd3a50afe1d6c9cf568f84fe1a043b79376ad1b066c822568b807a066c91996898e8a2d1ab43c5b709515a16246857eac4f192cb1356838b76287290ac13507be4852ad1c1872b4545d61329174ad03099406b567fa2a6064486f5457a89a515ab3ec265231159ee7de967984ca445aa66c03d299a08c4a6742ef85de3d8ab3bc24101e655d2976c06d25d959d6b3382c9059e0f9c92b9502ace70cb4b2e82cd2ce30fac34e566f85220b22b2ec29d2cb958261709608acdb11f4253566b833e4b42b13c03d2c4d59a620982ceaccf0b6c16f820aaccb071406d4a0988fa2822b31c1bd283555d623e9574acc311f4a3b565f86c6060ab2ec2a10659596e25e9178ab573b947b1495d80a6) (q (ReplayFast.packedGroup 6 0xf8462b48a398222fe462783e1914629541f04bd18ea624dc39342eb87f61dec16682eb15f61df4a2789510e4d2bee37486f518110bae3bd879f06620bac3be86f10dd2305c625893b91460dcc57d878485d70cc4149877b0f3e24ec451837310ea44d442a878505d60764a078649247e164a49dc93b0e4d2a8e5ea80f1249a563402693f70ef61e7cac49271020a02a46028c0717a22a8c31d8bd297a304149388c0707f6305431d8bd0982b1c3c3bd86f50efa1c94afe4c078ef61e7c60a894d1546301c37a87270ef92a8e19e8aa2980b2f5419e80f1249a563402693f70ef61e7cac4927111ea04143a98c05182a2a8c6034c0591ea03c4ac6875317aa0cf4926804d27ee1dec3cf958924e20414316926f18223014551c6db15452f56078924d2b1a01349fb924111ea2f5415f8c1f2b8e3084316926f18392f56078924d2b1a01349fb88f5283e1dec5ea8bdd0fae2f7c316926f17b1507e078924d2b1a01349fb941f183e571c31d8c20abfb171c3f155c78ef6513e3ea84a8a83f03c4926958d009a4fdc3bd87d909514dc6078937118be013405f818724824fdc47a941f18b6513cb6b862d0c42313462a84210b9a088c2358612a89f03c462d93710c76317aa0fc0f126e2317c619863918b54dc602680f127ee23d4a0f8c3326e2316c3178c4c9f1f11347c7541f81e223d4ac6804d017e061c92093f7283e5b5c62d944f18aa4dc430c8c4ca89f0d54111847d0499507e52c8c0b26e231340f484dd221e178488b53b78c4a316a9b8c4dd08414a962df84a8925b06a44965267a4da0da407e854b279d091e1908313048d498e14692409d2b10aca0f93b6924b03bcb3042558a8e0954b358924814f00c40538e94a4131a7434c822b0c253fd643f944e918b4dc4904923a82274c4446281129fbb11dca3b4fdb8c924a926d8c26725e1366eafe94f08cb714d424e865a89af135c8bc4157814a02840358156925b0a244964d95a1760644a904d91ab8e533a3a9c3472ba11d3e3a786ad0ea5101e38183390436499a201c2db068e0cb2185c4070616100a68dc395070636c268acff51fb5344e6898d911a2a163c6cd4d139b2a344c2c28d1a9b2b161c2c48d949b670dd41c783871b6538eeb7f92631c76377217bd13505ee099c7ee5737862a0c9c26e816088df012c237806d01455bfe3c096fe80fb015c03e56b986fe5ae2a3ac33b28e94fbe23193eea64310ac990560d884a5832afbc0532bed549e13b9526a6bb10949ae53fb81fa4fea178c6e705e15cd607592b6ad87104cb6144bb8a9212ea460c49b11814f3e05693ce909f014c42753fd891a4ff2a0cc64b2832241a1c9c9070c0e0e4c4475733846a4a32b98c80324a24bcc21d572f8e5a124ab96c47725715cae2348004ae5311a47725727900e5242b92c4630009565e2e09596ae47039c25357218f161a62b8fc47512ed5c76032878d02631a7434c82930c0604c2b8dc0e72499575621295d4aa5711c4a955719887622dc2b05449aae60374a2457178d9617e2b8ac2870cf55c4e34c89e524f95c4623e8e44ae1f1194436570d807a02c4a02d405100d4c26984887c89bb015426e570b80aa4f9a4a2c47712895c260759244ac4b09b4b12555381de554a984c8891ca515462f086470846235443f88930aa258f2975c015261148d60cb923525d5467e8cd86a9233d4b4eabf92d32e0f1a8c3038647092e1a3ab82c3f50f2d2c9e3788b270bfd5c0e00a801d01415c0671d92631c7b38ec71e56ffae02498c71d96feae031ea43d887a31bbd38f63de8e3c9c771f0c3d68e3aadff1ea43d08dda9c771ee471d55e385720d34af1531f807a4c7c21f56fdadf63f7e8a085e31fbd5bee2f085e51fcd137623b84dcadf310b405481a50a82170425d8493249e4ff42e8845a867f020c19f939689bb137494d56f780ee593ab7ac0eb09515bce2a081a10af55bc60749694aa9f152caa754a583325292b77d45d29115bb62a380ad18d15bae036845b261e0282b74c03d084614dcb74551d8b6e5472b74c85f100e42eab73c01100ee4ca422256e583464a12ae6c1a924b113be2dc853b26261e3427787632b995b8e0e285a2adc30a24b6fc76928d55b7607884a6adb716dc29d8773035a15f2b6cc4772a855b5e64a80bb17c14b9e01880b69c47089c2e98612997702d4407880d14ee48c4973866c992f06f427485a50b0e44ca178c335021a0bc21becc9706fa32ec6598375196932ee1c3837b1975375e6eb96d71ba61ec471156d78f5e1f1c6f04dd78f861f043d48dd69f6f014c17c82129f4b3ff47d2818d1f6d308e3d08c22ab5f56bc40a56d5a48a0fcc06d56d38ece51aa85dc1910161050625c8141020524e60738b729097017449c48339066212c85d56d1a4f22ad44698003247e525ab67c07308b505a64158168ad9b0c74188824f2d8d5b2e13d85fcad93222474a56c785be0b6c027828704155b06326946280fb0c7418896c100fa09ec12756c385ba0b6c13f96c297b7188431d8bda80fb0b7c16d85f30421001e003807cad6f0b74b5b819b031e39ec75e93d51d115b160d1825698033004606837f18454e3e9c7949683e7076401f81f2a85709f40da482f83b200fc173882e84af0c6c18f82dd05c205f4a158256ad871da41e3562784d2589ab60c2df05b617cc1095667858a) (ReplayFast.packedGroup 6 0x2e449e14b85970a2e1c9e14c3d8e1659749214abd82ce3514718862b1ac9252e1148c1712962af45f94c2b937207325fec3e910b21a5a55ec25317f929ae66c8c930c5633fa4a5c239040208f41a482db03f2081c0308b75298a24ec385894b10f6088422a86130c2a194cb39494b8692357a11cc201047a0b14101823918950ad608e816084730b1411e82030402312431c8a6b1855080615a82bf04520ae411e81f50472080412082c50692058408b811d157a520467385210a1e30f420189b90e1207344a54c3d87d20fac4a5c94b177a2fcc6208c3d1796305c6b1c381192d252e216861b0c5a252c96e8c5099cf339c319862d185d339e618862f18b1329e34e848d26b62e8255ec34905720b1416d8a6b119a47e4128815107d6194c34e48cd919a339c6fd862d1bf129ae29084a8865f29ac0b042b5847a0cbc55e8ca7056934f608e81ba994f17641a482c30132423449d8c7502c208842388e22856b2af419785d9047a34f40fc82b512761c2c63a8d63044221ec04784552c0201e41f480de98eb17646538c749ac70d2455e8d5f88fa058269ec23d1a7a005c02993889a7b08f42ec820f03b634f4a8183252ce935760dd94c70361356e2f08fd49a8309ac7fc4d3d8bb20b6c92b8d138e1624ea55ec5d92989254e55e89531f3a064c7d549538316254a55ec19510490e661cc8c83192a0e0c63f43998b4a441c6898399070234f24fecc850c6a33624cbcd4128d924a618286bb02050cbe2ec823d06be004c012848f065e265c10782c304f624ec4948b1b0afe1d2a494c70b065e1244247823d06be0d2416d82ff0e9615ec2bf87d92a061ddc19086c52ce6184211ec35f0692560c7218a5913fa047411e848f00c215fc55e835f13fa08f4ac1811d091e15fc162874b12512fe608e8abd8e96265e4e28635132d08f61a492810d72560c52c8e43047a2af45fc4d419a82187431b86331ac535066a086270c56357a6a0cd5b0c7e389a55ec34925021ae4ac18a591c860b141268abd013a35046a1cd431aba389431c8e269abb189c3118e2a9a8737cc6f786211be135064668c2d19cf18bc3198e30957b0d24126808d0c2610b455e4bf99276184c21694c508aa2af69f28220847b0d2494086b52b06047408b811f13fa2964721822906be0b6c11e821d10f624ea4dcd63102f921ee113887a847b0c84244848b0afe060c4dc82c505720afc8fc823d0cf21a6c92c8bf9157a29444dd838105ed2fe62168bf924aa24aa4dcc93b0456122c33c89b90586031463a8ca7157a29445bc838305ed329e31a862d145d31d65198b910c622dd24dcd2592cdd08a61a483e50452329c940493b8efa47bc715893b1c4d257e2ad8559164121ee116822084530f944af83492a06339c63a89b910f6247c1b48b7b045200846a09482986f156c2ac8c369a8316f43ee85110b3d1dfe117877f1a7e358430e8d429a7f187c31b8df88eff08bc6ae8df10c563892117c22f0efe189431e8dee8eff08bc69f86231ab508be30c86310c5e3502114c22912be0d241f2836916f6105c6738c7524da05e435b8305023e213416d86bf13421ccc362891f0efe08bc34e860e84530d241f2836916f61adc18282db082e1afc4d087330d8a21ec3bf895f056a08a40838221085633d633e85f699db198c89a4ce7994e288263ece5f1d7e066c7564c75aa2a0f9463a92d124d931d6244926698e731cc63a8ce70b1e33d263ac5890b0e33b2639cc7518e6161463e551586920f941828ca78d6e0da2650cc43176e15545da4c43977e30e42ab8c42993f32846538555193d53d6287845b09f94e261a4830502c21be49c4548387ca1dfc0ea9483082e01c4967802f00a605823bfc1db0efd3a6e9e18e428443047c74d421d84420872a5fc037093a4f3477280b114e3202c40188071026545234ac48d0b4e29c434a83f50b7e1e5aa27c6550925507e3a08b46a81f115c22c85cd045a1b44994854b0caa31a24bdc5e5046a25ea9fcc4bf29394dc62329636819b204c42f80cd0a6652fa985c23508d24a32938c06508c64d32937d49105b24e4a91fc49929ea5c74274848d2625239629d88e487271a9c1c952278c9a037415196bf13ba037c34e91fb0cf104c603284990261038e02280e324811d4e0fe8752a2ef1b5c388421d843a00ba880c72d0f29439e2118b549edf12fca5e4d4f8b5652f262bc03d03364dea627c0ab244d307623b84a6982b1d9c2c0413f94ce0fdc0e781d524fa04fc0c14c13a7f223ea604d169046a3dea175c04d01e24fdc92682eb1812301a608c64b261530260788c0922a61d14b2b9160981303c4b2b9100980f0bac02680f1249a56349fb913522621d04b2b9138980b0a5c9694bfba4ca561a5fcd1350bc645cc87391771ede5a348b84bd58d961b142a64bd3806a57825e8c35b21ad2bee21983e09547010cb244a558b32074249dc6251abd1df63be893b1aba186c6b0493b8c6a18a471248a38e1e35343148d4e8efb18ec310862d1ab50f861f091170bca45021f0c5e10bc6443a175c0f12b120134920924d2b1a4fdc47a810501524dc43bd92710f3e2f5455188a30efa0bac4a6872685d71dec3cf88a30efa098417582b307c1228e37886e915f6305c625833112750f86362872517a20f84216872687c31dec3cf926f02a2228c30c8c1317f6))) (q (ReplayFast.packedGroup 6 0x5744043804f017a504c5de8bbb0c5a2ee21d3cbdb023e0d241af828d18762fc412383e910820804622925d074e149429185110b4a31cc2248c770e533234669863d19ed11268d387290c5e18dc64843a7820a0d7c22485d9188627f4290850f074e31cc4a98ce318f2341c67586e3131d254e36b8635190e31b464a898f1911112608f810506920d7c224895305fe4e34629894b1562310c4fe494b929629aa629c34906be14842878c7318a631dea0980c498a733e463b8cdf19f60e9c67486d5131f15544c7495386be0d247218c4319be33ec64689fd181214844a94c4582b62f6a621cc430c6e4d92621ccf90c7e32325edc349051a2fc45ed4c3f8692058418286f90dde1ae4ac1804f015230fc06280bf03f202640448ac9085a30f25f8c11d03690a361238c3b07d22104100822906be0a342468181030a021c510811d056a005420e86b70d721bbc37c9583277a34f461f935123d20a1cb8186570a42143c5b38a292266311462991a697d32fa45f9863317e12ff66268c5f0c6630ca146c35f051a021c510811d056a1ae437786f92b0601246218bfd1a7a30fc98e847d1879314e3a49158988b313462f86352dad310e100828d056a0474ac18a210df20124377841d0a42170c69e94c5187f07f4a919240987b184c4cb4bfd8a8215e25edd00102c127f64fe8cd292a715541d3ccf319de18d4645428d985608a461d83e902fa00741a48859060a1be437786b916362104100869d083a1f74290850b0519091e61d83e91856210410082290692061c1d3841d0fb6091c42c817d03020c14285801d091a1ae437c85210d3a0a3622c8617119a350a123c201030e24a45ed80a9051a122c12380c50022005c5644247874e08040c3828d09160d245ed80a91876504c61e958324b22ff420e87db0a42022412394c4851b0d2410083a7083a1f645ed828d187e504c33c85c312a50a361008bdb051a30fe0c3938b2b06047c062428d84020a3461ec349282608041d3841d0fb607f429094c4851b19641464c37a82619f21d3c18718760fa41008229186e21641d38bdba23a434c0c78fc892a7454c89a819321bd115622a85570ab2383222ace070ab63852224c4492826484a1d3c4550402107442083a70fb911560548187186e047c1af83492ba21154926944512a607e4110808917b6596403c4bdb830e52d222ac1870692574461b811f08aa07f40624455986e061c1a495d1271a2d8c054811f018a080420e87d70692574461b8349282653140fc811f1276184c22a8bda986f080420e884116360d2418286ef0fb92f3e0c38c3718852f0e6a4855b1ab128a65148c3d179e16145e14c3d8b0e162461f4c3b8692080420b4c2b84020d241f3841697fb0d24ac1928104421ae40ef4ac98692088401795830092058212dc26904b52af61f481d092530d2408b892895131edc68242b586920ad24e4c18f21ad266e0ed820e92a712242bd482592a6266c412819721f1266e4a98fa4870326fc4cd8491070219f467689c894bb127c32396249453311461d858f1789228e3ed8580909b1c1c38487dc8e971d2c8dc91348e971d143a191cc8e53333c66d855519a10806100840d8a460e9a11ec42b0bed08e666d8cbd07063272100c3490472080411e830502c21be404c94c4847b1d2c10082bd058608e411e822906be045c08e840d0e5228c447a80eb17fa26e434b472985fe045c08f82db0e161374558820f03b6388c2fd8841194d103611e82ff023a1d2c10082c3047208a41af93d5288a103439494c515122ac2394c2db06be08a411e823904021d2c08e82ff27aa0b0ca22840d0e1614842c0857b091e1224394887b24ae1dda206c2c302ce28c429085810a1e15ec394853b0eee10343e681d1109a228c51486251a7634c46a88d0f1ac6355a514cda71b92349470d8d631c25228e6a68d231b4a371c6b18e18909b213431d86291b4634844518dc51ac6385a426c84d0c4234bc6aa88a31a72358c686484d9a9a34dc6a98d0b1a5a05946b78c968e9708041618239047a0d7c1a4884d022e047417f874b14ba059c04c852101d659642c0850f14521d9ca814a5d847a08e410082c30692213408f874b14ba17ac08e82ff06be0b6c38592a70af6142c9cf4a5d9276083c91085fa909b0c1458d86f90d011d2e1008239047a08a41af82db023e045c08e82ff14ba53143a5884d02cf2af40b38d450c4e18fc6b0474b8e9626a2426c23d0bd6047c08b82bd159230ac4268610935326a44e24c2b8c1a1934420869c959327741908e452a05297616180c5057a143c0758471145a216452e8697146250a4b594a3194622b24647862119212b2631d8cfc9463324c681862519fd28a616d83250642515c03c89dd145228c252ec709240619f4a139454945b0fa461549318b4a31cc89943819262297456483811391252e4a586270c7e323a4a5cc850c523352420c70907d65802100ca2d047a08e41648201040e539c4a54237868208dc420871097b7045cb058221170310b43094a2d929608e46208a2d0c765672516cbdb17b928a65c08a290c4228b451793c2945328ac5148e9a970318ec3148b8317023a6a4a5c2391296310461e893a98830f9c385822b2c0130f64a5823906920b6c61e8bdf18b22e163128c5294632e146208625146228cc9e14c41971e) (q (ReplayFast.packedGroup 6 0x26b6204912a931f391c7cf4943808a02f23fbc34902c2035c1af808f076640047ea440b8bc645f204ec34902c20244a918095011e0ec43fb840b12861c1c377809d2c01250ea91809529891fde1ae94c48f1356c43c441338452521438d8d7a81af025409980d70fee548ca6248a3a27a065c84d47f781ae023c17c87f7012f025c162824a8fef025409994c4822b00e408a430584da59e206bc09507320d7c04783b107660e741da8349060a1fdc43d894302c2142c08f811705f2111c45180d710b228b4a82967904e6443c7ac92c52221250e04783b30fee04cc04a92cf02b6244c5d98bb90c662ef2489c197212d228e5df8bb929de228a06bc0d704e659fa43dcbf5175e156c5f540d987d20f9c06c47f78266025404783b10fee2fa2182c133012a023c1d88be9011e0ecc1da83050fef09b41cc835f22a51df638f822f29b608a2099c0950a46128a04ec99b060d0256292808f07660ed4290877d060a027404a877d0a1e148423e87f7011e0d240b082f9022e0ec41d980bd08120e641af839d076a0dc416d8133108258044a98f1504e6399a099c0bd10f604cc5108267203121ee1b08a2c8fef023c1a4816105f20e64889477d811e027404a84090826143c290839906be0ec41ce83b506e20d2404c82c502c2041417c877d1a2658044a1891310f61fdc8c6487b86e20ed41ce83b10a42143c08289130bc614848f087f78fee24ec63a887a9287023c1a4816107320be41af83711286099c04782f907320d7c1d883b313fa031480c4943a31209b46038fe28efb023c162840908260ec41d980c5011e0ed41d982010762263c4d681e50692058417c835f1d4258044e28943222e19843328b951c6e21ec3be49c5ab8a56f47f387410cc238724a9cbed17ea2f945f789c512a62fdc485858503f104ce5f68bf517ca2fcc5d78beb17de2f0438f87b7290a04cc18649139b4236246b98d9f1b2e364c38f86d91b6a1edc3a688a5122523fe6b38c411b49027604a808f076a0e641af83b10766027447f852114d5027604a852107320d7c04783b107660ed41a482f902c20cbc04e809908ea083c18280bd1c4646a48cc8ff10bc209b469548ff8a4223fc56440958692047c04a81609593148423b919b2332178c10048ff88c2179410091a911fe03147f84a6ba2d245ac10084770bc245924fec9fd144309ccb3e49fd84da462222ac26d2351080622a8200931f327c4fe898f1b3127f62ad85591b0d26b64fe89ad0ab2155464349fd9a9635642ab8c94938b1edc3d28dac935b2f0c645498f8aae36324a9cbf517ca2fcc36a878892631244abd448f891e122401749299872313421a8c3291d333041298cac903f0fa4394d2cf083d16be2a0853d020511261339140873317041cc43e3ac021c2c4cb4399811e0ecc1da83490b0204840b0808f07660ed42c089d3076201241cc83a78476266a1ccc08f07660ed42c089d3009204841d885050992147428d83a7091e12242a08103070a0e621d3c08f07660ed42be4399a11a582c22c8c3c870b01240469382851b012484680a0848f1c1c3868a291d323c64146824686c30ca4474435f811e0ed41d88680844b01c41124305979e3282146c28d060a05945db87b7177d0c1660c87b7181d0a365e287b71799091e5de8c1702ca2f2a112c321065202ac1129244822b065ca4a881f0229080667d8cdf0aaa33ba047c3490402023c190841684731c6c2c483e30b5d08be1ed836084530e143c440938d121a1c680408f840208a41af834905b621046158c3b064a0fa4123828d1252023cae580930dde29641ae8511060a1f6c3eb852502b624c42c0824f045e504c11c83990c7a0e9c651422f849e08bc4fe85d103ba041c33c828e845f1ca41178d3f1921024e123828d1252023cae582010126112211cc2392239024e1a4824924ba024c046809d040607d44a9898f0c66271c4e2802e931f26ec030802e92a726b44d7802e88930a3404795cb1252091c61d832518560d7c1a484490df2254c7214449a98a112442082010a421f7420e444986be30ac61d8325048e0a34494808f2b961bd41a495d11636080422489531442531451883e910820b6c4c7850f13fa10742d286cb08621b142e887670a9a124c5fc80609443056c92e498f86be30ac61d8325048e0a34494808f2b961bd41a495d1163608044a9811f10820b6c518927f13fa2e74b05495390820b6c1018a3113ba17344c747d9976a1b645de40d980ce0362224c7d908390e9e6828383197d0ad636c86df1a0d07e648b86ae811f0a34494820106be02a41d38449010e288408e82b5083a1aec37795830b8645e49de8489011e2b240fc93f0919718d46a348a38cca4502047c06d011e5812224c3a704020d7c20e84490fae228a224c3a7048e0a344948201083a30fca2288cb06be170c2c087530891232e1d3854f048e30ec1f4884106be0d242d495e50b0215ec92694450a7a504c3a994fd0f3e1f5c5dd88cb191a324c3168c909197254c4658a6b1a0618c467c4a6b86825362465c903119616b24a9cce30c763382224ccf319e218ec64543a7874e1bd404383492ba24e343bd87d716c6091c100844912a629aa5ddc58318e6595427e4a6b851a24a41238c3b064a30ac420835f05b628c44fec613131f329c30849538692025c12744498692) (ReplayFast.packedGroup 6 0xecc1ce83b506e20b6c04e80d9064a0fa41f58409020600740be80950a9e16049a1850502820e144a941418b4a28a47f94103841211f405040d98692036404783b30762111c04e808905f202341048399023e0e741da82db083e040c4dc801d1411040e04a85810a36055c1ee8e5e81130d240478447011a08241cc811f07660e741da82db0282141428d808901b20284b818a2d00d605f442085a518e64494204824702ad02261a4808f088e0be40a0851b011a08240fd8399023e103437c83b3076a0224081848f03024f0c1d989a8830310bc215857d09cd040e1ce82f90df20ecc16d84b502061ca419283e929360604273854b0be905061a4808f088e0be40f08399023e103404686f907620ecc1ce83b505b60d7c11280990112149c386820107d20fac3fa8229028212e4a4481810a965084a7a4229841207ec37c82db045108de08f8099094508a69e18931091e04ca100c22500f60eccb008217040233cc645863f19a108061d883b3073a0f8c1d983b507620e74114820108aa08dc2ac8c7e88ab1f04544435f811e0e6420683b306be023c22381e1073201ec08f840d07660ed430040d9a59e036420f420187660ed46578c81040211522acc25319861564641460197622eb45df87d9177a2edc2acc21908ab1edc11b4447811a0d240ad929c87c723a465241338e6e2d3208fc08d0266047cad243dd9d1a062473e42b58a8e5a6a099c517011e0ec41d983b5056a08bc1a4811f056a023c1d883b5284e0ecc2e38161200204cc1ce8095103e06021edc3db04da454a1edc1971e990ad61a4808f0766171c08f8161200204cc1ed8095103e148404686f9011e0ecc1ce82db030215242a582b50e1650821edc349023e02340b086f908860f6c2fb438584da0e121edc08d0a4210342e68166823f148408f85172536023c17c808d0df20ec41da83a7a75a10821c2d5fb21bd0d06215867d0bfd0ad62068166845f5a144d84133881a023c1d9835f011e0ecc0998c81045e1484654422f811e0ecc206863f195908061da83b3195e085c10d8841195632c438587a1135a5802099c133081a023c1d9839d040108a615a86d519c9080629082010452094c66042298c76094c64142019a06324431f8cd68267103404783b1076604cc100422587ce0af420f4133881a023c1d883b5026634cc6d5863f0a423602099c133081a023c1d88da70266023c1d8839d1aea0e14099808f076234bc38f82d50dfe1b7c2ad808f07620dc41a0822507b608bc434886b122a08a43d0863f074e2104285821710ba04e42908d7e874f023c1d885211b05089628b808f07620ed41b88225074e36a2112c5c7011e0ec41a482251a2d0e9e38f87a1074e52121c2c5c70a2e103404783b1073a0ed41b883491a52362c6b883410e3e0f8c6c787a107ba0e141178e911a22058c0c8818d07d207347ec90a72d5a107a1c2c38510d10f8e28b808f073a0ec46b882d5081a362c37f85c706e20d24420850b044a085c6c28d1107b608bc09c87e887bb145c047839d076235c42068d8b0daa0ed411483a792220e1647e83848267145c206808f07620e9c1a4808f06e20e741d8840d0a2e171c22383e30dbe04cc11283dd0f6a18ec693877d1a110f7636f840d011e0ec41ce83711aee1c7c68c822f10d6245411486a90ea108961f58599103e1e6455e954f02c104ce36f840d011e0ec41ce8371026635dc6d687a307ba246c344868511fd04ce3da81331216219448b863b1a6a349c38d8225045e3422223c40d011e0ec41da8d330c7636aa1f1c55b074f34a431d8d8a873302340ad95a4870b0d0429087110db21b5431f8de686bf310451842259d221abc0b18583157904ce36f813284033294651863b18fd07d694d85fc83a7410414b9118822f0fac3cc411587d61f4420f40d780ca394a05ec8a31f99025647c898f1fa102467dc9005031a3e9a046c0950a3a025409089d3011e0ec41a4808d0812058406b82410a360f8a046c09502420d240b080bd011e0ecc1d8809513a6024409086fb07320ed428b851b051a25fc04684b524ea139a046c08d03ea01241c28941125615644aa40d780920e9a05ec39906be02f422a8091011e0ec404a851b17d102f604783b3076202544e98091013a0e647f8409d809e02f2048c3992246027404783b1012a0484a9189d306920584048899b211a074c9a8960b0132145c28284bd07320ecc1ce814901ae28b4a828c3c81af21041d9839d05c605f42d280d7022a23e463990a081af21042d283b3131e31cc7e9409d811e0ec404a81210692058404887f6812f180484d409590f6045c4948095013a023c17c83b3076a025c06b82010a46531206bc09d023e023c17c8095088e035c1af8fdf06be035c047809d05f25bea08bc09d023e023c1d883b3017a025422382f901ae0d7cb7e809d023e023c1d883b3017a24a408b80d706be0e741da834905b608042dd85c71faa397c7ec82250e822af47d98d1f19f605946e1422590b25a6c51692a909120892494c0d707323f4443dc08f013a047c1d887f787660312197c32f0817102c8e6432fa2a6179c889409d811e0ecc1d8809d069205844a1839901ae3f4404e808f07660ec41da887b012a0d2404e8161011e0ecc1d88943065e1fdc06b83b5138a24a47e649c58cca198c704855b19ed)))) (q (q (ReplayFast.packedGroup 6 0x435c0c385a90b8216ec86d94cd21b90a6e9678f53010a434449484a708c209940ec829b12f6435a14dc929183902164c788f51f6609ec49484a708c212a42d4840d21c23a34744808520720a6c86b8ae10be64cac86c86810cf612f437989070e7215c49bc888b21b6134c45a88f90ac9021647a8929094e118420690e1135a3ecc8fe881510fe20240188085128524a620690e101e203ac0798fb320723d4c018892921ae250c23491fd102a202443f808595de524421d80850bb24aea494c929094203cc7a980eb207203c47d9840d21c24d3c0fd90d09253128c49489ad88ee435a494c4a308c2103487080eb2072127c0798f5301e23ecc211954121a209ec4a1899321b624a486e853508e2506486c49938ee6568a4a1d62721a910364c78993135240e44a190d10c9a00d420690d72a823ecc05482eb01e20a0484580c3095251ac99081870b5215d424990db0a664fe24d4d6f501d60a8ca409226881b250c8688235006a264c326840d08d643644cd90392dea03ac913499b80be2abc041440d9286434476e8f53046a27b47d9803b1326103481c805d01062004404899b2a86436a4cdd0d1046a3ecc2a793cd2d022bba4c9c94321a21184b6e840d1d82128c7d990391ea616a401d954121ae550c9488e4509ba436c86e90e311f214d445d87390e8a51ac13f90d492874e7486b894308c211a44bfcec11ea5250e47a8fb3273a435c14d897f21b6250c4c7d2cf1ea525fe99f85eb1f821bc4326827b1d1a3a24b69875b254e438c5a6813b0925250e4a1903892a72694961494380ba153c7468e8916d64d5423490df21a23b94845805304f600f40578fc1244217649c9843b0d2e221c3ae88052a964e5c26680ff0292207a494c54f207200f40578e871d16127c2dd84a3095211840798ee51ea611c486c957f0c0e486c44580a714e221fc04280b2853709ec0578e8d1d125bd4075840d059624a414d82a321c2250486d894321ba0724196952721aa1a5c0db8269175d250e01e842316aa593443e90d5266610ecaa3908b0bb212f417c8b7692831704b7a408584c23ecc01e80950d2e061c0429680926308d488b4929a48a01bc16482cb1341246e02780be847315543d28238922f1f24a34491186a21fb2487c3eb24f924361f9954492171b841c582ec91ff12b408684c48d630bc44f784c68d5b1ab435884c291fb0f047a748e98dde4dba466c17313252276377834b060d051e0a394de90f70afcac9414f826e053a439c137095a043427689df029d21ae1d792488e9b1b7c4eb88570ff6229448a84c30d621d32434d101124619f2432c5a90951210600180b6904f06bcaa4481f825204b417c81b68fef01f411b8eae8fd35b2c33c47d98c96125c44e42378fd200dc2ac807d1d4a08dc2dd86cf1cba11a4b7a96551ce62dbc75a88e51d3e3af47728e7b00a658747788231112e1ffca6746cf81e212a211bc7d90d9a0c7411b84710c2611843f486cf1d4a0c6c188831f1d8e3b0c75a87f72d863aacb5b926e8fef3b0c364831b0f323b5c1c98ecf0c9a1a623ecc6cd063a08dc23886130ab201f475286bd0622397407888f5095217f412687d8846f1fa475282372dba397211bcea5081a00dcb95823708d21fdc21d939310fa061c40982571ce63b0c91d8e888fef1564752831d0622176446694c50d864cfc12647f581e22cca3ecc51f12751b3e2ac8ea50fb201f447a80f1063a0c4412686cd0d7a19642ff8b330c261b3c49d851f09511b3e07886cf29891fa62ac8e4c8fb315647268b6b1cb91df6323849f11391ca6135871b83b2179c324922d15464894442837f1cf11bee14b86d98076099448646cf8d7a0c44a9987ec8d5f0994946460181e654ca2fcc0f32cc115669678ea4896b11f4b6e407d9d4a3b7403e438184e61d0465d42e185ba0b842a3951e86fb483442541e78f1a2d6a03ecea5096a0f8c057842b0d921af416e847709ba156402b92b900fa4a6c25185c70eea0df455b8601104e079c25382c10bf20e021bec31f063611dc2ac8057094616ec0ea86c9257201f435e85c70eea4a6c28a83e309ba02bc18e82dd05c201e457085f91aba05f404a837c8bf30b7416d82772cce0f1a1bec2dd05b6036416282c1078e0df4755455988ee128c1f180af063a0c4412686010ab211dc36686c90d7a0c6c367831f05ba0b842d485c10b8e16ec3f6879902ce531430986c30bf22b849d8864d0a66153434e89b9056e061c33e873911763af2300c4dd08ee004c056954309464a6c41381b30a2a26a22acc0310076395225ac4471d49115628c85130fc9111e23b840d81d6129a1f1ce5d01e230721d3c0f124810e6618e8311049e566a16fc6cd063a0b7c18f82e10c2601e4498869a870b03bc439435f81de59b2123d6ff2e02378a11bc6bd062239143f6422984da398208fc03708d247f440a881710fe200c08f843a8413109424b941884030a5c75941fba6da481c8fe4157921e2bba0a0c4712d9d040e01881030165047e30f94ce82074a5cb07408f98160dcc60c408d8bde3a52044c349011e0ed41d8808d0df202240b082f909ba0e9a050c69b0f2d01ae03580a0811311f4722808881b303646498cd90c7a340a06cc0d9190a18e464840d98c7e18ec66b409d84da3fb2044c2370112023c22382f90732047c206808d0762) (q (ReplayFast.packedGroup 6 0xc2e43788cd1c0a0e4466e414b880a44ac1e98daf056e30d2092cded1b9e380c6398db918f204866e78ded0f8a0cf458c8b1529b237a40908c6b0e221b5436b8e051bee31fc6a395a5068e080c082811b024a574410e8371049a01ec0a592ab061504866f681211903351c63fc63b1c0104866e7833d0f8a53646f481212b4a45dc6fb4c739c0637b46e787c52b86380c6e78ded18e631e63e28c77920a21e41854c738f8a0cf41b8838907160dcc66e8e051b7e52cc68e95c3120a21e48fa438d871e0e34702486b826e1ac21c6c375071a36fc66e817307de21aa3a9c3bf0ea523361d588cc98db07f4aa84c53869a0afc20b4c4d84a636fa622c3450762105a621cd47058a30d2620c5e1228930fe29d857c987b01d422f4c3b8dda244261cd3b901c130ce19a95de9857043c0858966983326644d181e91375305e84d81891f9908ae385822b0659303e530948698171a64115869c980f09f49f84bf98f1a4c4c28687e297ef388c3098431005d2fd60d096a089a31344272910297e71d9c13d8ea30cfa509c264c5f126f21324a1948c781de5a520fcc1f9118d1ace02186b297e34fbc87a4bef80964a6a297c70d0a5d243610f890c97db4a3c4e285f497d714fc393857e97d3386c70e87b91ba12f6e23a86092acd2f3e3c1849b179b181c9508906978b51c4a3984c91e7d2f0e23280049777133c953948e976b1c343858456831306240424bb1862e0c4c0ea4b77821e275a5b1c671092508be3b9822e9637546c094471b835256121d3c4732dd50e5e821871b072e00645da8f9b04fa0e9a38dc397209e00648229043176a2c6c5d843978856411c216904908c610ac823871b1f3600f42458431004e39d473983970876221c4088b770cf619e49a2826116b62d8a5bbc3970856411c38d8f9b091610c42178e751ce62ddc33e8b5b0de24114368875b25b6412a5bbc42b208e1c6c7cd803d072e10ec443881126910e5e2ec83970856411c2458e751ce619ec33c83b9175e107413d8bc296c7071c05b471b8e360a04821471b9cea39cc5ed801924820e5c73a8e730e362ebc078841c8e372f145b143978e362f345bb842b208e2eec8208043072e00640ec8bcf20862fa47cd843b244a221c990881104fe02dc1c4904497d31c6c821828117764c8438d4bdb89160a245db4bcf84c609948228f9b208603c4884471b8856411c5bb8bbb2082413c916888510762f3402193af04ce48bc82182310e360a4c5da9045058e09f47cd4bcd8856411c5dd8bc38bca41025ddcbbb208609ec13c8bb51f352eee5dd85d90856411c216904917863e6c01e8b770876221c4028bcd1e6e017c9ab85d90856411c5e18f9b007a10ec443881110fa22242169049086200b400c842f1cea39cc10586f920861b445da890720a23f043ae875b208a071ca874bcd979a09048214bcda08603cc1674bc5891639d47398baf0cf92eee5dd8f9b178723d48214bbb97762f0c245802d0032410c13d936904252f0e5dd8e731cea2f0c13d9042978710bc9bb4bc1850a3eda5dac42b208e2ddc0024397976a0e5c827842b208e10c42f08ae324c2108456b8bc11f365644ac2904b035212fc8154bc1872e2eee2159047085a4124231969e976b0e5c8279045176a410c58dc42b208e2ddc58d4bb5872e413c1358a46872f410c1cb848b1cea39cc5da8bb796b619f25dad045072e291c00c826917630e9c7cd43978856411c8218b7704fe09ec8229041072e1794578867715c52ebe3aa876116992e7628f8ad296c7410c829904516c61d0c827842b208e122c5bb867d072f0984140827b1f36410499a81d90bca221c9128811072e53c25b1d0450856411c244843120862d8c1308b771636413c140827b1f36410401e933503b21794443920116f2315c408902b0bfa412ca78818727492dde2159047085a118c8244b6394be2d8c135904e96c7122c33e4b5b8eba1dbc5a64b1b9f7a3e6c13082790e364102564c5350e824e42557c1a304fa484a551c67d0cf61ce42ec9718951300f43b989b10e3b19e4130937c8d67179496f45cb8dba1c742e586b294e314d4b224a6b8b7612a2516c6a514531d04560941e94430a5c13393ec881b191c206411fa3fa20644618817006201743258297093e11a408f97310d1d282607293f693fb035407a49ef876e106a0b6c1bf247614e40b649dfa99248ea0b4d23b037e14e407c81691029275623092909053395c4148ee2938b03fc4e249d39cea508c75c49c580a606b417c84d1025d26e62a18492935b11dc9a74085810a434a4bfc03d12fd263eb6a81d08c1b01dc306845a930f13fcb2a497f90da530a4bdc4130fbd15b62b9856d0aee3e824a1c64d02dd134e01d89d4810b134c23e84771ea6021486b4567a49650ac97b44d389a625fa270c4e10acd24a695e864304c2180ca329240881b1a8c8744085881a434404290df0bce010c11a95552631134eb6e8fb3081a4344042887721bd103604290df11ea3ecc136864909a6436476f8f5316d6435c235840c89a7021486f88f51f66597c86b847709a51a7e0e883f70d3e23e634e88b58ba2184a269c8f51f66021486f965f21ae3b747a9864904da103694585d928621aa472290e2853747f44c38906810b24a425484a708c2021486892cf1ea600d414d8fb305d627b414080c32116) (ReplayFast.packedGroup 6 0x1ac4895839722720984218842d0c1e1e1416084a916e6147c8ab8c570c5a18645c34785886210ac4378a2b0c6218ec5b68785170d21d689586b1072e1b5c13084a705821694a74880b24a221e401e9175142d04e6215914504c21b5c1cb912b0d62008443a829d2e12122c34d8431085a054430983150642106c166887b01e6118c50b8ad30272299243dc431085a054423084a110f631d448485a490f710c42168613062a054489c851109161224215802d003200ac28c835d0a4a16744a7812d042215e433c90cd03765c9460c9180853b10c421682b7053a129c25486130a3e208a43cc4651ed521d6895848b0c061a6c159912b072e21be218842b0c42189430c8a330f0a289a42ec62110ab1894519482389161a6c5c382b3104318ec515479388360c5430947858dd60ba23a8c61915c90e5e288912b0ea22534a7e82c1056e03cc5748a2f14e616947ec813984320ce436b826129d2201c40988891daa3b641cb92691ed6506c09c89588ea303ac4a640638c7a018a3a6c1511425185e11186168e23252434289568daf10b48a746b19fb2144600c86b10a220a0489546b1a48203c489545118a2223d489546ad902a3fd440b45118b4a44ac078842b0842251c2f0851086ff2a141bf8aac8c674f7456b45cb96e2289c31d8b748b4b10ac8a2459584c609ac8c945778aee291c1bd8a848aef0dd41b98a3e8ac718ec4a844f5891613d2293d3cd014e187c9c945118bca464a281c48b04fe2eda27ad4d31e3513b637885f689d702ac2a2944e898f099ca7944c5846a11a46c84405862e2912200cccd06e60e2c66143ff832a53c21fec5bb2de90eae015817f075606121efc27b0cf90f76aca948c87ab14d42d5953687a706244b590be8723302c4ee8698871b12fc4418ee286d74c6c21d4367a93e3b8a1abc01109e2116219ec5452a950c3e3838526861b0f74731430b8642184c4f243098c2618542e887930d390bb60968b1b14b10ba62fe827b0bed018603082e90c5e18b458642e9961218cc5c742e5a942239c25e85d91582158a157c033097e11a4a4e4233892e4b5a115c7250dd21f243bb41d7821a30ca0a7d401029e3e7c0cc8fd082a71bac2fb414fa8023f2a0a5c5472dc504d6256814f11421312065c0cb026a2442092c3e7024904d63ed84a282470ecc45441218fae2442065c6ef1b721bb46f486e91c0a1c4c38a80cb0242373c0a9837106fe36fc1f2841a82431bbc6dc80cb18d60cd43768de9021a1c4c16986eb1bee1ba4702814b071651f442888570ff649dc45282330a1237b42aa87bf0e99032e38986ef1b721bb46f486e91c0a148c2888ded1bd608ac68e830d116221e40658dcf06620f541c581210801032e3768de90dde36e41158d1d0dd2381438985231bda15542888deb0da604d4a75810f19ba0c344558ad9115e161c2d2870505a61bac6fb81231b5e0f7c0eb80cb061e360c10c887b1a8d075e19982e51a8e44cc43d81d684571c4c38a86eb1bee1bbc6dc86ed1bd21ba470286d304560abc6e783e9198a107c1b882e90666310a174c0cb16ee360c4f78cdc855f1bb46f4822b027a1ba470286ef1b721bac6fb83310716242c3c281e9020a351ca918c34845704f42888deb095a1ba470285231bda155438a86eb1bee1bbc6dc86d30d7a1c1c42b87fb114a245427a84c119ba0ba41578daf045624346fe861f1a8d0abe15782e98e261bbc6dc86e91c0a0fa41f78dcf1b7e0484b5c42af8e2a1c4c3758df70dde36e43748e05055e373c1c581210bc21d3a157ccc513de075e1d08c4d1b05054e3778db905a61bac6fb8e050dbe31ac086833513ae214442b87fb24ee4a24452891503ae08cc2848ded0aaa054c35685e10ea108ce63586df097a2c5c6f585290e0a12b409b88df09da36d42d485cb092a14d49b0859483af1bbc8f68db882970d746dc833505a604d40de83d5029637a437685150a061c646f68deb0b4a351c382858703ae38141c587bf28ea0ba443a823310b9075e19a81d7104244cc0848cdd0786360c0f183fd10ea215445684eb05d9075e1b8838906e633746df85772d5d052e1ae8db9066a1b9c35884c710462b644b7947d070e0dcc7028d831b7e1ba450683671a8e19dc0f48df6826b04d409c8c6b0a2237aa091c3e706a2244437581231a8e049615c841e824737dc3188e0082430d5c291894f1bda1efc7024087810e380c6e781211c0a1ee436a833d0e221ee463b41219c06380431681210de237da090c63b0c5a18846a38df71bfa07fc33b92e0810f373c70181231c0a021c66e8e01071236e43a9863b1a8d021e7018dcf0242048c70283710aea04940438db906e636fc395814b1bee18b4700414b8cee4ac2092ce031b9e048c7028c6b024a36fc1b98db90ea63202092c1231c0a075c4378daf024a36e43a9814b1a8d075e3e18e00824b570c1e981d682470dc419e87b907220e2c1bc8cdd1b7236fc0928c6b0296351c1a38c6d03fa048c9408de90d6e0ffc1b589031a3a4a24157414b86e20cf431a8df70df2081c18481231bd20ffc4818905251221e40a58daf06163474157c135055d052e1e98404824b0d2408e941318da232c6fb41219c0631cc6dc8121120a21e46e78ded0f8a0cf4092814b1b060e348fa8d1c829737b46e78e0318e636e4090890510f21f1419e87e30295))) (q (ReplayFast.packedGroup 6 0x2e441f587a1173528660158489073e060c1dc82c3076204e400c857d07a6049c097851d24320fac50c43d38856025c8cc409d813a4502048c3d30121286650c8a4516d21e845b24a458f561edc5d34a19973e2e8c3d28b6083cb059487b41e3ab66078c0f28a9493af2bc409c842d0b4a2ba42ce87bb15ca2b7c226850915b526be4d78ba70f662d924d7c7bf0f4e2da2358c6b1173e1f145b24903891610c4215867d0cf20a1415f48cd8a262cb243acba30f4e2e7a070c0e110bb467414b906488f71d3423d8a368e9b28bc1a68ae88d7b1edc56f46b18f721efc5b0447b8f6a28ca20cc431085a1d34572429d886210b45b68151144d0286050829d0272122c218842b085a233420c86a71dd64674358847b062a0d4438a8613169a1a6457287250f7a2e2a358c42b053a04e420c8eeb119a0284218842d0d7a169436b8b5b120620840a88c750d622b8a410cb870c5a2db235ec29d085604e420c86a7233a216c0508431085a1af418a834d0c2620845c3485b891610c4216830a8d7b0a7420f441981420a74218842d170605443098315064211ec63a86b1083e2ba2050c6bd135e216c09c88cd0d7a26bc3148603053a122c21580a10c423bac4588aed16ea279434d834d0832087c43a81ff0491028609c88cd0d7a26bc3148603053a2dc45c88ae90c4e0d3458580a110ba0c7450c40a18272122c215867d172a07fc3d081f704922e6c190821f0141233624594d31199217633b8a570de22d6c5a695e30e5629cc1298ac28c5321743148b90935f11ec4d7835115d2189450946bd8272275c383835d05be11ec4d787150d7a27d452286250f7a289c33b8a36948b27d45b88a2f0cee18ac5ca8b0b0f7e147c5ae49f58c32187c51749d78d62216e30d861917211ac61fd829d0272216c35849af86aa11ea358c42b085e2e442d28b750dae19dc7758eed0d61216e1fd8139085e1c3c3e187c50f5a16945b88b5d173619dc38487252642552c18d885a92d71c243928b4c92170cc44854947952a2c944be8b41066a04d2499c10d215104d608681349257094c56349158aaa26da486c42b085a44ea482c42b085a3bfc3038f0c916310ac216919d0c0e465a42ac60720151e16215842d2362181c8db42bf8dd617f214ec29d0fee10b4218860f09160afc33d867910aa1e145b8861b0c3e2e445068a2e8f0b18643c28621141a2dd242ac48b053a1fdc15f867b0cf210c4216860f17062db43c2862d141a2e1a15fc48b02720a7415f867d26422334458842f2a96240c42a48cd885a10c4307842b1dfe2334786485582720a7415f932110aa0f76016801907b921e6aca820a90ab122c09c829d057e19f4395842d0862183c43c89050dae243442a8621174521563d48855158e0ae41298a74921b2e1c3d48b8c90ab1ea442a490582720a7415f8879091619f4395842d0862183c5c88b8317362b0c3d68ae904a629cc15c8628857f10b4218860f08560ba433b86eb0b4a0afc3c2882397222e0c314c629145d1fa65398a750f6a29e214ec29d0916534c218842b085a0d7416f847b062a0d5438a8613169a1af434c87250fd11af6218842b085e0bcc2fe937688f7122c4a787ed0dd619e216fc3110d7a1fb214ec48b29a622c4215829d0c061a6c23d8699123e208c31286210c322dd45198ac7056627d4a358a5b05be2bb2411c29d0c0622c42458699123e11ec34d94d308562e44561861b0c522dc451782b313ea51ac52b8ae905bf240c1ba8ef4853b122ca6988b1027210c4216829d170605443098c75063a243214ec9a9116210c42158019085a208c16d82dd06220c6c18e8ef50ab20b7c309841b053a15dc55f48238916534c09c8431085a208c0a8861318ea0c541908c0b122a24145ba48238916534c34c882328d6240c910491582721ed431d8a27120628da486c3150642302c5b889059206106c2d24903891610c401392930e4a28f2458c139091610ac458890329a63c32481c42b085a3bfc38588cd8c0e1a9c5c148cb97162e1c3dc8ae491631fdc28148af8e4a1b5a2d2c5a5172a2e443dc8ae8915b22a45b08b650f6a2d72455c9cb13861ed44e348a991522e543e08b9e91531eec3db8b9091432bfc58987bb1615220e39286d717361eb45c8487b95221ecc554487994c6295c3d48a5a8daf1b5c3d887c317451c4638887b10f7a2e9a388cb9b0f4e2e5236bcaf50f522bb22d2c5a515e21ed457645a58f861ef45cf45118f862d8227ad2330ac10dae3128a52827310ac8a288790a2213d479980370b4a40947378e6d085a3e4436b8139091610bc33d867d26421764aa5872507220dac81346b1a6421c94aa544f5a25610b443c8f910b4a10c401084f5000a03acb8480db129a55cc25491f123c635a438844f58dae08dc358888300be00f421688791f2204e4245867b0bb210ec43e888925b213d443d48838b4a21e472d8f9910f7140cb4c46b1885a21e47c8803d0272122c358800526fa19ea358c13901d624ca2d2c879085a1ac42d28f911f7921e6967912a90eb122c5db400b86b6002a092c34d024921be5908af9094224fa1d5c9b7135e128449541398a2204e47ec439789120eaa09cc42d229e09842d294e91016494409c933d22c104e609c85a5085a453c13094e9101649441428ee9223504e689592cf085621d48a284610272) (q (ReplayFast.packedGroup 6 0x64216821102a218dc3dc83bd0f8a10c421681510aea177446d46378ae608a41768561027218dc2ba86c98d922d8231bc57311950f062b983c088a310c421584508ae707a4050802d003215ccb218153886210ac0a9461d8c6e1f1c3d88b688ae70d7409c822904621874aca81e903c20bb42a7856111fe1ef43df8a9d16ba2dc4372890b0ae6142442b8b2d1692229425684c08f0f00b400c8879042507a6176856103d21e1c52c81ad11391e1e0f483c184520bb42b0809d014204e42d281390aea0f0437a890107b91cee0708a5a83d3027409c81e90b4a07a411482ed0ac204e42ba85118d9214445ae46c98f8e1f145c845dd8c362d621eec3dd16d21eb45b043dd8f8a1ecc5d141e984520bb42b080a102720f742ba86e903d21774115871914461ecc51d461d8ac20bb42ba82290272283430e463797361ecc5ae461d945e1f1c51145dd8e0e0bb4218842f08170b7c79f41e987ba1ba42b082ed0aea1e1c2ec8229014204e421581e90d923b843bb83c303c507a63748707086210ac2178f3f169a08ac395887b03d245bc1b98ab90f662b3a1eec7870bb20f74205863708162c4c218842d02a21872205c2ed0912146428f857887bb1e1c11482ed0ac204e420586dd0f7e1ef42a78a9d16ba14240f485731692242c59684ad07ba215a205c7870dba08a409c87bf05da153c2b080a10856450439d840b1416288c16985730a12286c50f8705095a130444f88a711e21fec2ee890a88171224205478784520bb42b080a10272220c218842b0aea22bc3c388db96ae1f145ba48af8bfe2d5c3e38b70910708a409c888316f21ef45b84883814210ac21046ed8f562bd2114c2ed0ac20274050813915d208a457885a5013a04e457487bb15be147caa14229886210ac217857515be1ebc3e08af515da1c241158f3f035e0f0c7848229148d102e38c86ed16090f7645284c085db158404e80a1027200b400c82ed07ba2bc43bd83c10786102c10582130de256543ba88af15d1102e04e83dd15e202843bd83c3148e0f04542842b164e236c57143dd813a028409c842b07ba1084571947908150f761ee81390e7202742d243dd82720284215874b06ba027457480a1085600b400c919f04ee0f7410942ed85da112609c80a1085651ea176c561013a028409c802d00320bb4499877b07820f0c22482130de2220c3ba444981421dec1e181390892296c3e18a56889310ac2248a1892670bb4465c09d0f97169409c43bd96f2186c46542ed8ac21f2c4d588ff05da0ef452c42ed91fe2a945608719014217fc5bc842b003200ac3768b3515f2263449982ed021a178c8614af9886210b429281511626187630e8b8a95832a9405085ff16f228dc0f48a198856443a499c98d085600640158b3505da24ca2ffc431085617fa47fc0a1086210ac0a981e116f20d7455286e514322d9428a8b350a4626341788857114a142447f8b4e943304e43e38b94935700b400c89ab07ba0d7410949ab8f96297c2b080a1086210ac50c89ab0bff1bac2ff4a198856296444e81a901c126ae3e58b7914be236c55247cb8ac2028409c877b0dd208f43e587b116e21ec41e08a9d0f620f041e1802d00321ba411e821314ae236e21581eb221d1f2e2b080a10ef60f041e1802d00321ba411e82130eea1c942158a6315521f2c5bf8661143108f6218823c8f971ba405087750e4a2e6a2b0c09d014204e44d58ac115f2271c2b087bf0f66272c4e786e90e4a1dd22b0caf9138e15841ae89a28ac326dc57c89c7158202744d580a10272122c2158019085e00ac1718aff12b6049c58489cb0ef61ba427387750f9626cc5c9872b139e04341e287b1218642fc84882610a6e158445c864911b52c261718af9138e2b0404e89ab014204e4218842b085e1ce43d3874b139e0f248a092830e821bb485f810d13652bfe57c8523138d2be604e89ab02721f0c4e14ac1813a26ac09c85c1136e1f1c4e14ab197222e6c3d08b94952b1eac5c84a758f7626da532ce811e7d0ed61da9236948b122c1f3c3e72ce128660f5917e941f197c5284a07803202fc16180c4933b296c3da8a568f270594042409d813a2534050813908561aa48a0436b8b32299a129c0190056049c28b812e81c356fc8a0409d813a53f4070809d014210c4215842d04a60af44ce80f105e628143c9860f06d51e4e2458431085a216c3c9869a933b10ac52b80f105e746d41368d4084a7027420e40e1813a0b1420e409d814204e42158021013a0edc1dd83a10766094c8cf82f3069a0382179c0a102720bec4ce82f28c6f28dc589863716f10bce215914084a710ac16282bd05f60bcc4ce917f03c628145078253140d26763548a57044b2dc43328b94813b0284244842b003200ac50c80c5013a089420782c505f6172c1ae8911129e1bb4097857f0179172e63a85ca85f710c4215802d003210842fb82fb0415089650c80a1085600848cf899d1046038620f822507d2216c0708a72904710c42168315069a184c411499d86ba0d444a783cd07ca107a04ec01914320314050842b133a027421582c51386266431286310c7626f44dd89c70dd62ac250cc0a108560b0c8cf89c3014210ac161919f005612241cf818307720ec400c8a19172a2a745228127130a305c08495852152430c21085e316e1291609c85232432) (ReplayFast.packedGroup 6 0xc1c08a870707d6106c04882370a0612240168579014217fc13b9595259a1e1c3758489086210bc01592830246060c503809514ea270a050c091027202743dd80a116410c36292851902720c341ae8a910f762a72186c2e3066a0d4409c8165060e045438383eb0836024411b850306e2122400c802b0af204b41de8b2112f22d7408683c112be1d044db89ef061a1e1c2ff90b103d62d5a1e0c6a921950ef637087bb165a26142aa81d7021a215c452850d1b6a2d2219ac10902720cd456f87bb15d10cd63e58109066a2a145ce81090a122b6c28a8ad7012210d4571959513ae284c291833312da01fc43943ad837e021219ac35d0f950c3652687bb14ad0c1e5cd87bb16d1086e0ff842082cb04e43c0816504362ac2169c34507ca0e7420d42298916122419283e50265086e3d487a3173d05963c0813902ca086c28a8229040a0b4c55282f1812210b4284851f0a462d3c589898d086a0cd45bc95950b3a28dc14c8b8a840b145416d820485a704e43d1821b0a2a08a4048842d153a142428f852316922c2c4c2809d066a56542ce8a2f17060a6603f844d10e508a659a87a31659086e10d87a30f4a2d7210dcb950f5e2d92102c7070916122400c802b0a461bbc5a6873707ca0e74777812911d1079616985e50bb653741784165821204e457887a315d1042608481e5085a0594aca859d146e2e2c3128b9482cb0794048813916f2059428f8b13086a145459a41e5827205940848515040a04e43de8091013a0792102c1390f7a10c4217842d2b2a1bac2ce85230e222cb451789851706142494186df06721c0c10d8b49158604dc16a83d106f22594428896f06ba2a720f4cb1916fe10d459c41e58a3e2c2a084c13907f61692070c3f7149d028621a8b56813b2dc421a8b2c812f30ac545810912e5024609c842b014202740f4818701c2025c102829901220c1c0f2914104522e9c3a090bf0a2a0c32114c13901220eb421581e9053208143d38aa5077a08a44c643bd81c204e404b8091013a148c0f243ad83d2061c070809105320c1c102809d014204e42158af1150a45043a090bf0212043c4b6851d15ad07964d78af515e21e9456f4091812e027409c8091075a02fe30e8af50f5e2ba2048c09101c21c1c218842f081602442b880e10a461ba414c820503d2061c04e80a1091210ac00c802b0eee1cac0c183bd017e426c0f2911f01ca276a1dec3bd03123fe40c58fb8877b42e4848818f1f4d0eb604b809d02720d2630e8ade83cb061c015848902fe10ac632834903ca2a040848968812303843748299040a07a40c3809d0142122c215877b0eea2e4c39583c5012209f41e94299840a03840f48187003200ac14c812e812f025c07082ed8dd2094e16f896a812f03840f481870142122421582530a3a15fc17681e9030e0064102802b01c2094c28e812f091215fc2158aa5166a043c85f855716ca0dac04b425384a607a40c380e1060e1122176c2ed22810c1e244857d0a2a15fa176c1390e8210ac89e425383d2061c10280190056049c215898d154a08a6084909a840b0d74070416582ca2e543e38b6482cb1ef43df8b5c81c3027409c85a5075a07a418380e1158e0ddc129802b030e12240c1813908561b241de91fb13ee059474b896b05da1bd411440e1875a094c46580e1040a0b6c37a896a875b027409c85a5013a2bb412987f712d61bc457186350c361062070c1e9030e006401580e10759094e04e81390dae2ba409c809d0dae094c3d68b9a84a704e404e86d7172108a60c3842b085e08a4379825309cd0bb60f48187086210ac00c842f00560bb42b88f3f154204bc598810f1d050ef60f48187014210ac00c802b0ef60bb42b88aa1025e2cc408790b8860f07a40c3809d014204e400c802b060e1b5c1e083dd077a1cac1d48d6b025e08145c843dd8272027418386d715d10f061ee9286860f027409c8431085e4a0c1e083070d622bb435e8af0860f07a40c380a1091210ac00c802b07521bcc097857b060e1dea1e0c1e9030e47dc1b5c4890056060c1b5817e877b21d43dc87ad174d038605083a903d2027409c82db0dea25ac36b8ae905b61bd44b5818708561eb45678377225a0b6c37a896b085600641df82f9018a038453143ad825e13640f48187003200ac09786f3013a028409c877504a61c941ee86ed15bd081609c842b085e1f143d687c3040a1bcc273857116b908160f48187014212242158019005608143bd80bd018a09f41d6818307a50c1e1d680c50179025e2158097217d08160f48187091210ac2bd83072136061c244842b00560c348fd817f040a0d240f28a81021e2aca0f2c37703c90d264ec810f13c50c1e24481870af610c4215842f00561dc4183830d0e1247ec9418f3f02fe3a5c4f9816515850c3659c810f15510c1e218842b085e3a0c53242ed827207a404e8aed0d9215c4598818701421224218842b085e00ac16d83a903062b1c1bb82ed060e26240858e831e7e42e2183c6f505b6061c218842b085e0d249f083071e7e561418643a98dea1cac1d4877685db061c2158ac706ee44b42158019077e0be4062873a84532cc40c3801900562a84097810f085642fc0c384890056060c04b41e98ae602740508139086210ac0f485f70de216920f4c3c10ae607a411482ed0ac2027409c8431005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a60f48af105c62a120f4c1e9154a0e1c52f41e9871e130a04ec2ed0c6602743d881e88b1f0c6c114458988a210ac01680190fb1101620282ed083e18e45c88623170d0e561ca8b9e8ac718dc5d18563173514761a487e3027110d621a8b690a3a280221ac43513d616144f344358b12163c59e4405894610d417685c7080910d631f84348c6b10c421787ae886b1e4c21a82370c691e4e3c982370d9118fe1768639886210b431f86270c721f2c517479385da128c3c985c702110e565c8866314b50b8e171839509851f6610584208f9705445c147938fa6101605087ca86d71f4c050830d07d60b0cac9839f080a272c1b58acb0f2629544fd4181891206023e5cb950c722e7a0c0c6f703011b26378896a85db128c58582ed0d922c3c218842d0c42054458346c985da0d543648b130f731f544a746c985da032c5858b070e7215c430c8b0285db2c2c50b86c9161e0bb458980a10f9e107c3128b0685db1b245878b0b0faa04e41768b190f62048456946c9942e18ec585443596622c3c21a8b74861b595c09c84a9061a1b2400c802b0f9624f44a689370f721f0c4a885150dd2148c49f896b124e04b40868e7a8f971b2416d86f512d61ee6b2b8139061a24f44a687b112ad1ebe16d86f50da11e962f3910a8f470e1c52147878e0e424a3bbc7250dd24c9a3a6cacf06ea298a288c3d707a22b3a1a4c51115be2bb43e08ae8817f02fc1a4468b886210bc3ac868b0da11cf600c802b136604a4412473b803200ac957471186320c9420b468b891200ac395875703061a5a31bc6370f5e1ea45b04637952a2d7231ac6f312d5185e218842f0dae172c385841f0de24a7a2b1c7a90f822da220fc431085a1b54307430d8d92158c20f87250e120c341188431085e185c36886f10dd2172a30bc2370121158e20f81390d92255c4a687a90242254220fc30d0d921f5c2b1894c861b1b24497841f061a185c4ab8949129a18d43eb86368c6b1b2409c87a9141a254220fc92f0daa291431a834d0d921f3420f4635891610c421682b90c69140e345850317351a2e344868b17051bfe9dd82631fd10ca6194831d175d16962c185850b4a2d12376cb350cbe2cb2372c48b186e19e236dc03d26f5177636d85dc8dc30edc370444d889a2662370c48b0cfa0bea36bc62914562e0c31d8b86840b08143148a2a8dab122c00c8027004200ac2168c0b17ee1a62364c9552cae0282363c62114b51af654e8b91165a0cdc75d888129b1130e523838b147d0dfe261837e8d631c1c38487de8cc319845c886611706186c5b84661904218643108b748c7b10c45c046378c42254230bc431085a185a31ac1510d35187618b95248bff10ac21691211eb6449c8949669223d177619b94ff2b851696217842d028a13f22c3c4890056521c0c2457b886210ac36986d50dba17dc5ba4109821202845784165814205945d345738c3217842f2898116522a6408690b08ae3122c218842b057e1bac0ff8cf4844b089452f8a0f14ad089611286630cc22de22b0c6b70f2d14762c38b528a071a1c5c644e78d0a29ba261c38b06f22a0223dcb710c4a2db215fc43108560afa102c2050c5218ec5c1444d938e18ec4e142198a7a0862224c48d28a508a61f58228817f16a405f4419806e5432205c42f13710af615e89fc87bb09fcacc43d9884a1f621e9d2cf1eb90f061c78d1a877b1ec471e436f8a7654721a1c03d087504561a88114866b16d450e41218dd20482199c47917dd0c361f59272860f08dc77540a18e72028216cc4712df10a6624c971c800f000400342198d8e5aaa0f5c0392c210796038895c83c7119c16c41d78142042457881d7057a25520ebc13901422d944548b95091610b434d859d16f2032c3188a36819710c42168150814304e405080cb1159045e0c180948197078c050833502ca04e401080cb07d6141c0f586ff0f6a2d2414c8117153a0b4c7778ac311560dac16a8521130a0d0c09b879313e635a42cc8683027e031cab982a3058a1fa4517821907b1045e0f581e302721ed408b85211309045e0f581e30272059405080cb0a0e1ed45a482990e12024411b833507d60c1c20d850306e21b5437f8431085604dc0eb885110ae49dc4528513165a12b408688df0986160c39e811703ca1adc2fb8b70860f07ac09c80a10f6a208c19a41d783ae233214cc1390f6a0cd40b280a101960fac411841e83d70cd409c81650142032c1f581eb083e0c541a68205886210b43148613170d07ae0508951027202840f587e917220594065833509160b0c4ce867d0cc6081414c892a83d7028419a81eb057a25420f5c0a1066a04e40b280cb07d6107c216843123e62e1c1a6862883c7028419a8165021204e406583eb03c62c3c5c881eb083e0d3431e847a83d702840f18335060e07ac51943078142078c5c8863d161d0a661f5873106de0e841b54205923e44d41c18ac683c704e43da8b0b03c618fc51741e3866a04e43da8b0b03c607ae16284a683c704e43da833502ca028406583eb0212107c31f874c81972e8c3da8b9a8143028428f80ca8247078c5138a0b03d62812065c0a10a2a0cd40b28091085a048c10280cb03d22ce455495950b3a14242918a3b171a2d4c4c883330531048e19a80a112221adc2dd925e81430cd461d8139061a228419a835102ca) (ReplayFast.packedGroup 6 0xb0c1db8c53082e0c544ee82048453122c218842b0cfa49820c0c0890352128c28d809d086210ac00c802b04521bdc0c081270e76094c372926084a7122c21883b105f20d02114c1a9094607e40ebc519011104e60d48089013a04e43508b9e827302745ca82c7013a2e5406581388353022428a8513080905964d98121812e256c08689a2823b0edc8f44115930a197c4be40898242022408e8165061a045416282c3024716240fc411d87d60d443e8841a822b022409083eb0032009c010802b085a262c20b8315069a0b8a044c16502420fac384809d061a122400c802b06e2075c091834f022a02843cf87d10fa6104c202857901320554044812f076e0e840d482bd023a34541258c0914090476245842b005a00640f0839904161af419680cb05be094a08ac09d166a075c082816502420064015811d154a04bc11483b70352045452f879f0fa2104c5cf8d1503c2177208ec1d70246059404e8489003204741d8839d08a20be42bf80c513965a6c5bc82252cfe5bea0ebc12107d6027424480190056075c3e9836b01422cd41148aa505a63bbc0c1857f018a02544e542298fa6028404e82f104520c32163c63b146d075e1b8816502420274186848b091215e408a879f0fa2104c208840503ae0edc1d083b3057a0b1c5ca8b9f04a618ec51b80cb0aee0b7e10f869a858f0ecc1d083b708261f443cf84890af20dc4186857b058e0b7c5508395219607e408686e11312026c1a942df8f3e12242bc837105be2a7451f866322a50b7e21595c311f62b6445e8ebb0e9e07842108224858f2cc45458ab30f12570a15ec2bd0af60b1c5988b2d14922a2c55986632b861c7c60942c78aaa12fc5b08a912b860cdc44095de857b02741868b35172a2e7c55284bf0c76177451b81e129c5075e04e81d705630b1c59a89cb0aae2d920ebc12102ca04543e8840508c2104c04e84890af2075c0fc842b0bb210849c995851fe1075e0eb812102ca04543e88405013a12242bc830d091610ac01582b10842561404a818302fe0e7c17d80cb01360af434d42b1824204543e881f883af04840b2811508261f443cf809d091215e41b881d7058e094c15881f8858f257c48a89b2856310ac228842103c21af2129d1a904731a8c8d541d7886210b43078b95173e04e63108b8a822b0fac04e8139115a045448881d70ac1059604e816504570c3424582c30cf9059609083eb013a122c08a84050456059433e811507d600640138021005610b41448417062a0b8a115c30d0916026c1a6824b0cfa0a1420b4165824204541f5809d0916122433c867d02ca15e408bcc45091210c400c802b085a1b5c3098315082e1b841cf812f022e11320b2c7d306d61072090c09d061a059409087db045312842024133803200ac0968123172d048609084a2820f1c1c245848905b61bbc5a68737073a041c4744121813a12240b2848b0fba1c1c090852508fa1c4c20f8903047a08a416d839d026508a604e890302ca104c383848b091200b400c8229146a092c18e8213169a0e7c39b4229824600b400c8211025215cc4fa8b82825311ec5134123803200ac5684121813a05943ee8525013a12242bc846102ca0c343ee83510242041c0dd81b501e2161c1f28416820f0d44186802d003200acb04812d0dde1b9452c823d0452105c16282c3020d048604e81650fba0d44186848b005a0064015812911d208ac1f48417058a0b0c078867d02a6084c0918121044a3f9a115c02b003204a411c822b136508e61a884890af20594186814f01e2105c18d8713045108ae4ca83ab139e08e44e5409d813a0ac405f81f9886210b433081510b9504860758004817f10c421584ec813b0484129830d09160064010842d03f204e405f84a10a46145428482ed013a1674aca8699014608ac1638a1312da2ba456d8ae500fe1a147c742c78f622e0c3158a2e845728ec3158b8c83f307e43838431085e08dc3ac41f98c661ba4158822b05be0b1c3cf87d5094608f428c850d0a4a107c88e81f915ea2b3c5a98b8d132214441b9874d05aa04dc5548753080e28ea0fcc6d5083e0d240fc8b570c322d620fcc4890b3e07e421a85850a3a18645a041f9a35e1a1455f81f90b610d263808b5d15862dc4596898516922e0c16a87230dc6172409b858511e50b7e16f894f05620c3407587d50946118400286e9047a08dc261875701e208ac31984890a1a107c36a859f069251742d28563171a18645bf45a59ab62dc22b1c56320421a8c80f45638a3a1a147eb451d8b4a2d621a4c6e90e0e1a2c4e189bb0c3226f216fc717058f0ac41158139017e0ac42e0877a85630c34245842d0692128420287070dd21f5431981390a2a0b7c4b58b5b0a3a0c54189834b06a20d5404e859d0cee1a641c4911d058e03ac158451d861a0d2425087b908090b7e1868349094210143ea82de86931474129856302721474384830d06920fac11b86c916b62d0c2e545638a3a1c2411b8bae8a3b158c3aa851d046e130a28ec5630a3a0ca4251830d083e18e45d783110c6d18e620f851d09460c3418c86378dae15de04d82c5049d158e09c85630aee04e2319c2dd0e56130a2bbc121017d130e38386e916990e3e1dc94fc871315dc55687a315010dde1c489a306ee2a021c4c38906e6269a171cbf70409094e37487c904a5)) (q (ReplayFast.packedGroup 6 0x181c0844099891215e404b808908562e2c5c18b5916522afc351855506f2473448191b28043025c08a8089061a122c215802d003210b404c810d004219f40a980d5044a084c04d8207238a3e1c8bf869b2cf64752086c3fb012e045408686eb047a240c28c851f0a4a02fa086c02104c2025c08a830d091619e406a809b0a4a146416082070d36128404e810d030e02ec090410d812e0454244851f0a1a15e459e8b49169e2c742aa823881ab0084094409987f6025c08a808901220c34218842f0132128428c85250e2600843f09283017e0f1c08a809701120244389830d120608f408684a10a4a146404e80bb0056006409684890af206cc06a83968243022421582172011043618682c102510356186807b091603d406a869b0bfd02fe24580bf0cfa07a411e8225226902fe04e802b003204b4244857923d20c3204ec02b003204b42448579011210ac091409989d20fec04b8115011202442458431085e008401389030cfa19e42b882bf0dd6078413d85190a3e14943f09283013202740448985153a04d4596409d87f618945c5837f223902664b08a0b10d6286a013c021004e026408a80970d6e08f4044830d08560064015842d0a32149409689470252026c7c38f891f063d2404e86ed0c0e043454c4099811202442459720804f025c383811501120244186842b0e2608f45a68e59013604a2010c0970e0e022404884310032009c010802b085a107c5fb860f063a1e2c0d440978132025c0904099812e02fc102821f01322b940a882db05ba2a641b98abe82a3081404c815116b202fc04480910ec212242158baf12d61c345738b8d168a1614783415183ae045204cc0bf01120244194863c812f02fc0448091085a025c1948099019627742e54099861a026416286d6813302240488097017e1da42158711060e2eba04bc0bf022a0c34245822b0cfa19e404b82d30dad025e0a8848b017e0224048867903f219f41f587d30e1208ac08a830d091210c42158019004e0084015842d0196183c5fb878b064e0c7418a8b4d02ca15e409982b1058e42fc04b809902c104ce3708b4b026507e61a2848b0cfa0ec43724151822a0224048830d09421f72091c097056242fa08bc48b0d3202242158139045102fe08b8123022e081408a808901220c342448431085610b40a88b8314a612845ac81f9017e49845c593bd1652198c2aa91cc822f045423e8115061a128404480910032009c010802b085a086c0658bf7063a045c16186170fc9045e217842d0436107c04480910862183c3c68019005600840138bf7064e13f418a831d10b610ac08a80cb061a128424481f90c2e108493087e5277a14ac0b08b4b0e36045a10dc66104361b5a10bc42b085a02248e2811508c20c34118809b1f0e017c018893525cd081610b8089085608148a04217849e045418682170c520b04169c09b25290b1e08a801900560af6097851b024d059624586f30dee19e204bc09702c908161278659040a0af452b8629043710ac10d42bd849e1964102842b0c5210840ff86c682670c3424485790266047215dc03113350816102824e853b09c488e42538112099c50c424f8c061982114c26b236d087e04480910ed210ac77a8ef7175d08161308205042f0224048848b086210ac21786290cfa4c8437887690406085ca6986d5175e1f3494183891de9085e04480910ed20ca408a830d120a1e145d782dd062215dc1c4420584c2180c08a808901220c3424580bf0b12026c2e387e5069a0b14127821f0d3622c20d4c71316990606386830e8273140c539850309ce29f208ac0891c8a0242084c0891219028604480910f161b5204ec11513190226186809d0112042409c80a101363912050c09d011204247228139013a0224084830d0916118406581d70fca14642868205040e06a4050869b0aaa0602050c0a1013a2e545bc8619171506a60508b25165a186459441818302027404481090272075c3f2851909124ef4118848b014219e4186842d23be1784112829d058257ba0c0c30d02720274044810903ae1f94103846101961464286820508621f8421787132506149424493bd01421e7c11482bb0aaa094c112811503520b0419d8a35047216cc10b8b4903022b0c4678705026e0b5443142bb965a2ca43438a68845302741148b9484a7027404481090272075c3f2851909124ef4118848b014219e421691d91f2600dc90d422997161a1c53c42078576586a102c4310112027408487e1085e1f94389928301421e7c5ab8b5d15be2d945ac886f167a2ae436e865f0e06172425682d50e3e0de49e441d789420c320d4c0a101122ba432f8ae2830310c421783d707a22e6c9418ac28273028409c82ed0302147c2e54181813a022408486b1014210c421687e50fc21c4c09486130c1e0c743c58b4c825304a44fa8b830c6228aa09cc09d011204242308e44814302740448109061a028415f840509421f92050c0a1013a0224090c1090b8e1f92050c1390a3e149404e808902121c4c11e8461014212249de85d9091610c400c842f00560f7c33e87e112060a1c1039283025a06ec0158019025a12240c1873d104a04849c98fa2827302740448e450211028604e80890212115472240898352128c0eb81f9011206a4251830d0302027409c80a103ae1f741f5842d0452) (q (ReplayFast.packedGroup 6 0xddc07c837e887b12f42ec843c8913013c06080a92d8e5b34045823c89071f04665447b851226c2237c0392c69114e30f845288ab176499744518216551a226d0bb010910b62318ee4883f0a1417c92a2844318744f0842c842307dc5ea854d0d7617f208ec11d0cf1079605680fd005d0446143841e8143055408880a10659046e05693f504490466ad0863b170903ee0ee805301560794b0582110442046408d80fa886b014c09696b101f510c65ee8bd90c5a2f7a050c0a10d3510be01b8921087510b6201821288570c844ee89e4883f17cc91044178ca22852208d5d72239101e27293da85a7138c1698bec880b04ec15843eb899e4caa1f2d4b911150d3e328834e87b3193c2eb43d1a7e611021e3c2b1027645e21dbc5d906850ece2e18c1487630054a0643a1a4620e821d5d10522390e86b538678873f201ca4a439d83365a221ccd059266640b21cbc7ff08310e563298a148713194c5e241e78672079a1bfc7ef090a555a1bbc18b01f207641ad87eb105a3dc21b5c87d26650d4e299822481f757c407d434f8a8a08921a4d1cf23161ca48de43418e9244e20c9c74b23a105860c9816086770a1496343398a8a1954112433786560c940e68aea86633ed457b8fa28653193499b431b8ece213475142538c9e094a187c32b064a0734af6430da88615e2183c76d09ad0c0e1a2830085f70674178c0fd27f608aa176d4d515cd081e032820685d3062c04242e384fe1d74a3542c985420b24166840905210b7e1ac818501090b7611c854c8033006427542d580322d8a169c01917d50b1e00c8ba48223006408841478032051a10ec0190439088600c8220858b006462742bf80324e8a158c0192d81094e00c9366849f006441f423d80322ada11cc0190e4d08b600c9462845700649e742298032213a113c0192439089600c8492805f0064017421f8322021210dc35906b64f540424217a6760212103c2970c9608ca102c26325e1080e06f806f07ee07420fcd3352bfe21f431296c883e748c4af941658c92098c0b241ef801a120cb0a81ee83d312fc2af41d78e6a0db20d4c01915ba02ac222929b0bda15b42708bba82cb535c0f941618c9614dc1ad883307b1054e385963a82a3062c0b44143806a131209ec805273504e613181f2826b1e341c84133833644b2094d3d71871048e29d94468243066c95a4055803203f402a802e823b0efcae841178446277208ac1bf093a06449d3410d83da55a48ff8333261e14142374109803203f402693d302fe4fec0ea8bb1027a050c9c08303024d041e3d387ad18bd03565d8937503a9032e9d08773296102fe1a382031c85028600c8227045a00ba04ec01907ea044204dc01924fa5cbc3cc4099ab4e312204bd4c513ba059a048c039031202da044c4bd088100b623b8e44805727c4042402788d61164b738456804311c4a82401980321b4c04b808901220c340108659047a00ac01387d701aa107c36a802d16da04a416088b0805b00842ef8018804f00643698115012e008432c823d0a32009a015c0190da6045404b80210cb208f404480910fa21f2422a80278032009c5bc86e31669009e00c86df0dba2c92010c0970112024401380210f921b52010c02700321b4c04b87070112122c21580210cf23c240508b4c80430064369809701120244245842d057e08f41c88fc10f9e0082013c0190da6025c38381150112024424584310856009c8ea8f0b175e19e433e82e90a3e0082013c30d0056025c04480910f9210c4216860f0272009c08a847d040e04a2015c0270032025c08a8089091610c4215842d0cf2471428c860f0c0e2e2c36f8b28804f045418684a100321b4c04b848b057e08f401383df0043025c0138571091600643698115047a19f4481809b0112024428c87170dca0082013c097011202443eb80988043027405f858f0265006604b80890122008400c87c90fae02645748ae3083e1d4200cc097022a0224048830d09161224215802d003200ac216809b01961f6c3e886d50a3214342bc8107025a027408e867d02a6009c1128213238a4754b3d917e8197008457880970e0e04540448091091210c4215842f085a146428f87130a1a15e456b8adf0fc22b6c256855525061c1426091c11e063c04556889f169a1c7c47880a10c0a183c572409b812e149408a4021812e04541fd802106720cec198809b0212032c2928571130a25f430c89808213025c08a852512c1026e04b811501aa14944b0875312cd00861fd8097022a0224048830d085600843e48099083e1b54084809b1e15042601083fb01aa022404880970c661c1c1868431085e2ebc3ac81090ea60b0488e950706ed042604b808901221f2420f83fb013204a206ac099012e02240488707091610c4217867b01aa1d640448091012e122c04c867b0f920454186842b083e1b5408491d5013704a409c809b040d042604b808901221f2420f8099022a0c3401680190212083c04d8207022e295c529861914a1042604b808901221f2436a863308562964129838914ae1a8c8db40d5811210ac00c8f0928de37041298a508133025c37486330e0e0224048823d0eaa087c33b86350711008601082db012e1c1c3778b4d07f604540448091086210bc28f87e101424a0c044842b2286045404b85190a3e10c4216860f0132) (ReplayFast.packedGroup 6 0x4c520f7c647006a127c2f186a3046a19b40f792fa881b59ec206914a8ec706f457b83ac8eb303c4a55445b88b62a4c00893e68eaf0a5c90f8db08eab1e040de958a8ea308dc73044378bc2235443f84372c791d3e2e290708e9b4fa4b834437886e1ce4b2d474b8b6e30fa3a3c2712c5d1cfe35385868e7b179c138950a8e7701949a642078d4e081a39bc5e111c11cd6334917c8e6719a488741d38c8e1a8c0e984670e65074e34186070e6619a40e992d48e67125c7ac82011e6d1b86aac8084890b179434841a58a8206920ccc271097e0664242430982b20872150c2a106121e3a34ec5e70d3906960d2857c8db3199caf5843e85a706b41694691840a3d0409c45b99f6e4c3c96644278dc2445214ad45f101e212453b880704e619240ec86d9292e491c3368295084d02d634880b480ff01fc5d444fb8a8e089215ac67f0af101d6a948077002200745da82b5033e0d8c2a9807489f306942a08281154e05fca2083ef06d10fa62a081a105e10cde29d83370b72048c57e878d09f613e40e6876307d1034614b80d08e57063c042472790fa3b8a2c9c649248e164a391c0a9069e0714b728e9d27be037a1f4c3e90fc11c7e01594908b87066ca5f44178ece5a942e1867d284e21342bc85cf082d0ec62a081a528120ec42be47198c964812388c8130dd90276384809c8e0713cc06644bb8a6a082219ac4bb06691bfe133826b221911be13a846e8df7192cb2346efab5e033a25dc1a50a8212ec27985b52dda493c57393ff27f90cd605484f30a760cdc19a86ef044a29841fb8c3d039a0c9cb2746f7806a00cc85846f3806a00cc85646398c72470a377c5b52a3117a629c820888bb1c3422e41818bd217bc26a818128c24fca376c3ad10950f46328932307a1109e3a384268dd3234c93c46e5832e3d0a370c64b0df50026409829700122d5236bcbb50ac317bc36b436986d21ccc2b046df829e06ec5df46dda85e241a1a0c74106811b5e9bc811a824309d4090446d88da234447392ff00ee4ca217dc54705f513de03984f709e6139236ac28127ee030c02681b4885300ecab1955e884f1cfcadd8429084e4f02242c7490bce50743698885090a219a369d49f28391b262a396ee8d8f491c40392be8d7b206cb3146b7a42e41ba350c5e525311a76a9a8ee28d2356dc407468f8bc2108471643c988060f222bbc2fd0aed1a2e23194068d0f4bcc3364685a48e21f2331c495248d1176385845c8cc31a8c908465f84da12744d280b68c7f18f405a4639a0e646c431c90fe8c7b3f344e4912c8c7354444038b2a863f0c7c18e8079047918dea5288b726650eee1dd817c8243066caa68120822f1aecb8b406b93ba045c03541478052051a31ac5cd260118ce2e194e48c63187c34743eb80fa09ec56e85f307d64dda316c5150a3e5282003c035000d18a628a851f0881177e2ef93bb1ffd18762ec95b4801709a4005430d8ee609fc0b7942706190dde88087950e5e0892117c47b035e0a24a21822e8317063c960400785ce098c29c837706b6062c7b88831000e20b21bec37d15dd1866325829726da23ac34845b18e8a16c230bc49f03b2192c14b826325f10fee6eb83fb0c2e1f143d98e388c2f0fec6eb8ddd0f5637622c4c6e90b1118166e58dff0f5a380229ec48d0a7e14f4aa586788ac3158493685ff815a089218dc5c3063517b624b8bcc805702bc01545df86e21bfa0a3c015028d0d8618e836080ab02b402a43d98bd60f622eec4d92c31175e056940e8b97014c40f452788ce149a2dec5bd17f11726211930486130c841844361864e0d822d9c49f182116c60cd88ba8b4b13349a9452d8d721b143bc44b9985e30c43108c2c87970f2ca6581b289671c2439786d1096e12cc29641478972051c27e43e786ba24441de42a987ce0aa22cec76f0df9150e3fc913e867b150c19e44018f7610022c7cbb500e9120e2c784831a061f1466444838f8e120a2c7ccf319e21f0c663458986ba1c64106458798b231743d08c5a80eb01d4a0a832c8b0b0054a7645038b0a2ee2218c4310a061f0c3d88c608a0731643d68c5c87830f0489c4387870e140a2c2c62d17790dce6648cbf06e632da200c7c10f8e377a153c3f3054d0de65f483791c421f0c6ea43798f7a1eec3da8dd2820f10046598cb906f232d2064c0c9020e308c610457f87ee026a2bdc03d278d15de26f812a870f0e1c1bd94f6870f2ffc1c38c0c8863307c61087a918490e2e2188099813218ec3188c4a8553302c154869c811f3004047837907162ffa1f9c3f707e61a722b9c4cd2a9515c6ad689be87f7375c70f8e1b0f5a37421e0d0cd1f62066480e43bd87f635b41e08db706f636f2123d6ff048e38ec1de87b51bc10fee1fd8db31ad90f361e683cb068a4a722b6c5e5099d158e23493328ac31cd41b44557923e56e41b4455580e65b3c283845e800f20ec40e80068a3b11b4a82451b809a0674062451183324f42281cbe317ca0dcc5f344ed8c121fca275c2632615139e9f992e889cb263c06d44e380da5c7a0f2c04703c913862708fe104d245c2270c2652591135e2fe8678899f3b8c45b81e886cf12fc1b344c58a6a3dba260c1970981130e0c89521292513062d5853527a112b635a8e10892707dc21587990721087610e8248891714dc0c894ba86ff00fc0ec835b04c6)))) (q (q (ReplayFast.packedGroup 6 0x448cb1b912083f31b3c7e896371f9d0336232933310fa22244ac84e90932017421186490199010e25a81f90fb611a485a8b6b1f5a5b7447a8471215e010c86341f9896a2dac3ed9125096a196c3ed81f9097e3f4c47a96dd01e210842f084a92cae457428986a91c1107e680b923d0bc2469c44288f5107607e48c34397ae1e0e5a3edc4b516d6196c25a887510e6448c47a96dd08c211c43ed4875896a196c7e888738a6a21be24e842310dd0dae232881d06d521be342923c90d706fc9a34863800a1184aa1465b8cb62dac25a465b896a196c431912510d601748908471176a0b64a0b821690d701ec0638fef01ea54fa433d6592021218e42d8825acb23f3a32dc4b50cb644947e48499046e108c75385c1104a48f4aae80848cb7162c42d8fd28b17119491e887d103a204c444884b0b16256225ac4b50cb63d7a42fc8d30fad209635e944b0caa0e5232dc85f096a196c7b088251eb5217e42f84b51eb5217e25a8f1f10b603c425496dd08c223d42e387dd1ec5216e0788b728e4b16ec4ea88968adf118443644b58ade447c2b791410cb615bc25a80af2d2e03cc23e96612a6612ac89e909b228a44fc2d4947b0a6a1f5491a41eb8c9209b40f544b5896a5a5c0799003200a02f4212849908fa5984a999007201a14d4a08941e8adf1c9432d885b2242216c231856e90b7031c00284611d81209606397248e4b196c1af87251f911ea623193328e4b1c9425a8f9f008203cc23e96612a6612ac7e88fd51f9e3f4c7ec85a9097e14d43a084632a6d199e2f086a90c92491c46986668e4b5a5c4638fc887131af40d383888d43118c02145e38c92178a32dc65b1ebe596432d88250e4a1ea47a88f750d423e4a3d4c65b1e86196c41287252cb21ea413985e7139a1ec23d4c7a91ee5196e32d969d223d196eb4e91270e4a2094b4e909728161784b2c865b04e62734891465ba226196c88a48578d5229ea412c82510ae11c4b6e8f5a90af3c7c412d31d2d3a3f22392c725104a447a428c49d227d20964128725224e21443d4909690a3596489148258e4a3d6c98e8fc88e4b3b7c7af88250e4a3b7c7a18edf0f523d9a412cedf0f6311c4aa18f628f53178494c47258e4a3b7c47a8f1d1e4e3cbc23886490f524a4479647a9884629c443e93028e4b3b7c47a96591e5518163628725241114b632683908773243c1dc852d24110e461c8842b0135021e04386050f621ea46e641b98c9a124c2b5839108560d9404d946b03fe06e2185c64d0672124c910827f061515c6326869913ca39020dcc0ad037220942b8430b8a5a48241859468909f44e44118f8a907f0d6c8774833ab9e075c112482d815208b2411c749006920863a083d48f971f2c961481f900e207624c842510be191443647fb84ea19241ad96d08ff306f400547ef8e8222ea3f5c6a90c9209b455547e98c9209b43a086a915551f9e3548a288fcb225c246970e8fc709fca3542998f1a16fc14c47df8286442a3eecf671e863d647b586490082179c13387412bb91f6e8a991470086444a3c7c78f22251f6605687bb05a91f5e3a086a90ccd1f561368fcc8fa700c43a4868715890b7e0ec92470fce525c29b80f705bd07ae35481ea8fa342740a8912e8f9b57ec851816922b11bc6a88932c8c7712741d68d7d179218ec5e5463d810a0eb429c86ed102a20ac43f86f10c7a44b45e8816a8de30df4150c34304c20a8235ec0ad0a820892051c0a307d115be8938fbd223d0f0e3269221078619e22b5c64d06ca124c142946a89a31bc42e685fc880f193405482250ad615bc25480bb28d50ea6140946685bb0b741124365872210aca3443398c9a0f7c2498678866f0e443cc836106422772065c541015a089420380ca81ab193405682250a960afc07e819d0aae0352150c5d9244108ae2ec933e81ab51fc1f980d483cf1934a6983dd04fe5a3c1b0946b0de250820d0c5bf03cd028e2a096bb034208ac19c406980d20874051412f825e5ad4ae8422b8b6e2b9a0d0c0ad0a82068407e8af727aa4fec11581d506ca483c19584d10f9a04aca5885c5075107362108bc68247048c57e8145039a0fcc1508491066d178e13587432bb90ce62db80ad0671168e2f181f984ce2f4a021c6490bc2010c13381d903f2318a14cc299247e123444886bd0b451f3e71b8b8f0f450ce619c87cd8a8202b426896f28f9758dc40347c9849a24ea3e3c26517a51f0e84e909b13a242523e0d1212216274488f4199a276444484e8199225d11ce239806d26811ef60778f7a8ddf12f49ec4003a24e000624f829714ba09b400180010ddd1eee2a4854b2a9651322fac5f525151d5e3ab8fe4811b102c04641d39ece074c7b047b980ca4c223d9c5e7283a09c4aed40358bc600d4263c235098d1ebeb748f548e7b466c60291968d1f10cc3474009893e0022084c19d02111866021873c85af127c30c400b831e002a117c2d7045d0b66b5e82d888b711ac22d473788c61cda1b0c48d2e250c5618a83608f5b1524a9741478046051a3d5c5d91275175e5da85d6821302b408440fb8d8203ea100c49f040106a602b81a88f4f1cec8e047a384721dd2397c9230f2a1cbc2bc4757893e1d5a3d0d1131eb242543c9d55b23f91e3e89e95411ec51e2e0fd8f628f130a5c0ab463588d64f9c25284450c6a2a4a3c2c6792d1e) (q (ReplayFast.packedGroup 6 0x3d425440338086426c01981b9054202bc15f8043182e01e403d80c70b7612a407a816f2caa44ec89e84c7073d05be2dd82bf0b06193432c86830a9e08b40b781b10e9626fc4da813b0d5623242d642a1837216ec0218fcd0d9e447a0dcc043213601e40dc80af00f6010c019864d018e0a8405e913f1d5e44f424e88c5292a260c0428807101a214c4099231044a4d642a4854b05261a6c3018321228a5a245a3912d0e72079c33c80f516660cda190ce451d521184053913a854301e40dc80af00f6010c019864d018e1af4aa18b7308c203d40b7863d227d06e602180331f9a0e5c88f406388fa018a03cc0431ebe11f402180639d82447a021c03300f2010c03181b8845f201c43e82a115dd06e60dc80af0b7612a494884612caa0afc03d864d018e03d4aa0822f012a4e4c29385d9267e42aa117c32911ca2e220dcc5bb2caa1934a6981b91f523a140548143044a42ac19e97148373193401b929108c216ec0dc84c7045e04c443e81491f3e02a4112859b087210ec25e85d90a56488433c82890eed06e64168f9e80c700cc021807900c60afc0c494910c9a201cb8785bb252259542308ee50652451a031c033008601e42dd84a92caa01ec32680c700c603d454f882d044a14cc890836b2245018e2dd9655057e1b3c11b80631fa202147e7853706d5018e2dd86cf057e1934063822d02de048c0d8874b02763f62021c079064202bc021807b0066193406383b300c603d425384a92cae2ccc28f81b92442098457788072e1e4272031c237076601e419080af00661934a69845108e211a4031827f244251ac2ec8571272613443ec809480c711a4057940103764f340318cd688a301e419080430066193484e846510da201c2938aef019a500413096de876701e419080af008601ec019864d29a6031c35e95430b822dcc23080f5151206c411b9541212a4d0c99f43218086425c0218033072e3e7a0f9c27b0f75010e03c804300660c84057807b018e07cc07a84a708c23b9489141f380f60eccb2a8ea90b5211440c480852922231440681f322a1114611b864d29a602b4112853306c20e2430487f30f1e17c499f43b388a245241d9914688a31934232886d045e21f422885268643017432686bd2cb20c840c49491100e07e640982172291010e0fc804300f200cc04280f9055e0e5c237848f08c211c48a4886b228d123e25185a9224611a4afa446f8c9a1194436887d2666448a157c0851fa602544ef41f980f200cc15783970c9a02b411294d3046e07e43ef43978c9a5b74078828111ea11c4b2b849324410abe019807900860e5c32680ad044a15242a585331cba3f447e796551f9216a40f3814f055d0e5e32680ad044a00dca69846510da1ffc43e94cf26663af47e881f9046a444a117c64d072d010e03c803700f600cc32694d30d7a59645b9808508de08bc02187d12291010e203954308c2596432680c7026221b443e804288df01ec0638fd301ea05440b78fca88ab25fc436826110fa0edc910407980f23d0c23e8ec1212d10f623e9542876714d41c4c4bf1dca0e24a5e43a188c216a4afa43898b5211842514329815e550c2308a8924d606c43774079806601e42dd92912caa11f47b0929108fa1184263887d26663d8c326882d11ca3c7a03cc0330c9a01e41d9830b0652128c2d483a10c9a0e221d9c07900660c841d9846108fa56aa1d9c3210c9a128c2d4838907433b0489184bf253252540cb85d9074220321c4cf631ede14cc2ff8f5686431934aa186bd08c20624436972680f301e419484a706423f2419cc0ef1eb50ca623e84711ec10c86b6e8ec11e3d0c2eb2c954308fa3d82066c64d06160ce405cc365267d01e6019864d00f202e406684a283f30a1c3dd40b9806601e432680b9019b118423e886d10fa4ccc7b140b98b5201e432684a7019a02a407782250a6607e405c40cd8c9a03340fcc46310d9033643e87a91fa102e643e88b31ec612fc77184550ab901e622580410c9a031c2e095430952118423e886d026221f478f84070087010c1d9843d0651010e32680a9044a14fc3cc839106c20c8c19092211c4616bc03c80b9091d00ce0219141071207e425a80330086033423788a30162201c263865b2275131e3929291091a15ba237c0332cb2550c23087cb227507e60fc80cd08de16ec367446f80863f321c4c04321350336021909b0086033489f84b50066010c02e88c5010a0e2489e88a301622034918941f228a171c4038649150e595489d43899d5e3ac405780330b820e242a086bd225a0bcc32286550ca611bc50a880f101615e453b88030e720f563439278819b12d402180cd223d07e6021911e819b00cc0668fcd11ea03c4b2b9145221e0f84a3d84c6819b170425480f11f99010e02190a3019a010c25a81f907aa11a4772915287ab596423488e5229507e606680430b763f543679126819b010c8518043096a03347ea80c708d2001489340cda24e5b7407888f508c22dcc25496570842144c28f9159006e454c57d9161097e382470587b507a9010e25a8b6b008603340fc85bb0d9e425a0fcc4b50086033423485bb247a21f43f2865b1f51033625a8b6b008616ec25a81f9019a196e2dd9654819b196c06691208cb71b3c0668fce83f316ec0fc96591fa21b3c89141f988d216ec91e887d03f2) (ReplayFast.packedGroup 6 0x392c727816306e2035414a8f5880d3018c019806909c603cc88f40cd82b6529c0ef40698066018c271940b018a00f407980692cb2448c2268807010a5a4c8924069818a018c01980690199047607e80ad008e0552066d2cb015a138c079803d08ea502c06391271d524ec4251811d225614cc2d4911d0b62448a034c06308ea39140668ea5006603140319659018e11d4ab3860325da08c40ad940b225604c4034871f0056203c40686a90bc21fc49188641263e1c3c25e85310b52448c3a08b47287a43c2098d12b04da4474891968b22490336031803301e6138a065c0310fd1028e23e815b008e13642e096032b2e0d740a3812c80c7031401980a30c9a018c09880cb1dfa396423382bb046208d47528ee100a65872065c131227601940988063014603140578033018e032c74782bf0b76128c26384a908c2201c3ff80f5053203dc0668f5f006248a4226917c819b1364b6d93d902da56a40c392e71f15032e09880cb223e0314051806302623d7c018864d019a39141ee846110da201c89e81330161032e062813101461934a6980af0066031c0658b730086550c2a18461133e180c34d82b7244251ac20b8364826308dc0988063014603140578033018e04fc74785bb095203d407b8f612a82444209fc131014603140078063015e00cc063813f035a03d425384a92cae1184290851302b207e6326856b244219e41e195c0835b028c062800f00c619340668e4507ba11840accf611d6e451c8a485c3225d04fe32694d30196550c185846100ba07e41174131814604fc062406381460314019806308fa4a44760843d2e221934098413f8c9a118c22a4131a242031c231813110da299c4039491030e00ac09f885881471fdc051911f018a028c890965f224d01a623e815b008e02b407e80d5033e0a840ac816f29a601a20aac19f294e0c22051c0c5035a086c10b80a3057a203c403880b14ee131c4018f83238a470402e8155055246c432487d282ab0314018805d238216ec17680af00661fa48e4952d0826118410a85bd24522b5428c854722f608c40aa42bda28202bc7af87d515dd048e2338f5e814706b410d80c50066031c26c917906de028c9ec87390246061c15e91c5236243fc8e486a90ff50af606280af006613641b782f3018e028c26388070c7d086e0d680c5018e275400242178bf206b606281ad259e085c10d9140855302bc179421b818a44ec057913f227a3d7c3ea853515de119c40f4217818e0014231821b04da085a10dc4691f19085ea74880b24a2452c91e8f60835b031401980c7035a218c1f48543042e18e48e24217815e506c40a880905e618fa0d6c0c50066031c0d686332d2e218c2e080a31622550c2ee854306c2118439c8603133e3e0c8e291c900621faa0d0c21f22790676403871e830746848769693234505be1b183f302f9055613b82f900a6082c0ed85851676172c0aa93b52cba1024b20412f830e12f498f41098e92164a062c109018a447a084c0c500660bac7e640d581fa014c0cf82f9294e38fc15e85170945031601980c701aa3a3c062864d0b76196c25482ed094611f40978a9f01ea0d3c112804d1de205bc3ef85bb094611f4230865b1eb204247b0416faa965c52097c0c501aa16ec251847d08c212a417682bf0cb600cc74782eb046e538407b83290f1a1e440978fd902da05bc0dc81b70d2e0b0c24185190a4a0d74095416f806e08dc07b803305d6193413f968f28d6176409d843b044a21f44438533103a20149148fe082db13641e3412f8b76128c23e84611e523c84084c4c71c1d03de3268fc10c0a0e2a062c0d501ee042409787df0152031c01980c5025e27a438d816d224e00dc88e912b0bc211a42f1416d8f1a06846078b1f091a0aa2097c9251eb503162dd804d1d1e067407e8547044e0bec062825703062b9c5d083a509be423a084cfc901ef00cc17580f681ff017423286ad283503de06a80f70cb63f547e784c7295d03de06a85f91e3d035601980c702de042410b8397009a24b406a80a109b206ac2e0938d0b0204bc07b9125010a05b410d911c814319340548225125a01341cb94d317aa0dacb8a8287091251ac16e80ff099a284425b8b3b0b8e3aa4904842b122e0284295436b8c9a02a4112892d009a0844910867905ba03fc2668a11025e02ecb2b421782de00dc03d80c706d6073c10b80f5094e12a4230851f0c763f4a10bc36b02de042401b805d1fa612741d6821708d235f440a823510fe3f1c9b1933e867b12a42e0833c87171934a69954b267d0dae0b781090c9a01ec06380ad0d7a08941b580f5094e12a4b2b8b330a3e0e44910867907723f641c5843113c2026a1b5c1090c9a02b4112816f29a608dc0f981431f8d0ca632694290d320adc194433dacae2ccc0664329a4421344a35410982de00cc19e810905d6449c1949124821300cc02680c7033a0bac06281090a6644944379126867b05bc7ea8fd310e63f442c58824865348f4388887c8643108c97742a1833e095c246966b27f60754907832b028a15dc2d28ba082df00cc0b782a081ab24b4026851b050e0352150cf1f08fa3b047e441b9a44228f4a35411d82b6011cb88864d29a602b407e819f294e08942a99381024e095c1b087f30b9a0474910416f85d60d7c7ad407994e2217a021c5c1087a))) (q (ReplayFast.packedGroup 6 0x5b614b8423093e4db41328ee703b2211c42185b30b1a20e4ae982d682d34bfca9496f704590566232933282af108c3be415588ca239208cc6470d462f3a04cc0992aca046209fc2970c9604ce3539570826312e462c862718a104860c48ab482372d541cf41179ca6118c1f24101831206541d540e58f724cf2071c28901c5038607294aa819701741bf40c588ee4a6c22085310a52004408b86eb0fda4b8c18b964b09f901f632483d480d313c43d64015800a005401ac4772521005600284dd006a01a400a8913018e001401a80af020200560348035000a137423b9543002a42840cb9150802b001426e803500d23b7423b954302b202bc0a780c5005a00540cb86e5214e032c8514015893a001426e803500d23b7423b954302b202bc0a780c507b6128c03e8187005a3afc84f8f6322a600e49618157100e0a4c409811b109600540de8132818b01f4062827f244101a60349125006a031c00280af00d211dc0708121000a00d4034802d09ba0ccc25e90970a6a52f42d5912a8243031c0028035015e01a4080d123011311dc09f4069806a001401684dd08ee3b7425185a9020201a40428537011242848ae8f65007216c445d91330e721d043f187cc8113021424e83ad048a260c40394951e8501a6080800508ee128c2d484a700fa3b7401a802d09ba0224850915d1eca00e4a4a880f100e20344249231024201a48ac412180ba00143a088bb0aca11fc2408533097a260c94d81bd00ae09b416f9114811300d4080800508ee128c2d4807d1dba00b426e85350242022401880b1101e203441d92310abe12f494d844100ae17640629117060a2f4a044cf4302620224a5e41218a6a12740b18005094616a476e812102aa00c405888bb101a1d049188ed51db2157c25e929b0882015c2ec8295223505567a18f6b00721fba080c00508ee128caa1807d094e3b7401a84dd22a2427c7b188c5010a04048a98069818a01a2080c035000a3b7423b95431ec6137484f802d22ae046c2ec8856802b02b400a801d02024a6c27f84db08b22e841c8413382fe05f42468f44823711dcaa184a3251611142209113002213fc139845909a6451a062c64d29a6046a01ac005005a137423b8133006a03144a294a1099605540429123031a425a0aac005030e528425e88e7018e095c89181df030e001490982610bb2449489587411fb62b22062cfc9006b04cc00284dd08ee3b74b6e83e302b23c7caa18fd3015a053c24e80351faa19349af82e30a92079a01ac4772a863f447e98535094616a426e814f005a3f6472f81870e82192401a84bd09fe0314a1f8445084a004422c8fce806b4a6c02b80351f8d04ce0b6816f224a001426e8133070a021401681551ed605a48534155800a1374099808508ee25141c281ad075a06e445994a1099612f42d58ac90aca1d1410a821702aa447210bc169214508567b381551eb906e6409920b262248ec7a141ada2a2427c0b48f6282674494002802d2256031c0028477005a25148918385015216ac0d681330346449c32684a726be02ec2a581b8826711dca5084cb11ce01444a280a9005a095c90981330262136c26584dd08ee3b2c5d082250a961fcc2fa8931252a54c464585151295077e7538561224d04c67b38e511c9a04c20d6c00508ee2514a5084cb09b6448c29a81ad03461d04054807d1d4e2e84112854b0bea442c354829d05c906b60028477128a448c47385d9242609843f3416f9f9205b6002802d09ba11dc76e96dd1e3e550c7cf816d010a03e4157416dadba397c00283e3015a05b47ea864d26be046c2a4854b0f0a11020b6d6dd1fa63f440028edd1e3e3f64a0f8741117229dc32480350fae2a5c7e34159adba550c04a41558152193414482dd28d504fe22185c101ea1292099c6d70a5904c6326811a818b02b426584db09fe2e841128b930bae0cda034d2210c520b04a6240638d52491c3a086e88067206c190400580c6196c062800500c6031c03496590066150c0d08851130500ce002913f018a04c4031800500d200c401980c71d5e04cc896819b0162203475492312d124512099c4711c8a04ca098c063000a596489e406980d23d7c002c06900c603142388005018e042605780e181ea129a002c0c7018a018c32d803d2cb203840848005089a201c40986ed2e5602140c88143026209ec88a41318c3a4882002c0c708d2001411788130dda4542084c0630cb601a47b280c500d2018cb2c80e11ec6130c04240e18066018c062865b046e59642388bb5015a04c4084813f028e129c9d881f306523aa43c080ad2762152c25185a9001e14d424e8237018e04cc0dc80e114ce098442c8aef030e201c44c85910e0a11a4a5f4147818e5caa09fc0ad018e196c11b8471176a5cac25193b10b5214cc0f98ea9007a031c09991330b62050c8c8413381fa02b43068bb5033e0a840b793b5013608942bb84ed0d31042606280ad00c6196c11b9659021211c45da806922a64ec40f9878e826302b403180c50cb608dc0848471007a01a43d88f671eca3aa425193b10a6a3dac2d4854b0a9216c40f38f5c821303145b580691eb619640628069018e218c0848b6b007a108c7b182ef1eca3d5c32f4109818a01a40198b6b018e19644318f631eca14d424e85e1084604c47ae8275021104c67b28535093a) (q (ReplayFast.packedGroup 6 0x2d44a538559005606545e0841f004a12f426684df24d6524440381f108c6060a0f8c5bb069e09420cac15b294e2d440a685d90056433c890414d801202220a3c5c1014d0356976930f2ad1022684b84dd223d00ce117819509ba03540a3814d011207c48d6919b21e62fd401991a883ab067cb3593fb17620754193858e83e3065426e80d5029a031c09f419581aa002411790a281ab03544d684dd0012425404481fb0299026604c921a82d700c402e80091002205419f4069899a01a206ac16b01a9062ea1d844c82d7053408f808881ab051c042814d0112127c3c4814d006202240ca814d01120024057816b031603548fe8817111a241c85e96590179062e0a6808903f6443a0b5c2692259051e0a3814d00ba02240c5923b0a72205440d880910fe05ac2118aef29221df49028261031e191489a867b0bb211a41a1416b829a062c0b584dd028e44b491d8815108a20ac0df800a8317053404481472876062c899416b828e058c0a68009018e073c8508163015e06c40049099247620544158539037e00c40c786f102d60e0c1bd837518f631bc5018c70828f0534044943b028e09142e081f1029a022400487f7214239f491d8539103607ec84a972d2136108ca48877d030e428c9a192ba828f09142e081f101121a0c26e84d90c6617743978773018e058c0e7814d00ba02240a3913f228a150c8a087830c8e27fc9024147828e0532122c14d006242ec044824522a2108c02e8718848b091426e814d006242ec89e4245829a00c485d824484a314bc36841f183e2053401890bb22450916004909e83e302bc06380f516e50656a1d80b0829b3d940f88f612cb23d8c7548f6b0b5614d40ca814d007a02246ca85b1010a3d7406a84291eb108be000808884373d0c26e8f5e81cb031c07297251ef907c6032808903e2205c4468e53029b05347af41f1a80602220cac0091e8505a62e0830c829b002408ac4dd1e8500ce24f864b006647f2053c7730bb9022600a80a722aa00548ad8089002a03fc24e85c117ea13643b1898306fa061c2c08085031e44dc136877322bd03fe00490a4814f005400490a501120054053814d01fe0854211849d006214d44a9915e81ff029c10a8115010a03fc7548089029a00c400a81690a6a458c2d585b101aa44da07fc217011204540538015032a08540428053018e02b407e831f2252149c0c380ff037a4b4476981f2832b08540b4d5412231053600a915a822b022400a803100ba04548ad40a7802a002426e90a4811300547b4401baa52006c0b4406b8bca27e2004c015014e02240358009029a009c2799115000226b48ac414d814e0534004806b08e20654948811f1ec906560358471252244fa0b7cf67027f5cac8a040098112029c035814d02de065408287a1027e0004004413f9d5226b47af914500ba04fa004c00922a50656b2c806a82df01acb2c814d00d611c405384a30b52131408f8f62801352540048806829b10f4035810d011205348878edf223d05360358089029a5a74885414d80d63b7c21195690c06502c053849f224a448c754853522561a9c14b8860814f02240359119014e3b7c89440a781124464053821500d63da42348ee52cb24552053c06b004e015c4c393e6811301ac04480a7029a04347b4414d80d6029c086806b2ac259643c540a78112029c7af91432ac210f489e40a7811201ac0538f692d3a44a2053c039093e0a5c9b68f4102dd02260fd954100d6085401384f309e2456c4628085011221dc8af4089815a11c47698ecf1d520f442b09163029a31a4a8091550a6612f46a7406b80d607c410b80150112457c05396392231029e0f88015018e01ac10b808908ce457c8948bc3042a11dcb96928b22aa17640cb93cd014e189453d408983e2005410b806b08ce0174063808922865504293842d223206548aa912904f644dc2e0899281133b4c76780af135a44649148801101252541ff9155226e17041868088842f00548a64215800a450a0f8c06b0536085403587f703e23ae48a385c1042e0c34897821b102a202477c83ff22765cb4888421ba3fa01aa10bc40d229644445b5972d22750856890829b00d507c63c9806b80d600547b481f100023d9a0f8c06b1ec23d6c7288e4d0072041410a8f630b820c3412e8217102a20240f880b6842f0054a018f68842b005410d8f6883bf452c34591408237444488b911b222a1094323807880d701ac8ff8005023645348a18131085a085208dc06b259e47fc8909271223d04061288607185a311c3178c5080d7077c00a806b2252176408d82170006447c89185c102025c3210bd299223d000e00181308237110c08d4131802a44a208dc015224652544038813280644a2035c47d002a077c24c80f30372046c199804b08863f7425e806b042e26b425585a90a2a08bc8ab91550d4e04c2117d4bd0a6a109c8ad421781e63f7422181b9002a085c0cb9495101a48c410d916322b6507c8af421ba80a525210bd1550002454a08dc0150bb2046c8a19299042b5a5c8aa411b83be10942fc9697042a44f408d913e842b5a5c0dc80f3002a077c2ec929922ae559481f41df8bb2077c89d9299228e5a5c89041df83be45242fc912083bf110c8a39495100e0054004914c837311f430041ad860e4de20b7c2651086574c359862b2b01) (ReplayFast.packedGroup 6 0x261c01340a5802a00cc0aa80a522be03b489440a582aa00cc98e80a5229601940c1816b022e05ba0c1c155006602940c1819591ea449a0c1c155014a1374851818300664fc488b912704fa062e3489134814b00cc022847d124a4fc4077801501520a1c14480ed031605ac25591ff0666171c316841d0cee145c97580a5043a0c4c3cd82472255062e01980ed27e20a1c98e84330f81060e0aa847d0066249498e93f10bb2239c0b6818b0306452c8a48287051214d48888617225d062e019847d0bb2239c0b5815527e200548af82870bca44620c1c065006611f42ec88e702d6055498e93f1022e05bc14380ed0f8105be89382eb214505ae0aa8033228203b488f415588fa00cc98e81550bb2239c0b5816d8846109489d416b806611f40aa85d911ce24940b5816d0bc244fa0b6c47d0bb2239c077953327e20984323891d11a619ac620416b806611f40aa85d911ce178410a4155806611f4492931d01de0054a9980332002061c9f8826102d605542129149145a453a0b5d001030e4fc4130915b0fce458a0aac64700664fc413088ed11a6226c48e9149052e5c1a03bc07724a648f2069c00101a505360128f28827744ac7548fee806700cc080c0011f9103fe0008fd68067000401980d3802a3f5a024c50f254500ce3258297093e000401985bb0bf200d4948965529c2118406788151032205c43f88c310061cec8018f29006e533c024843a815b040478f4033815a0a5c24f800101fe404406986070372408c353803281ff0004056864b052e127c75496552d3a408c796805d019e206446180ff200e047e01b805d093e033c40b88031032230c40a887f08d21a9ca678631087503fe754902308b6180cab540ad81fe02b2080c9071f9d03fe07f800109763f3a056c0ff000204047e7800103723f642128535015904060008f1e81ff192c14b80012d3a3c7c754849f000201740678819118636747ec40e588ce267a069c00129c2127c79690112ada241a056c6a7093e192caf386fa80ef1784b1e406b88ca10ea024d2f30c6100ce14b864b27d6500a012c2970e9a500a007c4630c0e081a004d3c51129000e23892fe8003003c024806b001213740008003006616ec0128683018e4a44187846108e201dc29d921511ae02b409d873b239102b626c853b242a3a3c1a7822508920b5433a864f035a143c286860f05b60c4418e893b2546093203bc47108c201ac00484dd0f4e0092024c06b0012137400080030066009434180ad17ea151c1a78f032522012423087a6801f000c01980091d1e003c01885bb0002009424f8077015a151c27d825515ce4a440de84611306326c0c387f702920bc42bb937880ef003c018818b004900260018033004a0024948846108ee11c4035873b217901ae007811f0049003e0018033004a0024007929108c211c439d8f4a801f000c019865b00d6000c0128f61001e3d6a035c4dd00063e0c0018033004a4a44230873a800301ac0018f670002031c001803300d616d405780d302aa5cac8d280f52a7901d611c839a800301dc26e807500020094035811f233501d6000800300123d1c26e800300660004012849f1eee3a947be8f7b007a191c07286611ef2447423880750f5d000601280ff0002031c00180091ea213740b740ff818e5cac069c07709ba01ac8a0407780d60024851406b8002009600a8024809311c4a948077176a13cc2dd96830b3e0fdc3cb962b276a2b32012c02500063da2012c0250012429426e8214804b0094001865b0065006e238801a804b002489490a5004a085c018805d1d9a031c24c846517864d54293818722324f8c768827b2c2605aa012c0030066055410b4003800603cc00a800901a6009427190a4804b034c00a8009214a000c0799575046259dc0698049002a00948e3806b2309009600180f32aea08c4b3b80d30092005488c80250429034e02480030bf2000c00480d301e611f4850913f2cee25dc271911500b63bec8a440d38006002406980ff2d3a427207fc00301e611f4b3b897709c6016c89d9111007a05b2069c0650006002406981b9214e4514b3b8efb2235034e06980ff0896000c079847d0012031c84d87c32e4a090413d828c81ff034c225800301e611f400a81012ae9034e3c186a70c0e112c00181b908fa0054004956501a659dc0fb87951c69034e84d84631bf1012600181b901e60054004804b09ba47fc1d3956501fe429c81f909c801f01943258297007a127c063972508c6181c729800f0466222c44788910d4e21fc9ae88c3103610ecaa3869301a61b8c2ed84af0e021c82001c0030091051eb58812a804b118c3574003829a00940018433000a1f04894412f824e04bc09640d581aa4de4368875d0cf1035617e859c800701b4012956927ca07940f684f125da088c0a68433000a03540018ea908fa1174a05815b008e02bc12493870d8647acb278355068e23dc35c8183028e2f540ce8225004604b427f8963010a455cb49915c83070a2c9bb4025800605342198005018e00940368475281601249768243055a08ec2398ea92ad2035430881cf0d8617ec5e0858f0d8a10741b6879507f101260049096804b00940a68433000a002485b927121650096012814d08660014894911d2c4e0532012c47d00060124142814d08660014b5983d902b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c40ac81cf075a17840e641598b8206ba069c0cb023e010400284230202003c24e81310c8e170489586a502b20eb404280d3264a57e488e818711a621f4ac887a50db105660988101000a047c219800f2aa606740ac411f832a047c080800f11ea2514887411f832a0784080800f000a2514b2c9697023e08520d7c75901e20ec20cac00f0202062e4a2911e830704040078945042904060198101224505ae019912282a30014019816b0cd2451a0a6c005006619a435191bb0e8e4702080c101001e23d4019911302d6001407888f50cb200cc32386690d4605342388929030644f20a6c033228d04ce41e866e8203003c07888f5000a00cc080819527e24c740b5911322ae09840d79146820304040028015006606e4a9984771f2a11844718f84820300cc0dc8f7281ff09849f791a081a702141749324819f512c0d284bd0e721eca012c46725a5003e00a80011fae033c0078001000a00947f740cfacb204ca007c0330002003c7e840c58c8e033a007c0c501a600040dc965901fe003c080972d1f8d03fe00280c501a600040dc96590299031600a80011fae5a5c0008f1f2d2e03fc0629659020300140008fcd2cd23f3a062c5c10b06001400a865900025cb426a847708824a6c06280112e6e4ca408c964b1f9d03fe0008fd8819f181c39b868c819700047cf8101212e03fc07880cf02a2032ca9f89d12139033e4a280cf031506be3528200819703c400280152a7e032a067c005002a033c862418b928a42a20a8d095020323d484b40ff8066427a067c0f12a7e288485e40cb8d424322002c0cb052e192c00281d902a207842e0849f03a6040407f81dd00ba077c07880cf102a2114978820504be098488e8359288a06bc3b9818a83bf2dcc0a841dd9eb603c417596870eb213e47a18f650dc23d72065c0ff002a032c0789128819705442e080ff128a00540e98101000a209c926953f07623da489b90a502da032c04241d382a2231c07f4151820203fc019815101da448a0a8c151032b00cc7b1415182a205ae019801522a9054601980ff224603c4599914714d645441c984a90b8e455a080d1270066454c07f89450eb244d400a800522be05bc242914081ff00cc00080ff1fa1003e0078f1e81ff0404b4b9659002a001407f80011e3e0004007d67b1f9d00160b5800f032a001406088f50671044610c840a800b02a4060828711ea12240889591000a013ca22958f01de074c20e80c70b8244740ee8e7f1d260c3c0a88ef283bb07740ef86510eb619f20eec3d903ba17acb59860b0442083a0efc1d32256170450a81df056a28540e985c10eda1624368867b07f6086439741df8b8217c495382d50af1074e2e08767063619f4426853d0991044601988f5224500160888004832b0654007419d85b211c45da400f801e00047ea400f801e04ce01980011fa1003e21e800e80db01b426c815b24f65a4435c91ea801f003c09980011e45003e0698133135a000413d87512d2e596420b8f271e52003c7994133802a00040998fd6833328542bc413b93c20832099c9ad033a074c14b864b00ba00047f98fed033204cc09d41d3833a0a5c32589ad000209ec3a8829b082e596402e800110ce04cc80a419d802a000400d929108c21cec7e7419988d21cea0c5c57d079a19fa0b5c0011f8e442c019885b2225055632386a30bd9046e22480a50b3d044eaa88301068a0b3a06bc0f1254902962a2872d044901e62338a8e80670054019811b01ae01e40288155253501e603c80a51eb601e488f805d023601e40b581130c8e127c2118077247a1d0443e912b123a171c381912482b33d6c88f96692241046e08d8079014a3d6c2339120823705ac0898079180a448206bc079022605ac230847708e2447c24f85511116035c890407982d6044c323849f014a00cc17588f500f2118423b84710f86047c2e480852ca61a2c0cc4079806623d417580f1022619640b580a5002a02a4a999477033a046c1bb815900f2060e028863480f3191c32c914507c210843c18b7d00f1056601988f505d6191c32c842308662bec0c1411b806603c447a865905d60674323811b084610cc0ac8a710e4e1f0a08dc03303e223d408d811f9ebe1ccc89d411b806603c447a865905d6067429a80c700a2111492585d904c2046c0f781d2822705ac0198113224e05bc47a9117023e077c219805108ee11142ec818a823f00cc08987f5224d044e0fd816b0066081c2388ea92dba44ac08982970c96047a089cea9006611c4b6e912b0fee05ac24f8015223e022402884452536132c23680270dae44942748085075a16ac089420782d600cc103912101e20bac47a89ed075229ac3e191112276061c8a485e50a6a2194267420783f60a6c0b541fb82d602940198f671eb603c417589ed1e863d7c599868b1ec1060e53888d310fa58fc0c141598846191c2f38a711eb2444484a887d02b107c617580f10a9e1d043a49145227206b6b298566831700cc17580f10a9e45042b38aaf031506762a7911522b2457485086470e821a9434e913f00a211142b385d9155e05948994183a28a3b8c853416b802a00cc0b5911911ea44a20b5c16b042a005405281431ed105ae00a80330a9e014426e8477088a42942ec912901e223d44f695330ace44648af9163155e1d040b2913682ab) (q (ReplayFast.packedGroup 6 0x35c0b540dd8002153c01980f105d6159a000c03300021d64078827d2496037447a80e5002a11a4471400181e201740008133027209c40b280152a7e4fbc1034165800204e41389629026504e600080f107a6085ca9f8669035d000600088f501e201740f7820101ca54fcb3480fe82670004078805d033a0374a9f866902a10006078924b04c223d41758477128a54cc55d80e50002085c0e782410bb21a94099813880bb01ec15a82bb00ba0abc17593f104f211e447385d9086603bca9981ab023608cc0f8816480bb0aec15a847911ce1764a5084bd2002061c9f8826101de01ec323805d223a1d2433688d9246242242b242bb980e00ca15ad3f104c24c740e993ef02990abe4a28014855b017c21742a9a47a576443e41e5a47a1254342408b9666196c07a808b03ca0b72111c18d06cd07fe326946b03fe19e205cc64d17e602e47e04127833e04aa066c223008e056c07e81e52702049c2e980cd26fd0a860b5941f03b90a7638b84148537241c0a8426384c6567a14cc0ab04590a5e01d92be852b53eca48400180021ada146c00107310a2e00089d284eb0004ae441c78002071a132c0011f35097e000907e84bb000483c4255800241aa128c001209d09260008e76848b000481b4243800240d2120c001206508ee000902884670004815422f800240ba110c00121010876000903a8433000481e4217800241ba10ac0012061081e0008f3c840b000482a4201800241620fdc00120ad07be0008f3883c3000481641df80023cda0eec00120a5074e0009046839f000484241cd800241420dfc001210506be000906c8357000482241a5800241ea0cec0011e75065600090648317000483e4183800241a20b5c00120990566000907682af00048334151800241ca0a6c0012091050e00090868263000479a411f8002418208dc00120810406000906281ff000482d40e58002417206ec00120e9034e000905e81a3000473a40cb800239ca063c32b064e0c8c18b82ab0251031600e8011024d03060d183691d3901d606e82a328b655e445a8b5e80cb20c43b28849101a2104a4b405d802a5bc4019c001208500960228870802b3d8c00780e92cd9003e000904a800b039c254400381ce0302000c001001e0054892400180065a5c0008003128a03c4a9f8015004a003c0028f65227e59a48a44015800600040548005002a19642da853b044a00cc3ac80f101ae01d4a9c4033800600140198065004a0174001818b000100ce01980030a7616d400080a9000a005432c875901e2035ca9c822500eb02b4280807522f102b608d822480673a940008003002a031c19a91208003000c007800100663fcc0568fef08e25304a9f40ad800200cc001800f1fe65b647f68005004a019402e40338006003c000803310ce019400780010066000c0128005015a401cb968756815b49c40124033800600940028015000217e400d94e1006602b402ec46300b902b601980032db20094002801500023c9c42a81550eaa039202ed2d9086e222a019c001000a0054001801b2db20094794900308d210dc44580ac804b000c0078015000200947fb90210066006c80940338002001400a800f20425b6480585f91e6248f49b8887c804b00548948003004a03c4a9f40258006003c0028015004a476c4a2875911ea474c899918f08c61ca2012c0030b6a1b3a001c00f002a00cc00080032356406c8ee88f501e224948c58fdd1f2a050c8e740038066000402e8ff1006600040628f2b000a0a5c0018025201d000e002800100661a8c14b80c51e56003c80b8647093e000c30193eb23c903160198001001e17e480b405d80ba003c019816b018a24948a840c5801e00cc8a882eb01e223d401985bb01ae3f74a3b953d08c2032c3798033029a03148c140cb800a00cc7c08f731f2e18647c240c5800a00ccb34873480bb00cc02e9123001e00cc47a80f1222645447b1947708e2054202ec00f0066249460391a6801f003c065805d000213747e6405d819600540008fd7000a108c062805d0c8e4814065803300023f4400780cf97ea0212065c00f020a0bac044800f01961d8c062884b102a21fc91e80048197003c175816a818b03140078005002a137417580cb03562fd48008f7f1eaa3ddc3238423240a5964a6840cb818a003c17584dd009a001400a80330f7a46ac8cc8f7b2482138c07f40c5801e127400280150066000426e80cb1fe2406c7959005037203cc80e84e30d461e0c062900e8197000478f800f17ea000426e81050b06001400a80c72d2a073c07983311fda3fdc29c84230efa206c068400f801e04040659553019e25147af800f0202034c4a280cf019605640028659033a465c233873c81a7060c067c1010196003c0ac80152252003c08080cb02b20674890811f000a003c08080cb01a617140ac874f223a191c06781a50e72554c03b8f6c823f040400780cb000a013cac7826127dd032e080800f01961274002811f128a04c480083ad030e055c0ca84230c924c920cac00f026240040c380cb023e04044a280c702ae03e498e8015232e21745254157a1d64fc4130931d000a00545f890ec8263021408f8f5b0a7206fc0078101128a047c425881b0262447c0ab8004823f0404069800f01e24ada069c101001e160c0028659018e047c21980d311ea) (ReplayFast.packedGroup 6 0x1a5405285a6816b02ac277409183965092032c00701e9018ead1826129d2587c405848d24a20edc33c400b83be07dc00584a8807f069c1b4403b8b8213540c095008017085c7b2800b1ed2077c05585c71ed60ddc9724019838a2cdc74e80df07da0302005cf5b0016089c7b3864903be03ac151957901be3d840e284251eca125400c8f630a6a2a1c43e803b1e3e4cf403180911ebd00ee0ef800b01d60a8c06f81c51eca089c7b3864900323d8cabc8f61150e20d447a965305d61bfc7ac8f5d105e3d0a00cc1df054603ac06f9579062a002c95b84a90d7a29b432986128017089c0ef800b007e3d6c07582a32e12037c03780192d0e074493282c88033002c7ac803f1e3e00ec1138f6700323dac13386491ec60bbc3a08270807f3d6c032800b1eb2089c0ef80e700723d0c01f808501f207647b3826701c22c04abe8f5d00b63d841ad8425271d0196113800b03be039c01c80191ec63d6c2b396dd1ebe11843ee401983be088c00c4039ab9a0134175926280333c7c00c821b05dd006678f82271ece19240058f5904ce0a5c4078849260e0a4c72881df1c9a3d6c07594492e1201d406f8bfb0599002e1138f6700323d740058f5f00723c7c39580910e861aa405a400b80323d740058f1f007323d47ad400b844e3d9c042835b04d6077c395803d04b6019405b8293101e212400581bd03ee037a00cc085044e3d9c0ef823d1e3e09b400c8f6305de00e47af803d047602dc3a0880710163dac92882271ece19242e381151eca2a1c103953d1ec104560ef823d1e3e089c7b3952b267a3d8201ccf63044e3d9c0ef823d1e3e00e411d8741012300b47b540398072045200cc1df047a3c7c0558e511c9a006401e80390491006609081df015639447268091045a00641ca91788123021410d8f6b0122089c7b381df047a3c7c13686491ca239347b2960d1ec2095c4078a7724723d7c23581a884af077c1138f67047a4b0c78f4091844e3d9c0ef823d1e3e09b432480ab1ca23934469880724720244124cf5f05a63d0a10dc1df2e6a3d6a090c1df03ee095c7af81df047a3c7c10d875f04921dac7b587710e72089c7b3826d0c9202ac7288e4d02423d0c4e28ba1058e12942f084612bb904861138f6704da192409042718d522ad212bc1df047a3c7c10d875f04921dac7b58739044e3d9c13686491ca239345f68f4302431aa4090424983be08f478f8e511c9a00f401c8f5f17da3d0a11ec0e70505086e7b18739010a0bbc10d823b844e3d9c13680b7101a48c4a1e85a9040e12a210dc03d0072086a05ac26d0169089e0ef89a91eb5088e0739656842f29ac103c1df03ef03ac7ad41f18b8e5bd20edd3610b2100a601481db16760cb20f7d6df0ad648820ebc0eb046e09220e7c535084a125401886c6835f119477241ad8d4a52b20d1c255000e09920cecf25226a3ffc7fd96691ff1063650480068197032c00340e3800e0094065c0e7183902a61fa809a804b009432880a9047219e40128007000607da012c0251272001a028c0e72d0d00960658025223a001c07387230da90096065800701ce014432680dd2262193401291330c9e4474022c535000e000c073828105d60ea425484a7062a4e140c38b330b52171c230948b01da4f4409c4025800e02a40228067047a3ab401240dda8b21e741fa80de8197001c00180e700a2193c32695492212068c00892452daa036c0de80cb09ca1e7418b8327028a0aac25484a72916117c23085a92a92068c00380e3125a0934986808501ba03b409c934702cb45548ab9339228d04e68a2913b2672450a076d0a7214a4ce484e40dda2a244fcafa90a08197001c05dc0e714d5014602886bb0d9602ec0038289000617f433d40bb80a2001c00180050b8e1b2c35d8a1109ad0146054822500a24474046c00701ce0a04254867b0cfa171c51e4051800e039caa49109034600442a680db0b2e12a2003c08d01da02a43268225000e15242a586bd00a2534ca5180cb28d619e423b93f3094e02ec12b40cb805a4c52046c0ed0c9a001c11383970065001e02880ed0152193409c8105000e08b40da83a90065001e02880ed01521934112835f0272041404692212e2a06340eb8006811b014407680a90c9a08941af8139020a0234203853f271a4dcc2ab800783be02140d5816b023609d400382e714fd023607680a9011a08e4a358281006502362ec805101da02a432682250272041495694a3001e09d406e81d280a303b4054864d044a534c09c8105051211eca3592210e721d742ec808d019601440b2408d81da0a24a35876f244202a4326822529a6089cb6287f30b9a15c2028c08d255a03b414492212dc202a402893e70a590596007816503a506363268289050e58cc9b98678826313740e940ed81da0732050d589014103b601980ed03be00cc078933103a604c401988f5035613ac08d4131806603c407682eb2ca61d640c68131048208ec29b8b33041208520c6c03301e24cc4b29875903a60634042800f10ca57d20c6c461094d059604285370466088c04240dd846620a404240d781e20bac0d6405d81ba035c02e96530065017602e81df0002208c0d54139846604ce175803281bb046c47a803281af037400080850a6e191c01981d305d623d421182330236063425f92230da621f43a095f903ba))) (q (ReplayFast.packedGroup 6 0x5c00984dd00aa002c09f801700aa002c0098bf50b8213740539659029a241c445880903a60214a8981aa80ab1704009804708fa028c0369568804f009c1284041801e010400b865900262fd426c84dd0086218cb2c9697043a0544005812100be02cc40788071016192453b88032c1a01f40af81588087005c0578042808309b400bc2650266004e068800f002600d4009823303a6005c2dd804104ca1b3c0194041ae52002a00bc01303a608cc492940b04ca10b40a640138026074c02a805d002e01540b585350082085424a80e101e208ba070c0070486595c1228741000e090c211866680830534020800701ca11f4722846301c10396020800700161194070965701e200ca00bc013002e074c02a800700bb09940b58535071208ca00bc01708e2015402e8265263a391400580e5006e11a4117816b01c312fc0ee882104a1017602a80130466074c94c85e104a1005eb4e800b08e25b74132805501c201740188055002e004c058880b24a203942348295087608ac14640e58026074a070d6dd04ca004cb9581d2802f005c02ac0d1001d005e00b802da59e003200bc16b0026005c11981d3001a11f429a802d04ca4c7407790012112061c0f488b321ce108c29a81430cc60882016c4bf032e094411d81cc802f05ac0098233032a003423e800704ca12fc072401382d6034400780e100260034086814c80270384009800b029a0ccc25e931d02160992009c7f7030200b40b4801300ae4f9c25e80fe802711ac0b484a308b618240168bb502122b8408584bd2a024f9c1ab85d90022004c00b845900aa081c284850b02024ec42f7946b09660adca144101806202c44069231101e20ec0809437023d0406a0f85a302010426235807b021105a6132846b02d106060a680e181a2003c23b80e1097a042c1328169adba00ca085c47701c903fe0ee85350b5652f411940e58a6a08cca5e85ab1c8a0772070c0d106660384005800d037e11dc94d80572cf60392070c0e1092a109422580d1048214d40168477048a1104a50929b0bb2099400980570a5a078412182730e82164a070c0d1005a11dc22094a12536015c00982650bb2112c296800f03ba094408d819704e61f9a068d6d901fe00cc07081d30466550c23e9659029a0734068800704ca1fdc005890702d2222c0d588091df103fe01380e183a600cc12880e110c60992070c8f50eb25b7408d81ab08c21ca205cd725029902de232805f285a5aa451c810b03c61b6a013c007008610f4b2c80270015018e246833680ab087c0cb8055046501760cb82328093091c3fe809a804f0534b6c8b7303ae193435e8943000e099423385c103a606ac04281f700c6063c0ee84050c9a534c0038265006202e4013880b0036200c9cd80d2804f524405b826f0401006e233880b03c6200c9c9939b0401000600681cd00360994003800104a1006e006800f039a002c2db853b15ce009c00d8251029a241c233967b0066222c08d962307d6074a013d6d9039a002c5b5962d100e006c444829a801b009c0b5800b00ba09940068b6b006a074a013c00b039a0174132800d004e01240e9949509ba08ca024c02703a613741198807101a48c429a95d504ca065c2c1814d1d520a82013c42305510036070800b039a01240068ea901fd003601380e10016073402e826504a20124006849b0a6a0604125828501fe11c4ab7912b0b561e0c0ca864b084611a426081db045e13a42dc84568303060414280ff08e255bc96681dd032a08bc23484c08303126c29a80ff08e207742d58783030213a42c888bf040a065441b85e50f8d060635384570c0608143218194804f038400581cd00ba09941288049135a137407f8ea9004e13a4895849b0a6a16ac3c18591117e2024102936b045d03fe29a820902ad0386070800b039a012429a847104120532070c251001a09fc00581cd009214d4104864b0936160c0a696551d5216a443481dd0f061a9c5cc81db1c0213a4234802703a50036024853500160734104814d00ba099402481cd001614d4104803103565934211819b04d202dc4069231073a0384006864b101e212412c802709d209940058031016e201c44c849b0a6a153c10b85a912e2164425e86892e1606ec4e040e1834a3aa40a8406b82a203fc2348d9a80930944024818102d501260b5800b00ba09940e6929108ee017c0188907111621fc068803303a64c6408b92fd00d6046c024823280bb073402e80e0809312f42ec804884a748e49e588dc849306c464c423b8a6a126c3238423007a0c84aec8487102221f405b8665087d05ee1f7817b03a108d607592a5062a0a8c25480df14da166447c42278ca20662111c1c50296247c364421b862a1da413f83dd08264c341658651049a0d5497a421788d6128a103c239245507deb10846103bf17143b38062833302ac112411182221d9c2e0819883b30da40e183ed01bd072e01e80b704b6203c40382931092482c3fc80de8187030c2ba83bc837b08d48854181830216ecb7a952b224106a611a916683034a44238814c80933a3c2dd87f704f61a04a26867b26ee124417f8761009202b2090c0310015045629d8ae727b212c49fe4111860e1fdc29d82250222094a00ad629002903e68dd91bd0cd245ca070c00704a103067888f1309ce4722052c0ab091a) (q (ReplayFast.packedGroup 6 0x15242a5805a80930124053405b800226a4075818701b600440c6805b003a246425384612dea4b3c005851308ee171c290851f1aba04b447e8eef0cfa0f7c33c804904c2176405a80b9a01a3fac80a8efb204d02d636d9181018259ec8eb404787fa000200fc00101d6036c037807d062a007c05a80472a4e1fdc19640b592820002023c00101d601f406d806f011602e48ae92cf0016011c018827f00b6007448c84a708c202d433e94270d021914764817f0bb208c40c3847701064e4c3ff91d1150e472205ac001017203ac03e80db00de022c25396f512324b3c13f805b002200744d48315016a0b3ca54851308ee52dc8ab9145214e458c08b914e8173000400689a901d601f406d806f01160ddc00e80df017209fca1386811d92565415c82468173000400689a901d601f406d806f01160ddc25396f5003a02d428f8430814b04e489f401f800203ac03e80db00de022c13f801d13520c5448c80df259e002c18c80a50ee6029c00f824d059e02d61d183ba803f00343838377003e00442188125076a082a055c28b1d8a4ce476940a7a2ba3c4c78d84bb1e2d0296000870701d601f406d806f011609fc00e80df284e3b2415c80491db5022e00089a9259e086cb61930d0ed2104c35889a0808f000407580db002206344d4831512321854045870d0e0e1c247328e6b008e39a499c8e6f0ed225ea045c00101d6129c23b800101d6036c008818d00de007403e89a9062a246425396f50b524b3c0058b730ea216ec28385130b8e148428f832d0f5a52dc20795272d1e022c0cc85331fae08247e740a3a022401c8108efb1fc9022e246867102fe01240c3915d1fd640748068fb10a6a15b203ec00101d60a7c0e180de80db066c035c03109e901a62f9824a80ab0004073805512350196032800080ab0154000406585460b32030d1431f7a457a02ed13b1f7a452a02ac019047a06d2029c4a7074212a2027c001009e52d2028c00101ce0062023c0010a8e06640e285a10b4e02942df83f12869010e1368fc8807f0034000854705c207142db958b045a16845b3824f0ca650e401f81148083000474e928502ee0004b5181a7038a151c0ec8184807b000400682990c9e0d3c29d85b715ce1fdc088402780020a643228017004e5bc40058037008600f402084bd22f24f6439c818703621dac89591291f9206b4893403d89b200f2021c05100010106000952b1f92449c8909097031209b4232857a807b0dbc88e4027801a021400b837106b620cc01e8041004e04141748013051e0922020c0012de2002a013c03d004e119432d9120807b09ac893402786b60dc40208739004e063c01e40418b6e14ecb0f803da12e006c7e44027801a000403d82990a7616dc5738433212e006c1478c991af208e432b86cd0b9e17540638d7307c2014c1148213041e01c44f0840280375c6c00040178002005c00d80270b6e00b4b43803381ce3f22016d6f50001009e00680010a7616dc573822d0c8a00f415882372d0e03ac05a9127225609b4129401b8002006c07591248037006c89280011352129c9cc91588047000413481ca8037000449c8fd2802f454400080131fa2448c96789a900162dac8a9401381760002007c27d036a52d2006c0ab0001001e29c86c6800300cc000802d0066001c007801305d60994b95800b01e6138c05c4007801a004c26e800704ca003c01e8023003603cc0058469004e005c020843b110e053409e811a8083179408d40278026137400d80f3001611a4000800704ca193432d8027052a52449c9880d0bb207749188679267e1ce45a380d2804f196c238800704ca00042a787f70026071c10f82e303aa01a40f34023801e001c13280010a9e004c02084711666595407a804702b64bb45ed81ed09fe010c02a80230df20be40fa402380262ccc00380f502b64bb4000854f04ca011cb2a81ed09fe015408e85d909e2009c32684dd025e5424011808b044a07fc10840558bb202fc0a3812e80872ccc00380f503da13c4b2a850909fe004c976815b08e21934000854f244219e403087532a12022a020c027001e001c132800d0002153c00984dd008212a4253846108fa144c290800b03f2071c0ab94912726078c0c14041804e001c132800f007a0004326854f002601042d484a101ea056c02181c72922202c40692512462015425e815708c64e4c2ec86790e722a0c1a988ba80ab10e42af84630a6a062a021c01302b616a40038265001e00f4326800d000213740f7856b03f209841428679078612f428a83bf0ae228e424594c5018a033423182188083001c54684a2804f001c2dd8a9a803729ac19e40178c9a00343fb8013267e0f7c07b8e8f06c9003600984dd03a6000400b97110019005eb2b8027002e09442e380010a9e004c26e80071d52128c326971104ca11840058065038e52449c982950bb2488499f82b703f601ac00d8b5f01a5009e01397110015009e000801700f6003401381a3002e000403d800d004e000403d800d006e11a412a864d0ed21c7433e402780260bac132972b0c9a0f7200bc01300660bac0dc826500162dac007c1310025000600780170082009c0e6804300ba01542fc800080bb004c26c84dd0372002cb2c805d28661d9c0a6848d07be119cb3d81df0401017612e972504bd01560218027039a) (ReplayFast.packedGroup 6 0x1b400080eb005e594c47a854f00a2007400f807d062a0d043bd805900b611c425480450a3e185403585e10d1e38a43108e2e80d70034000805b005e03ac03e801f2ca6016455d84a90a3e153c3bd8051013623d400e92cf00d6091c427918080d700bc2a780510119016eb6e802e80b3000407588f5183a1082017c0010a9e01b400f805b028203acabc83150c221ae436287752902490c238956f15c200b401085090a1613fc02487f700fa508c196891900e60074967800b00d611a404e8059017a00ba04ec0ab06822ff2035c0010a9e01b400f805b028203acabc83150c221ae4362877515c200b4010850b09fe01243fb807d28460cb4238801d259e002c03580fd16760274055c2f5024d02761a0829101563602035c0010a9e01b400f805b028203acabc83150c221ae436287752902490c238956f15c200b4010850b09fe2464a118073003a4b3c0058059005e02f42f0809d0ab6379202cc54f06821b7a017c001001a03ac02483150fee01f419692cf0016103c1688059005e05c40bc83c900fd016e000800d005a16a42a7806d00a2007400f807d01d60c5405d80450f36185402d851f0a2a148c28483510e2a0d541a5806b024e02fc0c380c1259e002c0518741018e031405c81cf03d64302063d2cf00162dac2f08077071a3eba060d29b0f46004406040c5814642f40f590028183000400f80eb01b64eac13b8c1d08421dfa05fc00101d64b3c005807f017e11a460e80bc817f4b3c0058bab1852300c5eb8c27186a306c3828137021e1b9c1eb897480ff2ecc03f8bac80d7000405d805b06961c5401685230a2a01f42a7806d00a2011418c85a9003a007c0758315259e002c1a0877b0dbe03f426e93b3086a04b40c3801101b605cc14883e7033a44cc17b806a80b70004075831500fa00b42a7806d00a2011430a879b01760074024801f183a016c051893b069a10c202dc00101d6307418a86150632153c3fb84212a4e26841a0877b00b502ee000854f00da007c075804900fa0c545bd87f7065a1ad43ba87070d821c2c0168051003a011460e85f701461aa43a087cf1c66186c71640b9a006401c08c900a81570bcc03b85de81474b3c005915d0a6a028c5b580a5a02a59a481340a3a39228948eb409d88d217846fa405b98aa4edc5f04051800203ac0e280511d3a16ec0a580df0e620a8c02d9704803b00040758b73003e454c00e806d83e2000202dc001001a171c3fb80eb0092071474e9665250a052c11180df02ee0ebc008829d0139011600080eb062a55e415180df14da184c36286531c91007600080eb0952000400f916101d6012403e83151d8e0294967800b0b5216ec8ac8535183a450423484c1214605740229573003a44d402d826900d901168b080450145029600080eb003e4b3c0058fd505d6594c47a816f0dee44d4498911705ce098c41d88850ac630748a040a38002457c8b091590c961e0c1c985350b562304039914a811b003400080eb183a1fdc00f807d062a0bacb2988f52dba001404d8b3306061dec20d84210a0e144c28f8319069a1bf449d87ad0c2a0a8cabb401d802200740cf949880d714d4035408b88ce0f3a02dc7450e8244d2024c00100de070406d40458d4e1aa48af401f80020034075807d003e07040238045011609fc4d480b501ba129cb7a83150fee2ccc28385130f5a016c0248319081e0d1cb4793ab05aa05d40bd83c48093000430a804880b7000403e89a901d60c5459986150fee007c0e08047008a022c05a80dd262e012605392a8808b000400680b5003e0704023807d01d6129c23096f513520c54967800b0fee2ccc2e085070a2611dc2e385210a3e18543d68377009202ac196805b069a580405180bb0c8a193c9bc80a501724e14149808d127628f4022915d0e7e456a022c00d00024b3c4d496f50b8e0ddc07583151666185425384770b8201140b240b98ce619d437e408d817e023c046893b147a1cfc80a805f017102fe3d586db0686177c98d84e0814b000400689a906ee03ac18a8615014902ee000801f2dea170407584a70a261484967831500fa11dc28f89a91666185402480ab038202d402d960101461fdc196834d033205d451840b58002152c113405b8002003402389a92dea171c1bb80eb094e147c218805a8147061c1d4812b029d023e808805f01450236211901b20263fa42ef8535092a57a202dc001003e03acb7a85c1094e171c28f85210a26076489c808f1e9e28f402d8199011a05d4095814f0a060dca02dc00101d65bd42e3913903b2016a047c0012dea171c89c801f038203ac18a87f700fa4b3c25384770a3e26a45998615009202ac28385130f5a07640479379016a1be4201893a816b1bf433983bc811f0004b7a85c722724b3c075831500fa007c2e084a708ee147c4d48b330c2a012405585210a2607640e08461033219f4046817504c2023c201810702560f02047c2cd052628c47ec819b011d02ae18c84ad0f91012600096f501d6129c28f85c70b822ccc023807d13524b3c00580ab06321ad435f841b0ef20122055c00104f65bd407584a70a0e144c3d687f7003e070403e831503e626840cc82cf0ca25804aa5820c814f02ac76d408fa27a444c421915480b7023c33a8386803f0004023807d01d6036c00e801f03b205f40c2848d0a82)))) (q (q (ReplayFast.packedGroup 6 0x16dc29d80ac800f00040758c1d000203ac5b98001001e011c00a80eb008a4b3c005802d000e118423484672a664714967800b001200c405780590fd2028a003c001001e002400a80eb008a01740b68085008e4b3c005802d00c2125c00385e922b1001e00a8085259e002c00480311f7a44fc0d08006801f00040078047002a03ac02287f72dea129c03685c10a0e144c28f800d000203ac4d484a706ee004418a8615259e002c00480310032026400080eb1352129c18a86150032125421284612dea16a4967800b001200c400a80852286455429c80530322008c076913704fe2a8c322848d0c9e39c49a9887d076e035200cd14d08c2002489d9147229e439c3c186a710fa38d471c861b068500468a4915b259e002c00480310131003e000804701d60054385832b064a1c240e880df054601b4053400980a200040758015259e002c00780092dea011c7df902116661704325901100de405a004c011001e002400991588023003400088f505d603ac00a96f5019600941d493f70502004c008400f801a000407580150b06006417588f5001e5bd4065802507524fdc140801186e200440da88330226036c95b8c670185003e0008019000a000400c80eb003a036c00880011272003a00ec00100325c8c00f88f50b0603ac18a8015259e147c60e801d0c2a00ba00fc00101d62cca00cc019000203ac25384711f9d00667eb806d00320054967800b0bd23f1200cd2cf0726002a004c0010cb203ac18a8015259e002c00f87f7183a01140358739009200241518153005a4e1404885bb00ea04a41308291081e01941aa8019201a4c2c7f540098002012400a80eb008a3074004801f259e002c535808e8093000400f80eb183a005402280510c924b3c5b980730016016c000801501d6011460e92cf00a22dcc0358739003e196400587410e9201240ce85c7082609dc3f082cb11de0f2a039c015259e002c80590031f724014037c425092e1b72035c00101d63074004801f259e002c0288a6b200e01dc8104051800203ac00a8045046a00b2022c00109ee0082004c00101d600542c1800900e624642728145004100262c1801f005a01143c0805100d60a4c004406b800203ac00a82032e11014600a92cf00163eec0aa8fc2808b00042c1802d003e03ac00a92cf001630740228fbb1f8659a47dc40458002160c07592cf183a2dcc00f8315005a185432c8015001614e4028800905265c2406f806f03a22af416583ef059a49940fe8277033a06dc34b809306e50026000853901d64b3c60e801f0b0600b400580510c8e126c022900308460022022c001259e002c00f8583005a03ac60e8539008a0146809900b084a0792022c6470d46022a016c00101d60c5400a82a32ae6037c037869e803f007c00088f50cb203ac18a8015259e5c8c0028013005a44343ac80d7001e00449228b0101b601ac00e851f005f10843e4402d800200541b882eb2e46001447a865901d600bc2198045005a003c0da801128ce491458082b300a101ae000948b0ba22f540cc40518a3e1084b03893a808b00340008659005e10cc00a83711066001447a82eb01d60c54039957d1232520427284210bc200740a291e70602522cb27819917aa15a495b91951b7500be017800111ea03ac97b910e805f00041b882eb002a24e40da401f800224e40078011003d003e00082eb01d600540079240803f000407592cf003e002a016c9390001007e92282932a2e211c41c85a2803b0c5c9df401986f2100400c87bf0f6e376200cc4011bb61f1471b401580da000403f80eb005a46fc028802f00fa0c54967800b008a0054570861522aa01e48a34015800201f403f80eb005a46fc0288045002a00bc00e805900020074017801501d600b48df806b00a201f403f80450f3600643fb801f062a0504010858f0c22142420786b90d8a1dd4123407f800203ac255802d803a00bc00a807d00fe00b202cd2cf00b2002a03fc47708e24b3c00585bb0b82011402cc06b00b22dac02dd01b2cd2403a00cc001001a0054017801d01d6007c03e801908ee00b42dd85c10a3e1dec035809b0d52161a02cd1c1239604648e74049814a403200cc00101d612ac000805900fa03ac024801d005e00548df8051003e1dec00c87f7062a011403584210f364ca42aa805b00fe1d0c36f80fd2bee17dc360832d13422cec28a809680ff4b3c00591b316d63ff202cc00100fa03ac00e802f002a46fc028801f0ef60064022806b00b21e6c02dd5030a46032202cc00100b6061c075807d003e01243fb801d005e00548df805100320164022831500fe02344d08f051e1e4ea4733408d800203ec30889970a2a0d74a7c407f80020074017801501d646fc03e8051003e1dec00c806b008a1e6c18a807f298a142401086150efd01fe967824d06aa023202dc001003a00bc00a80eb237e01f40248051003e1dec00c806b0fee0164022879b062a016c63e832d00fe5314046c34d048d01fe28a93b280d74b3c00591d116d6407202dc77b259e002c5dc807f065e268411f87071e2e106c06440598ef606ec0a786df032617845dc4019888e000200ac01f002a016455d4015801a0004b6e847108c2594c0758b23003e1dec03e8019013623d4017801d259e002c254808d008a147c123834901f247442ca8014805f) (q (ReplayFast.packedGroup 5 0x53a41a1818f04c2176432e80771482016a003c01d002a153c00885830b6e14ec0369623002e001c4458051004e113c2748008801f0044009801b008a119402f8023003e007400a80590b6e14ecb11800f111600fc039965100a1007e00d8013003e058c02c800f8022003c003401f80b20104042401b808a007c03a801b002a00442328013004600f4013c1df0021007e3cf801f0026004400d801500461194013803d9f7a016a013c583002201f432680b70a7e018c9a5401f8726014200dc01d00262dcc01140138022004c0228465035e005400e801a8027011400881af002a004c02c401b802200dc29a8045092a2194008933310fa12fc211949d0a22065c00a80e3248e016a008c01100ad003e038803c800b01845af81350f1a01240449208800701fc027965700ce000c141800f0036009c00280930b76147c00f824700e9003e5b9807b00aa0a0c04b80690022003c00180470132001428f809281330044b2b801f048e45148b0915722ba44e431b90a6808f0a0cb2b8046812f0a0c0018027acae1dea003c007004d025600381a8800305040004093ae460002006c00d069d0246003813a800b0014000400380060002047c00d10650236003883e81170a9c000408981f6000203fcb2f0001008601080008057001c0154043800e010a03ec2c5000101e60038c0880ef001c88e4075800e44aa039c5a1000101c600682b080df0724000406dac2e0002035c0072bdd01a659f800080cf001cac9406595e60002030d25b000101760038ea680b7001c8934059800e449202bc007223d014e003909680a3001c894404b800e4392024c2a50001011e003841c808b001c890403b81d2000201ac007049500ce003916c8063001c8b3402f800e442a00ec0e70001004600380010022002c00e80331839004623c8010803b00d400384770866550c25185a9003a015c94d84bd0046022487e9124803b001c23b84a30b8e16a4aa1802f003a176421980892256442c8939123032e0e02017c00708ee01ec057801d135a01a400c9291001a11dc722801d005e14b41bb956509ba1fdcaa180a7094600c42b084cb0f5a14240b34031836602546428c8f0c463242017c001003a11dc26e87f70a3a13c401d86d703660254251850901b100b600380310462008c8949121120e017c44588911012201405880b30102061c0cd826102921042012c0012c0e185403892448047001c891401f801a00042bf80a901bd007623b844109461454a62800708ee4a2c8ff824a8033001c0de4015800e3f22008c0010096019c0748333094a145c04f400f8016003c2328122801f11a489d4009801a) (ReplayFast.packedGroup 4 0x8c0088045001201dc0cd949108ca4e4c00281e314d60162004c04500be00442328005006e01ec219805d26aa00bc142800903de0144016921a80130be414280110fee01bc0068e8f0026552c048926b178212f40144005803a00240028045002f0044232805b002e010c48440178022178402d4013830e01940154007801e014a002c00f00a6011400f8231004e002400387f7000a00ac0cd8013016a01dc02e8017003100160088465001200149c94013833601dc19d8018800b017c008846500125244403888908a6004c2e3801108ca002493584bd2922202c401841902921e1c00387f709d214ac389801b003200b400281e300b1009e00380228027004c118801f80220024022846502064acc15682610ffe17649108889120e0142009c011001200dc009804508ca040c15682610bb2488490d8050803712349a99378802701140048007002210cc2328013030e00ac0328023033601dc00c833b0ad600b200bc5731c7d004e00880092922202c4018419029211949c985d924d612f4003801903c600b419d94f900b2514437a800d0ef1002600e8014800f003c0228053019e0044232805f000e016424a801d002a00dc29c80091002222c04080832a76052400c861f16a24e4c0c780768013004400e80150846202443f88932922))) (q (ReplayFast.packedGroup 3 0x540108469001a001c01580231dca014c0078b6f005d003e71f8505294d0036b2c80028013000c23880210cb60014326922128a23914251808b00ea51a41c78509010d001e00a80770336008a002cb3300070024002800300f600d4002800f004a002400395cd00ee5624006808f002601ac03c808d1a6d004e00b805f0026003c0028009000e013492082612b9a01dcac4801100325ccc019401980223bec0b0804a802f004c0028009000e01349208261002200c404a928c802711a4008400f80120014003800d001e000c01c400f802210cc25485bb0141002600a800f00a60024006c00516e5002602280af002e) (q (ReplayFast.packedGroup 1 0xec0054001802211a4002801d0006005432d800108e20164301800729224e4c9ca880f0bb2016c46180091c8a014487d8074800f000c0028011003a) (ReplayFast.packedGroup 0 0x180010009000e0008002800b129c23e800a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38578 : (runProg 6 (evenMask 217) (s38578,get4 s38578 0) p38578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h52 h80 h85 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z6991,(R u1 Z3 1)⟩,⟨Z923,Z4252,Z923,Z923⟩,⟨(R Z1629 u16 16),(R Z4827 u8 8),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2593 u116 116),(R Z5785 u120 120),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z163 u8 8),Z3635,Z7143,(R Z163 u8 8)⟩,⟨Z1137,Z4424,Z1137,Z1137⟩,⟨(R u37 Z1882 37),Z5074,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6194,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,Z7357,(R u65 Z450 65)⟩,⟨Z1354,Z4566,Z1354,Z1354⟩,⟨(R u108 Z2251 108),Z5186,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6545,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z668,Z4104,Z7530,Z668⟩,⟨Z1508,(R Z4694 u120 120),Z1508,Z1508⟩,⟨(R Z2381 u102 102),Z5471,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3211,Z6833,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,Z7029,(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z4286,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1658 u80 80),(R Z4856 u8 8),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2652 52),Z5850,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z190,Z3708,(R (R Z7197 u16 16) u80 80),Z190⟩,⟨Z1183,Z4460,Z1183,Z1183⟩,⟨(R u104 Z2055 104),Z5095,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R Z2858 u103 103),(R (R Z6296 u16 16) u80 80),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z501,Z3951,(R (R (R Z7425 u16 16) u24 24) u80 80),Z501⟩,⟨(R u91 Z1387 91),Z4596,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),(R Z5303 u120 120),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3117 57),Z6717,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z704,Z4138,(R Z7654 u24 24),Z704⟩,⟨Z1529,Z4726,Z1529,Z1529⟩,⟨(R Z2430 u103 103),Z5497,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3265,Z6903,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R (R Z7068 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1027,Z4322,Z1027,Z1027⟩,⟨(R Z1759 u102 102),(R Z4886 u8 8),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u52 Z2669 52),Z5910,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z296 u102 102),Z3754,Z7252,(R Z296 u102 102)⟩,⟨Z1239,(R Z4498 u120 120),Z1239,Z1239⟩,⟨(R Z2138 u44 44),Z5135,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2936 121),(R (R Z6329 u16 16) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4022 u8 8),(R (R Z7450 u16 16) u80 80),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z4628,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),Z5377,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3172,Z6748,Z3172,Z3172⟩⟩,⟨⟨Z761,(R Z4175 u120 120),Z7735,Z761⟩,⟨Z1545,(R Z4769 u8 8),Z1545,Z1545⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z5694 u120 120),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3281,Z6929,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,Z7092,(R u1 Z99 1)⟩,⟨Z1095,Z4366,Z1095,Z1095⟩,⟨Z1818,(R Z4902 u8 8),Z1818,Z1818⟩,⟨Z2766,Z6062,Z2766,Z2766⟩⟩,⟨⟨(R Z352 u103 103),Z3820,(R (R Z7305 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4530,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2160,(R Z5161 u120 120),Z2160,Z2160⟩,⟨(R u57 Z2953 57),Z6362,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4060,(R (R Z7487 u16 16) u80 80),(R Z612 u80 80)⟩,⟨Z1470,Z4664,Z1470,Z1470⟩,⟨(R Z2353 u38 38),(R Z5408 u120 120),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3195,(R (R Z6784 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z883,Z4218,Z7841,Z883⟩,⟨(R u27 Z1571 27),(R Z4797 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2553 52),Z5751,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨(R Z3314 u120 120),Z6950,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,Z6998,(R u1 Z11 1)⟩,⟨Z929,Z4262,Z929,Z929⟩,⟨Z1634,(R Z4835 u8 8),Z1634,Z1634⟩,⟨Z2632,(R Z5803 u120 120),Z2632,Z2632⟩⟩,⟨⟨Z172,Z3642,Z7171,Z172⟩,⟨Z1141,Z4434,Z1141,Z1141⟩,⟨(R u101 Z1898 101),Z5080,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2815,(R (R Z6234 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z471,Z3868,Z7396,Z471⟩,⟨Z1358,(R Z4574 u120 120),Z1358,Z1358⟩,⟨(R u108 Z2255 108),Z5193,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6558,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z676,Z4112,Z7554,Z676⟩,⟨Z1512,Z4702,Z1512,Z1512⟩,⟨Z2392,Z5475,Z2392,Z2392⟩,⟨Z3236,Z6846,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,Z7037,(R u65 Z31 65)⟩,⟨(R u91 Z979 91),Z4294,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4860 u8 8),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2656 52),Z5855,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3716,Z7205,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1195 u85 85),Z4468,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),Z5105,(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120)⟩,⟨(R u52 Z2870 52),(R (R Z6305 u16 16) u80 80),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z507,(R Z3978 u8 8),(R (R (R Z7432 u16 16) u24 24) u80 80),Z507⟩,⟨(R u91 Z1391 91),Z4604,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2271 108),Z5318,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3137 121),Z6722,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z714,Z4146,(R Z7675 u24 24),Z714⟩,⟨Z1533,(R Z4733 u8 8),Z1533,Z1533⟩,⟨Z2435,(R Z5505 u120 120),Z2435,Z2435⟩,⟨Z3269,Z6908,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R (R Z7073 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z1037 u116 116),Z4336,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1763 u102 102),(R (R Z4890 u8 8) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5965,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z317,Z3761,Z7263,Z317⟩,⟨(R Z1250 u120 120),Z4506,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2144 108),(R Z5144 u120 120),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2941 121),(R (R Z6339 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,(R Z4032 u8 8),(R (R Z7456 u16 16) u80 80),Z565⟩,⟨(R u91 Z1423 91),(R Z4636 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),Z5383,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,Z6754,Z3178,Z3178⟩⟩,⟨⟨Z768,Z4182,Z7740,Z768⟩,⟨Z1549,(R (R Z4780 u8 8) u120 120),Z1549,Z1549⟩,⟨(R u57 Z2490 57),(R Z5702 u120 120),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3291,(R (R (R Z6934 u16 16) u24 24) u80 80),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R Z7113 u24 24),(R u65 Z116 65)⟩,⟨(R u21 Z1103 21),Z4388,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u52 Z1834 52),Z5003,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2776 u38 38),Z6084,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 Z386 104),Z3824,Z7319,(R u104 Z386 104)⟩,⟨Z1327,(R Z4540 u120 120),Z1327,Z1327⟩,⟨Z2170,Z5166,Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R Z6449 u24 24),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4076,(R Z7506 u24 24),(R Z640 u5 5)⟩,⟨(R Z1495 u85 85),Z4672,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2358,Z5431,Z2358,Z2358⟩,⟨Z3199,(R (R Z6791 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z898,Z4226,Z898,Z898⟩,⟨(R u91 Z1585 91),(R Z4803 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,Z5760,Z2573,Z2573⟩,⟨Z3319,Z6957,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7004,(R u65 Z19 65)⟩,⟨Z933,Z4270,Z933,Z933⟩,⟨Z1645,(R Z4843 u8 8),Z1645,Z1645⟩,⟨(R Z2642 u116 116),Z5829,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z178,Z3651,Z7178,Z178⟩,⟨(R Z1146 u85 85),Z4444,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1903 101),(R Z5084 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2830,(R Z6245 u24 24),Z2830,Z2830⟩⟩,⟨⟨Z480,Z3876,(R (R Z7402 u16 16) u80 80),Z480⟩,⟨(R u91 Z1378 91),Z4582,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2259 108),Z5213,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3075 u44 44),Z6598,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z680,Z4120,Z7560,Z680⟩,⟨Z1516,(R Z4712 u120 120),Z1516,Z1516⟩,⟨Z2403,Z5481,Z2403,Z2403⟩,⟨Z3251,Z6855,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3447,Z7044,(R u1 Z36 1)⟩,⟨Z989,Z4302,Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4865 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2660 52),(R Z5863 u120 120),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3724,Z7212,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1200 u85 85),Z4478,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2093 121),Z5114,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2924 57),(R (R Z6312 u16 16) u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z511,(R Z3990 u8 8),(R (R Z7438 u16 16) u80 80),Z511⟩,⟨(R u27 Z1395 27),Z4612,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2275 108),Z5324,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3144 121),Z6729,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4154,Z7688,(R Z718 u80 80)⟩,⟨Z1537,(R Z4754 u8 8),Z1537,Z1537⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z5587,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3273,Z6916,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R (R Z7080 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z1041 u116 116),Z4348,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1788,(R (R Z4894 u8 8) u120 120),Z1788,Z1788⟩,⟨(R u101 Z2734 101),(R (R Z5972 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3799,(R (R Z7293 u16 16) u80 80),(R (R Z324 u5 5) u8 8)⟩,⟨Z1254,Z4514,Z1254,Z1254⟩,⟨Z2150,Z5150,Z2150,Z2150⟩,⟨(R u121 Z2945 121),(R (R Z6343 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4040 u8 8),(R (R Z7474 u16 16) u80 80),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),Z4646,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2335,Z5394,Z2335,Z2335⟩,⟨Z3183,Z6761,Z3183,Z3183⟩⟩,⟨⟨(R Z773 u80 80),Z4190,Z7758,(R Z773 u80 80)⟩,⟨(R u27 Z1554 27),(R Z4786 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),(R Z5734 u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3297,(R (R Z6940 u16 16) u80 80),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z7127,(R u65 Z126 65)⟩,⟨Z1113,(R Z4406 u120 120),Z1113,Z1113⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5062,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2784,(R (R Z6109 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨(R u104 Z395 104),Z3833,(R Z7338 u24 24),(R u104 Z395 104)⟩,⟨Z1331,Z4548,Z1331,Z1331⟩,⟨(R u108 Z2198 108),(R Z5174 u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2977 121),(R Z6469 u24 24),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z645,Z4086,Z7513,Z645⟩,⟨Z1500,(R Z4680 u120 120),Z1500,Z1500⟩,⟨Z2367,Z5445,Z2367,Z2367⟩,⟨Z3203,Z6796,Z3203,Z3203⟩⟩,⟨⟨Z907,(R Z4238 u120 120),Z907,Z907⟩,⟨(R u91 Z1592 91),(R Z4807 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,(R Z5775 u120 120),Z2585,Z2585⟩,⟨Z3326,(R Z6976 u24 24),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,Z7024,(R u65 Z23 65)⟩,⟨(R u27 Z941 27),Z4278,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,(R Z4847 u8 8),Z1654,Z1654⟩,⟨(R u52 Z2648 52),Z5844,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z185,Z3666,(R (R Z7191 u16 16) u80 80),Z185⟩,⟨(R Z1173 u24 24),Z4452,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z1971 37),Z5090,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6276,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z491,Z3881,(R (R Z7409 u16 16) u80 80),Z491⟩,⟨(R u91 Z1382 91),Z4588,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2263 108),Z5219,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3100 u116 116),Z6688,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z690,Z4128,(R Z7646 u24 24),Z690⟩,⟨Z1520,(R Z4719 u120 120),Z1520,Z1520⟩,⟨Z2418,Z5492,Z2418,Z2418⟩,⟨Z3260,Z6882,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R (R Z7053 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1016,Z4310,Z1016,Z1016⟩,⟨(R Z1734 u38 38),(R Z4874 u8 8),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2664 52),(R Z5870 u120 120),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z285,Z3747,Z7238,Z285⟩,⟨Z1232,Z4488,Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z5125,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),(R (R Z6316 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4002 u8 8),(R (R Z7443 u16 16) u80 80),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z4620,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),(R Z5359 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3158,Z6734,Z3158,Z3158⟩⟩,⟨⟨Z722,Z4166,Z7696,Z722⟩,⟨Z1541,(R Z4762 u8 8),Z1541,Z1541⟩,⟨Z2464,Z5616,Z2464,Z2464⟩,⟨Z3277,Z6922,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z87,Z3570,Z7085,Z87⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4358,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1813 u103 103),(R (R Z4898 u8 8) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2753,Z5990,Z2753,Z2753⟩⟩,⟨⟨Z347,Z3814,(R (R Z7298 u16 16) u80 80),Z347⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4522,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2156 108),Z5154,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2949 57),(R (R Z6347 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z605,Z4050,(R (R Z7480 u16 16) u80 80),Z605⟩,⟨Z1447,Z4656,Z1447,Z1447⟩,⟨Z2345,Z5401,Z2345,Z2345⟩,⟨Z3188,(R (R Z6779 u16 16) u80 80),Z3188,Z3188⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4204,Z7784,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1564 27),(R Z4793 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,(R Z5747 u120 120),Z2541,Z2541⟩,⟨Z3306,(R (R Z6945 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z139,Z3619,Z7134,Z139⟩,⟨Z1133,Z4416,Z1133,Z1133⟩,⟨(R u104 Z1857 104),Z5070,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6173 u16 16) u80 80),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3854,Z7347,(R u1 Z411 1)⟩,⟨Z1350,Z4556,Z1350,Z1350⟩,⟨Z2207,Z5180,Z2207,Z2207⟩,⟨(R u121 Z2981 121),Z6497,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z656,Z4096,Z7521,Z656⟩,⟨Z1504,Z4688,Z1504,Z1504⟩,⟨(R Z2376 u102 102),Z5452,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3207,(R Z6820 u24 24),Z3207,Z3207⟩⟩,⟨⟨Z914,Z4246,Z914,Z914⟩,⟨Z1603,(R Z4820 u8 8),Z1603,Z1603⟩,⟨(R Z2589 u116 116),(R Z5779 u120 120),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3337,Z6982,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,Z6992,(R u1 Z6 1)⟩,⟨Z924,Z4254,Z924,Z924⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z4828 u8 8),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2594,Z5787,Z2594,Z2594⟩⟩,⟨⟨(R Z164 u8 8),Z3637,Z7161,(R Z164 u8 8)⟩,⟨Z1138,Z4426,Z1138,Z1138⟩,⟨(R u37 Z1883 37),Z5076,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2806,Z6196,Z2806,Z2806⟩⟩,⟨⟨Z455,Z3863,Z7365,Z455⟩,⟨Z1355,Z4568,Z1355,Z1355⟩,⟨(R u108 Z2252 108),(R Z5187 u120 120),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6546,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z669,(R Z4106 u120 120),Z7533,Z669⟩,⟨Z1509,(R Z4696 u120 120),Z1509,Z1509⟩,⟨Z2382,Z5472,Z2382,Z2382⟩,⟨Z3219,Z6839,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3433,Z7030,(R u65 Z28 65)⟩,⟨(R u91 Z971 91),Z4288,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4857 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2653 52),Z5851,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z191,Z3710,(R (R Z7199 u16 16) u80 80),Z191⟩,⟨Z1184,Z4462,Z1184,Z1184⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R Z5098 u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,⟨(R u52 Z2860 52),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z504,Z3963,(R (R (R Z7428 u16 16) u24 24) u80 80),Z504⟩,⟨(R u91 Z1388 91),Z4598,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),Z5304,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3118 57),(R Z6719 u24 24),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z705,Z4140,(R Z7655 u24 24),Z705⟩,⟨Z1530,Z4728,Z1530,Z1530⟩,⟨(R Z2432 u103 103),(R Z5499 u120 120),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3266,(R Z6905 u24 24),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R (R (R Z7070 u16 16) u24 24) u80 80),(R u1 Z45 1)⟩,⟨Z1029,Z4324,Z1029,Z1029⟩,⟨(R Z1760 u102 102),(R Z4887 u8 8),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2670 52),Z5918,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R Z297 u102 102),Z3756,Z7254,(R Z297 u102 102)⟩,⟨Z1241,(R Z4500 u120 120),Z1241,Z1241⟩,⟨(R Z2140 u44 44),Z5136,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2938 121),(R (R Z6330 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4024 u8 8),(R (R Z7451 u16 16) u80 80),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z4630,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),(R Z5378 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3173,(R (R Z6749 u16 16) u80 80),Z3173,Z3173⟩⟩,⟨⟨Z764,(R Z4176 u120 120),Z7736,Z764⟩,⟨Z1546,(R Z4776 u8 8),Z1546,Z1546⟩,⟨(R u108 Z2473 108),Z5696,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3282,Z6930,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,Z7094,(R u1 Z100 1)⟩,⟨(R u21 Z1100 21),Z4368,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u52 Z1821 52),(R Z4903 u8 8),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2768,Z6064,Z2768,Z2768⟩⟩,⟨⟨Z380,Z3821,(R (R Z7306 u16 16) u80 80),Z380⟩,⟨Z1307,Z4532,Z1307,Z1307⟩,⟨Z2161,Z5162,Z2161,Z2161⟩,⟨(R u57 Z2954 57),Z6365,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,Z4062,(R (R Z7488 u16 16) u80 80),Z618⟩,⟨Z1476,Z4666,Z1476,Z1476⟩,⟨(R Z2354 u38 38),Z5409,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,(R (R Z6787 u16 16) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z894,Z4220,Z7852,Z894⟩,⟨(R u27 Z1572 27),(R Z4800 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2554 52),Z5752,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨(R Z3315 u120 120),Z6953,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,Z6999,(R u1 Z15 1)⟩,⟨Z930,Z4264,Z930,Z930⟩,⟨Z1636,(R Z4836 u8 8),Z1636,Z1636⟩,⟨Z2636,Z5804,Z2636,Z2636⟩⟩,⟨⟨Z173,Z3644,(R (R Z7173 u16 16) u80 80),Z173⟩,⟨(R Z1142 u85 85),Z4436,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1899 101),Z5081,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2824,(R (R Z6235 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨Z472,Z3873,(R (R (R Z7399 u16 16) u24 24) u80 80),Z472⟩,⟨(R u27 Z1363 27),(R Z4576 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2256 108),Z5203,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6562,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z677,Z4114,Z7555,Z677⟩,⟨Z1513,Z4704,Z1513,Z1513⟩,⟨Z2395,Z5478,Z2395,Z2395⟩,⟨Z3239,Z6847,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3443,(R (R Z7038 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z4296,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4862 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2657 52),(R Z5857 u120 120),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3718,Z7206,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1196 u85 85),Z4470,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u120 120),Z5110,(R (R u104 (R Z2063 u102 102) 104) u120 120),(R (R u104 (R Z2063 u102 102) 104) u120 120)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6306 u16 16) u80 80),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z508,(R Z3980 u8 8),(R (R (R Z7433 u16 16) u24 24) u80 80),Z508⟩,⟨(R u91 Z1392 91),(R Z4606 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2272 108),Z5321,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3138 121),Z6725,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z715,Z4148,(R Z7676 u24 24),Z715⟩,⟨Z1534,(R Z4741 u8 8),Z1534,Z1534⟩,⟨Z2438,Z5506,Z2438,Z2438⟩,⟨Z3270,Z6911,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,(R (R Z7076 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z1038 u116 116),Z4342,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1765,(R Z4891 u8 8),Z1765,Z1765⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z5969 u16 16) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z320,Z3762,Z7280,Z320⟩,⟨(R Z1251 u120 120),Z4508,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2145 108),Z5145,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2942 121),(R (R Z6340 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4034 u8 8) u120 120),(R (R Z7458 u16 16) u80 80),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),Z4638,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),Z5388,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,Z6755,Z3180,Z3180⟩⟩,⟨⟨Z770,Z4184,Z7754,Z770⟩,⟨Z1550,(R Z4781 u8 8),Z1550,Z1550⟩,⟨(R u57 Z2493 57),(R Z5713 u120 120),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3293,(R (R Z6935 u16 16) u80 80),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R Z7115 u24 24),(R u65 Z117 65)⟩,⟨(R u21 Z1104 21),Z4390,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 Z1845 104),Z5020,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2777 u38 38),Z6096,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u104 Z389 104),Z3825,(R Z7333 u24 24),(R u104 Z389 104)⟩,⟨Z1328,Z4542,Z1328,Z1328⟩,⟨(R Z2193 u44 44),Z5169,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2974 121),(R Z6454 u24 24),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4078,(R Z7509 u24 24),(R Z642 u5 5)⟩,⟨Z1496,Z4674,Z1496,Z1496⟩,⟨Z2359,Z5432,Z2359,Z2359⟩,⟨Z3200,(R (R Z6792 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨Z901,Z4228,Z901,Z901⟩,⟨(R u91 Z1586 91),(R Z4804 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,Z5767,Z2574,Z2574⟩,⟨Z3321,Z6958,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7007,(R u65 Z20 65)⟩,⟨Z934,Z4272,Z934,Z934⟩,⟨Z1647,(R Z4844 u8 8),Z1647,Z1647⟩,⟨(R Z2644 u116 116),(R Z5832 u120 120),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z181,Z3661,Z7182,Z181⟩,⟨Z1148,Z4446,Z1148,Z1148⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5085,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2832,(R Z6248 u24 24),Z2832,Z2832⟩⟩,⟨⟨Z484,Z3878,(R (R Z7405 u16 16) u80 80),Z484⟩,⟨(R u91 Z1379 91),Z4584,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2260 108),Z5214,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u108 Z3090 108),Z6600,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z681,Z4122,Z7565,Z681⟩,⟨Z1517,(R Z4714 u120 120),Z1517,Z1517⟩,⟨Z2404,Z5482,Z2404,Z2404⟩,⟨Z3257,Z6871,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3449,Z7047,(R u1 Z37 1)⟩,⟨(R u52 Z999 52),Z4304,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1712,(R Z4866 u8 8),Z1712,Z1712⟩,⟨(R u52 Z2661 52),(R Z5864 u120 120),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3742,(R Z7229 u24 24),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1228,Z4480,Z1228,Z1228⟩,⟨(R u121 Z2096 121),Z5115,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),(R (R Z6313 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,(R Z3992 u8 8),(R (R Z7439 u16 16) u80 80),Z512⟩,⟨(R u27 Z1396 27),Z4614,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,Z5325,Z2276,Z2276⟩,⟨(R u121 Z3149 121),Z6730,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4156,Z7691,(R Z719 u80 80)⟩,⟨Z1538,(R Z4758 u8 8),Z1538,Z1538⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z5596,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3274,(R (R Z6917 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R (R Z7081 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u21 Z1044 21),Z4352,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1789,(R Z4895 u8 8),Z1789,Z1789⟩,⟨(R u101 Z2738 101),Z5973,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3810,(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z326 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4516,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2152,Z5151,Z2152,Z2152⟩,⟨Z2946,(R (R Z6344 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4042 u8 8),(R (R Z7476 u16 16) u80 80),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),Z4648,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2336,Z5398,Z2336,Z2336⟩,⟨Z3184,(R (R Z6764 u16 16) u80 80),Z3184,Z3184⟩⟩,⟨⟨(R Z774 u80 80),Z4194,Z7761,(R Z774 u80 80)⟩,⟨(R u27 Z1558 27),(R Z4787 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),Z5735,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3300,(R (R Z6941 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z7128,(R u65 Z127 65)⟩,⟨Z1114,(R Z4408 u120 120),Z1114,Z1114⟩,⟨(R u104 Z1851 104),Z5065,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2786,(R (R Z6110 u16 16) u80 80),Z2786,Z2786⟩⟩,⟨⟨(R u104 Z398 104),Z3835,(R Z7340 u24 24),(R u104 Z398 104)⟩,⟨Z1344,Z4550,Z1344,Z1344⟩,⟨(R u108 Z2201 108),Z5175,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),(R Z6476 u24 24),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z647,Z4088,Z7516,Z647⟩,⟨Z1501,Z4682,Z1501,Z1501⟩,⟨Z2368,Z5448,Z2368,Z2368⟩,⟨Z3204,Z6800,Z3204,Z3204⟩⟩,⟨⟨Z908,(R Z4240 u120 120),Z908,Z908⟩,⟨(R u91 Z1596 91),(R Z4810 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2586,Z5776,Z2586,Z2586⟩,⟨Z3327,(R Z6977 u24 24),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,Z7025,(R u65 Z24 65)⟩,⟨(R u27 Z945 27),Z4280,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1655 u80 80),(R Z4849 u8 8),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2649 52),(R Z5847 u120 120),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z186,Z3668,(R (R Z7192 u16 16) u80 80),Z186⟩,⟨Z1180,(R Z4454 u120 120),Z1180,Z1180⟩,⟨(R u37 Z1972 37),Z5091,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6291,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z495,Z3882,(R (R Z7410 u16 16) u80 80),Z495⟩,⟨(R u91 Z1383 91),Z4590,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2264 108),Z5221,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3106 57),Z6712,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z691,Z4130,(R Z7649 u24 24),Z691⟩,⟨Z1525,(R Z4720 u120 120),Z1525,Z1525⟩,⟨Z2420,Z5493,Z2420,Z2420⟩,⟨Z3262,(R (R Z6886 u16 16) u80 80),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7058,(R u1 Z41 1)⟩,⟨Z1018,Z4312,Z1018,Z1018⟩,⟨(R Z1735 u38 38),(R Z4876 u8 8),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2665 52),(R Z5871 u120 120),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z287,Z3749,Z7242,Z287⟩,⟨Z1233,Z4490,Z1233,Z1233⟩,⟨Z2112,Z5127,Z2112,Z2112⟩,⟨(R u121 Z2933 121),(R (R Z6325 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4004 u8 8),(R (R Z7444 u16 16) u80 80),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),Z4622,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z5360,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3160,Z6738,Z3160,Z3160⟩⟩,⟨⟨(R Z723 u80 80),Z4168,Z7699,(R Z723 u80 80)⟩,⟨Z1542,(R (R Z4764 u8 8) u120 120),Z1542,Z1542⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z5639 u120 120),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3278,Z6923,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z7086,Z88⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4360,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1814 u103 103),(R (R Z4899 u8 8) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2758,Z6028,Z2758,Z2758⟩⟩,⟨⟨(R Z348 u103 103),Z3816,(R (R Z7301 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4524,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2157 108),Z5155,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2950 57),(R (R Z6348 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4052,(R (R Z7481 u16 16) u80 80),(R u108 Z606 108)⟩,⟨(R u21 Z1455 21),(R Z4658 u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2348,Z5403,Z2348,Z2348⟩,⟨Z3192,(R (R (R Z6781 u16 16) u24 24) u80 80),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z859 65),Z4206,Z7789,(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),(R Z4794 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2544 52),(R Z5748 u120 120),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3309,(R Z6947 u24 24),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7136,Z141⟩,⟨Z1134,Z4418,Z1134,Z1134⟩,⟨(R u108 Z1859 108),Z5071,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6174 u16 16) u80 80),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,Z7350,(R u65 Z434 65)⟩,⟨Z1351,Z4558,Z1351,Z1351⟩,⟨Z2214,Z5181,Z2214,Z2214⟩,⟨(R u121 Z2982 121),Z6509,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z660,Z4098,Z7522,Z660⟩,⟨Z1505,Z4690,Z1505,Z1505⟩,⟨(R Z2377 u102 102),Z5453,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3208,(R Z6823 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z918,Z4248,Z918,Z918⟩,⟨Z1606,(R Z4821 u8 8),Z1606,Z1606⟩,⟨(R Z2590 u116 116),Z5780,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3339,Z6983,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z6995,(R u1 Z9 1)⟩,⟨Z925,Z4256,Z925,Z925⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z4832 u8 8),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u52 Z2597 52),Z5788,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3639,Z7162,(R Z166 u8 8)⟩,⟨Z1139,Z4428,Z1139,Z1139⟩,⟨(R u37 Z1885 37),Z5078,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2811,Z6198,Z2811,Z2811⟩⟩,⟨⟨Z459,Z3864,Z7367,Z459⟩,⟨Z1356,Z4570,Z1356,Z1356⟩,⟨(R u108 Z2253 108),(R Z5188 u120 120),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6548,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z670,(R Z4108 u120 120),Z7537,Z670⟩,⟨Z1510,Z4698,Z1510,Z1510⟩,⟨Z2388,Z5473,Z2388,Z2388⟩,⟨Z3233,Z6842,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3434,Z7035,(R u65 Z29 65)⟩,⟨(R u91 Z973 91),Z4290,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4858 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2654 52),(R Z5853 u120 120),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z192,Z3713,(R (R Z7200 u16 16) u80 80),Z192⟩,⟨Z1193,Z4464,Z1193,Z1193⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),Z5099,(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,⟨Z2861,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2861,Z2861⟩⟩,⟨⟨Z505,(R Z3974 u8 8),(R (R (R Z7429 u16 16) u24 24) u80 80),Z505⟩,⟨(R u91 Z1389 91),Z4600,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2269 108),(R Z5307 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3132 121),Z6720,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z706,Z4142,(R Z7657 u24 24),Z706⟩,⟨Z1531,Z4730,Z1531,Z1531⟩,⟨(R Z2433 u103 103),Z5500,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3267,Z6906,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R (R Z7071 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1032,Z4326,Z1032,Z1032⟩,⟨(R Z1761 u102 102),(R Z4888 u8 8),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2700,Z5946,Z2700,Z2700⟩⟩,⟨⟨(R Z298 u102 102),Z3757,Z7255,(R Z298 u102 102)⟩,⟨Z1244,Z4502,Z1244,Z1244⟩,⟨(R Z2141 u44 44),Z5139,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2939 121),(R (R Z6332 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4026 u8 8),(R (R Z7452 u16 16) u80 80),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z4632,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z5379,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3174,Z6750,Z3174,Z3174⟩⟩,⟨⟨Z765,Z4178,Z7738,Z765⟩,⟨Z1547,(R Z4777 u8 8),Z1547,Z1547⟩,⟨(R u104 Z2475 104),(R Z5698 u120 120),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3283,Z6931,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R Z7108 u24 24),(R u1 Z101 1)⟩,⟨(R u21 Z1101 21),Z4384,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1822,Z4910,Z1822,Z1822⟩,⟨Z2771,Z6068,Z2771,Z2771⟩⟩,⟨⟨Z382,Z3822,(R Z7308 u24 24),Z382⟩,⟨Z1319,Z4536,Z1319,Z1319⟩,⟨Z2162,Z5163,Z2162,Z2162⟩,⟨(R u57 Z2955 57),Z6377,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,Z4070,(R Z7502 u24 24),Z621⟩,⟨Z1483,Z4668,Z1483,Z1483⟩,⟨(R Z2355 u38 38),(R Z5412 u120 120),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3197,(R (R Z6788 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z896,Z4222,Z896,Z896⟩,⟨(R u91 Z1580 91),(R Z4801 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2557 52),Z5755,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨(R Z3316 u120 120),Z6954,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,Z7000,(R u1 Z17 1)⟩,⟨Z931,Z4266,Z931,Z931⟩,⟨Z1641,(R Z4838 u8 8),Z1641,Z1641⟩,⟨Z2639,Z5805,Z2639,Z2639⟩⟩,⟨⟨Z175,Z3645,Z7174,Z175⟩,⟨(R Z1143 u85 85),Z4438,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1901 101),Z5082,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2827,(R (R Z6236 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z475,Z3874,(R (R Z7400 u16 16) u80 80),Z475⟩,⟨(R u27 Z1365 27),Z4578,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2257 108),(R Z5204 u120 120),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6564,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z678,Z4116,Z7556,Z678⟩,⟨Z1514,Z4708,Z1514,Z1514⟩,⟨Z2398,Z5479,Z2398,Z2398⟩,⟨Z3245,Z6853,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,Z7039,(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R Z4298 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4863 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2658 52),(R Z5858 u120 120),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3719,Z7209,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1197 u85 85),Z4472,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2067 57),Z5112,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2915 57),(R (R Z6308 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z509,(R Z3982 u8 8),(R (R Z7434 u16 16) u80 80),Z509⟩,⟨(R u91 Z1393 91),(R Z4608 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2273 108),Z5322,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3142 121),Z6726,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z716,Z4150,(R Z7679 u24 24),Z716⟩,⟨Z1535,(R Z4752 u8 8),Z1535,Z1535⟩,⟨(R (R Z2456 u40 40) u44 44),Z5507,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3271,Z6912,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R (R Z7077 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z1039 u116 116),Z4344,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1773,(R Z4892 u8 8),Z1773,Z1773⟩,⟨(R u101 Z2729 101),(R (R Z5970 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3763,Z7282,(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1252 u120 120),Z4510,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2147 108),Z5146,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2943 121),(R (R Z6341 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4036 u8 8) u120 120),(R (R Z7459 u16 16) u80 80),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z4642,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2325,Z5392,Z2325,Z2325⟩,⟨Z3181,Z6758,Z3181,Z3181⟩⟩,⟨⟨(R Z771 u80 80),Z4186,Z7756,(R Z771 u80 80)⟩,⟨Z1551,(R Z4782 u8 8),Z1551,Z1551⟩,⟨(R u121 Z2516 121),Z5714,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3294,(R (R Z6936 u16 16) u80 80),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,Z7119,(R u65 Z118 65)⟩,⟨(R u21 Z1105 21),Z4398,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z1846 108),Z5057,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2778 u38 38),Z6098,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z391,Z3829,(R Z7334 u24 24),Z391⟩,⟨Z1329,Z4544,Z1329,Z1329⟩,⟨(R Z2194 u44 44),Z5171,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2975 121),(R Z6456 u24 24),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4080,(R Z7510 u24 24),(R Z643 u5 5)⟩,⟨(R Z1498 u85 85),Z4676,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2362,Z5441,Z2362,Z2362⟩,⟨Z3201,(R Z6794 u24 24),Z3201,Z3201⟩⟩,⟨⟨Z904,Z4230,Z904,Z904⟩,⟨(R u91 Z1590 91),(R Z4805 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2577,Z5773,Z2577,Z2577⟩,⟨Z3322,(R Z6972 u24 24),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z7008,(R u65 Z21 65)⟩,⟨Z935,Z4274,Z935,Z935⟩,⟨Z1650,(R (R Z4845 u8 8) u120 120),Z1650,Z1650⟩,⟨(R Z2645 u116 116),Z5841,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z182,Z3663,(R (R Z7188 u16 16) u80 80),Z182⟩,⟨(R u21 Z1162 21),Z4448,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1969 37),Z5086,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,Z6249,Z2847,Z2847⟩⟩,⟨⟨Z485,Z3879,(R (R Z7406 u16 16) u80 80),Z485⟩,⟨(R u91 Z1380 91),Z4586,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2261 108),Z5215,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u108 Z3094 108),Z6664,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z688,Z4124,Z7566,Z688⟩,⟨Z1518,(R Z4716 u120 120),Z1518,Z1518⟩,⟨Z2406,Z5487,Z2406,Z2406⟩,⟨Z3258,Z6872,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7050,(R u1 Z38 1)⟩,⟨(R u52 Z1005 52),Z4306,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1726,(R Z4867 u8 8),Z1726,Z1726⟩,⟨(R u52 Z2662 52),(R Z5865 u120 120),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3743,(R Z7233 u24 24),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1229,Z4482,Z1229,Z1229⟩,⟨(R u121 Z2100 121),Z5116,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),(R (R Z6314 u16 16) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3994 u8 8),(R (R Z7441 u16 16) u80 80),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),Z4616,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),Z5326,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3150 121),Z6731,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4162,Z7694,(R Z720 u80 80)⟩,⟨Z1539,(R Z4759 u8 8),Z1539,Z1539⟩,⟨(R u108 Z2462 108),Z5599,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3275,(R Z6920 u24 24),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R Z7083 u24 24),(R u65 Z70 65)⟩,⟨(R u21 Z1055 21),(R Z4354 u120 120),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1801,(R Z4896 u8 8),Z1801,Z1801⟩,⟨(R u101 Z2740 101),Z5974,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z334,Z3811,(R (R Z7296 u16 16) u80 80),Z334⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4518,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2154 108),Z5152,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2947 57),(R (R Z6345 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4044 u8 8),(R (R Z7477 u16 16) u80 80),(R u108 Z595 108)⟩,⟨(R u91 Z1429 91),Z4650,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,(R Z5399 u120 120),Z2341,Z2341⟩,⟨Z3186,(R Z6767 u24 24),Z3186,Z3186⟩⟩,⟨⟨(R Z775 u80 80),Z4198,Z7766,(R Z775 u80 80)⟩,⟨(R u27 Z1559 27),(R Z4788 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2532 121),Z5736,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3302,(R (R Z6943 u16 16) u80 80),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7131,(R u65 Z129 65)⟩,⟨Z1115,Z4412,Z1115,Z1115⟩,⟨(R u108 Z1853 108),Z5066,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2788,(R (R Z6112 u16 16) u80 80),Z2788,Z2788⟩⟩,⟨⟨(R Z400 u80 80),Z3837,(R Z7341 u24 24),(R Z400 u80 80)⟩,⟨Z1345,Z4552,Z1345,Z1345⟩,⟨(R u108 Z2203 108),Z5177,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2979 121),Z6494,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z648,Z4090,Z7519,Z648⟩,⟨Z1502,Z4684,Z1502,Z1502⟩,⟨Z2371,(R Z5450 u120 120),Z2371,Z2371⟩,⟨Z3205,Z6803,Z3205,Z3205⟩⟩,⟨⟨Z911,Z4242,Z911,Z911⟩,⟨(R u91 Z1597 91),(R Z4811 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2587,Z5777,Z2587,Z2587⟩,⟨Z3331,(R Z6979 u24 24),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,Z7026,(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z4282,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1656 u80 80),(R Z4853 u8 8),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2650 52),(R Z5848 u120 120),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z187,Z3670,(R (R Z7193 u16 16) u80 80),Z187⟩,⟨Z1181,(R Z4456 u120 120),Z1181,Z1181⟩,⟨(R u37 Z1973 37),Z5092,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6293 u16 16) u80 80),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z497,Z3883,(R (R (R Z7423 u16 16) u24 24) u80 80),Z497⟩,⟨(R u91 Z1384 91),Z4592,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2265 108),Z5276,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3110 57),Z6714,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z702,Z4132,(R Z7650 u24 24),Z702⟩,⟨Z1527,Z4722,Z1527,Z1527⟩,⟨Z2427,Z5494,Z2427,Z2427⟩,⟨Z3263,Z6901,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7059,(R u1 Z42 1)⟩,⟨Z1021,Z4318,Z1021,Z1021⟩,⟨Z1736,(R Z4880 u8 8),Z1736,Z1736⟩,⟨(R u52 Z2666 52),Z5872,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z294,Z3750,Z7248,Z294⟩,⟨Z1235,Z4492,Z1235,Z1235⟩,⟨Z2117,Z5128,Z2117,Z2117⟩,⟨(R u121 Z2934 121),(R (R Z6326 u16 16) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4008 u8 8),(R (R Z7447 u16 16) u80 80),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),Z4624,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z5361,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3161,Z6739,Z3161,Z3161⟩⟩,⟨⟨Z724,Z4172,Z7721,Z724⟩,⟨Z1543,(R Z4765 u8 8),Z1543,Z1543⟩,⟨(R u108 Z2467 108),Z5661,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3279,Z6926,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,Z7089,(R u1 Z89 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4362,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1815,(R (R Z4900 u8 8) u120 120),Z1815,Z1815⟩,⟨Z2760,(R (R Z6042 u16 16) u80 80),Z2760,Z2760⟩⟩,⟨⟨(R Z349 u103 103),Z3817,(R (R Z7302 u16 16) u80 80),(R Z349 u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4526,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2158 108),Z5156,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2951 57),(R Z6353 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4054,(R (R Z7482 u16 16) u80 80),(R u108 Z607 108)⟩,⟨(R u21 Z1461 21),(R Z4660 u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2350 u38 38),(R Z5404 u120 120),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,(R (R Z6782 u16 16) u80 80),Z3193,Z3193⟩⟩,⟨⟨(R u65 Z866 65),Z4210,Z7835,(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),(R (R Z4795 u8 8) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,(R Z5749 u120 120),Z2548,Z2548⟩,⟨(R Z3311 u120 120),Z6948,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z149,Z3632,Z7140,Z149⟩,⟨Z1135,Z4420,Z1135,Z1135⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5072,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6176 u16 16) u80 80),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,Z7352,(R u65 Z437 65)⟩,⟨Z1352,Z4562,Z1352,Z1352⟩,⟨Z2222,(R Z5183 u120 120),Z2222,Z2222⟩,⟨Z2998,Z6534,Z2998,Z2998⟩⟩,⟨⟨Z665,Z4100,Z7525,Z665⟩,⟨Z1506,Z4691,Z1506,Z1506⟩,⟨(R Z2379 u102 102),Z5462,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3209,(R Z6826 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z920,Z4250,Z920,Z920⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4823 u8 8),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2591 u116 116),Z5782,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3372,Z6996,(R u1 Z10 1)⟩,⟨Z927,Z4260,Z927,Z927⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z4834 u8 8) u120 120),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u52 Z2600 52),Z5796,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3641,Z7170,(R Z167 u8 8)⟩,⟨Z1140,Z4430,Z1140,Z1140⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5079,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2813,(R (R Z6233 u16 16) u80 80),Z2813,Z2813⟩⟩,⟨⟨Z465,Z3866,Z7383,Z465⟩,⟨Z1357,Z4572,Z1357,Z1357⟩,⟨(R u108 Z2254 108),Z5190,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6552,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,Z4110,Z7552,Z671⟩,⟨Z1511,Z4700,Z1511,Z1511⟩,⟨Z2389,Z5474,Z2389,Z2389⟩,⟨Z3234,Z6845,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,Z7036,(R u65 Z30 65)⟩,⟨(R u91 Z977 91),Z4292,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4859 u8 8),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2655 52),Z5854,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z193,Z3715,(R (R Z7201 u16 16) u80 80),Z193⟩,⟨Z1194,Z4466,Z1194,Z1194⟩,⟨(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),Z5100,(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120)⟩,⟨(R u52 Z2864 52),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z506,(R Z3976 u8 8),(R (R (R Z7431 u16 16) u24 24) u80 80),Z506⟩,⟨(R u91 Z1390 91),Z4602,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2270 108),Z5315,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3136 121),Z6721,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z707,Z4144,(R Z7673 u24 24),Z707⟩,⟨Z1532,Z4732,Z1532,Z1532⟩,⟨(R Z2434 u103 103),(R Z5503 u120 120),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3268,Z6907,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R (R Z7072 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1036,Z4328,Z1036,Z1036⟩,⟨Z1762,(R Z4889 u8 8),Z1762,Z1762⟩,⟨(R u37 Z2703 37),Z5963,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z300,Z3758,Z7260,Z300⟩,⟨(R Z1249 u120 120),Z4504,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2143 u44 44),Z5141,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2940 121),(R (R Z6338 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4028 u8 8),(R (R Z7455 u16 16) u80 80),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R Z4634 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2317 101),Z5381,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3175,(R Z6752 u24 24),Z3175,Z3175⟩⟩,⟨⟨Z766,Z4180,Z7739,Z766⟩,⟨Z1548,(R Z4778 u8 8),Z1548,Z1548⟩,⟨(R u108 (R u104 Z2478 104) 108),Z5699,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3284,(R (R Z6932 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R Z7109 u24 24),(R u65 Z115 65)⟩,⟨(R u21 Z1102 21),Z4386,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u52 Z1828 52),Z4980,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2774 u38 38),Z6080,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u104 Z383 104),Z3823,Z7309,(R u104 Z383 104)⟩,⟨Z1324,(R Z4538 u120 120),Z1324,Z1324⟩,⟨Z2168,Z5165,Z2168,Z2168⟩,⟨(R u57 Z2956 57),Z6389,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4072,(R Z7503 u24 24),(R Z639 u5 5)⟩,⟨(R Z1494 u85 85),Z4670,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2356,Z5428,Z2356,Z2356⟩,⟨Z3198,(R (R Z6790 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z897,Z4224,Z897,Z897⟩,⟨(R u91 Z1584 91),(R Z4802 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2560,Z5759,Z2560,Z2560⟩,⟨Z3317,Z6956,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,Z7003,(R (R u1 Z18 1) u5 5)⟩,⟨Z932,Z4268,Z932,Z932⟩,⟨Z1643,(R Z4842 u8 8),Z1643,Z1643⟩,⟨(R Z2641 u116 116),(R Z5828 u120 120),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z176,Z3649,Z7177,Z176⟩,⟨(R Z1145 u85 85),Z4442,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1902 101),Z5083,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2829,Z6237,Z2829,Z2829⟩⟩,⟨⟨Z478,Z3875,(R (R Z7401 u16 16) u80 80),Z478⟩,⟨(R u27 Z1377 27),Z4580,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),Z5205,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3052,Z6580,Z3052,Z3052⟩⟩,⟨⟨Z679,Z4118,Z7559,Z679⟩,⟨Z1515,(R Z4710 u120 120),Z1515,Z1515⟩,⟨Z2401,Z5480,Z2401,Z2401⟩,⟨Z3246,Z6854,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3446,(R Z7041 u24 24),(R u65 Z34 65)⟩,⟨Z985,(R Z4300 u120 120),Z985,Z985⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4864 u8 8) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2659 52),Z5860,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z247,Z3722,Z7210,Z247⟩,⟨(R Z1198 u85 85),Z4474,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2070 57),Z5113,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2917 57),(R (R Z6310 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z510,(R Z3988 u8 8),(R (R Z7435 u16 16) u80 80),Z510⟩,⟨Z1394,Z4610,Z1394,Z1394⟩,⟨(R u108 Z2274 108),(R Z5323 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3143 121),Z6728,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z717,Z4152,(R Z7680 u24 24),Z717⟩,⟨Z1536,(R Z4753 u8 8),Z1536,Z1536⟩,⟨(R (R Z2458 u16 16) u44 44),Z5550,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3272,Z6915,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3539,(R (R Z7079 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z1040 u116 116),Z4346,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1787,(R Z4893 u8 8),Z1787,Z1787⟩,⟨(R u101 Z2732 101),(R (R Z5971 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3764,Z7291,(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1253 u120 120),Z4512,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2148,Z5148,Z2148,Z2148⟩,⟨(R u121 Z2944 121),(R (R Z6342 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4038 u8 8),(R (R Z7460 u16 16) u80 80),(R Z589 u44 44)⟩,⟨(R u91 Z1426 91),Z4644,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,(R Z5393 u120 120),Z2329,Z2329⟩,⟨Z3182,Z6759,Z3182,Z3182⟩⟩,⟨⟨(R Z772 u80 80),Z4188,Z7757,(R Z772 u80 80)⟩,⟨Z1552,(R Z4783 u8 8),Z1552,Z1552⟩,⟨(R u121 Z2519 121),Z5716,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3296,(R (R Z6937 u16 16) u80 80),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,Z7122,(R u65 Z125 65)⟩,⟨Z1112,Z4404,Z1112,Z1112⟩,⟨Z1848,Z5060,Z1848,Z1848⟩,⟨(R Z2779 u38 38),Z6100,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z3830,(R Z7337 u24 24),(R u104 Z392 104)⟩,⟨Z1330,Z4546,Z1330,Z1330⟩,⟨(R u108 Z2197 108),Z5172,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),(R Z6457 u24 24),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4082,Z7512,(R Z644 u5 5)⟩,⟨(R Z1499 u85 85),(R Z4678 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2365,Z5443,Z2365,Z2365⟩,⟨Z3202,Z6795,Z3202,Z3202⟩⟩,⟨⟨Z906,Z4234,Z906,Z906⟩,⟨(R u91 Z1591 91),(R Z4806 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,Z5774,Z2584,Z2584⟩,⟨Z3325,(R Z6973 u24 24),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z7022,(R u65 Z22 65)⟩,⟨Z936,Z4276,Z936,Z936⟩,⟨(R Z1653 u80 80),(R Z4846 u8 8),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2646,(R Z5843 u120 120),Z2646,Z2646⟩⟩,⟨⟨Z184,Z3665,(R (R (R Z7190 u16 16) u24 24) u80 80),Z184⟩,⟨(R u21 Z1164 21),Z4450,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1970 37),Z5089,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,Z6254,Z2850,Z2850⟩⟩,⟨⟨Z488,Z3880,(R (R Z7408 u16 16) u80 80),Z488⟩,⟨(R u91 Z1381 91),Z4587,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2262 108),(R Z5218 u120 120),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3097 108),Z6672,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z689,Z4126,(R Z7643 u24 24),Z689⟩,⟨Z1519,(R Z4718 u120 120),Z1519,Z1519⟩,⟨Z2412,Z5488,Z2412,Z2412⟩,⟨Z3259,Z6873,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7052,(R u1 Z39 1)⟩,⟨(R Z1010 u24 24),Z4308,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1733 u38 38),(R Z4869 u8 8),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2663 52),(R Z5869 u120 120),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3746,(R Z7236 u24 24),(R (R Z272 u5 5) u38 38)⟩,⟨Z1230,Z4486,Z1230,Z1230⟩,⟨(R u121 Z2102 121),(R Z5123 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2931 121),(R (R Z6315 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4000 u8 8),(R (R Z7442 u16 16) u80 80),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z4618,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z5358,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3155,(R (R Z6733 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨(R Z721 u80 80),Z4164,Z7695,(R Z721 u80 80)⟩,⟨Z1540,(R Z4761 u8 8),Z1540,Z1540⟩,⟨(R u104 Z2463 104),Z5606,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3276,Z6921,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7084,(R u65 Z71 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4356 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1812 u103 103),(R Z4897 u8 8),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2748 u85 85),Z5985,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z343,Z3813,(R (R Z7297 u16 16) u80 80),Z343⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4520,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2155 108),(R Z5153 u120 120),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2948 57),(R (R Z6346 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4048 u8 8),(R (R Z7478 u16 16) u80 80),(R u108 Z600 108)⟩,⟨(R u91 Z1430 91),Z4652,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,Z5400,Z2342,Z2342⟩,⟨Z3187,Z6774,Z3187,Z3187⟩⟩,⟨⟨Z776,Z4202,Z7768,Z776⟩,⟨(R u27 Z1560 27),(R Z4789 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z5737,Z2537,Z2537⟩,⟨Z3303,(R (R Z6944 u16 16) u80 80),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,Z7132,(R u65 Z130 65)⟩,⟨Z1132,Z4414,Z1132,Z1132⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5067,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2797,Z6130,Z2797,Z2797⟩⟩,⟨⟨Z406,Z3841,Z7343,Z406⟩,⟨Z1347,Z4554,Z1347,Z1347⟩,⟨(R u108 Z2205 108),(R Z5179 u120 120),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2980 121),Z6496,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z650,Z4094,Z7520,Z650⟩,⟨Z1503,Z4686,Z1503,Z1503⟩,⟨Z2374,Z5451,Z2374,Z2374⟩,⟨Z3206,(R Z6819 u24 24),Z3206,Z3206⟩⟩,⟨⟨Z913,Z4244,Z913,Z913⟩,⟨(R u91 Z1598 91),(R Z4812 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2588 u116 116),Z5778,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3333,(R Z6980 u24 24),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z7028,(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z4284,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1657 u80 80),(R (R Z4855 u8 8) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2651 52),(R Z5849 u120 120),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z189,Z3707,(R (R Z7196 u16 16) u80 80),Z189⟩,⟨Z1182,Z4458,Z1182,Z1182⟩,⟨(R u37 Z1974 37),Z5093,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6294 u16 16) u80 80),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z499,Z3915,(R (R (R Z7424 u16 16) u24 24) u80 80),Z499⟩,⟨(R u91 Z1385 91),Z4594,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2266 108),Z5301,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3112 57),(R (R Z6716 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z703,Z4134,(R Z7651 u24 24),Z703⟩,⟨Z1528,Z4724,Z1528,Z1528⟩,⟨(R Z2429 u103 103),Z5496,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3264,(R (R Z6902 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,Z7067,(R u1 Z43 1)⟩,⟨Z1026,Z4320,Z1026,Z1026⟩,⟨(R Z1737 u38 38),(R Z4882 u8 8),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2667 52),Z5874,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3752,Z7251,(R Z295 u102 102)⟩,⟨Z1238,Z4496,Z1238,Z1238⟩,⟨Z2135,(R Z5134 u120 120),Z2135,Z2135⟩,⟨(R u121 Z2935 121),(R (R Z6328 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4016 u8 8),(R (R Z7448 u16 16) u80 80),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),Z4626,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),Z5376,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3166,Z6745,Z3166,Z3166⟩⟩,⟨⟨Z739,(R Z4174 u120 120),Z7731,Z739⟩,⟨Z1544,(R Z4766 u8 8),Z1544,Z1544⟩,⟨(R u104 Z2469 104),Z5671,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3280,Z6927,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7090,(R u1 Z92 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4364,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1817 u103 103),(R Z4901 u8 8),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2764,(R (R Z6044 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z350 u103 103),Z3818,(R (R Z7304 u16 16) u80 80),(R Z350 u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4528,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2159 108),Z5159,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2952 57),Z6357,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4058,(R (R Z7486 u16 16) u80 80),(R u108 Z611 108)⟩,⟨(R u21 Z1467 21),Z4662,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2351 u38 38),Z5405,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,(R (R Z6783 u16 16) u80 80),Z3194,Z3194⟩⟩,⟨⟨(R Z878 u85 85),Z4214,Z7840,(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),(R Z4796 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2552 52),Z5750,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨(R Z3312 u120 120),Z6949,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z161,Z3633,Z7142,Z161⟩,⟨Z1136,Z4423,Z1136,Z1136⟩,⟨(R u37 Z1879 37),Z5073,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2804 u102 102),(R Z6188 u24 24),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7353,(R u65 Z441 65)⟩,⟨Z1353,Z4564,Z1353,Z1353⟩,⟨(R u108 Z2250 108),Z5184,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6536,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z666,Z4102,Z7528,Z666⟩,⟨Z1507,Z4692,Z1507,Z1507⟩,⟨(R Z2380 u102 102),Z5465,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3210,(R Z6827 u24 24),Z3210,Z3210⟩⟩,⟨⟨Z922,Z4251,Z922,Z922⟩,⟨(R Z1628 u24 24),(R Z4826 u8 8),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2592,(R Z5783 u120 120),Z2592,Z2592⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38578 ok38578)
