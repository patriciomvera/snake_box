import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s24396 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 103362079866940) (lf 155653) (lf 155653)) (node (lf 1369121227842879528) (lf 8707601881097975398432) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 134705543946405) (lf 85771571191836)) (node (node (lf 2080563219) (lf 84670985486344) (lf 2080563219) (lf 2080563219)) (node (lf 12819325083) (lf 990888682427482160) (lf 12819325083) (lf 12819325083)) (lf 1693423836756623476) (lf 138554572406908)) (node (node (lf 34636831121423) (lf 6493974566855176880140) (lf 34636831121423) (lf 34636831121423)) (lf 680003) (lf 3244303) (lf 94563771940908)) (node (node (lf 26940786663433) (lf 96762392346638) (lf 26940786663433) (lf 26940786663433)) (lf 136354475966616) (lf 3260741) (lf 792718200235491354))) (node (node (node (lf 1188972293469052932) (lf 7382630451) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8855301943827497320592) (lf 882793495277371424) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 2056427) (lf 864774701003046936)) (node (node (lf 85232590957988797898440714) (lf 846773490995822600) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399665309) (lf 1062952873535307836) (lf 103916399665309) (lf 103916399665309)) (lf 70926889492573) (lf 1080958479038251036)) (node (node (lf 53328528777241) (lf 8707655913298387664908) (lf 53328528777241) (lf 53328528777241)) (lf 647179) (lf 3440927) (lf 12012601352)) (node (node (lf 15704998060) (lf 129749620490254) (lf 15704998060) (lf 15704998060)) (lf 51133398294557) (lf 3342673) (lf 882793492458659872))) (node (node (node (lf 918828892453732493) (lf 76966753566728) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1098981675520925874) (lf 846766895268331556) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 9298240007367613317292) (lf 1144000076923781148)) (node (node (lf 51129237069837) (lf 107759522054152) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 129749754937424) (lf 4228243487) (lf 4228243487)) (lf 1139548160517701820) (lf 8412724189696705167388)) (node (node (lf 8265006124671624773784) (lf 76973196574732) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7449747535) (lf 3408169) (lf 806229005090111500)) (node (node (lf 11879686285) (lf 720660610156855322) (lf 11879686285) (lf 11879686285)) (lf 15034171550) (lf 3424613) (lf 90165322604580))) (node (node (node (lf 5570224147) (lf 103358119657480) (lf 5570224147) (lf 5570224147)) (node (lf 4362543129) (lf 7231970450385677025328) (lf 4362543129) (lf 4362543129)) (lf 8121131061) (lf 864790094165835828)) (node (node (lf 121506572230797) (lf 846753699786244108) (lf 121506572230797) (lf 121506572230797)) (lf 35737953509409) (lf 3252619) (lf 7084324435803647606824)) (node (node (lf 88253503491431971867082756) (lf 792721498568917006) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7852499029) (lf 3391803) (lf 98418102239246)) (node (node (lf 130303739076749) (lf 846761400931418138) (lf 130303739076749) (lf 130303739076749)) (lf 6778806307) (lf 3424627) (lf 990890336124108848)))) (node (node (node (node (lf 9518817198302440800260) (lf 107764152664132) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 132503030849709) (lf 8117360113933724549152) (lf 132503030849709) (lf 132503030849709)) (lf 1876137) (lf 123154966773827)) (node (node (lf 18143619768329) (lf 882793492458504200) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738222026805) (lf 882808886426894396) (lf 35738222026805) (lf 35738222026805)) (lf 8523849851) (lf 6641539518842936737816)) (node (node (lf 10551816850382935736334) (lf 8117288045344570212364) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 11953868501719538221060) (lf 3178773) (lf 1080989266974900276)) (node (node (lf 10920724719606218145828) (lf 882808885621522446) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1810651) (lf 3424585) (lf 882803943590625306))) (node (node (node (lf 106507) (lf 8590909520) (lf 106507) (lf 106507)) (node (lf 434227) (lf 87968312852512) (lf 434227) (lf 434227)) (lf 1639378441399517284) (lf 1143997877900525592)) (node (node (lf 981886983952629915) (lf 1062946276330831880) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557138589) (lf 1062957271447371844) (lf 106115557138589) (lf 106115557138589)) (lf 68726792364093) (lf 8264979100320919928860)) (node (node (lf 10625756967207516225564) (lf 846753701128798220) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12175328519692063621130) (lf 3326241) (lf 96760446189576)) (node (node (lf 26941055082509) (lf 120953661784078) (lf 26941055082509) (lf 26941055082509)) (lf 12839492374438441861148) (lf 3178845) (lf 87968916832288))) (node (node (node (lf 1216014783430647818) (lf 792710503452475400) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 974905) (lf 846766898489557028) (lf 974905) (lf 974905)) (lf 13503584176538449985582) (lf 810740301567524904)) (node (node (lf 6241394717) (lf 7382630408) (lf 6241394717) (lf 6241394717)) (node (lf 17114341567) (lf 120954869891164) (lf 17114341567) (lf 17114341567)) (lf 14093889002893577470014) (lf 9371954881531346681884)) (node (node (lf 2617548835) (lf 1062926485256241164) (lf 2617548835) (lf 2617548835)) (lf 1513262256791076936) (lf 3178801) (lf 846775145632071692)) (node (node (lf 15906218149) (lf 738675006653104154) (lf 15906218149) (lf 15906218149)) (lf 1843297) (lf 3244397) (lf 990890335318802468))) (node (node (node (lf 5704491027) (lf 129749619949576) (lf 5704491027) (lf 5704491027)) (node (lf 12953526453) (lf 846773494351364144) (lf 12953526453) (lf 12953526453)) (lf 7852564565) (lf 864793392700719162)) (node (node (lf 121508719763613) (lf 1062926485121253388) (lf 121508719763613) (lf 121508719763613)) (lf 106115691421857) (lf 3211529) (lf 9298023796645367906344)) (node (node (lf 88255274414894044227608580) (lf 990879885126008846) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14832804037) (lf 3277117) (lf 107756703342606)) (node (node (lf 34637904994319) (lf 882790196742488090) (lf 34637904994319) (lf 34637904994319)) (lf 64328745918533) (lf 3252619) (lf 96765613596720)))) (node (node (node (node (lf 4630585349) (lf 107764152909892) (lf 4630585349) (lf 4630585349)) (node (lf 132503030849681) (lf 7231970441589584003104) (lf 132503030849681) (lf 132503030849681)) (lf 16712081637) (lf 131952938606636)) (node (node (lf 10330428900450345598984) (lf 87968312459272) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860085) (lf 882808889648119868) (lf 68723570860085) (lf 68723570860085)) (lf 17114833147) (lf 1080958478769815576)) (node (node (lf 12819095707) (lf 7231862344203410636812) (lf 12819095707) (lf 12819095707)) (lf 14228750533) (lf 3326229) (lf 1135039059975962682)) (node (node (lf 12416524453) (lf 103361475477518) (lf 12416524453) (lf 12416524453)) (lf 1794259) (lf 3260747) (lf 1062947928685772826))) (node (node (node (lf 1206980094170578948) (lf 120954265911388) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1482931) (lf 1062937480372518944) (lf 1482931) (lf 1482931)) (lf 1639378441399468076) (lf 810733704497758236)) (node (node (lf 2214830107) (lf 103359462211592) (lf 2214830107) (lf 2214830107)) (node (lf 9298023808194401697948) (lf 990899677543759940) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 139105067049149) (lf 9371783744745506291740)) (node (node (lf 88521357598865) (lf 846753704350023692) (lf 88521357598865) (lf 88521357598865)) (lf 15705260236) (lf 3522851) (lf 12013142024)) (node (node (lf 59926672416781) (lf 8590835726) (lf 59926672416781) (lf 59926672416781)) (lf 139103053717661) (lf 3293533) (lf 1062937480976498720))) (node (node (node (lf 10738606220) (lf 990868890009567240) (lf 10738606220) (lf 10738606220)) (node (lf 1515699) (lf 882795694300626980) (lf 1515699) (lf 1515699)) (lf 111830139851395718072385586) (lf 837764098355052588)) (node (node (lf 4093878285) (lf 120954869743624) (lf 4093878285) (lf 4093878285)) (lf 12819226783) (lf 70927023841345) (lf 9298275991627431346204)) (node (node (lf 29139809902627) (lf 792718200033984526) (lf 29139809902627) (lf 29139809902627)) (lf 6107603027) (lf 3391797) (lf 990890333708189708)) (node (node (lf 103915728511141) (lf 792718202181648410) (lf 103915728511141) (lf 103915728511141)) (lf 70925010214945) (lf 3162479) (lf 98417297440804))) (node (node (node (lf 5704687641) (lf 738675003700232200) (lf 5704687641) (lf 5704687641)) (node (lf 12953526425) (lf 8707746005082144538672) (lf 12953526425) (lf 12953526425)) (lf 16980549845) (lf 1135012668878323776)) (node (node (lf 990895282853224602) (lf 6493947545257412608012) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115288670369) (lf 3178765) (lf 7084360466799689891884)) (node (node (lf 125356406538405) (lf 846766893925957646) (lf 125356406538405) (lf 125356406538405)) (lf 1098999269653364932) (lf 3375425) (lf 120958292295694)) (node (node (lf 61027123585039) (lf 84669777969178) (lf 61027123585039) (lf 61027123585039)) (lf 13134604253569890156580) (lf 3187075) (lf 103366106153020)))) (node (node (node (node (lf 303109) (lf 120954265763920) (lf 303109) (lf 303109)) (node (lf 132503030800529) (lf 846764699466301472) (lf 132503030800529) (lf 132503030800529)) (lf 7449976939) (lf 711652313672171544)) (node (node (lf 50029859676187) (lf 90165322481672) (lf 50029859676187) (lf 50029859676187)) (node (lf 95509714816837451367415836) (lf 103362683600956) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 17114816699) (lf 6641539521041959993372)) (node (node (lf 53328528793629) (lf 6936768482219049484300) (lf 53328528793629) (lf 53328528793629)) (lf 44535120437257) (lf 3195163) (lf 138554572243016)) (node (node (lf 15772115117) (lf 1062957271447273486) (lf 15772115117) (lf 15772115117)) (lf 16846119067) (lf 3211601) (lf 792721498770374688))) (node (node (node (lf 95118293082253) (lf 129754385612908) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 792723699739787300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9298240007368016167084) (lf 1026906486611935260)) (node (node (lf 1946378253) (lf 103362683437064) (lf 1946378253) (lf 1946378253)) (node (lf 4362592303) (lf 107760730357828) (lf 4362592303) (lf 4362592303)) (lf 139104127525053) (lf 8412670146501176623132)) (node (node (lf 106113677893777) (lf 882782500161093644) (lf 106113677893777) (lf 106113677893777)) (lf 15906611405) (lf 3260709) (lf 7382392840)) (node (node (lf 59927477723149) (lf 7231844337501482516506) (lf 59927477723149) (lf 59927477723149)) (lf 9298167940976811278492) (lf 3440993) (lf 98417029152800))) (node (node (node (lf 96767761850508) (lf 84664140283912) (lf 96767761850508) (lf 96767761850508)) (node (lf 3825639465) (lf 90167336108068) (lf 3825639465) (lf 3825639465)) (lf 2056371) (lf 131952939237420)) (node (node (lf 88521223397517) (lf 693631310173945868) (lf 88521223397517) (lf 88521223397517)) (lf 35738356162593) (lf 70926889394241) (lf 6641602572536254922782)) (node (node (lf 29140078370853) (lf 990876586591076366) (lf 29140078370853) (lf 29140078370853)) (lf 14631469267) (lf 3424567) (lf 98415686975500)) (node (node (lf 130304812916909) (lf 846761397710192666) (lf 130304812916909) (lf 130304812916909)) (lf 1843421) (lf 3342703) (lf 846775148047990832))) (node (node (node (lf 10182981059645553180690) (lf 84667764260872) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11585104750433446281242) (lf 1062946276331094064) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16443416757) (lf 16107307080)) (node (node (lf 1302559) (lf 8117261023746805940236) (lf 1302559) (lf 1302559)) (lf 869299194305052832) (lf 3293453) (lf 9297996777246626889772)) (node (node (lf 3154452519) (lf 90167335747598) (lf 3154452519) (lf 3154452519)) (lf 16644833492) (lf 3547567) (lf 12013535246)) (node (node (lf 1450033) (lf 6936714450018637217824) (lf 1450033) (lf 1450033)) (lf 16443547845) (lf 3359103) (lf 1062952878165819452))))) (node (node (node (node (node (lf 286725) (lf 103362683437107) (lf 286725) (lf 286725)) (node (lf 1369129474381430828) (lf 6936768493214165762080) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1099008066820014244) (lf 94567664214060)) (node (node (lf 5838725143) (lf 738678302235164680) (lf 5838725143) (lf 5838725143)) (node (lf 16845856923) (lf 990888683635441712) (lf 16845856923) (lf 16845856923)) (lf 13872528070710259515448) (lf 5829873772398985314328)) (node (node (lf 17044242358287) (lf 6936696424625011425292) (lf 17044242358287) (lf 17044242358287)) (lf 811075) (lf 3260687) (lf 131952938647596)) (node (node (lf 26940786647049) (lf 990888681219162126) (lf 26940786647049) (lf 26940786647049)) (lf 1794139) (lf 3293509) (lf 792718204798894106))) (node (node (node (lf 1188989885655097348) (lf 12013387856) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8855301943827497287824) (lf 882793496485330976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1941613) (lf 83572547977240)) (node (node (lf 102815008792731) (lf 882802288551657480) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021045) (lf 1062952874743267388) (lf 139100906021045) (lf 139100906021045)) (lf 70926889492541) (lf 810733699665920028)) (node (node (lf 53330676293657) (lf 792710507613519884) (lf 53330676293657) (lf 53330676293657)) (lf 745539) (lf 3178785) (lf 98416625664008)) (node (node (lf 15704998062) (lf 7382630414) (lf 15704998062) (lf 15704998062)) (lf 68725987057749) (lf 3342675) (lf 882803943993278496))) (node (node (node (lf 112161730035853) (lf 693631310173929480) (lf 112161730035853) (lf 112161730035853)) (node (lf 1098979476296319140) (lf 8117414159328276348964) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1648386740300103758) (lf 864777999537930270)) (node (node (lf 51131384569883) (lf 107760730013704) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575611) (lf 129750962896976) (lf 12953575611) (lf 12953575611)) (lf 9335178535360133824700) (lf 1080987066340999196)) (node (node (lf 8265006124671624773776) (lf 76974404534284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 5436465167) (lf 3457321) (lf 806232303625043980)) (node (node (lf 15906250925) (lf 720660611364814874) (lf 15906250925) (lf 15906250925)) (lf 139653010899102) (lf 3539301) (lf 98417297195044))) (node (node (node (lf 5570256915) (lf 107756703039496) (lf 5570256915) (lf 5570256915)) (node (lf 8120705081) (lf 846773492338098224) (lf 8120705081) (lf 8120705081)) (lf 8389566565) (lf 98965710766132)) (node (node (lf 121508719730843) (lf 882782497342078988) (lf 121508719730843) (lf 121508719730843)) (lf 70922862469153) (lf 3326211) (lf 7084360464600666636328)) (node (node (lf 88255274414894044227608610) (lf 846764694902669326) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 14832804051) (lf 3440955) (lf 103358119960590)) (node (node (lf 130304812884109) (lf 882790194729222170) (lf 130304812884109) (lf 130304812884109)) (lf 1876069) (lf 3473779) (lf 1062947930162167856)))) (node (node (node (node (lf 872488965) (lf 990899682174271556) (lf 872488965) (lf 872488965)) (node (lf 97318524493969) (lf 8707655924293503942688) (lf 97318524493969) (lf 97318524493969)) (lf 2040049) (lf 774702703288090648)) (node (node (lf 2214797321) (lf 87966299193352) (lf 2214797321) (lf 2214797321)) (node (lf 68723839311931) (lf 8117450201319434911804) (lf 68723839311931) (lf 68723839311931)) (lf 8389615707) (lf 6862900447727854010392)) (node (node (lf 105014166282395) (lf 8707583855704349605900) (lf 105014166282395) (lf 105014166282395)) (lf 11953940559313576148996) (lf 3195157) (lf 9298185932829023305780)) (node (node (lf 10920724719606218145800) (lf 103359462211598) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14832853203) (lf 3162443) (lf 84667764465690))) (node (node (node (lf 122891) (lf 1062970470351863900) (lf 122891) (lf 122891)) (node (lf 483379) (lf 87969520812064) (lf 483379) (lf 483379)) (lf 1639370194860933164) (lf 711654512695427100)) (node (node (lf 119859250954395) (lf 96764405612552) (lf 119859250954395) (lf 119859250954395)) (node (lf 139101174472885) (lf 107759522152516) (lf 139101174472885) (lf 139101174472885)) (lf 114852675792889672658419772) (lf 8412553052910864777244)) (node (node (lf 10625756967207516209176) (lf 8117414146134136815628) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1794253) (lf 3359011) (lf 98418102239240)) (node (node (lf 59926672416805) (lf 120954869743630) (lf 59926672416805) (lf 59926672416805)) (lf 12839492372788973043740) (lf 3195229) (lf 990890335050367008))) (node (node (node (lf 9961593105864873598986) (lf 846753699786227720) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 417831) (lf 882795692287361060) (lf 417831) (lf 417831)) (lf 13503584176538449985582) (lf 837761899331797032)) (node (node (lf 33537319477261) (lf 8590589960) (lf 33537319477261) (lf 33537319477261)) (lf 12819325103) (lf 17114808510) (lf 9150611967044938924060)) (node (node (lf 10699552943005363372067) (lf 76974404780044) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 184723389923400) (lf 3211569) (lf 882803942651101196)) (node (node (lf 12684992653) (lf 8117306067439661121562) (lf 12684992653) (lf 12684992653)) (lf 70925010313297) (lf 3260781) (lf 990882085961695268))) (node (node (node (lf 5704687635) (lf 7382089736) (lf 5704687635) (lf 5704687635)) (node (lf 12416622761) (lf 846773495559323696) (lf 12416622761) (lf 12416622761)) (lf 7852564533) (lf 1135009370343440442)) (node (node (lf 121508719730829) (lf 76973196034060) (lf 121508719730829) (lf 121508719730829)) (lf 106115691323553) (lf 3227913) (lf 1135039058768003112)) (node (node (lf 125906229502117) (lf 1062937480237678606) (lf 125906229502117) (lf 125906229502117)) (lf 16443482325) (lf 3309885) (lf 107764152565774)) (node (node (lf 61027123601455) (lf 882790197950447642) (lf 61027123601455) (lf 61027123601455)) (lf 64328745918501) (lf 3375481) (lf 98418102894640)))) (node (node (node (node (lf 106501) (lf 107764153057348) (lf 106501) (lf 106501)) (node (lf 106114751766673) (lf 846764696245076000) (lf 106114751766673) (lf 106114751766673)) (lf 16712081577) (lf 1135001672419401772)) (node (node (lf 12416458905) (lf 87969520418824) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 990895278289190972) (lf 68723570860077) (lf 68723570860077)) (lf 16980599019) (lf 810731500642664472)) (node (node (lf 104464343359642) (lf 738667310071709708) (lf 104464343359642) (lf 104464343359642)) (lf 15302492357) (lf 3424537) (lf 9298113881832055013440)) (node (node (lf 12416589993) (lf 103362683437070) (lf 12416589993) (lf 12416589993)) (lf 2056411) (lf 3293515) (lf 84669777731610))) (node (node (node (lf 1206988890263601156) (lf 120958292590684) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1532083) (lf 1062937481580478496) (lf 1532083) (lf 1532083)) (lf 139104396091565) (lf 837755302262030364)) (node (node (lf 18143888236557) (lf 990895278289027080) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401632412) (lf 990899678751719492) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 139104664527069) (lf 9298023790048298139676)) (node (node (lf 106113677910169) (lf 882782498147827724) (lf 106113677910169) (lf 106113677910169)) (lf 14832738501) (lf 3178789) (lf 120952453488648)) (node (node (lf 33538124849165) (lf 6051252716781923729434) (lf 33538124849165) (lf 33538124849165)) (lf 9298167940976811344076) (lf 3342685) (lf 87968312614944))) (node (node (node (lf 11812348044) (lf 1062926485121237000) (lf 11812348044) (lf 11812348044)) (node (lf 1564857) (lf 882795695508586532) (lf 1564857) (lf 1564857)) (lf 2056437) (lf 864785696119324716)) (node (node (lf 6241361933) (lf 129749754937352) (lf 6241361933) (lf 6241361933)) (lf 17114325167) (lf 70927023808609) (lf 9372062967922403770396)) (node (node (lf 55528088969251) (lf 846761396367736846) (lf 55528088969251) (lf 55528088969251)) (lf 5704933395) (lf 3473717) (lf 1062947927746248716)) (node (node (lf 97318390243469) (lf 8117360110635189665818) (lf 97318390243469) (lf 97318390243469)) (lf 1585320401323032608) (lf 3211631) (lf 90167940333604))) (node (node (node (lf 5704687645) (lf 792718200033984520) (lf 5704687645) (lf 5704687645)) (node (lf 12416524441) (lf 882802291370393648) (lf 12416524441) (lf 12416524441)) (lf 16980549813) (lf 1144019868133081152)) (node (node (lf 8117414157133615939724) (lf 6936669403027247153164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7121298999747529801888) (lf 3195149) (lf 8412526040109193527340)) (node (node (lf 125356406571173) (lf 882795691481792526) (lf 125356406571173) (lf 125356406571173)) (lf 188024407908434) (lf 3408193) (lf 129754385448974)) (node (node (lf 11142328850567662002214) (lf 84670985928730) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16443613413) (lf 3219847) (lf 990895278289027123)))) (node (node (node (node (lf 565253) (lf 129749620490291) (lf 565253) (lf 565253)) (node (lf 7084346957107568115856) (lf 882793493264105504) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449960547) (lf 774702708455473176)) (node (node (lf 85231410240267290920763402) (lf 990882084149297160) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 95509714830349899516968988) (lf 8707854098070271393852) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16846119099) (lf 7084306414808068325404)) (node (node (lf 35736342749209) (lf 7231916387398939181068) (lf 35736342749209) (lf 35736342749209)) (lf 180325276262468) (lf 3244315) (lf 1135039062794535012)) (node (node (lf 12483674284) (lf 107759522054158) (lf 12483674284) (lf 12483674284)) (lf 1810525) (lf 3244369) (lf 806241101060374560))) (node (node (node (lf 94568470151309) (lf 8590835763) (lf 94568470151309) (lf 94568470151309)) (node (lf 103916265447589) (lf 8117360116132747804708) (lf 103916265447589) (lf 103916265447589)) (lf 8855504637150434525356) (lf 131951865495580)) (node (node (lf 4093878299) (lf 107757508788232) (lf 4093878299) (lf 4093878299)) (node (lf 8523358271) (lf 1062970465587003472) (lf 8523358271) (lf 8523358271)) (lf 1139548161054703836) (lf 1080980469271134236)) (node (node (lf 106113677861009) (lf 882782501369053196) (lf 106113677861009) (lf 106113677861009)) (lf 14832738445) (lf 3309861) (lf 12013387784)) (node (node (lf 11068532865974057410596) (lf 720660608143589402) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 9298154428528259072156) (lf 3514795) (lf 806241101328810020))) (node (node (node (lf 221203) (lf 87963077820424) (lf 221203) (lf 221203)) (node (lf 3825639449) (lf 90168544067620) (lf 3825639449) (lf 3825639449)) (lf 137455329755314) (lf 1135001673762045996)) (node (node (lf 103914654638235) (lf 720652908340822028) (lf 103914654638235) (lf 103914654638235)) (lf 35738221944865) (lf 3162371) (lf 8412526032412612132894)) (node (node (lf 55528357437477) (lf 1062934181702746126) (lf 55528357437477) (lf 55528357437477)) (lf 1744981) (lf 3473719) (lf 98416625664014)) (node (node (lf 130304007577741) (lf 8117414153830718210074) (lf 130304007577741) (lf 130304007577741)) (lf 15101304993) (lf 3482023) (lf 882803945067020336))) (node (node (node (lf 10182981059645553131524) (lf 990876586591076360) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12819341499) (lf 96764405874736) (lf 12819341499) (lf 12819341499)) (lf 991351) (lf 136349106503752)) (node (node (lf 18144022454287) (lf 8707556834106585333772) (lf 18144022454287) (lf 18144022454287)) (lf 869299194036617376) (lf 3326221) (lf 864785691287486508)) (node (node (lf 3154436131) (lf 90168543707150) (lf 3154436131) (lf 3154436131)) (lf 15034122392) (lf 3178821) (lf 720660606197432346)) (node (node (lf 26941189365801) (lf 7231862355198526914592) (lf 26941189365801) (lf 26941189365801)) (lf 16443547813) (lf 3383707) (lf 1062952874139287612))))) (node (node (node (node (node (lf 286739) (lf 103366106546236) (lf 286739) (lf 286739)) (node (lf 1369129474381414440) (lf 7231916398394055458848) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1974501) (lf 116557896908867)) (node (node (lf 1253401) (lf 792721498568917000) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 1062946277673500720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2040053) (lf 702645109585575960)) (node (node (lf 34636696870927) (lf 7231844329804901122060) (lf 34636696870927) (lf 34636696870927)) (lf 1613893) (lf 3293455) (lf 864790090273521716)) (node (node (lf 31338833158153) (lf 96764405612558) (lf 31338833158153) (lf 31338833158153)) (lf 6241869907) (lf 3342661) (lf 846761396367941658))) (node (node (node (lf 1188989886728839172) (lf 8590590003) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 8855301943827363070096) (lf 990879885126402080) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 59930565189677) (lf 131951597060120)) (node (node (lf 102265185861787) (lf 96762392346632) (lf 102265185861787) (lf 102265185861787)) (node (lf 103916399599773) (lf 103362683846716) (lf 103916399599773) (lf 103916399599773)) (lf 70926889361469) (lf 8412526031313100505116)) (node (node (lf 10625612834976808796184) (lf 792710508821479436) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 876611) (lf 3211553) (lf 98417028366344)) (node (node (lf 1417261) (lf 8590589966) (lf 1417261) (lf 1417261)) (lf 68725987057693) (lf 3424599) (lf 882793495881351200))) (node (node (node (lf 1215997190170861578) (lf 720652908340805640) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1098981675319574692) (lf 8707709969688055742500) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1648386740300103726) (lf 1026907586123563038)) (node (node (lf 2214830093) (lf 120952453726216) (lf 2214830093) (lf 2214830093)) (node (lf 12953575599) (lf 8590835792) (lf 12953575599) (lf 12953575599)) (lf 1139544861982818492) (lf 9150593952646429409308)) (node (node (lf 8265006124671624741008) (lf 8707854071681992327180) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7449731087) (lf 3391789) (lf 806234502648332300)) (node (node (lf 12684992677) (lf 6936714446720102334490) (lf 12684992677) (lf 12684992677)) (lf 17047486622) (lf 3178861) (lf 90167940087844))) (node (node (node (lf 1946361875) (lf 5368823816) (lf 1946361875) (lf 1946361875)) (node (lf 3825541145) (lf 8117414165925346115632) (lf 3825541145) (lf 3825541145)) (lf 8389566549) (lf 131953476108340)) (node (node (lf 103914654638221) (lf 76971182768140) (lf 103914654638221) (lf 103914654638221)) (lf 96718788228421268288241696) (lf 3383707) (lf 1080962877890134056)) (node (node (lf 88255274378863047984037892) (lf 882793492458504206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295916741) (lf 3473723) (lf 103366105989134)) (node (node (lf 1433647) (lf 8117450182627737239578) (lf 1433647) (lf 1433647)) (lf 59930162520133) (lf 3506547) (lf 96764405637168)))) (node (node (node (node (lf 73733) (lf 1062957276212330564) (lf 73733) (lf 73733)) (node (lf 106114751783057) (lf 792721502729797664) (lf 106114751783057) (lf 106114751783057)) (lf 1974441) (lf 774704902311346204)) (node (node (lf 3825410057) (lf 990879885126008840) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504365) (lf 8707746011679214305340) (lf 33539064504365) (lf 33539064504365)) (lf 8389615675) (lf 1080950782188306456)) (node (node (lf 10805829787) (lf 720652913575460876) (lf 10805829787) (lf 10805829787)) (lf 11953940565910645915652) (lf 3227925) (lf 1135039059573309492)) (node (node (lf 101716705222821) (lf 990895278289027086) (lf 101716705222821) (lf 101716705222821)) (lf 16846135515) (lf 3195211) (lf 98416626106394))) (node (node (node (lf 221195) (lf 120953661784115) (lf 221195) (lf 221195)) (node (lf 417827) (lf 8707854082677108604960) (lf 417827) (lf 417827)) (lf 1639378441399517228) (lf 756690508969213980)) (node (node (lf 119859250970779) (lf 96765613572104) (lf 119859250970779) (lf 119859250970779)) (node (lf 7084401006900703232156) (lf 107760730112068) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 114852675792889672658288700) (lf 9150422815860589019164)) (node (node (lf 88521357631633) (lf 8707709956493916209164) (lf 88521357631633) (lf 88521357631633)) (lf 1925325) (lf 3391779) (lf 103366105989128)) (node (node (lf 33538393350157) (lf 129749754937358) (lf 33538393350157) (lf 33538393350157)) (lf 12839492374438441811996) (lf 3244381) (lf 1062937480237834272))) (node (node (node (lf 97317584773261) (lf 882782497342062600) (lf 97317584773261) (lf 97317584773261)) (node (lf 974887) (lf 8117450188125295378468) (lf 974887) (lf 974887)) (lf 16175177905) (lf 864783497096069160)) (node (node (lf 51129505521677) (lf 1062970465587003400) (lf 51129505521677) (lf 51129505521677)) (lf 12819325087) (lf 70927023841401) (lf 9371972895929856196636)) (node (node (lf 1351717) (lf 720660604922314766) (lf 1351717) (lf 1351717)) (lf 184724396580942) (lf 3244337) (lf 98415686582284)) (node (node (lf 15906349229) (lf 6936768489915630878746) (lf 15906349229) (lf 15906349229)) (lf 53332555735073) (lf 3309933) (lf 1062947929356861476))) (node (node (node (lf 3557007385) (lf 8590049288) (lf 3557007385) (lf 3557007385)) (node (lf 12416622745) (lf 882802289357127728) (lf 12416622745) (lf 12416622745)) (lf 16712114357) (lf 105562780532800)) (node (node (lf 846764701413228684) (lf 76974403993612) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557171377) (lf 3260681) (lf 6641611587432091074604)) (node (node (lf 98967590600869) (lf 87968312459278) (lf 98967590600869) (lf 98967590600869)) (lf 16443416773) (lf 3326269) (lf 12013142030)) (node (node (lf 61026184060943) (lf 990876586591518746) (lf 61026184060943) (lf 61026184060943)) (lf 59930162274341) (lf 3408249) (lf 96765614153776)))) (node (node (node (node (lf 2483134469) (lf 120952453726259) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607917) (lf 8117414157129253093408) (lf 132504104607917) (lf 132504104607917)) (lf 136355549839528) (lf 131956428505155)) (node (node (lf 12349341849) (lf 846766893925957640) (lf 12349341849) (lf 12349341849)) (node (lf 68723839311925) (lf 1062952873400860732) (lf 68723839311925) (lf 68723839311925)) (lf 16980598971) (lf 1080966175351324696)) (node (node (lf 1318945) (lf 8117306059743079727116) (lf 1318945) (lf 1318945)) (lf 15302557893) (lf 3473689) (lf 1135039060378615872)) (node (node (lf 101166882300068) (lf 107757508788238) (lf 101166882300068) (lf 101166882300068)) (lf 1794203) (lf 3342667) (lf 98416626352154))) (node (node (node (lf 1206988891270258698) (lf 129749754937395) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1482805) (lf 87969521057824) (lf 1482805) (lf 1482805)) (lf 139104127590573) (lf 864776900026302492)) (node (node (lf 33537319477275) (lf 1062952873400696840) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808193998979228) (lf 1062957271581818948) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 139104664527037) (lf 131951864905756)) (node (node (lf 88521223381137) (lf 8117450174931155845132) (lf 88521223381137) (lf 88521223381137)) (lf 15906480325) (lf 3195173) (lf 120958292295688)) (node (node (lf 59927477723173) (lf 6493974574551758274586) (lf 59927477723173) (lf 59927477723173)) (lf 8265136760400524181660) (lf 3318163) (lf 98417029005344))) (node (node (node (lf 96767761850508) (lf 76973196017672) (lf 96767761850508) (lf 96767761850508)) (node (lf 1564851) (lf 990882084149657636) (lf 1564851) (lf 1564851)) (lf 2007219) (lf 94567664255020)) (node (node (lf 6241624093) (lf 129750962896904) (lf 6241624093) (lf 6241624093)) (lf 17114325151) (lf 70927023808577) (lf 9372080982320913285148)) (node (node (lf 55528357404707) (lf 882790193923571726) (lf 55528357404707) (lf 55528357404707)) (lf 102157552558725185994768402) (lf 3359031) (lf 76973196337164)) (node (node (lf 130304007577765) (lf 792718205402873882) (lf 130304007577765) (lf 130304007577765)) (lf 1585337444088905760) (lf 3285391) (lf 98417297588260))) (node (node (node (lf 10182836931263069306884) (lf 846761396367736840) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1531963) (lf 882802292578353200) (lf 1531963) (lf 1531963)) (lf 16443547861) (lf 9664381000)) (node (node (lf 990895282651873420) (lf 7231817308207136849932) (lf 990895282651873420) (lf 990895282651873420)) (lf 869299194305118384) (lf 3244301) (lf 9297969755648862617644)) (node (node (lf 1026919682631073957) (lf 90165322481678) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 188024407908374) (lf 3440961) (lf 7382392846)) (node (node (lf 12819243183) (lf 8707854079378573721626) (lf 12819243183) (lf 12819243183)) (lf 15906676933) (lf 3416479) (lf 990895284127760444)))) (node (node (node (node (lf 4630814725) (lf 129754385449040) (lf 4630814725) (lf 4630814725)) (node (lf 8855301943827497320616) (lf 8117450185926272122912) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16846266603) (lf 810731505474502680)) (node (node (lf 85232590831888008332066826) (lf 90167335747592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557187765) (lf 990895279497248828) (lf 106115557187765) (lf 106115557187765)) (lf 2072701) (lf 8264898035527627112476)) (node (node (lf 53328528793625) (lf 792710505600253964) (lf 53328528793625) (lf 53328528793625)) (lf 745551) (lf 3277083) (lf 103366106472508)) (node (node (lf 15704899756) (lf 107760730013710) (lf 15704899756) (lf 15704899756)) (lf 68725987057755) (lf 3260753) (lf 792721503333777440))) (node (node (node (lf 112160656195725) (lf 12013535342) (lf 112160656195725) (lf 112160656195725)) (node (lf 846777897163571364) (lf 792723702961012772) (lf 846777897163571364) (lf 846777897163571364)) (lf 9298240007368015970476) (lf 1116978479159509020)) (node (node (lf 6241361947) (lf 990899676335603720) (lf 6241361947) (lf 6241361947)) (node (lf 4228341791) (lf 120953661784144) (lf 4228341791) (lf 4228341791)) (lf 1139548161054703804) (lf 9150539909450900865052)) (node (node (lf 123708011454617) (lf 990868890010124300) (lf 123708011454617) (lf 123708011454617)) (lf 15906480269) (lf 3326245) (lf 12013535240)) (node (node (lf 11879686309) (lf 8117288053041151606810) (lf 11879686309) (lf 11879686309)) (lf 9298167940976408625308) (lf 3375461) (lf 846775147242684452))) (node (node (node (lf 679955) (lf 90162369511432) (lf 679955) (lf 679955)) (node (lf 8120639541) (lf 8707854084876131860516) (lf 8120639541) (lf 8120639541)) (lf 8121131109) (lf 864786795630952494)) (node (node (lf 121506840682651) (lf 738667307118739468) (lf 121506840682651) (lf 121506840682651)) (lf 70922862567473) (lf 3195139) (lf 9298113863140357341214)) (node (node (lf 55528894308389) (lf 84669777526798) (lf 55528894308389) (lf 55528894308389)) (lf 51132995625029) (lf 3506487) (lf 98417028366350)) (node (node (lf 103915460010125) (lf 8707709964190497603610) (lf 103915460010125) (lf 103915460010125)) (lf 1843361) (lf 3359091) (lf 96762392371248))) (node (node (node (lf 10182981059645553180676) (lf 1062934181702746120) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12685107355) (lf 96765613834288) (lf 12685107355) (lf 12685107355)) (lf 1040503) (lf 138548129792072)) (node (node (lf 34636831121435) (lf 693631315811188748) (lf 34636831121435) (lf 34636831121435)) (lf 869298094524989600) (lf 3162383) (lf 9298023798844391161900)) (node (node (lf 1384489) (lf 846773490995822606) (lf 1384489) (lf 1384489)) (lf 16644735128) (lf 3195205) (lf 806232304564568090)) (node (node (lf 35737416622121) (lf 738678305187987488) (lf 35737416622121) (lf 35737416622121)) (lf 15369543845) (lf 3408255) (lf 103361475477555))))) (node (node (node (node (node (lf 548883) (lf 103362683920444) (lf 548883) (lf 548883)) (node (lf 106114751783085) (lf 792721500716531744) (lf 106114751783085) (lf 106114751783085)) (lf 2040037) (lf 9664380995)) (node (node (lf 1677910025) (lf 846764694902669320) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 96765614080048) (lf 1548349) (lf 1548349)) (lf 2039993) (lf 6346391613663047041048)) (node (node (lf 10551816850933027127318) (lf 720652911562194956) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 55531042054213) (lf 3326223) (lf 1008905279020531764)) (node (node (lf 31339370061833) (lf 96765613572110) (lf 31339370061833) (lf 31339370061833)) (lf 6241869851) (lf 3375433) (lf 846775146571595802))) (node (node (node (lf 1188989886728962057) (lf 12013535312) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1466419) (lf 1062937480238071840) (lf 1466419) (lf 1466419)) (lf 68726792429613) (lf 1116976280136253464)) (node (node (lf 119857371906203) (lf 990888681219162120) (lf 119857371906203) (lf 119857371906203)) (node (lf 139100906021021) (lf 990899676335702084) (lf 139100906021021) (lf 139100906021021)) (lf 68727329366109) (lf 9297969746852769595420)) (node (node (lf 10625756950164884652056) (lf 7231970430594467725324) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 876635) (lf 3277089) (lf 98417296834568)) (node (node (lf 33538393350181) (lf 1062970465587003406) (lf 33538393350181) (lf 33538393350181)) (lf 12839366271999406669852) (lf 3490135) (lf 98417028759584))) (node (node (node (lf 1216014782356905994) (lf 738667307118723080) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 466995) (lf 846766897281597476) (lf 466995) (lf 466995)) (lf 1648378493627121710) (lf 774711504548495400)) (node (node (lf 4093911069) (lf 129749620490248) (lf 4093911069) (lf 4093911069)) (node (lf 12953575583) (lf 1062970465721352284) (lf 12953575583) (lf 12953575583)) (lf 2089087) (lf 9298167905236374257692)) (node (node (lf 8265006124671490523280) (lf 990868891218182156) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1513262256791076936) (lf 3440943) (lf 806241099718197260)) (node (node (lf 11611185293) (lf 7231862351899992031258) (lf 11611185293) (lf 11611185293)) (lf 17047437470) (lf 3195245) (lf 990882084149420068))) (node (node (node (lf 5704458259) (lf 120952453185544) (lf 5704458259) (lf 5704458259)) (node (lf 8120639529) (lf 8707709976285125509168) (lf 8120639529) (lf 8120639529)) (lf 8389566517) (lf 1135006071808557108)) (node (node (lf 121506840682637) (lf 990868890009583628) (lf 121506840682637) (lf 121506840682637)) (lf 106115691421873) (lf 3178761) (lf 7084387486198430908456)) (node (node (lf 88255274414894044026257412) (lf 87966299193358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 121510330785989) (lf 3522875) (lf 103362079457294)) (node (node (lf 61026184060967) (lf 8707745992987516633114) (lf 61026184060967) (lf 61026184060967)) (lf 59930162520101) (lf 3539315) (lf 98418102747184)))) (node (node (node (node (lf 2483101701) (lf 107759522054195) (lf 2483101701) (lf 2483101701)) (node (lf 132504104607919) (lf 792721503937757216) (lf 132504104607919) (lf 132504104607919)) (lf 2039977) (lf 774711499381112872)) (node (node (lf 31338296188937) (lf 1062937480237678600) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064504349) (lf 882808888440160316) (lf 33539064504349) (lf 33539064504349)) (lf 8523833403) (lf 8412490000317058220056)) (node (node (lf 12819112095) (lf 720652914783420428) (lf 12819112095) (lf 12819112095)) (lf 125358554316997) (lf 3277077) (lf 1080989267377553466)) (node (node (lf 11879653541) (lf 1062952873400696846) (lf 11879653541) (lf 11879653541)) (lf 14832853147) (lf 3244363) (lf 990890334647713818))) (node (node (node (lf 1155085) (lf 120958292443228) (lf 1155085) (lf 1155085)) (node (lf 417811) (lf 990879886334459936) (lf 417811) (lf 417811)) (lf 13429788191944845590572) (lf 774704907478728732)) (node (node (lf 1286173) (lf 882808885621522440) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697964) (lf 8707854102468317904964) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 139105067180253) (lf 9297996768450533867548)) (node (node (lf 106113677910173) (lf 846753703142064140) (lf 106113677910173) (lf 106113677910173)) (lf 1925339) (lf 3457315) (lf 107764152565768)) (node (node (lf 59927477755949) (lf 129750962896910) (lf 59927477755949) (lf 59927477755949)) (lf 121510330736797) (lf 3277149) (lf 1062947929088426016))) (node (node (node (lf 96767761850508) (lf 76971182751752) (lf 96767761850508) (lf 96767761850508)) (node (lf 93696104730989123072213014) (lf 8707745998485074772004) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16175169712) (lf 810742500590780460)) (node (node (lf 51131384602653) (lf 120953661784072) (lf 51131384602653) (lf 51131384602653)) (lf 17114325179) (lf 70927023841377) (lf 1135039057962696732)) (node (node (lf 24741763391523) (lf 738675003700232206) (lf 24741763391523) (lf 24741763391523)) (lf 184724396580936) (lf 3309873) (lf 990868890009886732)) (node (node (lf 15906218125) (lf 7231916395095520575514) (lf 15906218125) (lf 15906218125)) (lf 70925010313249) (lf 3342701) (lf 90167335870500))) (node (node (node (lf 5704491033) (lf 720660604922314760) (lf 5704491033) (lf 5704491033)) (node (lf 16711622837) (lf 8117450194722365145136) (lf 16711622837) (lf 16711622837)) (lf 16980549861) (lf 1026926277821235264)) (node (node (lf 990879889489084556) (lf 5903651734897633214476) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115557105825) (lf 3326217) (lf 6862999537914772619308)) (node (node (lf 125355869667493) (lf 87969520418830) (lf 125355869667493) (lf 125355869667493)) (lf 134705007206597) (lf 3350935) (lf 120952453488654)) (node (node (lf 61026049777679) (lf 1062934181703188506) (lf 61026049777679) (lf 61026049777679)) (lf 13134604257418382426148) (lf 3449251) (lf 882808893070671932)))) (node (node (node (node (lf 4630618117) (lf 120958292295760) (lf 4630618117) (lf 4630618117)) (node (lf 132503030833297) (lf 8707709967489032486944) (lf 132503030833297) (lf 132503030833297)) (lf 1925227) (lf 702645114417414168)) (node (node (lf 1269787) (lf 882795691481792520) (lf 1269787) (lf 1269787)) (node (lf 95507501207548606221221916) (lf 103361475641404) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 17114816731) (lf 1135039057694261272)) (node (node (lf 18144022470681) (lf 738667312084975628) (lf 18144022470681) (lf 18144022470681)) (lf 125358554316997) (lf 3162395) (lf 1144046259633373248)) (node (node (lf 15772016813) (lf 990899676335603726) (lf 15772016813) (lf 15772016813)) (lf 14698569883) (lf 3178833) (lf 806234503990509600))) (node (node (node (lf 9887652997285959254020) (lf 129754385465452) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4094074917) (lf 7231916400593078714404) (lf 4094074917) (lf 4094074917)) (lf 9298240007368016167116) (lf 954848892573876252)) (node (node (lf 51129505521691) (lf 103361475477512) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564735) (lf 1062957272789778500) (lf 1564735) (lf 1564735)) (lf 139104664395965) (lf 8265096193911231774748)) (node (node (lf 106113677893785) (lf 8707745985290935238668) (lf 106113677893785) (lf 106113677893785)) (lf 13758931085) (lf 3227941) (lf 129754385448968)) (node (node (lf 59926403915789) (lf 6936696432321592819738) (lf 59926403915789) (lf 59926403915789)) (lf 9298167940976811344028) (lf 3375457) (lf 87968917078048))) (node (node (node (lf 11812470929) (lf 76974403977224) (lf 11812470929) (lf 11812470929)) (node (lf 12752191666) (lf 1062939679261327396) (lf 12752191666) (lf 12752191666)) (lf 2056403) (lf 1026915282704957484)) (node (node (lf 51131384569869) (lf 8590835720) (lf 51131384569869) (lf 51131384569869)) (lf 1581121) (lf 70926889590881) (lf 8412471989217083588638)) (node (node (lf 55528894275619) (lf 84667764260878) (lf 55528894275619) (lf 55528894275619)) (lf 14698586323) (lf 3408183) (lf 98415686828044)) (node (node (lf 103915728511117) (lf 7231970438291049119770) (lf 103915728511117) (lf 103915728511117)) (lf 1585337444088807456) (lf 3309935) (lf 846773490995847216))) (node (node (node (lf 10182981046451145162756) (lf 882790193923571720) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11585104751533025091634) (lf 990888681219424304) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 16443547829) (lf 123154966773832)) (node (node (lf 990895282853224588) (lf 693631313797922828) (lf 990895282853224588) (lf 990895282853224588)) (lf 869299194305118368) (lf 3260685) (lf 7084387488397454164012)) (node (node (lf 2751782947) (lf 990882084149297166) (lf 2751782947) (lf 2751782947)) (lf 15101239449) (lf 3522881) (lf 12013387790)) (node (node (lf 12752126127) (lf 990876587799576602) (lf 12752126127) (lf 12752126127)) (lf 15906676901) (lf 3539325) (lf 1062952873400696883)))) (node (node (node (node (lf 40134926082057) (lf 129750358917200) (lf 40134926082057) (lf 40134926082057)) (node (lf 8855234388183685070992) (lf 8707745996286051516448) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1941739) (lf 837753103238774808)) (node (node (lf 85232590957989897477251082) (lf 90168543707144) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139101174472891) (lf 990895280705208380) (lf 139101174472891) (lf 139101174472891)) (lf 68727732019293) (lf 774704902646890524)) (node (node (lf 35736342732825) (lf 8117360102938608271372) (lf 35736342732825) (lf 35736342732825)) (lf 876623) (lf 3326235) (lf 98415686025224)) (node (node (lf 128655344124076) (lf 120952453726222) (lf 128655344124076) (lf 128655344124076)) (lf 68725718605909) (lf 3293521) (lf 846775146974248992))) (node (node (node (lf 112161729937549) (lf 8590909550) (lf 112161729937549) (lf 112161729937549)) (node (lf 9002857885867424759972) (lf 7231970443788607258660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9298226494919463764140) (lf 1134992877669023772)) (node (node (lf 33537051025421) (lf 1062957271447273480) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 120954869743696) (lf 8523341883) (lf 8523341883)) (lf 1139548161054572732) (lf 9298113862040845713436)) (node (node (lf 8264866511433774596240) (lf 1062926485121794060) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1062970472097415308) (lf 3375401) (lf 98415686041612)) (node (node (lf 12685025453) (lf 8707583863400931000346) (lf 12685025453) (lf 12685025453)) (lf 17047486682) (lf 3391845) (lf 882803944261713956))) (node (node (node (lf 1812127763) (lf 96760244584456) (lf 1812127763) (lf 1812127763)) (node (lf 4362543145) (lf 990882085357715492) (lf 4362543145) (lf 4362543145)) (lf 8121131093) (lf 131953073455150)) (node (node (lf 103914386186381) (lf 792710503452491788) (lf 103914386186381) (lf 103914386186381)) (lf 70922862567457) (lf 3227907) (lf 6641602578033813061672)) (node (node (lf 55528894341157) (lf 738678302235164686) (lf 55528894341157) (lf 55528894341157)) (lf 6241820741) (lf 3522871) (lf 98417296834574)) (node (node (lf 130304812884133) (lf 846761399723458586) (lf 130304812884133) (lf 130304812884133)) (lf 15101304993) (lf 3391859) (lf 98418102501424))) (node (node (node (lf 2080579607) (lf 84669777526792) (lf 2080579607) (lf 2080579607)) (node (lf 16845873339) (lf 8707854091473201627184) (lf 16845873339) (lf 16845873339)) (lf 974935) (lf 139647641436232)) (node (node (lf 18144022421519) (lf 6051252709085342334988) (lf 18144022421519) (lf 18144022421519)) (lf 565315) (lf 3211535) (lf 9371810775139363586092)) (node (node (lf 22542605918217) (lf 882802288551657486) (lf 22542605918217) (lf 22542605918217)) (lf 16644833432) (lf 3227973) (lf 720660610760835098)) (node (node (lf 35737416605737) (lf 8117306070738196004896) (lf 35737416605737) (lf 35737416605737)) (lf 130307497435301) (lf 3441023) (lf 103366106398780))))))
set_option maxRecDepth 524288 in
private def p24396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac0234031805200c201ac029006900de01480368a5b15e429645678af2159a2c7c5ef0b1d14c62f785308adf17bc2e044e38ade138a2b6c56f0ad914f62b7853c8a3f15bc28f45118ade1442283c56f0a0d15762f9855c801317cc00445358be614d22d3c5bb0b4d052e2ed814a8b6b17d42ef44dd8bea13722d1c5f50b7d15862fa85608a8b17d42a2452b8bf614aa2b5c5b50ad5137e2f484de8ab317c42ac44db8be2136a2c9c5f10ba111462f384508b231794228458f8bc211422c6c5e308a10d562d1835486531644194458b8b1e0ca22aec58d0651156e2c983288ab3162c194424f8aba093a2abc55b049d14c62ac824e8a5f155c127414b8a5e052a295c52b029514b6298814a89bb14b40a5400989ba0022271c4e30011137e26f800889b7136c0044241846209025abc1c90d350e065318381160224a22e6c35b076913f60148b5689f706f40ce438194c6262c1c08bc4898315f42744381952a2f6405788b117be2a2417f838f00160f7c1c08a41036e0fb401984f909f616d42b785cd0b0a2f4a1c0cbd9015e22c40058029070200cc27885f109fa011c07c84c097cb06f40b74bcb85fe2f2a1c0c18f07012f6e23984bc870306941ef87f102de05b41fd8241090e024c1c0836317b6116c21081a097972f2c1844be387c62f860c7816e97bf0e3c5eec3df16e52f164c58bc517b116ae1c685aa97a70c34218835b17a52f6e3f881a502da05bc23b828308b52dce1998b7297b3004c014803109e217c427e804717af03e45eac38907b60f025e9c49d076d175e2da85d697a306f40ba43f987f2116a5e7c33306d20c5a5e6c15100e92f2e03780229787013419d8bc289c3005c0db83ed09c12f2624a81a0978f00ac27484ff0046011c04280f9027d2f1605c89d8978707040204b01809a0cec5804bc187da18e25dfcb550046099458745478666013458041f3849e15642f7854703e52ef657d842a89df15bc2774bbb81ba13025dcc333176f0da41884bb58322095a2d5c38b08b5157e12785790abd14662f985188aab15542d54bb39766240c47980b712552ece5d980b3019a276a5d9ca15018226da5d8c4e909e717cc2794baf8fea095a5d6ca8b09422a42567c08b004517561198ace8b5f16bc2ea85809757128c5b14ba9895210b2578caf104052e9e1388094850b08cc1668284974b2e9406580b5019e23e25d2cba501ae030c4774ba5921202fc4de4ba3879e0ea25d0c23305092e7e25184a91355145e28b80770be214225cec2db04052e6e0e38af89733071c0d04b97828604fc13882f4972b0f3c54c4b9389422a622efc5df08a12d7e5af86b294570b745154b9187c610aa5c7c3a7171b2db42cc45c78b8e17cc2cc450b8be6142a2c4c5ef0b112e2e03d850d8bd214325c4c5170be215ea2d2c5ef0b492e1e210845a964f0e245934b858b4214a62b78528970709d40d14b8180b601d25bfc27503412df61ca80a896f7071c0ce4b79865e068a5bbc35b07552dd61ca80ac8ad317542b44b1b8ade13ea190c321063a2c6a5b9c36907692dc60e3804296df022c09245278baa149a5b6c5f30b552dae0e3816c96d3033c1d44b67866e2d961fe831296c7002c5ad4b61872a029a5afc6fd007219c25aec00b00652d6e18f8b4c96b303a40a34b57806613c42f8851701722c6a5aac00b00492d4e13e80a8962f02cc59c805b162d14762ea851c96a325a40868958969f07140b74b4d968e00ca5a5c4a90372035c2168ad300692d2659a85b0968f2b4c2164b45830605825a1c49d0859153e2da854e968316842d98349167f0c741d34b15802e2c5259ec33d00852cee19c8ae6967300a400980c500612cde009803715a610aa59ac5b50b992cce19b804296630cbc1e04b2f846209b41204b2d80462cae27e85f109cd2ca648080c114112c9e1ed83b88b2b16541944b258afa1662584c4fb0ade1682275c5e909d517e658485f8964713fc590c5f30b8d2c7e06689d2963b17ec2fc4b1b80b6027258cc5f7006515f62f9857c962f027456b84f0962b00c418485f789f615bc2c245778aee15e42fb4b13818221ba588c36308b52c3e0c48adf849e2b7c29f4b0d81aa23e2585c0bd13710aae11882ab04d211cc1204b098bf617aa2a1c5db0a852c1e23784be848b08c412245ed846209a412045158a2a17b2582c2d50225177605e88ee8aab17cc292455188e612fa289c5ef0a25139627285dd08a114562fa8550891b13942aa824e831709940c580910a86176c28a423f846208fa121c231048509de246822b04ed2c0e0ad818889231244265469b883e0672287c0770b0213162ea850e89830e3c053423d846208f217ec4c508a61302147c69b0dc60a3c37342f985fa094c17c4b0181ce00f257fc1e115fb0cf401f4afb8b9215fe2f4857e86eb11fc1ba4af9866e00fa57bc1d3007d2bd619783be95e700540d4803304022bc627985f30a95138601984f509c215fc1854aef84d20bda576c4f715d717542d74ae985fe0fb400e830a95cf107c1984ae5839e10ea29dc5b50a752b8e1c8845a95c307b40244033805200ca024c02b00912b7e2fd855495bb022c0934adb89e22b662f884fc95af17c428b4ad58a3217cc27f4ad38b9a16d427c4ad189ea14de2f48536959f0b3c24c8284959b0cdc1894acb8326095a240c47b0901) (q (ReplayFast.packedGroup 6 0x12642654bed80da284c4948c7f152603342f884f115b2276407d8bec990b0e1c07d8c1b0139320e09385270a0532061fa830e98ff24a40368a13167213c456c838907b20f0463ec0f917db2fb40234c7b81f60c86190804698f3016c03b4c7798de13fa63ac04715b600c2639c419085531c620c842898c7318c0184c6f89e62ce2636c4f509d62b3a2f9c33d18d902861fa8acc80db17cc03680a1067a010c03681cf0be5078619e81e1008531b60e7804298d70cf402681db008131a62fb85f498cf131427b4c65835200ca631c5f70615318620e845a98a711dc1224c4d883a3092615c335066117ce494898b18a62a4c6268a630be630aa62fc33507ea0c4a626ca93189a17ce27f84f30be531761cc82830155313654b8c4d00d9311e17f8c4698b7056c01244bf892a12fa62cc17d0049315e0e1843a98a30cd46284c5598522cac0104c5380da0ce405087f107be0e241da83b906c60dac257845a98a30ffc189426f84de0902627cb5d17622d52626c345189701240f28b11883e070c0ce43f386720fcc2d583b9076a12bc5884c4981723002623c0d306be16ea622c1a916ba2b6c5704c4387fe2f3a620c1cf007d30fe1888c3906610d5e1ab839308b530f60428c3b86be01da5e0c41f038618da050cbc101ce2a4c06c806d015e262c0e780a098730e4c6124c3788f20902618c04d03b62be25e0c8b1125201b461881c314c62f04057800b006e13c456c8c2b131530d624e8436986330c44944c3383062bca618ca9700da107c5e080af1162002c01b84f115b2262c1a28c2f98320122616c3f308b52f065e080d901ce2a4c0d280af13160286036841f13b20e1c61680a114c530b619e804d007d02860508c2b952e30a61a28ae08143016c27f851916fe02825e0cbc11315309e1358240984b0d941b6845a98470e1c0504bc192522a5c1a28bc09843161460fcb1b00612f06036841f034a02bc5e08c1983ca067260bc15b0615301622683f708752fce0f28b5697bf0b2c5d04bc18bbe17c231bc335089a0fd421d45c186be0c22270c63702c90e060e9803a860b0bf432d406d8b8201b20b2c05b017a0272036c98b152a0e0407c804709fe00ac5e08c1700da2a2417f855d08322a5a036c38101f2138449483051162013453180470a0213ac27f85350a3204b45e08c17066e2dc45f98a410306003c010831307c605a40b2800500da02745ef430587022f0407c84e1125230644588bf915122a5401d81a50382071c5318a41008e060c1f68c05060930661c08bc1182e03e42708929183214742818c1d81f2011a60dc51d0a06011a60cc0af01b230044ec4c17870e2f7a5e0c38101f213844948a9515260cec07388b117822a240088b7114820fb460c804d008e298c27f850117e6060c60b4c1986762dc45208011008206940e08a630306011c27f8501182f14d42be84eb02d20c340388020978313844948bb786762eda182ca950c5e071c5208305178118de5c485f4860b0c141af863708ea100a60ac3e31599304e189831106ca11d422d4c118092303e282854f040130360f28048981700640b4807b18130f8c1ad8316980f06740f2804909fe14645bf8b1695ab2e640ce81e504ea012456a80a0980b004427f85350afa05a4039830c980713041854c0180b602721c0c38113152ffe0268bf687032a5c1c08a6303da2a5420c8ae117fb2f142824bfb89fe01225fac32d17df06840ce85d1859607da1c0ca9508320e042708929009a2fd40158bef17f22a2417f85d10b8a15641c18387014e27622e8c5d115292fe619b803c97df2a5420c838109c224a40268bf5005603644ec838717ee2a2417f855917dd2fde0e08af897eb22c42708929034a2fdc57c8a89005600445fa4bf7815e00ea5fac4e11252069457c8a8900760bfc54a84e1125203644ec838706be15642bd85a90bea109c1d544ad81b2029a1c0c4e112522a5408a8a930676039c1c081ed15c213fc2828b2117e61064216842b08c612b25f9c1a500852fc60fa825689c313844c54bef8b8a1742270c4e117db0d1454b4beb83ca13ea5f4c387013d2f9e2168bd9864e0ea2200c40108b517d61af830c89c313845498a95152e17d40698bd90be12f7e08689d897b303e420c802909e204344ec80c1166f2b5c1c38b3701392f4e0698034978b175c22345f587ba17d25dfc35b074d2e4e56b838701422cde0038558962f0e1c58ac05b014117d62708a93152a17cc54b84190be917ee26384428beb13e459a85d109e22b640d2804903ca2cc40ce45f381a617c645885d9801600c22e8cb93085913865ea80f90ba2176418e810d09c227622f7c1b116b9178e0d885e28bb317644c544ad8bae153c101820108920aec12f84d109120b942bb84ac8bb317442f185d901f217a627885e795b2011a2f2c4f30bc7004c01945d9952a0e0454b838907b607b41e184c70bc2176428380488bc310640f684488bbf13c42edcad9009116360a5858c8ba32a540d883810b832a5c1a2898a8b7f002c5df45bb80522c522bcc02d162d13f60148b3689c3004c27e448385fe1382184c2ff06110c3617f830c86170bfc185437388fe0dca23dc47b0905132623e84c884f308ac13c409b805a026a050c02d0141027e016809e813b00b404e404b8056012a11cc229047101160158044808f) (ReplayFast.packedGroup 6 0xd326bbc1dd007d35d60ee80429ae709d40cd4add81922b726b8c00f0306329a6b7c26d0479359e6b380489adb32dc1bf4d6b8502066a6b4cb8d075103fe07f8046996b32d40114c6f98de16626b3c5050bae11226b2c0f9010a0f240a24d63828e050c0878cb69ac308dc3334ca786860d2c6538024813f0e1c07d809e9abf13fc6aec4f319d52d661778b589ab703940eb803a84d7193c323826b04792b560e38ad49ab307140ce4d5783be107c69f4d5599e233aa665c32b1995354e2548419168d0d1e1a085c1164a0d1a080c101008d35461a0834c9a9f09f40cf4d4d872e0cc26a5c1c903412bf60e08afc9a930e1c05b809c9a8f032c01b4d4580220c641844d43802e0c226a0ccef02b62d5269fc27d034134f60d880328b9b02bc2e64d3b8b062cd42144d3987ee10e260fc3a9183e16ca685c0cd1a1600d269bc337062134d61c48bdc8a8b0d0c01184eb0a892f2e1a18bcb069534ce18c806c997b0e241df4717868632f401146ff831e05d210bc717042e1bfa595c343008e2cac68f4c8f898e323a138c27105ed34c6105819a9a5f0c641a44d2d846e18c2695c34106952dbe07c8b6e9a530cec691c3df1a45349e1a183489a4b0e2407083b499c30e246704d2387120ed2690c0d100611bf606886f9836600da37bc33b01ce0102378c33b01d6010a377c401062d0a5614a86fd0dea0a2437c4295852a1bdc14886f0852b0a2c14a86ee980700446018d1f863200440114d1d802e00ca68dc343009134661a18b2d965a0122631c01718c5090e23c82429a2f0dac2d54d1586860d2a58ccb25069522c600d83088e371184458470f802e2c6418447098e361c3c14887089a2710641a085589a2310ac1f183149a1f03e41e04d0d81a633ac685caed074d0ef62cc857d0b810ede1db832b077932960588ca49a1302cc0d880349a0f005c65f4d0595d60eb2681c0eb03ae01025a3cb47006d34061ca810d078133fe02d838719fb2c5c03d8291075505961c3816499f7073c67cc41f034133de2d783aa8adb15b42d94cf58a3e16ca679c3090b5e0e9a678cb09069933be0058049008e2d5401182c100fe07ec0bc85be99db0cac2204ceb8026034c0184ce9964a0c22673c0170061339604580b100b601dc2848ad915ae31ea671c38f01c20cc405581990085110613e80aa887310e41968440812301fc08e809099c30cec07383b499bf0b0c5d0423f88e612545d0825305962d5c11f4cdd89a2336e15d82e4850b028c1424cd9863e15162cd834a8a830d0c1a58cb1009106ee0c481bb0a8a150266bc3fd17c1335600a8cd3836e00ca668c1bd065e0e3c1c6819d034207d45d0434787960d1a667c417093a10f2666c3b5077a0e0c24e85590b8a10b22a9cb31077e0b54265454382ba08e40c485430aa5331e0c48cc707dd332e197843a999303741c783b4998f168c2a04bcb802216642cd84f30afa13ac5e58030998b003456743b1889a076c1fa83b0998733045848caa9983002c65fc0cd006132f665383489977039c63543b180860c5c1d8844099730e3c0554cb78126095a65ac5e709cd124e2208493087532ce26f84f49963141c2d04cad8bce165a655c3cd069114f629e85ce994f13bc2d04929801624a2636cb0900612f160058ad388562a4e569803294272c2401945f1870e1572204c20100962b642a4406d881217c40368a13178a0cec5494bc5881202bc2f8806d18d9298e23b8a6295270324549455b978a156a64ec3e3093a10fa644c4951741310619e8c4098fb05f410f4ae18afa0c2a54bc39319552a561c98330951300741f6830c94c705ac11f4a4183da012a4ecc33b01c200f24c5c4a1079e0eb2458c25d08f51fc627780228927124c22d44099162262c0368a1301161fc4544801b0be2102419d833d15262a541af8a97068a32b44ec8c7d09fe1404285857d09d601f42fa8021046a0f8c1f6817d148110260368a131162262c0458c9d15261fc4544835f003617c454b8345195a27641ca833115c2298c02b840918fa13fc280850b0afa13ac03e85f5004208d40be815d148305c45204b95808e03e464444098116006c1f18405081217d42bd858115b2149c02480470256079407c82d7043a00e40534ae180da2e545094a63882e2a5c1a28ca714c62b840f68bfc994f327c2f84c9d952e22c44c5806d0be20d146538c9d13b1329e3f88a8900da284c015808b00360bfc02d80fb008e13fc28085030a160024275852700ee01d4010812706b608d40be8151079229041bc840702e1170600d85c0993b0384636c03d194e010a3f8c98b193a2a4c4588c6d13b20e542f88337062217c419b83310fe232be2108c2498db01b4509800d0be20cdc02d838701f6027428d83110a1a31b2656c05b190932ae21083309953175c2824ca78382015a652c00d159e13a4273851915b231ea651c0fb008d32861fe817080d701ac0b34c9f838200fa64ecbb70be1326e010823502fa05b264cc3ed18e5325e1ec83b2992b107c61f4c9387122cea648c5110b65323e07c83c6991b13a427985d898ff0ff418a4c6d80da284c1ad808b18f117c62f8898a97db106422345678ace114227ec41909f92f365e684da9253031463680308be301b4509892918fe2a4c06685f109e22b645f68c7d98fa322e1ca8c89815a321e1e382cf859e))) (q (ReplayFast.packedGroup 6 0x7e42268533044e0a1c2118229002e0bfc0158247045e092c116873309b613c4273857b16ba1e1418580250376056c012878586322052237c46f069514ce19c8d9a88df2c941854227844e0bfc01580d10a65089e11387d7002e0bfc3d9809a844f107c11487f310421e1419c82270386113421d843d08de12bc6a6845a904302e417f802b0a65203e16281f68fcb12e457347cf84fa02923d9c02b045e08b426f850118511d56060822f0456308a299c22f045a005c6598ce68217042c17581428137208404d882d193235c204dc09b0eaa14cc4078229802e08bc1148ceb06be2e2a2f2c01718d233aa299c7b30fca14cc2f28cd70f9d17962f287b30fca026c3aa81b7178220d239cc3cb0699179604d87550bca22e441d880f06321ce241dc599068620ec1a683cb177220b23d9c343159e33c43d9883501361d546c587cf195707e4632c41f16ae17446a54b8b81a62e2c27a45cd9a8617346734acf959e1ecc41a8c991902203a567c3c90f6620d404d87551932203c62883690f9e20b400a8c6518ce2b3a3d9c7b3101e32663c987388f670d0c3d984f30b320d341e484f50a1a2ee44168acf81361d5411782290026034c03a807b010a0d6c1bd47b38136178c3aa479386860bfc015822f045a0c64008834b09c6168204dccaf10420d0c117822b1b2e02bc567882d01c2039c3c987b301f6306c04d4acf9b2e02bc4108343159e14cc015822f045608a4655880f066e2be439c80571932036419287931726142403d835b062132ae117822d05fe32aa6cbc8210a662ccc40782ff068600ac117822d09b6165c39c831906952b3e4108acf195f003439c4acf959e1ce2655c4db0a1208bc114835f00f52b3e1a1853300562b3c0578c9905fe0c8c4078af9009a1ecc5c885090a1a2b642d68ca30f26038469b882d06b60f341d34c99845e08b426d84df0a12146c64c4acf868614cc015822f045a2ccc40782ff0632136c00484e70b2e2b3c69787b3079201345e34c99845602bc5c887b301ce036464c4b91845e08a43fec08b00e914ce01585330fca1ce45c881a5045e08b4114800b006613e4278853b0ad6136c17f880f037a06fc0e187cf0ffa20d40b38caf07c62f3c4164b9183821d522b4c56b0ad216c42e583ab064e10ba299ccab039e20d40e387cf034a1ce4015822f045a003c5a285330a6e136c2e482ff064a203c5c88acc9957069401587550e7232ac27c8b5c9957002c0d2853b0ad62d143e781c503921ff441a8caf195620b417f8d719772203a5a2c22d04522d12657c22b0452035c2548298995708bc1168cb31a7932663c98b17105932561de8caa98fb06ac64c4ba58712325a573c38f01c60eea54fc1bf04f607d40cd4a91883e09ec0cf4a1983c600fa2d9c5b3163633aa4c9c50b00ed17de2fb8bd2926335e45848d969173166468a437386e622e2349c33d0c0f0e54573437393260dcc548806d0632181c498869314320d0c5d280e7153e2a6658c85c08c0f0dcc548860706322a62303c607153131e6160817900fe16fa303c3731522004430385990b3613cc2be84eb006235145a0c06f1a3d0f5629885b907a92a8e05c80308d270dcc548806d06321a4c494893084df11b413746938d262a624f0c52715b91a4e1b98a9106322d0454f833b0d260f241c48aa313c203841da835b1a8a16142778cc495470dcc5488319194a264a349c37315222a8c697859b09d60c64662407380e61a4a5a0c37315221fc61e6831900220d7c04580c90fe22d02552ca9718252a8e1a1899294d7022c2c8c0b118f10dce1b98acd1a6e11d42c8480596da2c841d38327085516462c88373066e20141f54591900a0d5a1b9c59100a60dca2c8cc95154624c40058a6b0b2200ca535c4f909e213cc2eb8ad90b322a944c98c95154601b46a883c908320d04524c047100f03e4401c5fb0789181e6958aa48b2306940db8cd714910fae657833087cf079463e437380da24c45358a49154a3254551800b036e00cc279859909f22cd427880291006201c1a08419085610b41f183eb07ce2f3c6b88a9f0ab2127c18085910b4e0dcc3034d71885610b41a683e3073a35c2535c00b192a2a8c6d380331a7a069466b8a6a9b4f0ff4189832d09e22b644c98aa5068630a40248beb14d535c65e78a9e9a4b0fd45e74c95866a201464a4c81866a320266ec343195a32aa5d9c33b1a492e9603685f315462e945248343069616642be8ae915222fe402688b91ae229aa5d2cb71038e0cb40ce806d03ca150238dc3431955145660d8164847308e428a871a8913034c06888b288c312242308cdc8aef02e405e894489572e945d9447b88f22cba133c26708f511862bb84aa8473118411c4da589a2368e24484c89b430d0c6cfc5e90bb1359e1a28d6699a7005c66985f715112b465688166891f123c2644c8d801632340124d9d87c6318a04ecd9d0139017e03f805f1b3b0c74023422383ca088a6cdc4b90879162e2bf858a9b332db41d44d97819a00d26cac3c90785364e100825f0405364654681ad126d1bc60e586f09b1f03ac6ba4d8d81c2010a6c5c01518c936261c784409b0f12dc22d4b53871e038c5a94d85803e04926c1c183035208126c0c3cb1aa9017e02f807f013935fe0628a1e9afb08ec0c8816c981f30a40f68c0e9af7072c0204d79879a) (q (ReplayFast.packedGroup 6 0x86c0a182d1196e38f61188233055938be1a18d151962012a2e6c1b9034a01b468a85410b32079466884f30afa067419685cc84472d7427982229c33386460181f9002e38847168e2e9c33063c0a68c0303f2005c71088251c3238f417781d10436079400b8e211c2e106471f8beb0ca613446b34e3f8bee231270cc0171c42063c1ef8e1900da0bbc0e880e916b2086c0a1808505a238943988cb69c7b005c710806d09462fac4628b8b1191386625180171c422fac70c4e33837a068270cce1d168d383620c8b469807005c01482ff180638340db81b910ba25d44b8897908320d04695859909e615f42ae85d906120e0c1d080af12ee0f7c2e68ced0172253a706cc03002e38344ba83ed1b6a268a706cc03002e383418b83ed1bf625e2601c017031e38cc0dc8e3f0eda2694713806d153e32dc60183e30616160c59a8429094238f44cf4c0380da0694177821b1806386271fc1b9034a063c71f8bdb05de086c0f28e411c8b34ac2cf8e438bae2fb2720c77703ea311c65b8e3d13512f6e211801710c2264469583470b322634279857d07be17641858309015e02e41f1835b12a605d41db8c5d17b538fe3bc8373153e311c65b89ab1c7b0f7c5ac42eb85d6095a719c18f002e38cc3b689a51c4e0c5c2fb83e3133e0f7c5a3806d05de074460180e90436050c71dc2d104ad38ce00b8e311c1a2d1c7198e3983a2195271bc06d168f03442518b469c6b005c7184e339bf62642718cdfb1361383618f8ce49003005c7068343037206dc0d280170a82079410d82ef1a2a1e4c2cc859f0b2e166c2be85d715b213ac1858cef084a38044004e2f913236e44644e2d802e2d7424187c10f8a16fc52c4e2b81a200da714cbeb0caa128c0e8806c9c4f10644d14e2596ba2ec40114e2383ca086a5f5cb5d16b613e42788b3515b22fac2164825919620944148ac50b7e2d72710c3431425387e08680db0f9d16fe1a284f109ea2b642758047009216fc0114a93802e2a4a70ec4191191386e24189749c331db45f84e178bee2af270ac10d1bc933a6674834a9717035c5c54e13868a343e56c8559008e0e0c6874e1187f611cc0ba4e0f988e267a706c17d194d2fae20b8beb0091382e07c81408b7f01fc16081ef0b7d38260de821c9c0f0fb42174e0589e615f42e6422389d213fc5aa804902fa088a701c0cd174712845d14e0188fa110a1dcc38f01c60ee26ffc35f119d37f65c381a295a710645694dfb8682284a3ebc7d7088937e611a81749b1f0fb4215458d81ba363a116c22d0b1937de06984a1168d37860748de11be5019e03380228a5714ac2de83ee9beb0e3c0564bed86822fb26f9c0e9076d37c6210819c9bdf09a412b4ded98de34aa6f5c3d1069d37a6243837e89c30e1c2704de7966a31ca6f2c7b304fa378e06d832f0151378615581408ab710642ad4cf59bba33d40b24ddf8b8216045758ddd870e0d7c05e83a68933068424c8bde9bb706bc25484309bb30f2c1a74dd78952030c1d44dd588f6090423983b6970302d404582371701341657d842e8abf09fc22d44519a0a16021a8c55f06a211426e9c32d16f53746196819c804f022c6e280269b9f15fc2cd8d2a9b7b00b46de4dcd835e372e2548dc9883210b26e3c3e31b8537160be8dc3838e05ba64bc389093a325a6e0c1af09522f9e0678be680cf019c26d4dbf838a08ec0b94dbd870e344a6ddcb35086136e61f68db49b6f113c33c4b9d835e2e7266ccae9003a0fb40d5857f19b20c5a6dac419062d30ee05b80110116016c61d4ba9835e2ea26d9c307075536c6251842c980302c46004dad870e36b22aac12b0aaa0eb26d7c3d9176536b605b83a69b1b0cec6c64dab805a0e1c6bc8d959a26165a58bcd79162e165a224c4190b32174c224834d098e36526d4c27d038a066a6d3c35f074d369659a842e9b2f365c1024d9b8396037c67680429b2f2c842a54d8f871e02a26b8c3ed035610aa6adcd17076a12dc2d54d178772345c1db4d53879e0b7c0944d4d8172031406989bc9a9705d4155822498b331640b74d4785de0ad250ac0d301a228526a1c2ef06e534e61788193044934860ec8d03897210e22fbc5f70b81339600b8a1394260d2a671c8930796223262bc41f18ad321619c84b9190a32ce0ec8532995f113469c4c03831a300a3b7c3a9075a0c741838348845308cc0554227844e08a4649876e99330f7c1f94c85865e0ee25efc1a117be067263dc173047e10fa634c309164a0d3a611c41f087d30166788030980708ec0ba4bbd98de0d3a5c9c339097203a45934b9187c6127421c4b09961235e2230c4d108c12e2e0dc8d52969702c463d4b45816e3212270c01b09c12cde0168b92962f00b459b4ae78676338a567c31918052a460148b4a943300345c8425d801e2d1211cc25d0471027e05b809e9077006c69048358016351a416c00d19c90ec619e83b090430754602452d845a14b20a5c22d029514ae116852a89bb08b426e435586020d522fac01b0be91fce0e68a908fbb0cf450c47d785763692247c04d1ab50afe15f848e8f67071469f47858676340a3bac1bd19ad08fe151823e8e670e441ac4729817a2c5a18bcbbd0615092e19d8d8e848f107c6a54243866e0c5a117c26d0485026e04d8774844f005c17f822701361ecc39487930fb9089e11381cd083e) (ReplayFast.packedGroup 6 0x5c18c8a9310d6235c019834309e213cc56c8599069a0f241e588cf168f0e24569cc1d07812a4e098801715a608942d5c3e3037a2f8225bc0f916f90e862c084c500f9089604c8131044a06fc1d08017096e22741f688d7116e00cc2518dbb09f112de0988225037e005c25b83ed15a512de04c8131074204c400b88950066227c25b84f88743005c17f831900da0e8452c83ed16ba13e427884f50a7614340368029077608dc0b48167003e00145e643a18632005c20c83a107da2a4c21543a188322d1c52d4225844a04c400b802905fe16ac44c88c9119621941f68419068a10ac2e285c90b9e15642bf8b1b151200dc1ad80af074223141ef8ccd1c6e02bc67680b910f116ae1128131002e00cc27c84f509e62cd42bf85990b560fb45448c7306b621ac46b834308620d3424e84a309420f2445b8df3119d16ae44e889f1b92128c25088950b56226a25bc419166a36c2112c09902620c6400b803309f22cd411283ed16b612dc0364b5b806613e42788ad9166a2b4c56289a3094610bc18f8417185d2d0e6f384f8896f04c400b803301320c6427c8b35044a0fb463988230566179455e422594b2296c6e484a3094201b42d58a54826306e425b806d037212dc1b98099063206e40db8895116e21841a281311b0222ca098c1a5031e33441ef813102de101420383c1044a04cc1bf413182de101c1e0813106fd2b2e1e584a11aa2171c638494f95d60eaa400c18f0b7d12de25b81a5100121c61ef83891596043c1e04801831e2a7c2dfc16d1afa08c412b45ab85de03a471e82b28abf115c25d44b7896e02640db85bf034a226444f83430abe360444d455f8e4e0aca25bc099036e16fc0d2802905fe0c6452c87c308320acc52a8ceb09e20f7470942b381d20bbc25b8d4716b20acc23c83630abd12de25884b706b316ac22d836306b11f4e6de85c48b7f25d418c885c87770344036410b8172255a04cc01705fe120c2df81b90132042c4ba897112f234ac1dd8599070613cc2be803106120d6c1d080af12ee0f7c05c83b519da253a1ddc02905473654695410b87760a8c0c780990b7e069454f8c4702160d043bb89a907be05bc2038d6c82170a8c58c8c470b7e069404c818f05460eec00b802905fe0c2c18483e3084a0d6c0ba834b0b3213cc2ae8031070602bc05c810b0fa6079472247d39b5220044ac410b831e16fc0d2801706160f8c0ba8231188e02641dd810b13510eee151818f013216fc0dc81a517b60dca151c18f013216fc0dc81a5002e1db4707806d0216161458d8031017238544ab410b87be03a400b830b06120f8c1ad817516b20a8c719832d1ab502662df8483002e026408583bb06861f4a1ddc48307760d1452c43bb837201b424187c50f82005c01482ff102a13cc2be803106160c24057842506b615741c183a114aa0f7c05c83b519da2722085c1b90906005c01482ff113222541a18d150b3213cc2be803106160c24057842506b615741c183a111360f7c1da8ced017221c204cc5bf02162d6c5e58343031e06e40d28423002e00a417f8d150b3213cc2be803106160c2405783e3084a0d6c0ba855d07060e8463c8099042202e40ce8da903360cb41dd887a81330bbc1c18231015e08740f28e2f01f20264053887b168607d465b4c79815e22cc05c83df10ea0edc62e8e1109792d6e0c785bf0372069403682ef16b60874601c40502dd2d6e0d281b916b6079460183451c8e208c0fa83df18d332dc1bf848704ad300e00b8e4a96b701b454f8731159735f412b47d39a2a1e4c2cc859f0b2e166c2be85d715b213ac1858cef084a38043e9483f8afa165c2cd830b15b213ac6a0481589d213fc6774801833a066c19683bb85460eea2dfc5bf0e1e0d6c00b88011c6237ec01984f30b32284c1a78b5b07961274251899116b226a2400c5bf002e00cc27c8b350e1e0d6c713880100da17dc41f899e900316fc71389a5002e2d1a2dfc017090607e42df8e211c5a22622dfc017100216fc710848303f2005c41245bf8e1e0d6c00b8033090607e47108acb17d612742508b591c2e206440a85be96b30f7c6f94b4387be3782565c0171c4200cc27c8b350e1e0d6c71f8e1d107f0f7c5a18df29003005c241803309ea13ac2788ad903f220047128b55159620941a18dfb0092011c04d883f18f12b2e00b88011c4201b42518bea9003005c4008e211195200601984f9166a38840368e1d1b6117360fc8e21104a01b42518beb1c3a10b2085ce19036e300c00b802905fe17340858acb1002227c44d83cb1a2a31a444e85990b2e344c27983a100612b2e08581b7188e2952085cde505de06dc0d2801707be03a45ac8143010a03e472088010e4e3454717859903ca13cc10d8031159602e408588709c8322640118a5909ce0d142f34de5837206dc03688011129173670c81b9034a300c17f818f0b9a39041b98d430436079472488011a2a38bc46b88d10b2e03e46de8de5110139266238abe9c83300c70c85cd031e069400b802905fe3904177821b03ca39241a188011a2a38bc2cc80f909e615f4018830b061202bc212855d070602641d080a710f539260f280171c8e0d147248e4b965a012427f84f30afa00c403783089c93311c4624e47988e2af2720c1b900da200445b8347116517360c781a507be173417780e916b2)))) (q (q (ReplayFast.packedGroup 6 0xbfc27141218686311c08f81f901a204846958a9c849b01a41268339089a16fc62b80af01a21cb464c424d80d205de19c8343089a089c08f801703f216fc62b80af01a20f8c090830b1a4e01941e4871d07e5053e03481bb034a00bc0a78051049a06940a7844d02ee0d0c08f801705fe07e4412830b06120f8c1da8c57015e33b46a6414f834a0bbc0a7824d889a05dc62380170906107c05780b910f6353c3e781e501f238ba0a7c1a5089a005c0a780af12f60c240378d190493079434d421d889a063c1fb8d4b195d06ee2268c470376267c19c867b09d201b20ddcc47089a06ec10e824d0492219a126c24d190a318a126c0c501a2258a10ec1bb188e09344c6821d107513a60688be0849b0ce42268be1017203444a9810d177506ee62381bb0cf6219a0ddcc47037619ec124c92912d106ee623867b0376176410ec4f30b3219fa0ddc0af0172256408a8b510f9d05de6908c031649053e1a18c8d0bb205f4278821d15b23032090c0170b32166c090857d09d60924126830b004a056c0dd4121802e20fc2cc4069823e01a40a78177111e2ce427985990242231a0bbc069029e047c0fc8177023e005c17f81f91252289c27183431252311c51687b10f5a005c03280b901a20c244df8a1700de2d4c65a414f823e21a4494896a80d301a45a0811f002e0bfc01481f900661c3c27884f509d615fc185846918de053c4634177802e00cc38784f50afe0c2c23484eb09e20bfc0aac029029f3894012826500ce054c0bb40699682047c0a7815500d2311c55d4069823e005c17f81f909c6047c03482ef188e034454d4155988e2332034c0af0686005c17f802912f60c2c184846900de01a40118b2d09d200241f0815502f614aa0a7c11f002e0bfc0fc8677029e231c03680d109c7318c1da85ba829f047c00b82ff03f2053c63185bb006213cc2cc87b7076b00c427a84eb09e211a40148c8d0046019c0ad8cc6829f047c0a780d11169053e1a181a5023e005c05c80d113ba1fdc3fd838f07be01941da830880cb005c17f80290b0a15f42778815004600940a7806509c50ed6057801706b601bc1da8b2d065a306233bc11f002e0bfc01481f91986318c2dd803108d213c427a84eb0b7e231c33b8c8d0046019c0a68cc7811a05da5a9c0f916a525ee2bd85850afe2b64277859b12f5330e08f8cc3017232cc4f74cc3823e005c68a85990b3615f42758309017201bc011887d19670e3c07484409683047c43489a1168234ac4d64b41802e16642cd84f30afa13ac0188b4106112f265e48bde97d711345f544b5838610f2249c1d9087212d42494c8587c62bba63cc0cd01ae258a1bdc3dd06f52c4e00b803309ea15fc589830a98df005c710417782ee0f846634c2f8796235260ec4a50759300e0578d9c97d70f8c62b4be19b3a315a592c01716491fce0fa87f2964b11343368c8507c60f241858b251a4d2f6e1e888d08243349c1e888d4823304640908cb4872f332c1cb8c2c904b15ec2c28ad909de2092589c3e3089a2bbe19c8c5695c32b8440a497b80460d0c6938047010a0f2470548b989720ce421f4825804a0f9c02447b79a56234a33fcd2b135119ee226841f196519e6589888c8cef295c463815b191919b62268d028c4708c40b645cd83ca012a2dfc017090700c427988b8884f038c6c4442581960334459441181a2221a1a7c29d05ed0b9e13e819a853f08c46f74239818a00da111c4f5041313ac6624207817226ca08fc2070446219404c8017005e014408f84831132082401984f9166a38e42e64223840e00bc04c8051023e088c11c829f002e120c0fc8e2910490a7e0fc8e2c8473120c0d281b900da188c0c7821f04360b9c27d84210336132c14e829f02ea104433e867f0cc619ec26682388447026470d8209002e00cc27c8b351c36389c4d2865503a236c40364209831e06941044207823e00bc04c8051002e088c1038e210906026400b81a5069e063c10d8d150b3215f418583e3084e05d4155867c869f220c6378d148447005c1038e21040e0d0c2418099002e34543c985990b3e165c2cd81170afa175c56c84eb061633bc2128e010f6d045e1a185990b2e166c2798ad909d6176402381170045081e08f802f013201441038017006613cc2cc8dfb013225b46f58e34840f06942418099040e063c104c21b031e066c161816d053a2bba103c95f1bda25e208fc02f0132014408f82091196222c2418899031e081c1a78654840f081c0e88bdb0cd9082608f802f013201440fc80170b7e120c31186770caa082410381d1044619b40368825068a0b7c5144677834a19e40c78c028c47120c04c892913f916fe70d8623031e06941a7c1b900da07d42df411f83ca047c2a0809903ca216c43683d1069e167c721886a823f00bc04c8051023e188e32a82090cf1047e33c8677031e06940f285410132083c336897b023e1664695834f07a226c208fc01709e615f42ec830b023e0f8c311817504da02524bdc541013239144b6467783ca1504241809912f6257c1e889790cee0d0466183d912ed2f6e16f806c979708cc0d14b7d82fa086a5adc4a31b912a4e2cf8d2a90e310646fb42b18f2a095a112c4a11b9104c617780e90561026600b809915260894464813113462b145f58823094612840368abd03a221c204cc1310132) (q (ReplayFast.packedGroup 6 0x94416d81950072148c3e68b9d0a922b6468d875e8a4708cc0d181e503061cdc5ce854915b2346c39042fb846633ea147c25504a20bcc02b864c807308cc11886e1051e00e4326428d8c9a0574330416782ce105c17d87af04660a3217dc4190f69059e10481f902ce1e5c02b8b9a82cf059c05087ae851b073c0d04167982a08243cf81a703f2095412882f305f610b42e485370846116422a82330462148c3d584c3052a16745fc80af046e0a34002801902cd16761188039046e0354353452389aa1df402d80bb05190bee25187b8851b08dc00c81a708561724286883500f5084e19383aa84130bec3138be1051a1dcc291873f0e42082418c876b1a6e2edc1ad8771079a032410984c50a1a16742d68b3f1af1084e14687210ee6148c39f83190ed6022c5db8771019234dc1ad868d0ebe003c03b807d00b608dc3ad821301be1d92104c7210d1608242cd468d83a620fa345cd2b0eed148e29183410eed148e390800b0a4600cc27985990b7e1de2291cae90ed606dc3ba875e851b0a3459c852301f613c41a185e68d130d0c11480af006a13c42798ad90b321a240234523851a0d0c29187910e462ba43c48bb915a21e3a291c28d06862ce429184f08d1303e43448d790d491a261198df48d0708cc5ba879089cf03345848030851b139c1a1828d0a472b641198047009203e40f28b7901590a3614685230d06084c2738ad9068608cc02481e501e2075c0cd421384521e3c39182130fe21e22109c78f0f22116422a823304622fe459981d70426130c3c384a9019e1abc35382890d65139e3418523051a0d0c27385090b2e1a241148d790f1d1a2605786890f1e1cd406f87f5198a022c0068319101634dc5b3835b0f9208dc03e452b803214aa341c52304aa1354089861f87120f641e04523851a0d0c3a0879b045202bc34180e30e92179c2918251046608c4028871f012a022c30f812505121872341c3430d061d42146c343051a1a2c3a98751016e0e1c5a985a917461d62345c0fb0686016c3458d490a3a2052345c34316a6139c39a808b105a347c1ad8d3710151a261a18d788d0f0d0c07d8683808e186656c85971af10a3612a80970226300c1468737194a20b418c835b1a6e2032146c33b185603ec1468af704a208c404a861901161cb439381c10d310a3605880fb04a208cc04a828d03a634c4311428d846608c434180390d1a1a64393808b0d161a1c14686888d1b08cc396819b011608443464699846e06d436c468384621a64341808b0e5a08dc3934c2b846608c43c280eb03ae0ab4106819a980703ec1a18757008e2b646018c198b2e3542601c3d10eb12f863a182fa96a72b64651479b81f208cc5ba874084530e5411446a584662dd43c746278c4e0bec3cd875d06862d4c3d1872506321a9454c87aa8d4b1e8c35280eb0f3e0704379883f0f2d1bce21184550462053411b81b507da100c37946a586761e8c21184550462010c58b81d703a61df43cf8797080602ec11b83ed0d492d4e3ae8233177234dc56687ab06b60f8c0e08b3303422d4c057841708520d0c2e285cb15b22bac02383ad075603e41e4838307812d4e25087b896a312a46b0479b8f5e1d0e11981c319f118a61188ca08c4f0bec31387a30e861d74392800b0c52188401846298f6a0d0c2788ad90092079427c8b3504662f040cd87af034a06fc6e48c730f3e0f8c2548bcf0f55189e3a187250c4b0c640324621815e034c05c87ab162e1df226ac0e1162d0bee02b879b0e56116412a8251012a022c17d87eb0c42132c314862509aa102c3134b4181c62c5a0f1c1e316792cb602d8b44964b0e5406f8228962f0e3c1144b13836e2d0c66a4aef816e2c5a574c319023d19de067867695a32c246604a9d87c610a228bc51702c9276e064893492f706dc6fd483f831e188a41ac35b1a6d20961368dd490330f642a948158b3a35e23e7c3cd1aa1093619c824c80cf054c03346379902313431b47b7883e30aa38ec3cd1aa9124e19a83f5089a32041b284928cdb07641fa866c8447088c41a4631846e18c46b786168e1f0e1c05b8ba28cff1284638467b837e353a33cc0d50cef12a41d6447388e6091211cc013047117de00a86f88b7f0f441a645bb837206dc51f452b846e059a274c0d1046e2b4401b44e38b8e31ca25fc32b0907131c1df443b9b9e2ba2208c01d1b710fce3a08256877302e44ed43b581de18ba126c4b90771089e0028166843b12c46c341f5837e06720ddccf10065063663c8969019626320bbc679019a02cc43d415583ea053e0c68256824307d46b5406983aa0872032c06500d2113400b803309ea15fc18583e30242053c5778e3e829f005c032803309ea15fc185870f023e0bfc0fc814e82430194637806500d22c4c090414f88d200cc27a84eb02aa13c2090c017006613cc2cc85f70cfd0196034844d023e07e4623812100ca01b40688c63076a0f8c57788c480cb048403481bb0cf6113462381f9023e23141da80b913da02bc40c81a5044e005c20f8ced0876391c1f1834500ca0c2a090cc4700d206ec0d2811f005e07e40a7812100a208740bb824d116606cc44d424d876a24a450a417782ee16fc06284108243311c0d28069089a093409084891166318c0d983e3113610e40c782471c2212fa090c227023e07e409083b5802e) (ReplayFast.packedGroup 6 0x4417f87fb0fee20e451b85990b2e166c2be8ad909d60c2c4c78023004a290468d826502f20414081805b0a5e00241f0815309b920e64388a17131e20e41e488b5063235141ad8ce114cd20e645a8343079220dc4388a17009a0c64008857d178e039c41c4a37916a0c64693898e90e30d2443889dc869322d41a48a170632004451b4349916a20dc18c801105fe013406c898f070200ac1a18a4515320f241a485990b2e166c2be84eb1a8a0c2c033c06700492a6645a898f0686036441b804d063200445e3857d1a8a0d6c5d9835f1535299e2e08a9a94830d0c6568d2e946f22d404587f115360e3c4c78343196a1c5c509c0f907920f02438c8b5063232944c748398efa2a6a41bca6700da263c1a183190696165c56c8c29154120ae1a1871c902b2d4c2cb47f5839e10fa3f1c77d06911f3619d87b981ce2dc23dac31906862a623d5c1b11c411e7e18c8c468f370044275857f182e0092208c31908211e5e17183728f2b06dc4384791868a29023bec3cb06e51de625084a906e51dce0e281a08ecb0054019475d932e05944aa475b802e3084186475383962cca3a0c3e304851cd62638cbc8e4b0e5419844ad872a043425646e1802e0bfc01483870ab213c434146d981d635ea359c2750e511abe1e68d790b322db45908dc08d4b03042ec4699801600da01ac03509f213dc59a8aeb17b210ba345c68b035a06a451f468b94c206cc51b4689925602f44794683818200c2070c0e11785194e01c880886af32dc087835707810e9e01c805501321a0c09f872f00160e9c27f84f3006617640dc80af0ca61fba341c03900aa026409f876a874f0d0c60683a68cc307941d3c23305f706f40cd420995b2346a09fc18f0c5101561d3813f00aa1984119824705f608243df874b03ca30cc39746618e861f6a02ac13f0e860152324c3190e3d15361ca82330c9105d60ea818f07ee05d202ac13f0466091c02a87270632004417d87450a9238843af4055803a0bec2a683190e56015438f454d82ce08240d281e50a9a198438f454d94260d043f3854d15e519c618c8d2b0cdf32c461446618e8e08cc39f8247194e060c3a2465f81ba2c5a32ec3cb0eb104fe39b83a7101a0c6409f875300ca1f8c32e877309e20d0c33085da8ca708cc11882ef03a20ab209fc13f0ee51936119823103ae193209fc0390cbe1f8c02683a7101a0d0c337857b0b0a15fc56c84ef0b36011c68f8d2f01f202141e4813f01ce194a337c039074e203418c8d4506b619bc07385c1105519be2e08d291055197e1d3880d00220c6411887730686198402484ff0a0215f4275830b004a0f8c0be818302e21f3232ec7530cde2d721d3cc5f0e6e317c5dc882b0cba197c3f186610686003402484ff09e62db4285851919d61d4c19b831106b60e9c05780d50086072c3fc43a7807208cc33883a70f2219a608680a4874f0e1c33483a68ce30364072879119fe1fe2337c1a5051d19860f688368cbf2ee43308c5f0cbe1e4401c882b070e2fdc3a98ceb09e22b5c62480f90cde0d6c1ee831106560f02337cc5f0cc22fdc3a98c5f0cbe1e4441583871a1a19a61e588388cc3317c5dc882b18be197c3c8865d007201343a980c10e6e1764278834315b2011c07c804903ca08cc1ee8b310345197e62f865d068600e41198661014a2c5c32f80f9105601340238d5f0ea5198662f8737012e19741a18039015e03643a985d909e22b6402380f90d05197e62f865d068608cc5fc80a5162e1d4c07c882b1abe011a32ecc5f0ee5194e41c83cb1055193617782ac8c9304340564239835206cc3ec87430ff1082620f8bca80ab06a46c584f90a9e107c1468bcb0e5a079410182dd0e7900e601c820900aa08e439f81ed0ead08e610486490c9a1dcc0d8875d00aa07943bb8bcb06820cb4197823909f213cc59a85991b9235e41a5834d093a1dc41e483b306d21dac18c872084730824324864d0ee606c411c875c8c9b01540f28649041207b441b81b117961ed420b832d065e193468486890f2919361a184f909e62cd42cc842d1a2a35e41a6849d105e0f241d9836910220c6439d4055841207e401c80550c9209540fb844f0cbd192e5c281288c9308240fc841f0466068c12a81f68a9306940b342f3879a006c64a835f063a33ca146c1cd02cf08cc67c40398072072c0b340398072059e10481f9051d00e610481670c9a152414681f904aa0944179819508b211540d281cf0ca600e40c1879705b612f40cb4039846608c4324864b051200e2329c7ef0ff21ef421ac31919b10a360fc825504a20bcc0ca845504621c94393872d034e0b6c329828d032e19bc21a84028c9b08240fc8627838e0a3a2cec03f065a2e622a4c20903f2015a0b3c20903f2059c204c1cb0a450a3e12a823303ee066a0cbc2330462198433482910ce1059e104816703f2095412882f308120a3c10482db03f2094429181a5038e065c0ca80390a92153639d81830fa1152610482db034a09440fc81950072015c32e81ed0e42060c3af428f8412059c0fc87ff0a4606940e3828e8a47015c57c428f84120a3c0f6876488130bec104816703f2095412882f304662e640d081a3034a0794291828f8f7a08240fc82510e5a06540c1800f051e08042a684eb00421d9408d83430811148e11981a303ca06840d28b9903f2))) (q (q (ReplayFast.packedGroup 6 0x59a219c46d0b89059e219816710461cc40c187c30e621db461484ff09e62d74313874c88db2b6461444338fbe0bd602a8423089d059e227842300aa209c3ef825504a208cc118828d02ce0bd4036843305ba1b8c37382910dd111a6329864d0fdd11960728bf888bf15043af445d8686304220ac31900220d0c1a585410a8a329c2cb817904ca2b644f080470a7e0f0e160807f09190e8618c854485d30f2c1e78a1a85930cb42108c12858f35fc49b42c5889a100a15fc01b0bea0d7c1d042b78d761b0c1d186ce827b04f44ed890482d735340b588f90162242214fc49715c509c647a80bd1269099e56c850884830324585416b8192177209ec0d3018a2872076c01301d90296052826d012a0ba414f41378aee27d2099c3ed0cad03b60698ceb18ce01f2054c31919c90296155847b02660b2405280a9027a03b413682c514c62014120816b0d561b3435c86cb0d8204dc15f416b84822014054813d01da0294164813308f6099c0b58271058e120426686c482d711ec05280a9027a03b4120816b04cf117423486bc82d705ac17c847b02660b2414f82b7014a02a409e80ed100a0904133813b0c6618f415f864084cf1adc36384690d861034362869d04ce1b22163c6d50d8e0afc368424184da11b412042bf89a60afa162c2c5082904de22f84650da103b609b80ec827b0a7c16382c902d60be409b813b027a0f0c01e448189ae133c369426784ce17ac58e8da281530a7c163816b0266209419780a9026e0be215fc4810bf20afa412c2c50266068a052c0a5100b05ac09e82f88d5320143548a1d016a2792402ca8b13ae02dc50846a9819e030c4dc40a582d60be4057829f058e04cc09d80a5015e20946b7859d07711a2643d8851017e22ca1e1c32b0785133626686c887731aa434480d307711a26354868882d705ac1078215082b04cc0cd416b9ade2cbc236816b04da04ec04a416b831e10540b582c5043d1ac61fb84148d5b1ab45d681528d5b12942518aae85930b2414f42c5858a0a7a354c0d101762c32138c6a90d5a134c3584133858604cc13847d980262e2a38dcd91035e06c44934133826604dc136824108a62d8466f471780da1c5c50187d907ba2014530871b14ca1fde1c487f68e3725f41a1871b1141201638b8a0307ba1f641f0c3e10fed1c5e48c8a650e2e2ee45304717914225f40368319011600444028cb50e2e329407c83c907aa273208bc00b022d2466036897d124a29841a187d90d0e273438e839512320cdc1f5c3eb1a6d24963f888a0916335742cc471b86be1c6a456c38901ce2f72402c34114d11fde1e087ed821e31a23f5c02b1a1d1fa6042837e8b3b071c2ce4685867a0f641c486848fc70d7c6864227844e01ea377c2370005100620086ef08b611e623c81728e370c646a2857f0b361f8a0cfc3d907120f045828cbc82d3107c0cf4163801e0082001c1690006058a24dc49b17bd094e4a785ca832b094c0ca46a38686205438d40879a263062039c07314ea021c5dc8a8289c707945f643d5872a0f02043c3d5010e13061ee8d0087ab275453e898706861454043807314ea1fac0bdc0f9020f0f743fb4087810e2a0c0398bb914e9021e4568a7d010e24945078cc109e616641e68d51150d021e04388ac820b138c6a84087941e01cc53a8a7d010e0f345db8a82810f022c0068a7d150e0d040398a75176e34dc5668a8306b603246a880870b32001c4c9408787c60f341fe83f5147a2a146a88599100a36ac0d281b513aa2914599407394fa1a8c49288ad020e2a0c18c808713aa01cc0838a83010e2754456898706320d0c2bd858515b213bc0238cc501f22eec5074087915a261c18c83430056041c00d82ff0fda1fa402d8ca511623514260857b0afe021c0468ad909b6166c0238d1b1a4e04140bd83d4916322b418c8987194a283c3518925020e2a0c1ad88b48d47261c0838a83005e24a435189d500b602e467384f115b22b5c5eb809c8d4700bc49488ad130e041c541801b01ba1a8c1ad83df1992014c53e831906862f1c279883b19da0dca351c107150600bc49480dd115a261c00d83df14fa014c18c88b1068615f45e344c1863222c42608d1e8d0b0cc420e855280e722c41ad8dae80e301c4037807280e31a1403886a294cf0fb4589410794fa041c18c88ac820f041c4564a4581be0dca083c7f10b821614277858115d613142bd8ad715b20d7c00d87ed0fd2261c01280230686346c023808704ca0b040bc852f0a6215842908107070e02f402d8b15075601ec14882bc9253249450788ad148a24a21b5c36b17492916456831914f9290620f8bde946f0cbc1e34a17800a01aa4f0c17903f62c0a15ec2bd04ed27761418dfc931f073c2f98af901ce015a496c013154517861a285e0916b0f6c670464d81ca1932310c0c50c4108e60db823890e3075465747a780721e9a40ec05510391fe605e8c06869300645e6415380da22d44c78153151a2ee40a98a8d0692285c1a18a9b0ff20cdc568892c8ff3054c54687f9154920e64f085028693054c54687f9069224b441bc33707ba2b34188836d06ae101c1bf434986922a6c0a98a8d0ff233ac2788ad907ba263c1a180470ff703e43fbc3c107c30cac1c98c128693054c5dc8a8c82a722d418c883702a6019449641538692277401688b50632) (ReplayFast.packedGroup 6 0x83c22a8255046608c411481d708061f0c1f68b250f1a08e40cd876d022603ec32286db0416056436b4239841e075c3d3873104a20254045868e832f083c3268196842b083409f820f042a08a43e181c10de508a6346820e842b08343988011032e1d343d381b9006613c456c88230eda0d140238ca301f208a43c6420d841e00e404c820d0eae00e409f820f0d1a19340e087d10de61ffa106c20f00720264106873f0e3e0c6421d85410cc21d12106c039084604fc107845908aa08cc026868d03821934201819b0dee0794261820d0632117c18c843a841b04c411982310e4e1cb41f68708832f04fc107880901321d320b3c743103904fe10782150a9a083c10a8167027e065c5dc80b901a61e3a0cbc20f02ce0e9c106803109f213c42eb819704722b5c56c8288832f0bbc02a8423032d0a2602a83dd177220bc3b8878f068a106440383208473059c1d3820d02ce00bc02a83a7090200c427c8b3504aa094411c8787095237241584239870e11641cd845500aa108c261803109ee2bac098823304621de460f83ab07921df41ad82b70d021c34388828902721c5209fc2150e621e3411c8bc102ce002c40b868309f22cd409f802f103a0ab44138225104508e609f87c30e62059c00580b900b60f6c1c4803109ea14345e0823901d22f7211cc33308b21154036823700f60d6c25e83b2842b059c017803900a21e9c398876d042a04fc05787c3052a1e34162834709e21a6466a82390cda20721a3cad915ae2d2a162c02f01dd0a5601c876d0e621e9c0178051045203e414a8817198213c456c8047068a208a14ac0390e621e9c128823116820254036808b046e1872114c23316e9085601c876d0f4e0954114878d022602cc07d862a841b002c00a872682cf08543a6823304620a543a181c117ee066c398876d0f4e08341058b6b0f86059c157878c82cf207422c8455046608c426a8b250986059c03642af906a20b214ac45908aa08c40268c310c9a151c346881d0986205c0368b510f85085601c8bff0e7e0d0c10a84ff0b32012402380f9052a0f240f28b3117950a566a88756842b08545dc8750842b197412882550e7e08541f98387068600ac02a803902620f743ab84190c2a157210ac54d0071083e39587df0072083c3dd87610686085418c87db07fa2ee45b383130fc21d1c1958ceb09e22b641ee8ad2842b08543ef83430e561d1c01c820f0f760abc02380f9058a2f5414a42c5846218a41fe817d02e6069462742af89fe140427984eb16ba2d540d2817d0c450a563f08c470fb5085610786270f75083e14781a50e561f7c02a87e708221f6c00787df00aa1f9c20c8341041e31cc6e483e3159a085427c84f30bae16642218d51099e01ca107c7df00aa1f9c20c83410b8a2b642c98bed0886131c107421580661d1a107c1e50fce0d043b08047179603e451b4167836a0a52098c167089e152409841678e86207410a8131034a083c240816700720ab63e181b70e99083e156881d042a04c40d2802f041e00e40b3804d062e1bdc1628319055e06d43e887d5068e1f22157c25504a21ffc1b98347175d083e40e82150262069422c8455046608c43e181b500da066c1078211055e1e1425d42ad8e62207410a8131034a00e40b382ad062e120624081b703721ef218bc04d15f10ab601c821502620ab42408317036a1c9a240c745036a1d220b3c2ef02cd0c5e01c864d0e590b163df874b036a11a2156c1b701321efa10ac131034a20fa0cbc1bf02cf116422a823304620abc15680e9097504c6098819702ce08543b687310e9a0d140058743058a20740df8419169a01b42518826858b08cc0cd81e5042f177c5ae4215842a059c0e0816704662be4108819a842b04c40cb816704661134346876d101220743e1834508320fb421585c515b20704606819a8263065c0b38455090204c434682c500720134346864d00aa108c22c8455046212f410a846910261efc2518d60842b015420c821507da1ef439387d516b60c6459a8a92842b006c02a842308aa116425e8231062e0c64393872d0e7a128c11b870a8263120402a8423032e059c22a813107c6100c0a683a7042a1c7c18c80111b6904c60b3848100aa065c266813118e6173c59a8b1b0b3e1d9469586490e9504c6240819700aa106401c816708b209541198231099613341f6874b102600545a68217093a128c09887ee899b015401c8231042a02643a2818f17a112060cb80550832059c240813f0faa1c9c2668745178a002c5a683e309422f3c3e444cd80aa00e42a38acd0f920f8c1e581048903065c02a84810eca13e459a8c7307c6059c22c825509962f3c10bc0550eca13cc2cc8d5109f22cd400a8419169a127401c825504a2133441984a309b2133c5d782ef042e19ca266c055083200e41198231044a2a441b98d4308f5120601c816717fe065c02a84190682059c39f8759090213fc2cc85d3008e354407c84978792200a240c055007208cc1188b211b922d6c24e874905de11ee0df82ae842b1d2c1d387be832f1cec41180550072059c0cb875701322d7440884f30b321ddc1a1834d107a0f2c5dc882e832f059c4118039009a19343ff80550846116422a8233046220f425e84a30cb6199c33582150512065a236cb4316b9059e206816685eb0c64653416785ea)) (q (ReplayFast.packedGroup 6 0xa52117cc5113ee272c0f68c32826f034c05c8167005e0ee40628025002602bc09b83eb13ca08bc4e98d3d09e22b644ac8c2913ed08be1f982ef006613e427884f3166a2b642cc89f7068237246a88c73093a0f241f18959008e03e40a081bf0eea0ad4117831487e706dc3ba89ca87d70c6457489590f56274a0b3c0c50172009400980d1015e059c1f9815307d6275c18c8ae912a61eac4e643f381a202e40b383f31a4a275a1f9c0d101720314012816707120c6419c83df1c0a166469589de87d71e1c1c6cbdd07160e341fc8bce82cf031405c802502ce02bc69a4167818a02e4012816706321e24190c3df0fed0ace19c84b91a2d059e06280b9004a2e4c06280b9004a0f7c0b3802f0172004c062802500a602bc15983210f061e044e7895106862f1c2be841506150c8600980b90362279c4ad806f851235140378544856700bc029803309e616641908d2b12b9059e06280b9004a07e40b381bf056508560e382151b850ece1b883fb08f10e9e2c08aeb0b062cd406a84a907560e4e1938428871f016c1c3835f0b8215ec2c08ad7098a2bac67e435781be075c59941898676010a0bcc17903fa0622152c2a518450d1e573819e86430d0c5e342b796da157466783a885630ac4521806d0f7a0adc0268971112a27e43f88a3f066e0abc4e282d3872a0faa15bc06d0562290c44a82b7147e0c642e089710afe0d0c2cd877d1a5d0ade15b89f90f7a20da162c35706fd0ade03682b114860f3415b8a3f15f22bf40d28acd02a60f8c0828a46856f01b444a82b10fe2290a158c2b1160227e2158c971112a07041588a3f056e36344e242b79a663292158cd8d12e20abc4e242ad83561c5a150c1ab0306303a14ecd6502c50a561448d4500de0e82144c34306322c62131cbc9087908fe20f833d0661081e5c7834c8323064450f81a503e6242c0fc823f040e1704516833b04a3015c01f4207834a07cc4858a2712d60d0c11f8b188323081c0a981a7140207cc48581a507fa370c121817382e6064461b423f83f2223c513805706322be450f420783e6242c1038a01034a25ac11f8a1f111e289c0c1801d05e908fe0fc8522840f07cc48581a51afa081c11f827507c6092c5168d9b004a0ff450f8729171217d211fc7af03f206840cd832f1c7607dc16983c6840f092c5168d9b004a07e40b9820700ae1672103c0bd00b608d413a82a10e522ccc28d8a1f0a1a0d7c00d807a83e707cc0d881ad02a606a450082070f5e08fc3b9827b1b7e095a11fc32d0626287c518832f047e339c2788ad9185225aa11fc0af01721104012420787c606a40d881f314021eb43d88a2707fa287c4b5888f0686005c0d4831915c107fe210827f0ee507ce0d681a9034a07cc1fa81ff07ee27e44fe841f07c634fc1038c630632220a0ffc3f713f507ce0ff81a9034a06b40f9825113fe107c11f8d3f004908fe009868309e22b5c5bf872883ff06940b9802f034a06a40d681b103e609446ab80ef048e09fc20f819d059635340fc823f053a10e402c86390c7e18d423181ff0c5a104c265863d0c82098c230425193f2094421c840d02dd09460b98247092a154210acc2702e507ce19c841f087e22e45e4838f1675009612881f3004a26d410a89b3035626fc14480a113710a2601289b503e608544d981ab137e06944dd869b03ca07cc10a89b310de253418c879b0a02346a10ac86f04a20854196833716f626ec4dc81e5063215044a6421584a200944da81f3034a08544df81af136e015c6bb4215883e091c5ab833d03c20fdc1658215087d09460f981a5004a26d447781a9036206b44d989bf136e107c14483f710de26e445c89bd04a2311a144c41f066a091c1ff8c7a8467073c34d41f383e621bc01289bb046626cc5b389b90632015c0e3865483e707cc4774251863226ea119c86f004a26d40c189c1181e25320f9c9c1004a26d44378b5d09e22b64614894c804b21bc4e08025137226ec11988ef176e26f462f89bf159a0f8c56589c2830b329c2a0834b0a8a05fc0c2859715b2011c160807f03e500964a689bb063215044dd8251137e08cc47781f90ef61dfc01283e307da26cc0c78dc2804b0d0c18c801106162b3c2bd85850afe2b64277859b008e009469582c100fe05e413281f284a308cc47781db1376253412882498492346a128c9bb046623bc19e8319002213fc2be8beb061508ce11989b90c4a26ea119c233178226fa119c9bb04662ba45dc89b8846726ec4a68343046613e427884f30bae2b642cc804701f2270411cc419092e3542119c02f02d61762118c1b716b908a61c983be842b0a9c644420f86821ce2106c35b0e81082e1a1834111d5059e3108131826604fc10781670e9611a4114804d026208dc3df4167827e04cc3b588090686059c32f8789125a13c41ef8ad9168d04c609882310cc9059e10782330462059c177847b0416116422a84ba82cf04fc099880b0416116422a87ef098604cc09f820b101a12a439780d502ce1d2c2ec81b909f22cd46e4881082cf04cc09f820f046208a40268d610f7d04ce0998167041d082e3a1820e832f10641a2859482b305ac31d4133841e083410a806d037e083410a806d032e05641078051084604fc22a825502662004201413384621bfc3e182ad02650566106821500da065c3d38423027e) (ReplayFast.packedGroup 6 0x17540d1472f84ea2cda36bc23714a90a3e14786d68e5b371c274453d9bb614f4001472b83da2fb2393c07b0e4732441d5468b8a0e065a20ec41d0d1504fe0fc813f09251c46065870a8e1b0d1465144e9802213a2325c3d101f6192c23c470b802e133a00ec1b300391b8e0668d0715da1b8a384c3411aa91b9e0ed8523831e1c2224ac839008d062e00883190a45017e0d6805e82930cf40e7841f0c2a10f40b48495160d017e5788d1c803b08dc068838d09ea14342788ad715b213e429d801d00b601d403d805f060e000c23f81490315036e0e680da8cb306cc0e1865888830f2c37340db81b60e5e1cb84408e130fdc0b746fd983e0c742d3446b87361bf212cc25908d502ce01780b28a8b115c4ee449b865e126a210c32f0a8909fe210827e89030cec240436386660d8a152c2a517411bfe1a08daa832f00ac0cb415981de056211dc23b04ad1bf61e68ce28def2be459980d900ad1bce5d880368dd32b6462546e386be1b8c2f245af8bea16bc6d3441186be1042373c0d71809058611b80d102c112e625c82b284ff073413f439986be08dc0b0c16100f50e5e1cc83968dc72e441d64131827e04c236dc0131c551a7e1f18c3482530b8c1e781288ccf1a0c65f802484d3013457e41e383c6015c3ee414184d2050209cc6550d3e04e437d45358a1614d433345f980da17e45158a068db313c41e487ea8daf07fc61246d583ca0b9a369cd5700dd1b461b588208d9f0ce43f243bd877a3762366c3871bad1b2e2bc88ec878f17541e346c9883a2a52363c2d716f91b161e5893a82b7056c11246c381d20872360c3cb11ad1af670f806e8d772f0446646b9899e267235bc23701a20002355c06f18091a762cb85ea8d33033426780728d1f13cc2cc85ea8d1b083c529421396422db42548ba901aa084a06ec0dd1c3e2e5a242c3cb01710a7e1e0837f090a0a7a345cc2519011a0606381528ce7013406c83808cdb0bf431f466b8022148a144c2890b81019e0338d2a8c9f275c0da84a9046e193c239865a8ccf006406a81a7046e05840d3823718151996072875283c703940f142a7883e073c3fc4243848a0db423b8242854b0a9c15246618356069c0a9465f8d5a2aca32ec43b12ed195e6e98b708ca70f8c11a86fe841b0e4c10686768c4b07e46cd86528c47188c43b439389520e4c312465394e61abc5474481867a0cdc557433186620dae19c836b0901118628584608c9b325c14d45f98bf201cc16f87168c930f44436436b89660daa240c48118c1056e250815b18e102b613e80ac8c8b06d4320c4a9079a35e42cc8b6d16422f9a182c1b50952070418245c78b8e0d3231ec0050a5518e65cf898c8c670d5c06f805717f1097e19b8df1182505e612f8adf02f118ae0da8dca8c5321646cd88608c4b12a45b446239b3622ba310c20f1275187610788c28c2b0cf420f8ae48bf30b6c3cb45f184ea09f439488f48bd7083c03945e9931225541c385471339177606780b710e9173e02b8c408b8f0f4456445b3805a17c213fc27f0341169e1e58c048b2b0ff45a74593818200922c2c90f0af308942e3820e8aef083c449455386be0bfc5b6857d0aba0eac2fa8417193915461078a228a9b016c56a454980e6151e10784a5079635a2168c2d103ed151624d81a08a87306c5f44263883e098a29fc1b7036a240a185c34b00cf003c2cc85970b3615f4275830b00ce0c22299c3cb1445148e1af8ce889df12841e58b63069906161a1800f030913a618c846e87230e4461644d780a218ba26ac41f0345134e1c3857880fb00441864079883206ea000c07d000201e2267cc6d08f111ae2358542823f0c1c08f40b3899e02cc58f44cf96520092266c27d03450ab60da82ac88930d04279844884e309c40ce43a180220e82265c34106862642261ca8915f635c225ec39d0ab906560ca81f689030e2c240447f803211fa25dc32f0aa505e612f817888c7004c231449786761b62098c1330261120622b881888ff06cc27442f381920bca23dc00d0ff911e61a085be88d300544bd446383723832230c00f1701117e0678d52869f09a4161834e84e3068c0e585d48217042c138437188e20dc222dc2d50921116634589271236069c48842e985d22a9c1e88a1c826304c4329438f8182275a1b7c3e31b8a329a0b0c00502c102ee05d801b071d0d9e00b81ad0bd200ca1b1c36f06ce0d8a22ac41f04fa07340d04439879630721faccb11a550fae1fa80c707d5104e2d983aa882333dc2fa4403826204cc09f87a287ff077459943f5942a0fac06a890887e7125426143eb87d60314064892a87d7285448142a9855217b2127c47f049e169c1ba438d802a1bf21b1ca9708b506ee61481ed068a2ff205cc343037501be06280b9004a01bc085872306410ace1b48b58826f33c469e410b81a602e443d806f826e01bc0854137826e01bc06280b9004a004c06880af00da0d8c4e882b313de34f42788ad9185227c2159c3df0f1a0aca1b1c363172627ba1b1c78d01320e344f1421d9a2e356c1b1821c856b107c0e68532852b02640a9422f9a7a059e56d8c28826f034c03780b913d901be09b802f02ce0ee411781d901a602e43c782950172004c0698167063201bc4ac42958c6e2792117c0b901a6059c4e98959026e059c06980b9052a08bc4f242958026))))) (q (q (q (ReplayFast.packedGroup 6 0x271a0a4c0d9009a04060e0803a81ff076c19e80f1008100b609880db015605241cd802d004a0e1c07f86a91422151c51140ff829200940eb80ff143e288c10785990a321ca420f8b7e81ff0a1c4b2802b004a1e843d2817503e214cc1208419070e0d046a880870b32165c181830116da2cdc1d48277094e040207ec18f16d500b609880db015605241a080fd005a03fc59689e703b60cf4226826281ff0e6c35485e8805b052407e8241005a0d0459689e713d611e43748596805b075c1e683411332255419e802d070e022c226899d08f2166407f8325056d03fe1c383cd068235e42cc859f0b422db42eb85290752110c09584d1133903f61e68d510b322db459080fd0a261a1c4eb862b01fd03f614380ff001e0f346a8859b09d61664590824101fa1a1c045802102b627aa07ec34108320f346a8859f0bae38042cc8b6d0b2e1da44aa83870dfe2bbc59b8dad07520c0c18080fd04ee0d84080c49f0acd03fe1a08419079a35442cf85d71c021684294859b09d6165c56c85990a16090411d8175020203fc0f7817884770f346a8859916da2554387899c829308ec0a48693143d05261378d9b04760d046bc85970b422b642948d1b03ca0f341cd82a9089a0522154c1530d02022c09582df156d09be6cd8989074a022c06783cd0b4214a409582df133908ee1a08d9b047609bc154839d9af20df62cb832395b20c1602382cd81f2322a154ca11036a10f2137c9650c8a262211dcd9b068208ec0ba81e504de070418289fb031e0b340b683fb055210147044305815e07c40f7841906820f346bc85990b3e165c2cd85a10a16175c56c84eb0a52380407f8178859b070415ec121029e370a0bcc00d011628640108179025509be0ba81e50682195c4fd8d790b2e2b641ca804701f2029a11dc97312ca26240e983cd1af216645b68b2107260f8c090814f17c905d668d8e430a0902ae46080db015605d4026823b15fa2ad211dc04d0736108c2478305151d05d6510899b02160d0c1ca8ab90b7e165c56c8b948157036c0558a510dce2ad2055c13101b605d4211839b14a2288408581d3031e02ac54784a902de05b420384050242095c136837d01160af434b40ab81be0e545b080ab02da0b3411d4175809a29444cd81d30ce62bdc01d834313d20cb405783870a99042e510899b0d0e27a206dc17501b609bc1a088e30c4216642cb8b6d16422b6402380f90216241440a8c8b11e9042e488834115b201240f2810b162224da085c34115b21b1402481e50c560e7449383231c3e0e6c49d84a102160ea21cecdbd0c5623d449382e7837e0b9a137c93901b705d406d826f115e225c46080d70a1e17da137c0db02ea0e74137845100a211a42a8844d0cb115460058a11019a133c1b94469801628fc4fd80d7099e294a228c26f08d2114406b838d09e213cc2cc820f15ae2b641ee8d01133a27ac68d83870bc62c52228c34100160dcc1e580d3180909be2288551071a1f6413745518016054c4c485bb090a0dca234ca3f01ae176427985990d19114651f87d9149d0e7606d800b13362a3c1a1824981ae169c55c40db81b618744604219899e230a06dc1750262002c228834109ce002c10c81d9089a036c2a8859909e617641ce866681b711340ec84690be21a9406d82490b2d036e10780db13d517c60ec872e88d322c41d2c20f13390e760578396843317c410c826f19d508661a0800b005210643588469036e33545a684f109e616641a683a5073a344c0df86110c06183410c81350c1e007c30546b191621a32228c45102ea04c435881d91336288422680db13d21a94397c4f104932b6412446b1956a002c4cd8a51036e121455c45f193f6287c0db843d8af2288a137c4f30b32083c55b4175887a0e6c0ba884d124e035449c826f022a022c07b80510c2e2e9c49d82df0c6909be49380d5120a249c1ee8d0111ea0e1c2a3893a82eb10f4137861d02ea034c2ec84f30b32083c55b800b1aa22e2c3be426f918209bc0bac44d02e909be06985d909e616645478ab5037213bc55c4175831e1ac4137817488a320ac4cd443d887a24e41a088e30c4216642cb851915b217c402481e505f510f621e84510c3b33ac287c4f30b321872228c43d19d613cc2cc820f09e22b64069800b068235541e4899d1a3631d40f280f9166213ea21ec1d101a633ac278899b15b20d0c68d81e509f636a40cd84170e5e27a208ec05b00360e1c05b85af0bea138408e850e861b0cf420f81cf0c2a10f41f1849d08a20c322c1c4a907da2a243b28583064e36923b2ccf715111d861c38196886310c421683e3064e2ddc18a475f868226123acc1ad0362054a366c23701a201d22f1c1e504ea13522c6c1670bc50a062cc820e81bb0f6c086858d050203722afc05b0121144e4c486cd12a90e9e1f683a688e3105c5f743719a7617d215ec37108e2157a12dc95d01762642048c3870e520d7c1d5807b05220e1c02d81650e520eac03b807b057a096c2b1851301211b861a18c74874f0d7c1d385f4871f106437040bf871e2a2c05f89e4871f035c1c747538af62a223a8c1ab0362244217ac01105e9190e16d86428e9710642614749985232c46a847478fe225aa1b7c01109d20c641b7474596e2195c19685d117311a2e17f868b18511d060c18661181d1cf60d68b5c8e73) (q (ReplayFast.packedGroup 6 0x2ee44d4819912ee26a420c800b05620bdc4c68b9f1699066620c8341036e335423684f909e60f8c2eb85991aa20f2418a8443184a131c114411397721dd4089415597ca055427d411386860564098811314be08c42798599041a171c517411382f60144089416b88320d0c0058231036e13e427880b90bae2b641e48a48822710641648c3f0656066413b8a9f03ea05ac08981e5089217620ccc343001606641f580f716ba02e430086d882b305645dc88e682b304c40bd8051177205ec1c98733062a0fe4202836302b10e4e484835b184a20b447c836398ba09dc07b436186660d8c188430f992623a217bc775033306dc0dc8a42807b0b0c17b402d805a00f4451830f10be04c41c988ab06821bdc0d286931152066444286330c821c5a187c02d007a228c42488ab068204c442f830f11521f6438b8361072721cc343817b11090d8670f871d11090c3e42f820d110a0c3c3438872861f0cd4303427187f20c3a01ec03d005a25fc1a18271140a0f341b080f909290d8653983431916273c40a85ea84e300f4016897f068613044e7827101f21452138c02d007a29cc1b084c107ba25fc59883c5098e0e4c53884191ace07941384393805a00f453983610982273c05e81e3139e0e1c53985490e2d0d8601e802d1236002c1b0869914090d8648d800b0982273c149c68f0d0502ae34a80ab0d2104ae06780c3004902ae1498696807b00b4095820d00ae2be419b803d0156072c1cd80f0815702ac0954239982a04120ccc0d9066e1c940cc86688257083401d812b06c2002c33384f30b32317c11c89850f9e258211cc00b0cce13cc2cc84f90bae0e6c05986e101f2139c505823914190d8646f88f1165a2402095c03b041a04ac005836109ce25821b0c00b01a6322c120c0f90dc104ae01d820d11be248c48083cd020f0df46a8403b86861d7a016c02d020e09041b0886b06860e4c01d88b7025618cc448868710fd00ee5ff8891079a00ec6bc439390d6234c61888910d0e21fc19b860686c30904106885510d620ac448424182920902192c861110e1a1c43a430390d2223c343887c85a703540648886848304c4120817b057b11ac38442b78fd613c2158c1d119ad090642081310482210c34382a982f62112120c131048221041a08e1f073a211213bc1bf04ed09be07d84d284830e6c0bd805107d603dc120834104de0aa43ec871d110d0aa638e888e84df113431d424187360fac02880f70c76212c1cd844d10a612a4336423b8a8e215a0c6c41f0969041e01681070292063210acd51171a19da0c6c34102620854106823b001609040c68b8b09ce258a0c6c20d0262085411d8241073606342ec84f30b32083c5e089ae848304c410a820d0476002c1a0839b07d6176463a84f106822b6402481e501f2322c1648c3f03460cac1e3423b80a20d0411d88db11c209044748641036a1dd446e424191c2236c067839b18a203dc46e808b0c6108ee11d83410482240c3438d7906fa23ca120c77506820b2412086411af206942cf819d0bae138a120c8ff0a7e161211dc341178208ea10ac20d042a04c4120826f11b60d046bc8131037e23b42cc8b6d0e1e236413bc27d05920682137c277068235e42cb8ad9009207940df826e84ef09dc107890e84ef06fc1a0859715b201240f2826f85920672120c3410016139c120877512be06dc2bc896e84830d0400584191aaa0f240698ceb18ea13e407c85d7100508561068215048204fc4744241868204fc11dc90b0d0e35e41be88fa842b083409f834119d613cc2cc820f1af228ca106c13102f70f741f041759ae61ca2095c04d08c9041e0168149025605d40bd813106860f740838d0101f2145447e417b8262002c1a180d302f631d20bcc0931bd105d6016814902ea317c4d6417591d6002c06989b10796128437e412b829204c4095817502f2317c518417990560d0c4a48335165a23f420e872482eb04c44b688eb135a330427a850d18a2022c4bc8c8109260d6c35b899082570524028817502562434005834301a6169c51a412b9056003404580c912960f341a184a10b7e16640958b6d16420694218412b8b2e166c2d08ad909d614a468d8021025607943634175829205d4475896d19d613dc2798aeb0b3205e44bc81b709de26c20bccc7f06b6262c4d8417581a6032446d415b9b5a32442c841498262036e19b8aa4815704c419b82d2807716645b68b21041900b606d8131015600b40a4804d00762bf445f403b81b602ac0168131029200ec04b81c106820e6c211841902b622bc06184a902ea225c0da862b0b8a36f417e861282b7123c0a4403b8382013443b80d90075052644488630d0e21dc31181c1079a0d041ca823f117e35443208599036a2db4590889707260f8c15e402d8156036c016804d0292123c0ad8179042a02bc0618c6b02a50856026814902f20e1c57e81530a8e2ada0bccafd13cd05d60e0804d15ee1674196827517be2cdc22985c5153a08520adc48f029201340ba80af070207040ad80bd0c9d05d60a485e902f20704026823b0c9e05d41c3802b07ba0dcc1e58609010d08ee15889c7070e151c52941798056106402683410736074c57b832d09f62f7c0f2845708a6346c1d9821509fe2b641f18b210b2e10a46a884bd074618120bac1b50c56180c3e9415b817a) (ReplayFast.packedGroup 6 0x304061884a807b00f412f803b114e023c454803b10be0d0c4558419013622143438d7906fa21ca04dc03b11560d0c01682ff07ba1fac34e408f807a173c01e803b10be22ac1a088a709820a9c4394067808e10640cc403d807600f4442802d109202cc455403d820a00ec01688ab114e212400b84c1052621ca01dc067022e0d1c016803d013601cc08b83190076023c27480a902320f445de41198f321e7420a8960822f019c1ed8389007a00b404d8011063200ec674834b06b6166445a84f3011e339c05783b70782116c0b4410582620c82047c9231242023c46f40b3818a1c2c039409b9926019e059803d005a026c0338a7f1306023c54040678632045c08c8067020904661798a0a822f0bcc4b0409b813602cc01e85ce820b0bcc50640b3816600f44c18343024e00b2059c03d005a0c6401d866a813700f404d802d0166247c480803d005a0c6446f86a319ba0b3447840b38f3e2824008831915020d044c181170166349c64581190481026e01e802d0632026c48f8073079613046ef88f0813700f4016809b150213044e983191a561664279892c81371e7c016403d807a09dc016831900ca026c01e8105061d08fe0b4861f08b62e920f8c33906d61c940cf409b805a2ba4082809b11d50416016803d026205a41ec861f05aa03e412b8b2b090e1fa204dc02d15d20c641a0843b1a56166c275808f11ba13a41f18011063206f462c408f88320d0418c8d2b0b3e175c700859715b210ec17a83a10f261504023807f04ca07c40f78b0e807b00f4016808f05820c642e0857f0b3637644d8408f805a1ed401e4067868600ac008831905fe106469582a319d213a43c985990b3e0e7c59085d71b92380420a403d805a00f403382c5011e026c162810512ee269c22681db00220c641a584e90b3613ac62d8702830b0cf43648615072208fa082c10513fe022c1d04105858a00ac18c82ff0615023e162808f0137063c396408f8632023c32e89a8811f019c1628319013627fc52f87cb0f8e150427483a103e207bc20a808f0112093c0e0870081370c6421d809b10620612033c131020a013457e8ac7134e019c52e81d305d3063c15840678056019a082c105058b0d0c1a089a8820b01342118319091e0bf433e81270c7100f6016831900ca00f401689470416062a01ec02d06320194016803d058204120eac1d50a450b061a0818a824f004418c8ce907420d6c042837a820b239c4a2810506820c645f983f500910416473802b122a019e18c82ff00cd00f60168ae9041600f40c58946807b00b4574820b0316106418c8d2b0b3e175c700859715b21664590801108de0f941f48ce905fe1d3c473802b05ea0e8420a80471a360a8c132842d058201fc0f7848b06a100b601e8105114600b45dc88a6820b049c01e802d020a29bc12fc13104730c841a34127820a00f40168a6f12fe246c09883210c3e09b450280f91b42032c38b41058292049c082416b81d2348a093c13106c1041601e802d123e260c0828a81130604c41ca87b714fe049c6458c7f022230941b681f70a89049e0b58a3a820b247c098817b0167274c0598a0901f6368201ec105007a00b445e8277024d0866009861f098203e403786e0824f041401e8131005a22f4460884d00260c8444480c50431041601e802d0262049c5dc833716ca2ffc0828c5f1199041644d88cf111a2f6c56683e3111a219c1a082391aa204144598597034a18cc56c887b04be03ec2e64239836a08e2097c1b90db5049e098803d005a2ee435d885110ce004c4678419068205ec44680c51672301427c83c90bae0904401403d807a00b40988277025e120406d8997155e181c1a18269143a279465185030a4e03ec50e81db167a02bc559808b05d2049a097c0db025e09de5808346825f265c558812f143a2ac41a181c10442011c65180f919162792110c4190a0a2b642eb85970886111c6a884c703ca0f2457a819c825f013420c8221149a074c57b838106560f741df83c1098e0b540978d67029e388a110c1c1009a108c559848f0d5a2a2c17e81b50cb5044e0dc8baa807b044c016813104ee0b1401e813d9562266c5108363018a368201ec03d027a09b44cb413d807a09dc0058221089a0bdc15a8ab3027a133a17bc44d056a2872110c22104db109c0cf4221955e06fc0b58a4d032735f454f825682d30f6465e403d84ee002c17b827700a209b401e8a8b06720e24198403d889a0e4c1ce80cb0bb213c456c8d1b03ca070c10f81690442064c01e439d889a196419c86d113f50e4e0058a1d0196133c559426d801609b417bc9651312032c35c426d85ee0e741c98a3f031e06f41ec819f02de04840b68257080e09b41bf4393872606e450f80cb06c636821c9c39316b90e761ce816b02a50e761c6839389e22b641a0804706c703e430f42f780162a2c55781b90832197c5a642c5826200b40898321132e09dc1628343001613041ee89e500de24b463a84f101f22b641e28d1b059e079426a42c595622abc0b58a4d031e06f4158c3dd02de101c1fd82c506f109de49a88e3041624e413b8c93126d09de20c83d90c3e32f407c84c703eb011c0cccca9088505661a08c04822700b4089815917722f044d34159805a2ee40898159041a2f0451680c51b4203e407d8c8b13e9044e0ac81310226))) (q (ReplayFast.packedGroup 6 0x7e46db4071818607e403880f3839e032a061c071007a108c02a844d030901c60618071084601540f8407180e203cc42a80c31122023c4678d07019a13dc29381070252235a083c0c300e203cc42a8891119e341c2788ad901f221ac1a18ca3191621fa079cc93011e07e408b808f0682030c038810710a221146bc859715b230a442040c3818601c40798855002e233c67580d309e213d427b8ad70a1a2bac03888cf098221fc2af8ddc81e7324c079808f025707e408bc1cd019503ce083807110a2212c26083b906be03cc42b4107811e01c408384f30b3213c456c8c290201041e2448ce681ff107c3fa4071992601c40d2803b03f2032e20f8bee816b0b6c5b74071816a00ec03880ff020e02d401d81f903c6032a07fc071016a00ec0fc86710582078c4734071816a00ec03880ff020f26a4162894705ea060c1b78a5e81ff0c6407f818b06860bcc4b640ff8632062c1a180d98982096a065c319051223aa038c0b5007607e40088319068219c42748ce907c60b044c688e7067a107c0e7843f00e2015c32a40718caa26ac16e81390df602bc09d82ab00e1030e2118055064102d6649803b063202d406180cb188e26a2065c3190686345417a859703f6176a061c011063238843cf89a8816b004418c8d2b0ce237ec2cc81ad035213cc2ec80b50f3e1b4c4bb40b58632311c4c6408f806600741368033003a00f401d802d0262023c05a8851119a233c533889b03a2064a05ac0b50036322c07c80c310a62154420820b008e06fc11040c381a6339c37084f310b621ac2cc87ce816b02d417f80170cce13c405d80a90686139a05dc891004a36f4447408f83b2023c4468851119e005c22688d107a20564057839702ed023e04780bb10aa21041058c8b10ae03e4656820e8177076405d83cd089a1b8a05dc2bd1121023e04780b5908a210c3438840811f005c0bb866709e213cc56c8599016a023c435887f0686328a047c341099e023c6518880816b15dc4484033803a00f4247801d1c3e04c41908032811f216443680c1011d019e1ee812d026a00d614f83c4806700f400e81bf007600b409880330176019c01a82e9108d019e05d82ff006a210c42a885306be36f43a94035813221f41c38c2f0fc500ce01e801d02621fcc1ee8c68803b007401a8347006a007401e803b005a00cc45b83410076212c01a803d005a324c0a98a670c3e218444a80f9037a03fa019c033192602d41a1801b018e05a430f84c701f21b8442a806710a502d6420886b10d2032c53381b909fa16ac42e403385fe21144488887002e0d0442d8c93111e10640dc803307b20ada04dcdf105f6337c10d4035807a00ec016809b006a02d44598867119e0d0434988cd191603e406180471136074c11040c388320d0406c85e70b8902d6061802d007600f400e809b006a02d408388d3116e21ac1a183cd1bfe19dc19185a8820f0d04061802d007600f400e809b006a02d41e682d3022e041c430411786be03cc46a83cd0429030e016803b007a007404d8035016a0b4c06140f3841e2e3421c40c3879a113400d835f061902d642d834311220704349888f191603e407f4035803a00ec016803510a2223445988cf0e22234201ac09b003a00f401d802d006a221c4258425116e1c2c1b94035816a030c07980cf079a21544698d07037212a427b84f3006a2bac2cc876e81e7030c1e680f310a635442cc8b6d06be19da079c0cf022d030e42288910fb2223a05ac0b5019e107c0e18051191611340d080a30c7502d6422889101ae339c27985990aed02a642c88690dfe21aa04dc03b003a00b404d80a9016a03cc061812b10fe21ac3438890825711ac08284190b320c945b68b21095206641d640c382a621f444788d310d2030c46a411981f603fe1108046815302d407983bd015102d607f88b3111a02d443d40ff82561774443409b807a026c0e0801d067a03fc588821104c503ce459888d10f6233c43388d101870b7c32540a9912621b435188808137007401e803b005a03cc25580a90186014408c88511096210c429885510ae129404d411985fa18fc08b88cf116e129446b411799ce13cc2cc8105111a1c2c468410588d63542061c4ab018621444258843022e2152061c1c3095603cc26b8ce709e213cc56c8599020a030c0d9888710ea21842658ca28187030c44e4105883e070c5e488708203219c107886c815302a4032885110821a8c42240d9836a363a00ec105007a0074026811901b2040208cc03d003a01341ee81c1007e10841968499077d026e20c82ff070e36f42e285a91b6610a200ec01d007a00ec01681190982026a0ccc3070851046614a884a813700b401d803d003a026c05dc8510132233204dc01b0772026c469809910a9026e04d81171085026e1a080990882235200ec03d04d204c401e801d089a070c5888d3917e1023e1e58158803b130401d802d003a210c43d887f00de339c279828111010076016803b007a026c08a808f10aa21ac45b801d03aa2272047c03b01ea023c05d88511096045e1c3823a817700b401e803b19ce13cc2cc80bb03aa030e44f820f113502ee0168ce709e6166401d80bb1166083c1b940bb807a06cc0e18b1104221a82059cce709ee2bac3ad8b910755026e04d80a980ca210a04dc06510a202ec425408f8d12) (q (ReplayFast.packedGroup 6 0x1fc02a8bb916ca0cac04383430172284c02340878eee05ec04340558bde13dc57584f509d613c456c84f90a9e2cd40d8800b1772015401c8087068602e402383c90ff5021e4d4896d019a139c1e6831d063e2efc688405582f61f443bb81831b060b5c02a407f804e007401685ef09e6166427c85d703620d0420c846d1aa20f8c1e48313097e110a01ec01d005a009c01e88e3017624e201ec01d005a009c01e800b010e17bc279859909e22b6427c85d700160d0420c8c291aa225941e484e708861cd44cb403d804e0074016803d00fe17bc2788ad913360d0c0238d1b07ba130407c81e516620f146ac873880ff17bc279859909e22b641a08419185235441e4876b09e22b5c27c85d71006043419080f90eb900f601e801d00fe29440078087933624e4510834309ce04f203fc03d003a00b4013875103f2014c5288939030617bc27c84f109ea153c56c84eb1b060b5c4cd8055801e0d0c023829d017100f60138419068200740168751007a003c0c18c0f11c617bc09b8b4d09f2153c6c184d9133900f648889730077059c2f740278076009c01e801d177222fa01ec0270076007445f803d066e2a5c00e8027007622fc01e833700aa304a01ec03b004e234c01d802710a6233467584f115b200ec013801d005a30a4434403b807600f400e8cab005900f60138c5f007901c61a68d5100bf0d0c435403d803a00b4431884d1182225c0f68d8b041213c2013c027007a0cdc02a8aa4807b0074016803d00be293c01381c7133207e455a84710375017e00e802d007a060c4cc81f9156a303c0dd81a50cc2105c0d0819d04f607da01ec02700770074016803383f203ca013c01d005a009c019803b00fe01c402f805506c2002c1a1803c80bf017c0d481a500aa0d8400581f9185213fc279808714ba0ff41478314810f015465f817b032101c6038807f80aa0d844a2807f0e92252203fc055079a05ec48540718eb2017e0058b5d09e22b64614834300aa0d8401ec055158e139c0bd8a30807724dc01d84ff09e62d7438d8937001600c435e82c6807730a455a403398be04ac6498033126a24e436287488067324c0fc8c6500160d0c0fc845916ba13c456c8c29151e09245584027804e00ec01988e9001626b41a080551772269c273817b12d500ce013803300770074095802c804f009c02a8361192600ca013c055004e00740168033135a23a43ac8b5d09e6166402a8d5102f625ac1e689a6806700744cc4027804e00ec1a0801d1335009e00e802718a2238c005803d0066265a01ecc51048e072426080bf0baa126c60283c9077d009e013803b8f6e30e46404027803a238c0058997004e00ce2738964804f007447184c1003a00b40fc80bf12e6014c0c180f50c5a103431d401d804e00ec00e805f00660d1c42a403380be009c01d803d006600741a1861f04da03e41b388b680bf009c01d873b06420072019c033003a0d1c047401d8076007401388ce803b0074038807f00be00f41a1803b004e22443578687010e22da00ec01d00be01fc01e803b004e224434380879b3621fa03fc03b004e233c01e83430076009c260887f1bfe0e1c05e86c1040d01c601d8071004e234a02fc03d0076009c03888d310aa233c04780170362121446b403d8076009c435403b807607e402f8057007a0c641a1879305ea0e841a58181030e165c56c8d1b008e07a403f824f0ce9017e01e8343024d00f601d81f900e200f402b80c2807b009c01e8777064100f6013805f1352009c01d803d086a0c643bb89790982257406c80bd01ca077435a840d0561017e01389a90632311c475403d80e226b4013c05f01220d1c0488027020200f2013c03d010e009c02f83410152216c43380970d5e18a2048c03d020200f4043841900be024445a835b0986039c19d802716e22172048c03d0122040604380bb985232a43954091804e024426088588123009c433808705fe36f42cb8100810f021c02f8347010e009c03887370641021e0388027119a009c038803d10d20d0404384c1111e18646144087804e01c401e886910fa006c05e805b185213fc5b6850b0a3202446ee403d80be04a400e805f1b36041c00e805f007a075c01980270152021c446887b06820462043c033015200ac083841906820bfc05d83cd1af2021c2cf85970706175c56c8047191e110a05dc02700660bfc03880bb0b2e0412054c02700e20bfc42d80a910cd041e083805f025300cc1a34107803a017c6cd8071004e23340198302804f017c01d8071020e04a41a38435063200441a08ce91a56166c27584e907c619c41af8969004e25da094c1070ce21d1c1a389a6820f0c646958011068233a41ad859b09d60dec0428d1e80bf04a4038808f00be214c4208107025b0d8c3c885050bae17842638168820f04a402f8071011e21044298107108a0d044288d790b3e175c395405f811e04a40838341002e017c69e813702ce192442d405f802e01c40478129020e0d04447886909ce07b4466805f04da054a02fc2db00bd04a60838071063200ec0fc80591b6d041e038803303f2014c08380c302521c7c190412984321c841904107898200cc038834103f2014c061810703da00ac17f801b0252214c4288843070e156a094c341045e01c44668c2f0d55041e420886910ce0e3c42c40c38632) (ReplayFast.packedGroup 6 0xedc03643b989ea14342788ad715b20aac00983a5874a078c1ee84c1064201bc0bb81d700b6027407c8c3d00690ece25c810a874b0aac0bd438b99d6075c5c9806d10760e340f18c4302090dae5c1872885670d1420c88071b3d0a3613e8de3099909c60698412844b0a3413f8c24825708940958c5f041508960ec8265022a004c1d281f9080604ac105822502720da41ef8333026e118c03680e9056612c45b9838b04e108960ec826506d604640db8bd309f22cd4112813686d704ac00983a50eea082a095c12b0132099408a812b03f2100c1b5832102710dae069812b03b20d1467386e909e104ae09583b90766107c1dd806f01a20daa1ddc1d903da0d142ef8ce6807b339c27a850d00260d7c2f2803d00f50ee600983a4876f32cc03743b383b207b41a281190bbe362a1d2c31b03b1016602c83a4875b08246e681e28753373416d8d96847b0b040bd41418d4e08f46b78140874b01b407b82db0c6a2e9c30b43a381f2367a1d0c01f0cc50be6066859285e706bc17982f8855b01b415681af024d0e7e1af857b0b5217d434f83ac85c70f3c17142f980da0bf417c839716bd0dc61f18370835317d42c08aeb06be009c4c5815282c706a43798162873b1654082439983ae01b41d38104869714d41a54397894612a410741f383e606b2171c2e3094215521c9c1d302dd0e4614781ad0b1a096a1c7cd9b02750e060f681f3042d0df60f280f901590dee024821709fe06dc2798cc102150ba603682e90df10dce0dc806c86df320c023436b8f6601b21b3cd9b00d90d8e2d984ff1945057e06484190942262c2d885ad166a1434112842902be00021b0cd9b02790d4617f8319032e141c18a434d87da2a240da8d048077082406c803b0415094e6e684a904a50d2e332806c8663035419841618366058200ac0150f290c4e3a18312868706d42c143418392290207fc33d01fd0cc600d839882c3004c0b0417382e605ba056c67b065e02b218cc2ff068a00ac20c83188103020426d4325836e2d32191cb490cfd0c7e11d822f04310c6e095822f04c90c662c58a88862b30a4093431383862fc434d431183660e3427c84f50a761434187c6b7181218f4187401781a201941c68c67002d0c3e00a86cc806f06e401b430d81160c2e007818318a90c0e0b382af0231026e0de809a85ef0a842f9821885eb2dc4094401d803a1b5a179c01d0bf10ba600e83ba85ab00743c542d3803a0f4a164c01d0e610b1e00e881e858b0074560406d803a01b2160c01d0e990af600e8940856f007449f42b1803a28a2155c01d10450aa600e881a854700743e0429f803a1f1214ec01d0f510a5600e882885270074427428f803a241a144c01d11ed0a0600e894284f700741eb4265803a231a131c01d14ad097e00e8ac284b700745134255803a29e2127c01d0635092600e8a6c8483007453d423b803a29da110c01d1279086600e8aba842b007440b420f803a2afa105c01d1175082600e8aa8840f007455341ff803a2ab20fdc01d143507de00e899483d3007440441e3803a2aaa0ecc01d1191075e00e8abc8377007456241ad803a281a0ccc01d1449064e00e89e2832300744ab418b803a27ba0bbc01d13e1059e00e89c882b300744f64153803a27ca09ec01d10f104ee00e89d0827300744624137803a232a09ac01d111504ae00e88a4825300745254127803a28e208ec01d14b5046600e8898821b00744fe410b803a2952083c01d1225041600e8a58820300743e140d9803a24ca061c01d123902fe00e89a2817700744b340b9803a25d2054c01d133d024600e876c811f00744324087803a239203fc01d134101d600e89a480bf00744c0403d87c637e201cc0d1002d00b607d8c74802f08dc00b800100ea0c1c002847e804f0d7c08e401d803a00f401c88c1003a00f401c8863005a02ec0134039807a00e41a0805e8073021c01c803d003a00b403f80268073021c01c8bb9003a00b401381b1007a02ec42d893110cd021e01e873b010e05ec4484087803a00b40138039036200f44988bb9119d01c6332840880732ee401c803d10a201c401e80390e3e0f341544071807200f442a8841003a00b4337807080ff05ec05d872080cf03946ba4055846e024201ec055003a00b40138067007a2ee4105807f18fe021c05d873f11ce05ec61288db03fe1abc47040879772007401680270eae251c0bd8c25121a07fc357892e80ff0154033803d17720074016802700fe02ec47388dd03561b2a03fc027003a00b402a8067041600f45dc88eb0eae245c4a3817b059206ac0c1890d18221a1c35781e511fa13344974067803a00b4013806700fe0d1c190881100f21daa03fcbb900cf01fc00e802d03f2189c043805700ce1d12043c1c70b3a00fc19685d116f501fe00e802d004e00e4043803900fe13041ee8027003a00b44cd8ab114a227a40d5800f03060e1c22e81e5017a016c0478a8f095208dc393835b06f60de46b7840f08161b92048c1ab0a79023e07281cb1ba2010a03fc039003a00b4013807f010f02ec4cb8973035615e44ce407f803a00b4013899b156228841a18625021500e600e802d03f20cdc01c8a9707ba05ec12a81f709762f2a01cc337062200e454b8c2480ab00bc00e802d03f2014c01385ef09ee2bac2788ad909f22cd40d8800b007a)))) (q (q (ReplayFast.packedGroup 6 0x1a627884f515b213ac02483e70041019600b803b03c6012c094800303f60d140168193018a06dc6cf821701f20794056806d08c607fa025c0170076000c0fd81e3068a00b40c9808b005e0144034818f04122ce42788ad9009207946d483730095005e001802f00a20234039825b089a01a408681c3002e0ad40cc80d306be02cc1c384550049005e032806d002e06cc11b801f04d501ce0468065000600bc028801301162ce427884f515b22b5c275850d169600840be807d00da00e404983450092011c0f280f900e6322c04d407d967213c456c8ad716960234001802f00a201f404983450092011c0f280f9015a062c5ab807281270b14034810480fb0a1c0458013167213d4275802102fa13c456c8ad716961434062808d00ca0bfc0fc8003005e0144015817f069201f403581a501260d140bb84270bca075a049c049008e079407c821f015a11340c5407d860e0964000406b800a13d42bf84f90a7601ac03e408d85fe000c009802b011a06dc1188cd307da13e427884f50a7613ac2868093018a022c0108a170691024e0db846d056102360328003011a0ac40868345031e029c049826d0331029e0de8003005e014403681b9042e191c0f2801f00950236001802f00a2004c062808b167213c427a84f715b22b5c2758527169600840be808d020a05dc64580f9008e011409281e505ae086c0e8806d022606ea046c08b00262ce427a84eb004205f42788ad915ae2d2c06281f90262000c0178051068a367c02480f903ca01cc0de819b0436012c16181b900da0bb412b40739916059a025c1bd0c362e9c10d403b8096314401d81190076000c09a8073068a00ec025833500260314016808d06d204f4213806d05d206cc11b84f9026e15ac16f864c811b01cc0468073068a00b401d80a7027900b606280130059029e02581cd083e01cc1a2803b1a9e079402484ff09e633ac09c408d8096107c0628345066a004c03682e9036608dc18884f909e215ac56c80470092046c0f28b83052d01ce0ec803b8006004c039808d014e0314045803b020a09040c181628077000c0258073014e022c046833501ea049c692823b04de04ec22a803a81eb000c0258073014e022c0468c29061613fc2798ceb1a4a042a053c2b1035a0d141c0408d80e6319402540739782012e025800304b62ce42788ad9011a01cc12a408d98520b12039c04b00e60994162800304b62ce42788ad904de062c1a280d3073600bc6cf804901f207941ca80ad01ee029a025c07301a60e6c001802f011a0ac459c84f715d601440ec808b009601b407b861701ea04146b78d2c809706ec0958003056209bc0bb8b3909ee2bac2788ad91c060c74025412b80060ac459c84f509d607640458013004205f4069839b005e090402c8183073903d663f835b131606ea049c003005e33ac2788ad9163601441a280d3073603d407780250c021d82046c34500e6034c1cd8003002600bc046809301de04ac18d82cd1b3d04ae001802f19d613c456c839b01de0d14025c2e703ca0b3402540f5826a367c1be804881a3163409d4093811a0d1403980d30736000c009802f00a233ac30084f11636065c56c8387012600bc3ba81bf09ae06dc086811902ce1b541bd4093868a0c6c6148d9f027609f425b408d80e6004c5c5806c80e7000c5dc81d703320d140628b3909e22b640398d9f0e1a03e4645815880e72ee409c403b862201b201ac3650e65000e08a80350076000c036807303f204fc201808d04320ccc1ef86c2811b01cc001806d007600d409f812b025e06fc1a280d319d6367c27880f915b22b5c02481e5051a05d40c54073800601b401d8035025e01cc0498c2909fe13cc675827118a20eca039c03b025e0d140958073188a0952039c00300da00d41128c80800700ec01a812b005e0a1c11782b309f213d429d850d0006014c12a80931902314419a823703660d6c1b6830f02c209141d04003825e0d140958035007608bc15984f115b2011c07c804903de13d428684f90ad614ec0398115050e0bec0a6823703662f0416382a901a2086419983df179e0c3c1f18c53011a0f0c00185b7003e0b4c38340d1836608dc0a680d1050e00bc1cd84a505fa0a6413a83dd02822dd407a42fb97821dd413142b399d60e340498bc104e32ee410c422f825e04ac6148adb0e7901ce01d803500e62f0412f409384aa3144093403b825e00d408a8013045e100c0bd4035874600d401d812f068a00bc19f80930132086467584f115b22b5c02481e507ba130454b818b09760daa049c12f0256004c18f80d319d613e427885d715b230a412a83dd056500ee0f48321025e00bc01a803b049208241a28ceb09e22b6402481e503fe33ac2788ad708c6005403681291c3e0bec3598192806b04bc1a2809319d613c456c8c290092079401a8b11049100d6049812b19d604bc1a284f115b230a40698d9f01f217941f18ceb09ea0d7c08a84030a1a034c00983dd09820f04598832b070600d41388085093a01dc21b805b089a04ea049c12f068a04ac1c583a3042a0f74260806f19ce367c27880f915b200d46148093062608ea1d1c12f068a04ac260861f00de0e8a1c5c1e906430c84103412f80260aac09782c5071613c427a8ad915ae14341d243b7810a00d2097c013077233ac097803103ae) (q (ReplayFast.packedGroup 6 0x4c0f0825508320d141b1838e805f01040a6801304aa366c038813b04920e1c1af8350802700bc0098176806b063c0b6816f046a0f8c15f402f80060af402a82b101f60e1c600851b0a1a025c00182bd03b2019c61d81e28027016401782b10076366c03680cf011a108c1cd801305e60902009c0350e6600bc158803b1b3601b4067808d09520aac211839b0142370c5b583e3046a11dc2f68013170e078c719835f057e0fcc38986bf0236028c36e40a180760aac0e38121029d00d601d802f056202340508035046a03f2050c03b005e027e0e38bef065a094201ac1c71b3605cc1f1835b00da033c254803504820b6c0d78569053500d60e38d9b02e60f8c23a806d019e0aac00981e3057e022c0ec4013866e00d45c3801280b300bc158803b1b3601b404684a908460e6c08281b5073208dc0f18acd1a6e090c1f1835b00b2070417e86f480b304140368237003206d406784a90482016416d8327053615b41d54047811a027c0368419068a0e5464580f9008e140c29385050bae03e422f85fb077e04dc1e48adc813f366c01d409d8f4e322c0888bb500f205bc0e981ac813700340458c9b08f5023602082c5068a00bc12d881d0076036c10482ff011a062c05b80fb06c6150c20b82750342068c0e081cb05a2095402b880f0c8601b2046c041007600bc12d82c5068a366c645806d01f2011c281852708be097a020c02f00760234020839b013603c42f9409b8d2600ea020c03b1b36073c1a2833d005e00ac0208025070e02f404d8af9046607ec0f2855317f5026e017803b1b36009419e80570fe608cc0f28211013601240c683c909fe124428c816501f20f1204dcd9b004a02f41c3833d03ca0844024818d09fe12746cc40418076366c1a2802f0192010402b841f00760d145968153079e026c02481e50465026e19e8ad9014211341cf81928083366c20f81cf067a2be4020823304fe06840f282cb04ea012415284ff07c614642be809f0bea064a049c82100ad023601782b103b2107c01d833d0142078c1af882d0e4a05da03ecb2d0275019e15881d9055e05da01dc003057a0d14017828f05262cb4144808b0192322c07c836f079e0a02017c003005600bc17f8033057a0d1401d82b70832019c1c385590b520e1c1af80bd075612841404067800600cc033403b800600cc01d806789820a2201dc03b00970f740bc8312807700cc00182bd005e030c1498c2909fe1464285801105820f741af805b017a00ec0b24033806601541a2806700fa12b4025407d8066019c03e84c1027501f602a803300ce095420c8345005e0bfc1ee83870b66065c2e9851f100e0592033c067095a013403e8afd031501f602684ad00ce00bc019813300aa01cc03683a702ce2bdc19684a908320dc40aa407387ba013407282ef1ac501a60da8e0680cf00bc019813300ce0bc41754067805e0f741af801b00ca01b405e805b070e013408a8067028a021403b85090a1a2b5c2d6872902ca37741d5810305160a44252827b0b7216941e0837506561c1457b8d6e80cf00bc1ee835f0036019403680bd00b60e1c02a834505fe045401580f919ea0594270851b0a3a2b5c28f850d065216a40cb807b08360eac2338237094a09ec2dc856f07dd019605e805b009a03941778143028e03e4042851680ab00cc120802f098205dc05e805b06be0e1c0ec8011009a0e6c2478afd00da0b14254839908221c9c022c1d30ca500ce01783dd03f2130402a801100ca0aac0bb835f017a01142fa83e300660b1454481051b86071c5da8bef021e2cc2032c055185214142eb84ff0afa142c0f68345005e004426081f905fe0f74015835f0bea01e4032855d082e03cc0c5805b017a002403d8ad502ae098a032c3270706120c2254055898207e401782ff03b204f41a280550b661064079826480ab13fc61481d8808b016c2bd858115b22b5c262809d007701dc07c83b6805f00bc001803b047a2ffc5b3804500aa0194150820c80cb04040bd405980da0ab425480d5046e10bc2e4850d0a6e089a02ac24116ce0414566818307c6199402a806c808b000c02282bd01420b12022c05901422d9c1318045066e30a40c1834b09fd0166001823c80970a9c09d404597fe095201dc02f059205ea017c02f07ba0cac1e081e907ba1fb2017c00301b200bc124820b009613fc5908519008a12b40c9803b0e5101160f1800301b208241d682a100da019c094403b84ea000c67d80d8805f000c06c804d193d005e0998810802706f471982830801000e001801703b1000e0098002805b09341bb86ce8007000c00b81348027005c1a2802d0026031463a80f9191604f200bc003002e00ec0178255035a09040628345005a367c16680d0805f00ec0018013005e0ac416280c5011617bc27884f509ee2b6456b84eb0a4e2d2c0108177191603e402281fd024900be01d8017000600bc1c88c77185100ee00b8003007613c456c805901160ac461481ac80b3005c01d84f115b22b5c0018059035a09045a58345060a04ea02cc013007613d4275801709e22b64010817d000600bc614818305620aac08280c507ee07c402c81df02dd012e0f18c29049100ee00b800316ba2ce40f94017802e00ec0f1804b0252000c0fd808b068a00bc028801300ca082422681c300d233ac17482b5040d) (ReplayFast.packedGroup 6 0x1e45f18026801b09dc0038075017a0e1c02d800500ca074c017800d00da12a4007831700f2002400886530e4d003e0038075017a0e1c03380f1166601e4004872318750016017800f002e0104002801b00ea0074003833b1602004a00ec07907da00241d38387004e02f40368067005616ba00dc00500f2005c020801b000e0e9c1b3401b86760384009c00100cd00160028bb7000d001600b8041005e106401d8d3700360d6c009806d095206d401980d50a5610bc02680050b92007403340139a6e0d6c01d80170082123c03380c90026010a00dcd3706b600ec00785390a6e13142e4801b00da12a40da842e8037123c1ab806714d601d200bc02f0306005c1cd802d003601b2016c017005a07e403840178072019c0fc80070676005c036803f00e201e201fc74b06b605aa00bc03900ce001c20c8bb7002e01e201cc1ab03f200bc08a80570072001c24b806d00fa276403a4039805e07e40c181ab075201b4038802d80f200243a5401d8a1a007200dc0071b9a172401d85370089004605e84108003004403c8007005e022c000803f009201440628ce709ea14340cf801b00da06cc01c82228037339c27a850d09e200a400d802f05fe038c30b802d012a011c13983ed036e18b40358348807f00441a38006800300041ad823e80030d1c032802f0116006c02480c519ce1d6c27a83e309d614340008235004205f40b8401988c601b2008c07900220024017801b011600640248cc101da179427a823507c613ac010817d02ba05c40324019805e022c0648d9b00da006403281c7007e00d402b4019805e022c064823700320e9c15f804117d6011a008c075005e01e400880090116056c1e78042803308dc06380190306022c00084c509da008203ec2db03060814230854a8007000c3b3407b8006042203cc00303ed01d6001819080e7000c05f40698006258a033c0030175019600180b880bf000c3b1405980060242024c003010d011e001807e8087000c03a40418006017a01dc00307c60fb456681f68067000c1d38bf703ed00be001808e80570f24032401f84f2194200ec00d005d0026001835f03ed001e054800380120074001800700f2075a001c01d003e0024001812d0579007e019802b003e0e241ec8009003a01b4075824b16e604a4150820a806700cc0158bb7041500ce004801d003e07b461485050a9e2e74015803b0012007c00e802b05420cec07388ad05e900ae00f833b001200741a380e7116a2c9c1ad849d0e9600cc0d7802b00d900ce00481f9006500ae00f801d00120d1c45a835b0e960cec07383d90496040410e401f855608e200bc33b01ce22d40208b268013002400e861f01f205a4263801708320d140fa401780060af40048bb7002e08e2004c00703ae00240038003044100260158009000e04c411d8007003e042c03681c101b6081c02381e5033606746f8832d065e010c1428c86808f007420c8345009213fc590839700d1007e0e9801d000e04e403681150846083c1cb82fd05be063c0b7816d080a1bac38a8719003e02941a780aa8057001c201823b001206641ee84ad02f2095c08783c103821082004c0090806001c11d8073033100266cd800702b2001c004802b0272077438684ff0a0213ac285805b0162026a015c0070215002600381390e1a13fc28084eb00120abc00382068013003c01582ff01160084285800f00b602c4004815108f501160da86ee80830d6c24e834c80772edc0fd403396e2007408283151646372200ec003003a0adc00180071926088200ec033000e00ec342801d089a08540c2401d8d0a001c11d8139000e1a140eb801d061a066200ec269039e001c34281d7029a08ec0f6813903060114072806d008200740d386ed032a1b7a022c00703ae08ec17b81388083314c23980fe807700ec0e0825503960b14019874104c900ee0038219007636340c5403b800e086402d82c5068a00cc378818900da02bc073823704b60994651826708f500ce019803b000e086400182b7068e00cc001803b056e001c3e682188077001c001803b04420b0419c841f039201041fb843e808312cc257835880772bfc01d804d18c900ee57f841f067a024a019c0070006041c1318685021500be045807680270c8c4c54007807600cc01781f90262001c02c8013000e023420c8041004a016c05e8387005e0d1401582ff00360d7c0cb8559063214442bd810d00f601142fa40078026011c003808c808f011c020808d027a022c0098d3706b62d9c0338302808f0104046813d011600bc009819306be011c0c7816700cf057c0a94047832603240a9808b06be06a40af83e30726059a020c041008e004a020c02f03f204c4020805981b607ea020c35f011a366c03680410b022bac33c83c90af6004c20c82ff068a1faa020c35f1b3601b406a808d0686043400985f507c60272003c345000e10641a28362805f0104017806d00b2019c017806d04aa0e9c0a4824880cf00bc036803300b2027c0934059802610cc0098dcd011901560c18330805f023401780550066004c1508345026a2cb41b040558066015402b8d9b02ce07745fa8d7680ab004c0178345070e015c596810d03ba2be434581fa800f001c5a2402f80260d14017805501be039403e81ac80ab015401981ac80ab049c1ff824905fe))) (q (q (ReplayFast.packedGroup 5 0x8426d812306a6342a00cc1b10bde13e42a7802d0832175c0058b4d09e200a400c83010bfa17fc26e853100c2136a018cb1d003100ae0028049001200bc2f7807309f210642eb802b05720aec222402d83ce0604100402b8056158400b402b80e6002420c8005009200bc54885ef036213e427a84eb0bae153c0058b4d094217f42b9801905ca07f41308020804f01cc00281f9009200bc00481b108322a442f784f909e22b5c0078b35085613dc29384f509d6175c2a7800b169a127c25384e50b1e16d42de85ff0ac600640f581e7045a005c0058029019a007410283f1030e0bfc29780890102049200ec1fd0039005e0028049001201cc20c8a91003e005c008810c803f0044034401d85c214bc00dc0890041006620c87d70405005e0048073000a01240d88419005e002c5a6849f152207e40e2801100920e6c027801701de0be43174017812e09f400f400f809208ac3aa82a300be0b5400881c504fa013c3284009808e00bc002800900ca07546324009809200440338c5f00f2002c65f84f509d600242f2808b001e03b2008c0050092006403c80110132012c0234011803201e400280490022005c0368e1f00ea0304017800b008200c427c8b3500360194039811718fa011a00dc011000a012400b806d003200bc0058e1f00ea030401884f50a1a01e41ee81c50012016c03b803d010a103c1bf401980b205ea00bc017008e00645e08019002e011c00280490022035c017800b008200c402184f905ba31442a78d8300c9006600b8047000a012400880d7005e01e400c80650bee06cc27c84f50a76143402580550081006600b8047050e0f7412384c1068217541144017800a012402c8017008202640bd8078802f0014024801101ae00bc005803709f22cd46e68072802731fc0324011800e00440398049005e002c0218c93008e10640098079013201042278053036203745a6806f094618ec074806c80270ccc1b4816b003100460068072801f0574010400580e6001402381cf000a011c0658005008e09a4002804703b60cf402c8637002500360028047067a001c0068cbb0762004a006c007000a011c2f98005008e0cf4073898f00250016017800d0082003c0088009002e01b46cd8075017a0014072806701160b8c021400580220014032800d0082003c004801700da07745fa8d74802f00bc6e680d50426172c129852515d60e1c33c8075079213041ea80b500cd0046007800500ca001c19d87b90025003e0028b6700c90036002806516ce09dc003802f000a0194006867300ce022c06481d3006a01e2006c277000e001403281d3001a123c5b3806700ea) (ReplayFast.packedGroup 4 0x31f412e8d83030608040f5829516aa0084130800f003612342c3824e801f17bc27c854f1b06060c27a84eb001600841308b55036208040f58419166a31f45a684a115220b942ba8589049d000e0048073000a01240d88419005e17bc27c8b35085613c456b85d70a9e002c5a684a1152207e40078003002e0f9408e8019003e071400e81e51b52066c13a8023070e030458a40238022009200ec4191b26080c01884450ae2336a00cc049005e17bc27c81b10a9e00b420c84f509d6175c0058b4d0942127c54881f907360454066804f003207946c982030062111416c8587099217fc2988089049e008a00cc01900d9000e02481f9073611f4001829f088a00440f2804f053a033400ccda9038a0ed200bc005009200bc00485ef09e2002c01480270602017426d802f000a01240048073001606c420c8b4d0bde13d458d84f70a4e13e459a842b0a9e00b40fc8a9109e22b5c0078027003208140c3820303d600740a58565002d00762bf84a7001600a4066801d00c60d4c030852f0a62168c29083f100f63614184401d870a0c0426f814b0a5a155c2e1808907e204941ae808306a900660028049001200bc2f784f100e6106401381f903622a4427c8ad7001e153c01684f509d6002c01582d905c200640fe801d09ba0e14180800b0052)) (q (ReplayFast.packedGroup 2 0x32e2002c41906660da45b28ba500ca12741924003801e010c0398009005e0014024800b0006005465f80cd09f213dc59a8aeb0cfe262c020835b023e004c03c40158022019a007c0730012001402480150085000e039800908320014024802f001617bc0d88b4d09f213d42508b350a9e14ec275802d0006) (ReplayFast.packedGroup 1 0xc00380011926011a000c02f00e6000c00680490016001c008806700b20f64002819f0c3e05a4088800104ae121c1678379075e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24396 : (runProg 6 (evenMask 217) (s24396,get4 s24396 0) p24396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h38 h47 h56 h74 h85 h99 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u101 (R u99 Z1995 99) 101) 111)
  have u107 := (R u111 (R u108 (R u99 Z2201 99) 108) 111)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u115 := (R (R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103) u107 107)
  have u67 := (R (R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103) u107 107)
  have u51 := (R u115 Z2594 115)
  have u113 := (R u116 (R u115 (R u99 Z2623 99) 115) 116)
  have u119 := (R u116 (R u115 (R u99 Z2626 99) 115) 116)
  have u83 := (R u116 (R u115 (R u99 Z2630 99) 115) 116)
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have good : Claims4 f s24396 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6527 u119 119),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z7408,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2587,(R Z3979 u8 8)⟩,⟨⟨(R u27 Z524 27),(R (R Z6778 u68 68) u128 128),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1487 85),(R Z7676 u119 119),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z3073 u44 44) u52 52),(R (R Z4899 u8 8) u56 56)⟩,⟨⟨Z732,Z6934,Z732,Z732⟩,(R u37 (R u1 Z1677 1) 37),Z3385,(R (R Z5465 u100 100) u107 107)⟩,⟨⟨Z995,(R (R Z7110 u71 71) u104 104),Z995,Z995⟩,(R u108 (R Z2275 u100 100) 108),Z3637,Z6245⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),(R (R Z6621 u104 104) u119 119),(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨Z1251,(R Z7451 u119 119),Z1251,Z1251⟩,(R u101 (R u85 Z2746 85) 101),(R Z4740 u8 8)⟩,⟨⟨Z643,(R Z6818 u68 68),Z643,Z643⟩,⟨Z1532,(R Z7730 u119 119),Z1532,Z1532⟩,Z3172,(R Z5098 u56 56)⟩,⟨⟨Z790,Z6979,Z790,Z790⟩,(R u37 Z1881 37),Z3463,(R (R Z5958 u68 68) u71 71)⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R Z7149 u71 71) u104 104),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z2336,Z3696,Z6309⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z6713 u68 68) u71 71),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1356 u74 74),(R Z7514 u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2805,(R Z4767 u8 8)⟩,⟨⟨Z680,(R (R Z6846 u68 68) u119 119),Z680,Z680⟩,⟨(R u27 Z1570 27),(R (R Z7815 u104 104) u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z3208 u128 128),Z5172⟩,⟨⟨Z826,(R (R Z7014 u104 104) u119 119),Z826,Z826⟩,(R u37 Z1961 37),Z3509,Z6038⟩,⟨⟨(R u85 Z1124 85),(R Z7305 u119 119),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u111 (R (R Z2430 u103 103) u107 107) 111),Z3778,(R Z6369 u104 104)⟩⟩,⟨⟨⟨(R u1 Z421 1),(R (R Z6737 u68 68) u71 71),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u27 Z1400 27),Z7633,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u57 Z2950 57),(R Z4827 u8 8)⟩,⟨⟨Z706,(R Z6890 u71 71),Z706,Z706⟩,Z1623,Z3322,Z5316⟩,⟨⟨Z904,(R Z7070 u71 71),Z904,Z904⟩,(R u10 Z2136 10),Z3591,(R Z6122 u71 71)⟩,⟨⟨Z1140,(R Z7352 u128 128),Z1140,Z1140⟩,(R u57 Z2497 57),Z3837,Z6470⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z6538 u104 104),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1231,Z7428,Z1231,Z1231⟩,(R u116 (R u115 Z2677 115) 116),(R Z4023 u8 8)⟩,⟨⟨Z570,(R Z6783 u68 68),Z570,Z570⟩,⟨Z1501,(R Z7689 u104 104),Z1501,Z1501⟩,(R u57 Z3106 57),Z4924⟩,⟨⟨(R Z750 u47 47),Z6940,(R Z750 u47 47),(R Z750 u47 47)⟩,(R Z1734 u38 38),Z3412,(R Z5639 u56 56)⟩,⟨⟨(R Z1011 u52 52),(R Z7118 u71 71),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u111 (R u101 Z2304 101) 111),Z3654,Z6254⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6627 u104 104) u128 128),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7466 u104 104) u119 119),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2774 u38 38) u56 56),(R Z4750 u8 8)⟩,⟨⟨(R Z668 u69 69),(R Z6826 u68 68),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1538,(R Z7745 u104 104),Z1538,Z1538⟩,Z3178,Z5131⟩,⟨⟨(R Z801 u8 8),(R Z6984 u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,(R (R u37 Z1888 37) u38 38),Z3475,(R Z5981 u68 68)⟩,⟨⟨Z1107,(R (R Z7161 u71 71) u119 119),Z1107,Z1107⟩,(R Z2353 u38 38),Z3742,(R Z6319 u104 104)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),(R Z6719 u68 68),(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,⟨(R u27 Z1366 27),(R Z7521 u128 128),(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R Z2830 u56 56),(R Z4786 u8 8)⟩,⟨⟨(R u10 Z684 10),(R (R (R Z6861 u68 68) u104 104) u119 119),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1586 91),(R (R Z7842 u119 119) u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z3234 u47 47),Z5177⟩,⟨⟨(R u1 Z833 1),(R Z7034 u119 119),(R u1 Z833 1),(R u1 Z833 1)⟩,(R (R Z2033 u8 8) u38 38),Z3545,Z6058⟩,⟨⟨(R u85 Z1128 85),(R Z7312 u104 104),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2435,Z3813,Z6378⟩⟩,⟨⟨⟨(R u10 Z466 10),(R (R Z6745 u68 68) u71 71),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u91 Z1421 91),(R Z7641 u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2954 57),(R Z4838 u8 8)⟩,⟨⟨Z713,(R Z6898 u71 71),Z713,Z713⟩,Z1635,Z3352,Z5371⟩,⟨⟨Z909,(R Z7076 u71 71),Z909,Z909⟩,(R u108 Z2154 108),Z3602,(R Z6129 u71 71)⟩,⟨⟨Z1156,(R Z7360 u119 119),Z1156,Z1156⟩,Z2558,Z3854,(R Z6489 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6562 u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1237,Z7434,Z1237,Z1237⟩,(R u116 Z2684 116),(R Z4355 u56 56)⟩,⟨⟨(R Z590 u44 44),(R (R Z6791 u68 68) u119 119),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1507,(R Z7696 u128 128),Z1507,Z1507⟩,(R u121 Z3132 121),(R Z4962 u56 56)⟩,⟨⟨(R u111 Z766 111),Z6949,(R u111 Z766 111),(R u111 Z766 111)⟩,(R (R (R Z1760 u66 66) u97 97) u100 100),Z3420,(R Z5703 u56 56)⟩,⟨⟨(R u116 Z1030 116),(R (R Z7126 u71 71) u119 119),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u111 (R u101 Z2313 101) 111),Z3666,Z6282⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z6667 u119 119),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7486 u119 119),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2779 u38 38) u56 56),(R Z4755 u8 8)⟩,⟨⟨(R u10 Z672 10),(R (R Z6831 u68 68) u104 104),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1549,(R Z7757 u119 119),Z1549,Z1549⟩,Z3194,Z5137⟩,⟨⟨Z808,(R Z6991 u128 128),Z808,Z808⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3486,(R (R Z5998 u68 68) u104 104)⟩,⟨⟨Z1111,(R (R (R Z7172 u71 71) u119 119) u128 128),Z1111,Z1111⟩,Z2374,Z3747,Z6339⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u71 71) u104 104),(R Z6725 u68 68),(R (R (R Z401 u68 68) u71 71) u104 104),(R (R (R Z401 u68 68) u71 71) u104 104)⟩,⟨(R u91 Z1378 91),(R Z7529 u119 119),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u57 Z2929 57),(R Z4801 u8 8)⟩,⟨⟨(R u10 Z688 10),(R (R Z6873 u68 68) u128 128),(R u10 Z688 10),(R u10 Z688 10)⟩,(R u91 Z1596 91),Z3268,Z5190⟩,⟨⟨Z885,(R Z7056 u71 71),Z885,Z885⟩,(R u57 Z2070 57),Z3564,Z6078⟩,⟨⟨Z1132,(R Z7335 u104 104),Z1132,Z1132⟩,Z2455,Z3818,(R Z6394 u119 119)⟩⟩,⟨⟨⟨(R u10 Z475 10),(R Z6765 u68 68),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1426 91),Z7649,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2978 121),(R Z4857 u8 8)⟩,⟨⟨(R Z720 u74 74),Z6920,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1649,Z3372,Z5432⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7084 u71 71),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R Z2168 u74 74),Z3614,(R Z6146 u71 71)⟩,⟨⟨Z1168,(R (R Z7375 u104 104) u119 119),Z1168,Z1168⟩,(R Z2565 u52 52),Z3866,(R Z6502 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z6607 u104 104),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1246,(R Z7443 u128 128),Z1246,Z1246⟩,(R u37 Z2703 37),(R Z4734 u8 8)⟩,⟨⟨Z622,(R (R Z6798 u68 68) u104 104),Z622,Z622⟩,⟨Z1525,(R (R Z7711 u104 104) u128 128),Z1525,Z1525⟩,(R u121 Z3144 121),Z5060⟩,⟨⟨Z781,Z6971,Z781,Z781⟩,Z1831,Z3443,(R (R Z5784 u56 56) u100 100)⟩,⟨⟨(R u85 Z1077 85),(R Z7134 u71 71),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u101 Z2322 101),Z3690,Z6301⟩⟩,⟨⟨⟨Z287,(R Z6706 u128 128),Z287,Z287⟩,⟨Z1329,(R Z7504 u104 104),Z1329,Z1329⟩,Z2801,(R Z4762 u8 8)⟩,⟨⟨(R u10 Z676 10),(R (R Z6838 u68 68) u128 128),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1558 27),(R (R Z7768 u119 119) u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z3204,Z5159⟩,⟨⟨Z817,(R Z6999 u119 119),Z817,Z817⟩,(R u101 Z1939 101),Z3493,(R (R Z6021 u68 68) u119 119)⟩,⟨⟨Z1115,Z7297,Z1115,Z1115⟩,Z2379,Z3760,(R Z6346 u128 128)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u104 104),(R (R Z6732 u68 68) u71 71),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u27 Z1396 27),(R (R Z7544 u104 104) u119 119),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u121 Z2941 121),(R (R Z4809 u8 8) u56 56)⟩,⟨⟨Z699,(R Z6885 u71 71),Z699,Z699⟩,Z1614,Z3280,Z5209⟩,⟨⟨Z894,(R Z7062 u71 71),Z894,Z894⟩,(R (R (R Z2112 u73 73) u97 97) u107 107),Z3575,(R Z6098 u128 128)⟩,⟨⟨Z1136,(R Z7345 u104 104),Z1136,Z1136⟩,(R u111 (R u108 Z2462 108) 111),Z3825,Z6450⟩⟩,⟨⟨⟨(R u10 Z482 10),(R (R Z6771 u68 68) u104 104),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1472 u21 21),(R Z7664 u104 104),(R Z1472 u21 21),(R Z1472 u21 21)⟩,(R u121 Z2982 121),(R (R (R Z4864 u8 8) u56 56) u100 100)⟩,⟨⟨Z724,Z6926,Z724,Z724⟩,(R Z1656 u128 128),Z3378,Z5452⟩,⟨⟨(R u27 Z941 27),(R (R Z7093 u71 71) u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 (R (R Z2270 u100 100) u107 107) 108),Z3620,(R (R Z6166 u71 71) u128 128)⟩,⟨⟨Z1201,Z7400,Z1201,Z1201⟩,(R u116 Z2581 116),Z3880,Z6522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6529 u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7423,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R Z2592 u113 113),(R Z3991 u8 8)⟩,⟨⟨(R u27 Z531 27),(R Z6779 u68 68),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1493 85),(R Z7677 u128 128),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z3074 u52 52),Z4904⟩,⟨⟨Z735,Z6935,Z735,Z735⟩,(R u37 (R u1 Z1678 1) 37),Z3386,(R (R Z5469 u56 56) u100 100)⟩,⟨⟨Z1001,(R Z7112 u71 71),Z1001,Z1001⟩,Z2276,Z3639,Z6247⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z6622 u104 104) u119 119),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1252,(R Z7452 u128 128),Z1252,Z1252⟩,Z2753,(R (R Z4741 u8 8) u100 100)⟩,⟨⟨Z647,(R Z6819 u68 68),Z647,Z647⟩,⟨Z1533,(R Z7731 u128 128),Z1533,Z1533⟩,Z3173,(R Z5117 u100 100)⟩,⟨⟨Z796,(R Z6980 u119 119),Z796,Z796⟩,(R u37 Z1882 37),Z3469,(R Z5966 u68 68)⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R (R Z7150 u71 71) u104 104) u119 119),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2341,Z3706,Z6310⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6715 u68 68),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1357 u74 74),Z7516,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R (R Z2827 u51 51) u56 56),(R Z4773 u8 8)⟩,⟨⟨Z681,(R (R Z6847 u68 68) u128 128),Z681,Z681⟩,⟨(R u91 Z1580 91),(R (R Z7816 u104 104) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z3209,(R Z5174 u56 56)⟩,⟨⟨Z827,(R (R Z7015 u104 104) u128 128),Z827,Z827⟩,(R u37 Z1962 37),Z3512,Z6042⟩,⟨⟨(R u85 Z1125 85),(R Z7306 u128 128),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u111 (R Z2432 u103 103) 111),Z3783,(R Z6370 u104 104)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z6738 u68 68) u71 71),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1401 27),(R Z7635 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 Z2951 57),(R (R Z4828 u8 8) u100 100)⟩,⟨⟨Z707,(R Z6891 u71 71),Z707,Z707⟩,Z1626,Z3327,Z5341⟩,⟨⟨Z905,(R Z7071 u71 71),Z905,Z905⟩,(R u108 Z2144 108),Z3593,(R Z6125 u71 71)⟩,⟨⟨Z1141,(R Z7354 u104 104),Z1141,Z1141⟩,Z2541,Z3839,Z6482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1233,Z7431,Z1233,Z1233⟩,(R u116 (R u115 Z2678 115) 116),Z4063⟩,⟨⟨(R u10 Z576 10),(R (R Z6785 u68 68) u104 104),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1504,Z7691,Z1504,Z1504⟩,(R u57 Z3111 57),Z4925⟩,⟨⟨Z753,Z6943,Z753,Z753⟩,(R Z1735 u38 38),Z3413,Z5641⟩,⟨⟨(R Z1014 u52 52),(R (R Z7120 u71 71) u104 104),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u101 Z2307 101),Z3661,(R Z6261 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6662,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7467 u104 104) u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2776 u38 38) u56 56),(R Z4751 u8 8)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6827 u68 68) u119 119),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1539,(R (R Z7746 u104 104) u119 119),Z1539,Z1539⟩,Z3180,Z5132⟩,⟨⟨(R Z803 u8 8),Z6986,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z1891 101),Z3477,(R Z5982 u68 68)⟩,⟨⟨Z1108,(R (R Z7162 u71 71) u128 128),Z1108,Z1108⟩,(R Z2354 u38 38),Z3743,Z6326⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z6720 u68 68),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1368 27),(R Z7523 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R Z2832 u51 51),(R Z4787 u8 8)⟩,⟨⟨Z685,(R (R (R Z6862 u68 68) u104 104) u128 128),Z685,Z685⟩,(R u91 Z1590 91),(R (R (R Z3259 u119 119) u123 123) u128 128),Z5180⟩,⟨⟨(R Z852 u21 21),(R (R Z7036 u119 119) u128 128),(R Z852 u21 21),(R Z852 u21 21)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3546,Z6062⟩,⟨⟨(R u85 Z1129 85),Z7314,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2449,Z3814,Z6379⟩⟩,⟨⟨⟨(R u10 Z469 10),(R (R (R Z6746 u68 68) u71 71) u119 119),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u91 Z1422 91),(R Z7642 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2955 57),(R Z4847 u8 8)⟩,⟨⟨Z717,(R (R Z6899 u71 71) u119 119),Z717,Z717⟩,Z1640,Z3353,(R Z5413 u56 56)⟩,⟨⟨Z927,(R Z7079 u71 71),Z927,Z927⟩,(R u108 Z2155 108),Z3603,(R Z6130 u71 71)⟩,⟨⟨Z1157,(R Z7361 u128 128),Z1157,Z1157⟩,Z2559,Z3858,(R Z6490 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z6566 u128 128),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1241,(R Z7436 u104 104),Z1241,Z1241⟩,(R u116 Z2691 116),Z4363⟩,⟨⟨(R u108 Z610 108),(R (R Z6792 u68 68) u128 128),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1509,(R Z7706 u104 104),Z1509,Z1509⟩,(R u121 Z3136 121),(R Z4981 u100 100)⟩,⟨⟨(R (R Z771 u71 71) u75 75),(R Z6951 u104 104),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,(R (R (R Z1761 u66 66) u97 97) u100 100),Z3434,Z5723⟩,⟨⟨(R u116 Z1033 116),(R (R Z7127 u71 71) u128 128),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u111 (R u101 Z2316 101) 111),Z3668,(R Z6285 u119 119)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z6670 u128 128),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7487 u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2794,(R Z4756 u8 8)⟩,⟨⟨Z673,(R Z6833 u68 68),Z673,Z673⟩,⟨Z1550,(R Z7758 u128 128),Z1550,Z1550⟩,Z3201,Z5146⟩,⟨⟨Z809,(R Z6993 u104 104),Z809,Z809⟩,(R u101 Z1936 101),Z3488,(R Z6005 u68 68)⟩,⟨⟨Z1112,Z7293,Z1112,Z1112⟩,Z2376,Z3749,(R Z6341 u119 119)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u71 71) u104 104),(R Z6728 u68 68),(R (R (R Z402 u68 68) u71 71) u104 104),(R (R (R Z402 u68 68) u71 71) u104 104)⟩,⟨(R u91 Z1379 91),(R Z7530 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2931 121),(R Z4802 u8 8)⟩,⟨⟨(R u10 Z689 10),(R (R Z6881 u68 68) u119 119),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u91 Z1597 91),Z3270,Z5191⟩,⟨⟨Z887,(R Z7057 u71 71),Z887,Z887⟩,(R u57 Z2074 57),Z3568,Z6090⟩,⟨⟨Z1133,Z7337,Z1133,Z1133⟩,(R (R Z2457 u44 44) u47 47),Z3820,(R Z6395 u119 119)⟩⟩,⟨⟨⟨(R u10 Z478 10),(R Z6767 u68 68),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1428 91),(R Z7650 u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2979 121),(R Z4858 u8 8)⟩,⟨⟨Z721,Z6921,Z721,Z721⟩,Z1653,Z3373,Z5437⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z7085 u71 71),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R (R (R Z2191 u35 35) u44 44) u47 47),Z3615,(R Z6158 u71 71)⟩,⟨⟨(R Z1170 u21 21),(R (R Z7376 u104 104) u128 128),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u116 Z2578 116),Z3868,Z6509⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z6617 u104 104),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1248,(R Z7445 u104 104),Z1248,Z1248⟩,(R u37 Z2712 37),(R Z4736 u8 8)⟩,⟨⟨Z639,(R Z6800 u68 68),Z639,Z639⟩,⟨Z1526,Z7720,Z1526,Z1526⟩,(R u121 Z3150 121),Z5077⟩,⟨⟨Z783,Z6972,Z783,Z783⟩,(R (R (R Z1839 u35 35) u44 44) u52 52),Z3445,(R Z5858 u56 56)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7135 u71 71) u119 119),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2329,Z3691,Z6302⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6709 u119 119) u128 128),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1344,Z7506,Z1344,Z1344⟩,Z2802,(R (R Z4764 u8 8) u56 56)⟩,⟨⟨(R u10 Z677 10),(R (R Z6840 u68 68) u104 104),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1560 27),(R Z7805 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z3205 u128 128),(R Z5161 u56 56)⟩,⟨⟨Z820,(R Z7000 u128 128),Z820,Z820⟩,(R u101 Z1940 101),Z3495,(R (R Z6022 u68 68) u119 119)⟩,⟨⟨(R Z1117 u21 21),(R Z7299 u104 104),(R Z1117 u21 21),(R Z1117 u21 21)⟩,Z2380,Z3763,Z6354⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z6733 u68 68) u71 71),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1397 27),(R (R Z7545 u104 104) u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R u121 (R Z2945 u113 113) 121) u123 123),(R Z4811 u8 8)⟩,⟨⟨Z700,(R Z6886 u71 71),Z700,Z700⟩,Z1620,Z3317,Z5241⟩,⟨⟨Z896,(R Z7065 u71 71),Z896,Z896⟩,Z2117,Z3577,(R Z6106 u71 71)⟩,⟨⟨Z1137,Z7347,Z1137,Z1137⟩,(R u111 Z2465 111),Z3830,Z6454⟩⟩,⟨⟨⟨(R u10 Z484 10),(R Z6773 u68 68),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 Z1475 85),(R (R Z7665 u104 104) u119 119),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4865 u8 8) u100 100)⟩,⟨⟨Z726,Z6929,Z726,Z726⟩,(R Z1657 u128 128),Z3380,(R Z5454 u100 100)⟩,⟨⟨(R u27 Z947 27),(R (R Z7094 u71 71) u128 128),(R u27 Z947 27),(R u27 Z947 27)⟩,(R u108 (R (R Z2271 u100 100) u107 107) 108),Z3632,Z6233⟩,⟨⟨Z1202,Z7401,Z1202,Z1202⟩,(R u116 Z2582 116),Z3881,Z6523⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6530 u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7424,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u116 (R u115 Z2674 115) 116),(R Z4015 u8 8)⟩,⟨⟨Z565,(R Z6781 u68 68),Z565,Z565⟩,⟨Z1496,(R Z7686 u128 128),Z1496,Z1496⟩,(R u116 (R u108 Z3092 108) 116),(R Z4911 u100 100)⟩,⟨⟨Z738,Z6936,Z738,Z738⟩,Z1712,Z3388,(R Z5600 u107 107)⟩,⟨⟨Z1003,(R (R Z7116 u71 71) u119 119),Z1003,Z1003⟩,(R u37 Z2281 37),Z3641,Z6249⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R Z6625 u104 104) u128 128),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1253,(R Z7462 u104 104),Z1253,Z1253⟩,Z2760,(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6821 u68 68) u104 104),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1534,(R (R Z7732 u119 119) u128 128),Z1534,Z1534⟩,Z3174,Z5121⟩,⟨⟨(R Z798 u8 8),(R Z6981 u128 128),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u37 Z1883 37),Z3470,(R Z5970 u68 68)⟩,⟨⟨Z1095,(R (R (R Z7151 u71 71) u104 104) u128 128),Z1095,Z1095⟩,Z2345,Z3719,Z6311⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u8 8),(R Z6716 u68 68),(R (R Z321 u3 3) u8 8),(R (R Z321 u3 3) u8 8)⟩,⟨(R Z1358 u74 74),Z7519,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R (R Z2828 u51 51) u56 56),(R Z4778 u8 8)⟩,⟨⟨(R u10 Z682 10),(R (R Z6857 u68 68) u104 104),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1584 91),(R (R (R Z7817 u104 104) u119 119) u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z3210 u128 128),Z5175⟩,⟨⟨Z828,Z7024,Z828,Z828⟩,(R u37 Z1974 37),Z3528,Z6046⟩,⟨⟨(R u85 Z1126 85),Z7309,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u111 (R (R Z2433 u103 103) u107 107) 111),Z3810,(R Z6371 u104 104)⟩⟩,⟨⟨⟨(R u10 Z460 10),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u27 Z1402 27),Z7637,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2952 57),(R (R Z4834 u8 8) u56 56)⟩,⟨⟨Z711,(R (R Z6893 u71 71) u104 104),Z711,Z711⟩,Z1629,Z3341,(R Z5348 u56 56)⟩,⟨⟨Z906,(R Z7072 u71 71),Z906,Z906⟩,(R u108 Z2145 108),Z3594,(R Z6126 u71 71)⟩,⟨⟨Z1148,Z7356,Z1148,Z1148⟩,Z2547,Z3840,(R Z6485 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z6558,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1235,(R Z7432 u119 119),Z1235,Z1235⟩,(R u116 (R u115 Z2680 115) 116),Z4131⟩,⟨⟨(R u10 Z579 10),(R Z6787 u68 68),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1505,Z7694,Z1505,Z1505⟩,(R u57 Z3112 57),(R Z4933 u56 56)⟩,⟨⟨(R u111 Z754 111),(R Z6944 u119 119),(R u111 Z754 111),(R u111 Z754 111)⟩,(R Z1737 u38 38),Z3415,(R Z5648 u56 56)⟩,⟨⟨Z1026,(R Z7122 u71 71),Z1026,Z1026⟩,(R u101 Z2310 101),Z3663,(R Z6262 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6665 u119 119),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7476,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R (R Z2777 u38 38) u56 56),(R Z4752 u8 8)⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6828 u68 68) u128 128),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1547,(R (R Z7747 u104 104) u128 128),Z1547,Z1547⟩,Z3181,Z5135⟩,⟨⟨Z805,Z6989,Z805,Z805⟩,(R u101 Z1892 101),Z3479,(R Z5986 u68 68)⟩,⟨⟨Z1109,(R (R Z7170 u71 71) u119 119),Z1109,Z1109⟩,(R Z2355 u38 38),Z3745,Z6337⟩⟩,⟨⟨⟨Z393,(R Z6721 u68 68),Z393,Z393⟩,⟨(R u27 Z1375 27),Z7525,(R u27 Z1375 27),(R u27 Z1375 27)⟩,(R u116 Z2898 116),(R Z4788 u8 8)⟩,⟨⟨Z686,(R Z6871 u68 68),Z686,Z686⟩,(R u91 Z1591 91),Z3265,Z5182⟩,⟨⟨Z883,(R Z7053 u71 71),Z883,Z883⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3547,(R Z6070 u104 104)⟩,⟨⟨(R u85 Z1130 85),Z7332,(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2450,Z3816,Z6390⟩⟩,⟨⟨⟨(R u10 Z471 10),(R (R (R Z6747 u68 68) u71 71) u128 128),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1423 91),(R Z7644 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2976 121),(R (R Z4849 u8 8) u100 100)⟩,⟨⟨(R Z718 u74 74),(R (R Z6900 u71 71) u128 128),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1643,Z3355,Z5418⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z7080 u71 71) u119 119),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u108 Z2157 108),Z3604,(R (R Z6138 u71 71) u104 104)⟩,⟨⟨Z1158,(R Z7371 u104 104),Z1158,Z1158⟩,Z2560,Z3859,(R Z6491 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6605 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1242,Z7438,Z1242,Z1242⟩,(R u116 (R Z2699 u100 100) 116),(R Z4659 u56 56)⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u75 75),(R Z6795 u68 68),(R (R (R Z612 u68 68) u74 74) u75 75),(R (R (R Z612 u68 68) u74 74) u75 75)⟩,⟨Z1513,(R Z7709 u104 104),Z1513,Z1513⟩,(R u121 Z3138 121),(R Z4998 u56 56)⟩,⟨⟨Z777,Z6953,Z777,Z777⟩,(R (R (R Z1762 u66 66) u97 97) u100 100),Z3436,(R Z5748 u56 56)⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R Z7129 u71 71) u104 104),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,(R u111 (R u101 Z2317 101) 111),Z3670,(R Z6286 u119 119)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z6701 u119 119),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1307,(R (R Z7488 u119 119) u128 128),Z1307,Z1307⟩,Z2797,(R Z4757 u8 8)⟩,⟨⟨Z674,(R Z6836 u68 68),Z674,Z674⟩,⟨Z1552,(R Z7766 u119 119),Z1552,Z1552⟩,Z3202,(R (R Z5153 u56 56) u100 100)⟩,⟨⟨Z814,Z6995,Z814,Z814⟩,(R u101 Z1937 101),Z3489,(R Z6006 u68 68)⟩,⟨⟨Z1113,Z7295,Z1113,Z1113⟩,Z2377,Z3756,(R Z6342 u119 119)⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),(R (R Z6729 u68 68) u119 119),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1383 91),(R Z7540 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2934 121),(R (R Z4803 u8 8) u100 100)⟩,⟨⟨(R u10 Z690 10),(R (R Z6882 u68 68) u128 128),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u91 Z1598 91),Z3271,Z5192⟩,⟨⟨Z890,(R Z7058 u71 71),Z890,Z890⟩,Z2086,Z3572,(R Z6093 u119 119)⟩,⟨⟨Z1134,(R Z7342 u128 128),Z1134,Z1134⟩,(R (R Z2458 u44 44) u47 47),Z3823,(R Z6398 u128 128)⟩⟩,⟨⟨⟨(R u10 Z480 10),(R Z6768 u68 68),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1447,(R Z7651 u128 128),Z1447,Z1447⟩,(R u121 Z2980 121),(R (R (R Z4860 u8 8) u100 100) u107 107)⟩,⟨⟨(R Z722 u74 74),Z6922,(R Z722 u74 74),(R Z722 u74 74)⟩,(R Z1654 u128 128),Z3375,Z5441⟩,⟨⟨(R Z935 u66 66),(R (R Z7087 u71 71) u104 104),(R Z935 u66 66),(R Z935 u66 66)⟩,(R (R (R Z2195 u35 35) u44 44) u47 47),Z3616,(R (R Z6161 u71 71) u119 119)⟩,⟨⟨(R u85 Z1176 85),Z7385,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u116 Z2579 116),Z3875,Z6510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6618 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1249,Z7447,Z1249,Z1249⟩,(R u101 Z2734 101),(R Z4738 u8 8)⟩,⟨⟨Z640,(R (R Z6804 u68 68) u119 119),Z640,Z640⟩,⟨Z1527,(R Z7721 u119 119),Z1527,Z1527⟩,Z3158,Z5081⟩,⟨⟨Z784,(R Z6974 u104 104),Z784,Z784⟩,(R u37 Z1879 37),Z3446,Z5911⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R Z7136 u71 71) u128 128),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,Z2332,Z3692,Z6303⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6710 u119 119) u128 128),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1354 u74 74),(R Z7511 u128 128),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2803,(R Z4765 u8 8)⟩,⟨⟨(R u10 Z678 10),(R Z6842 u68 68),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1565 27),(R (R Z7806 u104 104) u119 119),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z3206 u128 128),Z5162⟩,⟨⟨Z822,(R Z7010 u104 104),Z822,Z822⟩,(R u101 Z1941 101),Z3496,(R (R Z6026 u68 68) u128 128)⟩,⟨⟨(R u85 Z1122 85),Z7301,(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2381,Z3775,Z6358⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z6734 u68 68) u71 71),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u27 Z1398 27),Z7554,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 Z2948 57),(R Z4815 u8 8)⟩,⟨⟨Z701,(R Z6887 u71 71),Z701,Z701⟩,Z1621,Z3319,Z5283⟩,⟨⟨Z898,(R (R Z7066 u71 71) u119 119),Z898,Z898⟩,Z2122,Z3578,(R Z6110 u71 71)⟩,⟨⟨Z1138,Z7350,Z1138,Z1138⟩,(R u111 (R u108 Z2468 108) 111),Z3833,(R Z6461 u104 104)⟩⟩,⟨⟨⟨(R u10 Z485 10),(R Z6776 u68 68),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1481 85),(R (R Z7666 u104 104) u128 128),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4866 u8 8) u100 100)⟩,⟨⟨Z727,(R Z6930 u119 119),Z727,Z727⟩,(R Z1658 u128 128),Z3382,Z5462⟩,⟨⟨Z989,(R Z7107 u71 71),Z989,Z989⟩,(R u108 (R (R Z2273 u100 100) u107 107) 108),Z3633,Z6234⟩,⟨⟨Z1206,(R Z7403 u104 104),Z1206,Z1206⟩,(R u116 Z2583 116),Z3882,(R Z6525 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6531 u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1229,(R Z7426 u104 104),Z1229,Z1229⟩,(R u116 (R u115 Z2675 115) 116),(R (R Z4019 u8 8) u107 107)⟩,⟨⟨(R u10 Z567 10),(R Z6782 u68 68),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1500,(R (R Z7687 u119 119) u128 128),Z1500,Z1500⟩,(R u116 (R u108 Z3098 108) 116),Z4922⟩,⟨⟨(R Z747 u47 47),(R Z6938 u104 104),(R Z747 u47 47),(R Z747 u47 47)⟩,Z1726,Z3390,(R Z5610 u100 100)⟩,⟨⟨Z1006,(R (R Z7117 u71 71) u128 128),Z1006,Z1006⟩,(R u37 Z2285 37),Z3652,Z6250⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),(R (R Z6626 u104 104) u128 128),(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨Z1254,(R Z7465 u104 104),Z1254,Z1254⟩,Z2771,(R Z4748 u8 8)⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6823 u68 68),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1536,(R Z7742 u104 104),Z1536,Z1536⟩,Z3175,Z5125⟩,⟨⟨(R Z799 u8 8),Z6982,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 Z1885 37),Z3472,(R Z5974 u68 68)⟩,⟨⟨Z1106,(R Z7160 u71 71),Z1106,Z1106⟩,(R Z2351 u38 38),Z3722,(R Z6318 u104 104)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u8 8),(R Z6717 u68 68),(R (R Z322 u3 3) u8 8),(R (R Z322 u3 3) u8 8)⟩,⟨(R u27 Z1362 27),(R Z7520 u119 119),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R (R Z2829 u51 51) u56 56),(R Z4784 u8 8)⟩,⟨⟨(R u10 Z683 10),(R (R Z6860 u68 68) u104 104),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1585 91),(R Z7840 u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z3211,Z5176⟩,⟨⟨Z829,(R Z7025 u119 119),Z829,Z829⟩,(R (R Z2032 u38 38) u56 56),Z3539,Z6054⟩,⟨⟨(R u85 Z1127 85),Z7310,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u111 (R (R Z2434 u103 103) u107 107) 111),Z3811,Z6377⟩⟩,⟨⟨⟨(R u10 Z463 10),(R (R Z6742 u68 68) u71 71),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u27 Z1403 27),Z7640,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2953 57),(R Z4836 u8 8)⟩,⟨⟨Z712,(R Z6895 u71 71),Z712,Z712⟩,Z1634,Z3351,Z5352⟩,⟨⟨Z908,(R (R Z7074 u71 71) u104 104),Z908,Z908⟩,Z2148,Z3596,(R Z6127 u71 71)⟩,⟨⟨Z1155,Z7359,Z1155,Z1155⟩,Z2548,Z3841,(R Z6486 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6561 u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1236,(R Z7433 u128 128),Z1236,Z1236⟩,(R u116 (R u115 Z2682 115) 116),Z4255⟩,⟨⟨Z582,(R Z6790 u68 68),Z582,Z582⟩,⟨Z1506,(R Z7695 u119 119),Z1506,Z1506⟩,(R u57 Z3118 57),Z4960⟩,⟨⟨(R u111 Z760 111),(R Z6945 u128 128),(R u111 Z760 111),(R u111 Z760 111)⟩,(R (R Z1759 u97 97) u100 100),Z3417,(R Z5694 u56 56)⟩,⟨⟨(R u116 Z1028 116),(R Z7125 u71 71),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z2311 101),Z3665,Z6270⟩⟩,⟨⟨⟨Z247,(R Z6666 u119 119),Z247,Z247⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7477 u119 119),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2778 u38 38),(R Z4753 u8 8)⟩,⟨⟨Z671,(R Z6829 u68 68),Z671,Z671⟩,⟨Z1548,Z7756,Z1548,Z1548⟩,Z3192,Z5136⟩,⟨⟨Z806,(R Z6990 u119 119),Z806,Z806⟩,(R u101 Z1901 101),Z3483,(R Z5990 u68 68)⟩,⟨⟨Z1110,(R (R Z7171 u71 71) u128 128),Z1110,Z1110⟩,Z2373,Z3746,Z6338⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),(R (R Z6723 u68 68) u104 104),(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u27 Z1377 27),Z7528,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4800 u8 8)⟩,⟨⟨Z687,(R (R Z6872 u68 68) u119 119),Z687,Z687⟩,(R u91 Z1592 91),Z3267,(R Z5188 u56 56)⟩,⟨⟨Z884,(R Z7054 u71 71),Z884,Z884⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3550,Z6077⟩,⟨⟨(R u85 Z1131 85),Z7333,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2451,Z3817,(R Z6393 u119 119)⟩⟩,⟨⟨⟨(R u10 Z472 10),(R Z6764 u68 68),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1424 91),Z7646,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2977 121),(R Z4853 u8 8)⟩,⟨⟨(R Z719 u74 74),Z6917,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1646,Z3359,Z5431⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z7081 u71 71) u128 128),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z2160,Z3613,(R Z6145 u71 71)⟩,⟨⟨Z1167,(R Z7374 u104 104),Z1167,Z1167⟩,(R Z2563 u52 52),Z3861,Z6494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6606 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1243,Z7441,Z1243,Z1243⟩,Z2700,(R Z4733 u8 8)⟩,⟨⟨Z618,(R Z6796 u68 68),Z618,Z618⟩,⟨Z1521,(R (R Z7710 u104 104) u119 119),Z1521,Z1521⟩,(R u121 Z3143 121),(R Z5052 u56 56)⟩,⟨⟨Z778,(R Z6957 u119 119),Z778,Z778⟩,(R (R Z1763 u66 66) u97 97),Z3441,(R Z5749 u56 56)⟩,⟨⟨(R u85 Z1072 85),(R Z7131 u71 71),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u101 Z2320 101),Z3689,Z6294⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6702 u119 119),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u10 Z1324 10),Z7502,(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2800,(R Z4759 u8 8)⟩,⟨⟨Z675,(R (R Z6837 u68 68) u119 119),Z675,Z675⟩,⟨Z1553,(R Z7767 u128 128),Z1553,Z1553⟩,Z3203,Z5158⟩,⟨⟨Z815,Z6998,Z815,Z815⟩,(R u101 Z1938 101),Z3491,(R Z6018 u68 68)⟩,⟨⟨Z1114,Z7296,Z1114,Z1114⟩,Z2378,Z3758,(R Z6343 u119 119)⟩⟩,⟨⟨⟨(R (R (R Z404 u68 68) u71 71) u104 104),(R (R Z6730 u68 68) u128 128),(R (R (R Z404 u68 68) u71 71) u104 104),(R (R (R Z404 u68 68) u71 71) u104 104)⟩,⟨(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123),(R Z7543 u104 104),(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123),(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123)⟩,(R u121 Z2940 121),(R Z4807 u8 8)⟩,⟨⟨Z691,(R (R (R Z6883 u68 68) u119 119) u128 128),Z691,Z691⟩,Z1606,Z3276,Z5202⟩,⟨⟨Z892,(R (R Z7060 u71 71) u104 104),Z892,Z892⟩,(R u121 Z2096 121),Z3574,(R Z6094 u119 119)⟩,⟨⟨Z1135,Z7343,Z1135,Z1135⟩,(R (R Z2460 u44 44) u47 47),Z3824,Z6449⟩⟩,⟨⟨⟨(R u10 Z481 10),(R Z6769 u68 68),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1469 u21 21),(R Z7661 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u121 Z2981 121),(R (R Z4861 u8 8) u100 100)⟩,⟨⟨(R Z723 u74 74),(R Z6924 u104 104),(R Z723 u74 74),(R Z723 u74 74)⟩,(R Z1655 u128 128),Z3376,Z5443⟩,⟨⟨(R u27 Z938 27),(R Z7089 u71 71),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u108 Z2262 108),Z3619,(R (R Z6162 u71 71) u119 119)⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R Z7386 u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,(R u116 Z2580 116),Z3879,Z6521⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6619 u104 104),Z161,Z161⟩,⟨Z1250,Z7450,Z1250,Z1250⟩,(R u101 (R u85 Z2736 85) 101),(R Z4739 u8 8)⟩,⟨⟨Z642,(R (R Z6805 u68 68) u128 128),Z642,Z642⟩,⟨Z1530,(R Z7722 u128 128),Z1530,Z1530⟩,Z3166,(R Z5092 u100 100)⟩,⟨⟨Z789,Z6976,Z789,Z789⟩,(R u37 Z1880 37),Z3449,(R Z5954 u68 68)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7146 u71 71) u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2335,Z3694,Z6306⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6711 u119 119) u128 128),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1355,Z7512,Z1355,Z1355⟩,Z2804,(R Z4766 u8 8)⟩,⟨⟨Z679,(R Z6845 u68 68),Z679,Z679⟩,⟨(R u27 Z1566 27),(R (R Z7807 u104 104) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z3207 u128 128),Z5163⟩,⟨⟨Z825,(R Z7013 u104 104),Z825,Z825⟩,(R Z1957 u104 104),Z3508,(R Z6030 u71 71)⟩,⟨⟨(R u85 Z1123 85),Z7304,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u111 (R (R Z2429 u103 103) u107 107) 111),Z3776,Z6362⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z6736 u68 68) u71 71),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1399 27),(R Z7555 u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u57 Z2949 57),(R (R Z4822 u8 8) u56 56)⟩,⟨⟨Z705,(R Z6889 u71 71),Z705,Z705⟩,Z1622,Z3321,Z5314⟩,⟨⟨Z901,(R Z7068 u71 71),Z901,Z901⟩,(R u10 Z2135 10),Z3579,(R Z6114 u71 71)⟩,⟨⟨Z1139,(R Z7351 u119 119),Z1139,Z1139⟩,(R u108 Z2474 108),Z3835,(R Z6462 u104 104)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z6777 u68 68) u119 119),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1482 85),Z7675,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4867 u8 8) u100 100)⟩,⟨⟨Z729,Z6932,Z729,Z729⟩,(R u37 (R u1 Z1666 1) 37),Z3384,Z5463⟩,⟨⟨Z992,(R Z7108 u71 71),Z992,Z992⟩,(R u108 (R (R Z2274 u100 100) u107 107) 108),Z3635,Z6235⟩,⟨⟨Z1212,Z7405,Z1212,Z1212⟩,Z2586,Z3883,(R Z6526 u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24396 ok24396)
