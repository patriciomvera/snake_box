import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s30568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 57349) (lf 57349)) (node (lf 121506840682637) (lf 107214061633582) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504365) (lf 7822203205952626606120) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853203) (lf 87971265249306) (lf 14832853203) (lf 14832853203))) (node (node (lf 92919001391241) (lf 3457353) (lf 92919001391241) (lf 92919001391241)) (node (lf 8264866511433774596240) (lf 126456924405862) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11806208975238779568176) (lf 8855274920576303972398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1612349146651181094) (lf 114361021104176) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1342130966965354530) (lf 7084252369413516525592) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1646791) (lf 7674638242969750470664) (lf 1646791) (lf 1646791)) (lf 132507191877809)) (node (node (lf 10268893333) (lf 1008892087766876188) (lf 10268893333) (lf 10268893333)) (node (lf 132503030800529) (lf 7822257242551085383708) (lf 132503030800529) (lf 132503030800529)) (node (lf 8855446076609906966672) (lf 7231790287708884205582) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 14020088513050675216444))) (node (node (node (lf 1597579) (lf 3277089) (lf 1597579) (lf 1597579)) (node (lf 86440483642843358226989070) (lf 963877535123947578) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 106115557187757) (lf 9371900844932887904296) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218709) (lf 108861986488346) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 147337511141389) (lf 3424599) (lf 147337511141389) (lf 147337511141389)) (node (lf 15369347241) (lf 756690508969213980) (lf 15369347241) (lf 15369347241)) (node (lf 12953559201) (lf 9297996781644673400884) (lf 12953559201) (lf 12953559201)) (node (lf 15503794345) (lf 130854501072956) (lf 15503794345) (lf 15503794345))) (node (node (lf 29139004497941) (lf 107214464483380) (lf 29139004497941) (lf 29139004497941)) (node (lf 61026184060943) (lf 8264952076524132401176) (lf 61026184060943) (lf 61026184060943)) (node (lf 1486246157188972610) (lf 8117504215927661133832) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056403)) (node (node (lf 32437673631771) (lf 900827138461597726) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443220149) (lf 954848890963263516) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045637) (lf 8117459183229922230286) (lf 64327672045637) (lf 64327672045637)) (lf 17114816751))) (node (node (node (lf 1155205) (lf 3244337) (lf 1155205) (lf 1155205)) (node (lf 1318945) (lf 1144021520621748288) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 8855220876281263800364) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101305041) (lf 7231970441589584003104) (lf 15101305041) (lf 15101305041))) (node (node (lf 87420906365063) (lf 3359079) (lf 87420906365063) (lf 87420906365063)) (node (lf 15503532199) (lf 86871083253790) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 1035944470581657684) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846282987) (lf 114362497499206) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136316053) (lf 139651064135806) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071953480082833550) (lf 6346436651858344083484) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432133) (lf 5903651734897633214476) (lf 14027432133) (lf 14027432133)) (lf 16980549813)) (node (node (lf 33537319477275) (lf 900827139132686376) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543157) (lf 1080949680529866780) (lf 4362543157) (lf 4362543157)) (node (lf 16443416725) (lf 7231844334202947633172) (lf 16443416725) (lf 16443416725)) (lf 139654890127552))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 106113677910173) (lf 1144030866671910996) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 8855401020266358947884) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 120957017227296) (lf 15504007331) (lf 15504007331))) (node (node (lf 97317584773263) (lf 3408249) (lf 97317584773263) (lf 97317584773263)) (node (lf 1384615) (lf 102264246042682) (lf 1384615) (lf 1384615)) (node (lf 7896134315035445444742) (lf 7305541231908302716936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9372026984762366017742)) (node (node (lf 10671562903) (lf 878288799225069596) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 8486276978811053899804) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14027448463) (lf 96766418878476) (lf 14027448463) (lf 14027448463)) (lf 8255135803)) (node (node (lf 51131384569877) (lf 1008913530458210348) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 954849990474891294) (lf 1531963) (lf 1531963)) (node (lf 15101239497) (lf 7674737328758622568468) (lf 15101239497) (lf 15101239497)) (lf 3195149)))) (node (node (node (node (lf 286727) (lf 3473689) (lf 286727) (lf 286727)) (node (lf 121508719730837) (lf 900827139937992756) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860077) (lf 7084360464600666636328) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846119067) (lf 8117360110635189665818) (lf 16846119067) (lf 16846119067))) (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8265006124671490523280) (lf 1135039060579942512) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 11806208974138999439392) (lf 9371846805035894243374) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15504007367) (lf 1441840) (lf 15504007367) (lf 15504007367))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 4094009357) (lf 7084261376612771282968) (lf 4094009357) (lf 4094009357)) (node (lf 14027399365) (lf 8781442887394336833544) (lf 14027399365) (lf 14027399365)) (lf 16174948529)) (node (node (lf 88520954912905) (lf 1080949681804935196) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 9297996768450533867548) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107603027) (lf 8117288046444081840142) (lf 6107603027) (lf 6107603027)) (lf 16980598973))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357615247) (lf 107214866939962) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399665309) (lf 9298185926231953539112) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811344076) (lf 114359544709146) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 112711552966797) (lf 3195229) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369412741) (lf 900805697045331996) (lf 15369412741) (lf 15369412741)) (node (lf 12953460897) (lf 8855392020763685584954) (lf 12953460897) (lf 12953460897)) (node (lf 16174882985) (lf 8781541999571487998020) (lf 16174882985) (lf 16174882985))) (node (node (lf 83418980732527781374738436) (lf 109964250185800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468943) (lf 8855446045267516456984) (lf 7449468943) (lf 7449468943)) (node (lf 1925325) (lf 120955406614536) (lf 1925325) (lf 1925325)) (lf 8389599349)) (node (node (lf 10404369013426366930962) (lf 1035935127282958366) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 516153) (lf 9298122869240100470812) (lf 516153) (lf 516153)) (node (lf 12544308438262509879316) (lf 114358739402766) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204511707326))) (node (node (node (lf 1613957) (lf 3424565) (lf 1613957) (lf 1613957)) (node (lf 35736342749209) (lf 1026930679290298440) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 7822257251347178405932) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709890896033) (lf 8117450185926272122912) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 6420178585566483398790) (lf 3162479) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 15503581351) (lf 1008898685172187176) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 1135023662652391508) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574823) (lf 1622086) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230220957885309074) (lf 878300893584719896) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 7822176177757792567324) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 8117261023746805940236) (lf 13758931085) (lf 13758931085)) (lf 1135041811574325428)) (node (node (lf 51129237069845) (lf 1080956278874701864) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543129) (lf 1144000075715772444) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 87970862596116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123708011454623) (lf 1135024766928781398) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 9298167914032467279916) (lf 12953575583) (lf 12953575583)) (node (lf 195719848542276) (lf 130852622024736) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 97316510998665) (lf 3506553) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879653513) (lf 1008916277358231624) (lf 11879653513) (lf 11879653513)) (node (lf 1646665) (lf 8117206978352254140424) (lf 1646665) (lf 1646665)) (lf 9372026984762097385646)) (node (node (lf 10671546503) (lf 878296495806578716) (lf 10671546503) (lf 10671546503)) (node (lf 97318524526737) (lf 9371720694350722990108) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 8117450174931155845132) (lf 1712209) (lf 1712209)) (lf 16980598971)) (node (node (lf 103914654638235) (lf 107213927415852) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 6420241649148895789096) (lf 105016045559963) (lf 105016045559963)) (node (lf 123159665344712) (lf 114359142055956) (lf 123159665344712) (lf 123159665344712)) (lf 3326221)))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615939732) (lf 1035935128759353396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311925) (lf 8412553059507934543912) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057749) (lf 8117414153830718210074) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 7379454317793767399558) (lf 3293521) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1368227) (lf 1144052853146370172) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 8412724199592309817390) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 107764756545596) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161191059) (lf 107212853870620) (lf 14161191059) (lf 14161191059)) (node (lf 11879686285) (lf 6346436649659320827928) (lf 11879686285) (lf 11879686285)) (node (lf 13490495625) (lf 7305793433487435923464) (lf 13490495625) (lf 13490495625)) (lf 1007715)) (node (node (lf 10268876937) (lf 1135014318951071772) (lf 10268876937) (lf 10268876937)) (node (lf 1482805) (lf 8855301932278463594524) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 96766553096206) (lf 14698586323) (lf 14698586323)) (lf 16980353213))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 87421577519247) (lf 954870336271843392) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 9372080988917983051816) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298154428528259072156) (lf 130852219371546) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 7527046286980976582794) (lf 3440993) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1026919682362589316) (lf 1080949682140479516) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 581699) (lf 1008908579166224442) (lf 581699) (lf 581699)) (node (lf 126459139653800) (lf 120959433146436) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 86321931657363) (lf 123158389719136) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221927) (lf 6420178592157042720796) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925327) (lf 130851011411976) (lf 1925327) (lf 1925327)) (lf 8389566565)) (node (node (lf 6862900449933387776138) (lf 1144021518340046878) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1396149973103722518) (lf 9298167905236374257692) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14295916693) (lf 130851414065166) (lf 14295916693) (lf 14295916693)) (lf 17114734817))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 53328528777241) (lf 1135017070347386952) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 9371783753541599313964) (lf 4362592315) (lf 4362592315)) (node (lf 1843361) (lf 7674737335355692335136) (lf 1843361) (lf 1843361))) (node (node (lf 7600842271574514024582) (lf 3375473) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26940786663433) (lf 837765197866680366) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 1080987063925211232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076833839) (lf 120960238452816) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1237015) (lf 954870333587488792) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 756690507358601244) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 7231844329804901122060) (lf 5436465223) (lf 5436465223)) (lf 25233924152)) (node (node (lf 18143888187405) (lf 1144021519011135528) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639513) (lf 756691606870229022) (lf 8120639513) (lf 8120639513)) (node (lf 14430036119) (lf 96766955749396) (lf 14430036119) (lf 14430036119)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 3227973) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106113677893777) (lf 123158389522528) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325179) (lf 9372026947921477763116) (lf 17114325179) (lf 17114325179)) (node (lf 15369789637) (lf 7674728336952530599984) (lf 15369789637) (lf 15369789637))) (node (node (lf 114910844559501) (lf 3375485) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416589993) (lf 1135023663994601556) (lf 12416589993) (lf 12416589993)) (node (lf 44535120437257) (lf 81372987424776) (lf 44535120437257) (lf 44535120437257)) (lf 202317723713616)) (node (node (lf 1253401) (lf 837755301926486044) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 7822203199355556839452) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271052884099144) (lf 108861046964236) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16846250171)) (node (node (lf 121506572230805) (lf 878304193596047406) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004373065261210) (lf 7822194198753371848744) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123159665246360) (lf 1212436) (lf 123159665246360) (lf 123159665246360)) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 1144021519816441908) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 8486457129393218813992) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839366271999406669852) (lf 107762474844186) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 1269899) (lf 3473749) (lf 1269899) (lf 1269899)) (node (lf 15369314467) (lf 864774701003046936) (lf 15369314467) (lf 15369314467)) (node (lf 106115557171361) (lf 9298185929530488422446) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023753) (lf 114361826410556) (lf 15504023753) (lf 15504023753))) (node (node (lf 1220629) (lf 94567664803884) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 8855211858086892765208) (lf 1433647) (lf 1433647)) (node (lf 1646729) (lf 107761266884616) (lf 1646729) (lf 1646729)) (lf 2056437)) (node (node (lf 12416458905) (lf 878297595452440606) (lf 12416458905) (lf 12416458905)) (node (lf 12685090997) (lf 9298059818845317169180) (lf 12685090997) (lf 12685090997)) (node (lf 8043744303020015894674) (lf 103363622961166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 210015244730478))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (node (lf 855771900802187414) (lf 1035935129564659776) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472877) (lf 7822203208151649861676) (lf 139101174472877) (lf 139101174472877)) (node (lf 193520556802128) (lf 8117360113933724549152) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1215997190170861574) (lf 3375461) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3154452519) (lf 756691608480841758) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 9298239979323086733370) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 130855037943876) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516339658901) (lf 9664815224) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403384938639) (lf 8855148809891132719132) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925339) (lf 6936642381429482881036) (lf 1925339) (lf 1925339)) (lf 7852564533)) (node (node (lf 8043618172539877081226) (lf 878297596123529256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564839) (lf 9298185919634883772444) (lf 1564839) (lf 1564839)) (node (lf 16443482325) (lf 7231817312605183361044) (lf 16443482325) (lf 16443482325)) (lf 16980517057))) (node (node (node (lf 10134560903) (lf 3440955) (lf 10134560903) (lf 10134560903)) (node (lf 10625756950164884652056) (lf 1035944475614822484) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341807) (lf 8855392013067104190508) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 8117504229121800667168) (lf 7181492323) (lf 7181492323))) (node (node (lf 114908697059469) (lf 3391859) (lf 114908697059469) (lf 114908697059469)) (node (lf 10920724719606218145800) (lf 95667176276014) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98531217785703672605851654) (lf 1144046255204139120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361574202983892762670) (lf 1802332) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5838659603) (lf 1080971123154092056) (lf 5838659603) (lf 5838659603)) (node (lf 62125695672361) (lf 6862963500321660567580) (lf 62125695672361) (lf 62125695672361)) (node (lf 5302181903) (lf 87970325725196) (lf 5302181903) (lf 5302181903)) (lf 8389615707)) (node (node (lf 51129505521677) (lf 878307491996762156) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 8264952079822667284510) (lf 12953526441) (lf 12953526441)) (node (lf 14430150809) (lf 7674728321559367811092) (lf 14430150809) (lf 14430150809)) (lf 3211529))) (node (node (node (lf 84122371432583) (lf 3162439) (lf 84122371432583) (lf 84122371432583)) (node (lf 123705863905425) (lf 1080989267981631588) (lf 123705863905425) (lf 123705863905425)) (node (lf 9371810785588751483038) (lf 8855247898978539700270) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16443547845) (lf 7674737344151785357360) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844690577) (lf 3473789) (lf 114910844690577) (lf 114910844690577)) (node (lf 3959808045) (lf 138548129792120) (lf 3959808045) (lf 3959808045)) (node (lf 110514274869385) (lf 7231844327605877866504) (lf 110514274869385) (lf 110514274869385)) (lf 1974511)) (node (node (lf 31338296188937) (lf 900827138327379996) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751766673) (lf 783712105122873372) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353681) (lf 120955675049996) (lf 132506252353681) (lf 132506252353681)) (lf 68727731888189)) (node (node (lf 88521223348365) (lf 1008913530592428078) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026805) (lf 8855211866882985787432) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255152219) (lf 7231844337501482516506) (lf 8255152219) (lf 8255152219)) (lf 3473683))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 121508719763613) (lf 1135014320159031342) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504349) (lf 8264925063722461151272) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846135515) (lf 6936768489915630878746) (lf 16846135515) (lf 16846135515))) (node (node (lf 110511187435657) (lf 3162443) (lf 110511187435657) (lf 110511187435657)) (node (lf 8265006124671624773784) (lf 1135033563021803622) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806208975238779568160) (lf 837765196256067630) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1612345298024710182) (lf 114361021104176) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 7674638256168252850312) (lf 3441023) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1417261) (lf 8264843990133075312664) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 8117360100739585015816) (lf 13490512009) (lf 13490512009)) (lf 1974481)) (node (node (lf 88520954929289) (lf 1008913529384468508) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607889) (lf 8264979100320919928860) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906933904) (lf 81373390077966) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1711436586065559612))) (node (node (node (lf 1335443) (lf 3326241) (lf 1335443) (lf 1335443)) (node (lf 10551816850933027127318) (lf 1008913531397734458) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 106115557187741) (lf 8412724196293774934056) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928797) (lf 8781541976481743814682) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 1206988891270258692) (lf 3490135) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 15369412777) (lf 783712106733486108) (lf 15369412777) (lf 15369412777)) (node (lf 106115288670369) (lf 8412580087702768582708) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175112393) (lf 7674737355146901635140) (lf 16175112393) (lf 16175112393))) (node (node (lf 46731190542357) (lf 102264246198330) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154436111) (lf 8855247886883911794712) (lf 3154436111) (lf 3154436111)) (node (lf 1695949) (lf 114358336749576) (lf 1695949) (lf 1695949)) (lf 1859795)) (node (node (lf 10404224882845128286226) (lf 954870333990141982) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 134702859460757) (lf 9298113862040845713436) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995510293) (lf 108861181181966) (lf 51132995510293) (lf 51132995510293)) (lf 17114816703))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (node (lf 18144022470681) (lf 954873085252239432) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905906333) (lf 783720901215895596) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843421) (lf 8117414157129253093408) (lf 1843421) (lf 1843421))) (node (node (lf 96216999387271) (lf 3408231) (lf 96216999387271) (lf 96216999387271)) (node (lf 11745419427) (lf 774711504548495400) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 1080980466855444564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 120959567364166) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 878287699444989976) (lf 117110136348821) (lf 117110136348821)) (node (lf 1071961176731410574) (lf 6420223628153316507676) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832771277) (lf 6493947545257412608012) (lf 14832771277) (lf 14832771277)) (lf 16443547861)) (node (node (lf 51129505521691) (lf 954870334661230632) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639449) (lf 9298239962830412316700) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 7674566191972782178324) (lf 134705007206597) (lf 134705007206597)) (lf 139654889996480))) (node (node (node (lf 13355835527) (lf 3408193) (lf 13355835527) (lf 13355835527)) (node (lf 88521357598865) (lf 1008923977362178134) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 8412724198492798189612) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 8781641058972081029152) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 114909770817679) (lf 3424633) (lf 114909770817679) (lf 114909770817679)) (node (lf 11879653543) (lf 1135009370343440442) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 7674476113383164837896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9372026984762366017710)) (node (node (lf 14429659287) (lf 756690508633669660) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333678124) (lf 8855211860285916020764) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040714439) (lf 7305757406889440149516) (lf 16040714439) (lf 16040714439)) (lf 17114833147)) (node (node (lf 51131384569869) (lf 1026927928967725100) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228358203) (lf 8855446048566051340318) (lf 4228358203) (lf 4228358203)) (node (lf 15101239449) (lf 108861583835156) (lf 15101239449) (lf 15101239449)) (lf 3244301)))) (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 121508719730829) (lf 954870335466537012) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 7379535391378320605224) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 96767358402586) (lf 1810525) (lf 1810525))) (node (node (lf 7379382255801213173892) (lf 3178833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1335331) (lf 1144046259834699888) (lf 1335331) (lf 1335331)) (node (lf 106115691421873) (lf 954858786567913518) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911047) (lf 130853695766576) (lf 16040911047) (lf 16040911047))) (node (node (lf 10109185061857406386195) (lf 83572548526104) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 33538393350157) (lf 8264852997332330070040) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455598217) (lf 7305757404690416893960) (lf 114912455598217) (lf 114912455598217)) (lf 1007733)) (node (node (lf 101715631349909) (lf 1080971123422527516) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 9371783744745506291740) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704933395) (lf 87970459942926) (lf 5704933395) (lf 5704933395)) (lf 139105067049149))) (node (node (node (lf 872488965) (lf 3457321) (lf 872488965) (lf 872488965)) (node (lf 105014166282395) (lf 1135014320964337722) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399599773) (lf 9298194933431208296488) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265136760400524181660) (lf 120956614574106) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 6346382602072256233604) (lf 3277149) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 810742502202294404) (lf 954848892573876252) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 7121298999747529801888) (lf 954865383637680186) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131956832239816) (lf 8117504248913009967172) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 83418980840616371656237074) (lf 116561319952468) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61026049777679) (lf 1008889887468552216) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679499) (lf 120955406614536) (lf 1679499) (lf 1679499)) (lf 8121131109)) (node (node (lf 102815008792731) (lf 1080971123556745246) (lf 102815008792731) (lf 102815008792731)) (node (lf 466983) (lf 9371909845535072895004) (lf 466983) (lf 466983)) (node (lf 12544308438262509764628) (lf 120955809267726) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17114833137))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 53328528793625) (lf 1035937878545055816) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298010295745849426076) (lf 8855274919476792344620) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101304993) (lf 107762877497376) (lf 15101304993) (lf 15101304993))) (node (node (lf 7600770206283894702214) (lf 3211631) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 15503515783) (lf 783720902826508332) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 1144030862041350228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856897071) (lf 130855172161606) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230218758660702340) (lf 878304192119652376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26941189365801) (lf 8264898035527627112476) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738445) (lf 84671790792716) (lf 14832738445) (lf 14832738445)) (lf 25233924212)) (node (node (lf 33537051025421) (lf 1080971124227833896) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 9372080982320913285148) (lf 8120705081) (lf 8120705081)) (node (lf 1761367) (lf 8781370836397368541204) (lf 1761367) (lf 1761367)) (lf 3195139))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 88521223381137) (lf 1026943873429831776) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114341567) (lf 1026915281094344748) (lf 17114341567) (lf 17114341567)) (node (lf 195720855199812) (lf 8117414165925346115632) (lf 195720855199812) (lf 195720855199812))) (node (node (lf 114908697043081) (lf 3539321) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450153) (lf 1080973871396290632) (lf 1450153) (lf 1450153)) (node (lf 44535120453701) (lf 78074452492296) (lf 44535120453701) (lf 44535120453701)) (lf 9372022478413690945710)) (node (node (lf 14429708439) (lf 783712106397941788) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783081) (lf 6641611578635998052380) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750412361) (lf 107761535320076) (lf 53331750412361) (lf 53331750412361)) (lf 17114816747)) (node (node (lf 121506840682651) (lf 1135014320024813612) (lf 121506840682651) (lf 121506840682651)) (node (lf 138001394393243) (lf 6862963506918730334248) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008923978503880856) (lf 114359142055956) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 8117414157133615939724) (lf 1080971125033140276) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311917) (lf 837761897721184296) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555767837) (lf 103364428267546) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 7379454317793767399556) (lf 3342673) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1859747) (lf 1144052856904466556) (lf 1859747) (lf 1859747)) (node (lf 12953575601) (lf 8855446057362144362542) (lf 12953575601) (lf 12953575601)) (node (lf 131407143297191) (lf 8781532987974186729532) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 86871083409438) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511117) (lf 8264898033328603856920) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712329) (lf 7674728314962298044424) (lf 1712329) (lf 1712329)) (lf 1007699)) (node (node (lf 12416393365) (lf 1144021518205829148) (lf 12416393365) (lf 12416393365)) (node (lf 1387172460931514421) (lf 7822320292945868685340) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14295916691) (lf 96766553096206) (lf 14295916691) (lf 14295916691)) (lf 139104664395965))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 105014032031887) (lf 963877535526600768) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138589) (lf 6641611587432091074604) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976408625308) (lf 130852219371546) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 7527046286980775231620) (lf 3473761) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1026919682631024772) (lf 85771571626012) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1614019) (lf 1035930176930496570) (lf 1614019) (lf 1614019)) (node (lf 131956832010408) (lf 120959433146436) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 99516071190675) (lf 125357412974692) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015240155279) (lf 6862900449926877265948) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695883) (lf 78074720927756) (lf 1695883) (lf 1695883)) (lf 8389566549)) (node (node (lf 8043492070650799079562) (lf 774711504212951080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564857) (lf 9371954881531346681884) (lf 1564857) (lf 1564857)) (node (lf 121510330785989) (lf 130851414065166) (lf 121510330785989) (lf 121510330785989)) (lf 17114734785))) (node (node (node (lf 2617368583) (lf 3522871) (lf 2617368583) (lf 2617368583)) (node (lf 53330676293661) (lf 1144024269602144328) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 8855301941074556616748) (lf 4362592303) (lf 4362592303)) (node (lf 15101206689) (lf 8117459193125526880288) (lf 15101206689) (lf 15101206689))) (node (node (lf 79724190736521) (lf 3441009) (lf 79724190736521) (lf 79724190736521)) (node (lf 1333096279248805926) (lf 864786795630952494) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1630279) (lf 1135033558257041510) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 1704016) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910035) (lf 1008913529116033048) (lf 1677910035) (lf 1677910035)) (node (lf 62125695688745) (lf 9297915703657241051164) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449747535) (lf 7305631306099873546252) (lf 7449747535) (lf 7449747535)) (lf 2056315)) (node (node (lf 33537319477269) (lf 783720902490964012) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526453) (lf 9297915704756752678942) (lf 12953526453) (lf 12953526453)) (node (lf 118211594469526) (lf 7305757411287486660628) (lf 118211594469526) (lf 118211594469526)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 3260741) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 123705863938193) (lf 1135030264486920288) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819226783) (lf 1144008871808794668) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 8117450194722365145136) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773257) (lf 3391869) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879653513) (lf 1080987065535823968) (lf 11879653513) (lf 11879653513)) (node (lf 1477220814650114056) (lf 81372987424776) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 202317723713584)) (node (node (lf 18143619768329) (lf 878304192388087836) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849681) (lf 8264925057125391384604) (lf 132503030849681) (lf 132503030849681)) (node (lf 1513271053890756686) (lf 8117504218126684389388) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16846119099)) (node (node (lf 103914386186381) (lf 878307492130979886) (lf 103914386186381) (lf 103914386186381)) (node (lf 137451571470490) (lf 7895981175048344272936) (lf 137451571470490) (lf 137451571470490)) (node (lf 123159531028632) (lf 130851816718356) (lf 123159531028632) (lf 123159531028632)) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1335431) (lf 1335431)) (node (lf 18144022454287) (lf 878307492936286266) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570745373) (lf 8855392010868080934952) (lf 68723570745373) (lf 68723570745373)) (node (lf 12839492374438441861148) (lf 107762474844186) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 12148121763) (lf 1080947483117223960) (lf 12148121763) (lf 12148121763)) (node (lf 12953559225) (lf 1080959576134516782) (lf 12953559225) (lf 12953559225)) (node (lf 15504023721) (lf 120958896275516) (lf 15504023721) (lf 15504023721))) (node (node (lf 15944596496403) (lf 107213927612460) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288719375) (lf 6641611576436974796824) (lf 3288719375) (lf 3288719375)) (node (lf 745551) (lf 108860778528776) (lf 745551) (lf 745551)) (lf 2007267)) (node (node (lf 12416393353) (lf 878300893987373086) (lf 12416393353) (lf 12416393353)) (node (lf 103916265447573) (lf 8265096193911231774748) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 103363622961166) (lf 1744981) (lf 1744981)) (lf 1720444884832075838))) (node (node (node (lf 1122437) (lf 3457327) (lf 1122437) (lf 1122437)) (node (lf 855771900802187406) (lf 1080971125838446656) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139101174472861) (lf 7895990184446622285868) (lf 139101174472861) (lf 139101174472861)) (node (lf 193520556802080) (lf 96767761055776) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 1216014782356905990) (lf 3391845) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 6912548903) (lf 783713206245113886) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 1135009369001230394) (lf 1613893) (lf 1613893)) (node (lf 909419) (lf 130855037943876) (lf 909419) (lf 909419))) (node (node (lf 117108525703317) (lf 13087408248) (lf 117108525703317) (lf 117108525703317)) (node (lf 131404458745999) (lf 711654511084814364) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794187) (lf 7674512144379207122956) (lf 1794187) (lf 1794187)) (lf 7852433461)) (node (node (lf 1286173) (lf 878300894658461736) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 9371972895929856196636) (lf 1564823) (lf 1564823)) (node (lf 14832803989) (lf 8117261028144852451348) (lf 14832803989) (lf 14832803989)) (lf 16980385985))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 10625756967207516225564) (lf 1080980471888609364) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341791) (lf 954857687056285740) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 114359947362336) (lf 15504023779) (lf 15504023779))) (node (node (lf 88520417992841) (lf 3473779) (lf 88520417992841) (lf 88520417992841)) (node (lf 1333096279248805896) (lf 1008905282241953844) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 98531217821735768159698950) (lf 9372081028500401651824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058031) (lf 130856648556636) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080563207) (lf 107212585238552) (lf 2080563207) (lf 2080563207)) (node (lf 62126769446957) (lf 7822194192156302082076) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 6936768482219049484300) (lf 7449731087) (lf 7449731087)) (lf 8389615675)) (node (node (lf 51131384602653) (lf 900827139401121836) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526425) (lf 8855247890182446678046) (lf 12953526425) (lf 12953526425)) (node (lf 15101255881) (lf 8117450179329202356244) (lf 15101255881) (lf 15101255881)) (lf 3227913))) (node (node (node (lf 92919001325703) (lf 3211591) (lf 92919001325703) (lf 92919001325703)) (node (lf 123708011454617) (lf 125357412778084) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 7379535394676855488558) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8117459201921619902512) (lf 1892455) (lf 1892455))) (node (node (lf 6493974569610265067656) (lf 3539325) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1342104577880981538) (lf 5829873772398985314328) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14027399367) (lf 8117288043145546956808) (lf 14027399367) (lf 14027399367)) (lf 16175194321)) (node (node (lf 10330428900450345598996) (lf 954848892238331932) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607917) (lf 9297942725255005323292) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906966728) (lf 120955675049996) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 68727329235005)) (node (node (lf 103914654638229) (lf 1026927929101942830) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026797) (lf 774711502937882664) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241869851) (lf 7674566195271317061658) (lf 6241869851) (lf 6241869851)) (lf 3178773))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 286725) (lf 286725)) (node (lf 103914386137229) (lf 878304193998700596) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860085) (lf 8855220874082240544808) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853147) (lf 7231916395095520575514) (lf 14832853147) (lf 14832853147))) (node (node (lf 110512261177481) (lf 3195211) (lf 110512261177481) (lf 110512261177481)) (node (lf 8265006124671624773776) (lf 131950724448368) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11806208975238779502624) (lf 9297996778346138517550) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1612349146650951718) (lf 120958090969136) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094042157) (lf 6198817661073102192664) (lf 4094042157) (lf 4094042157)) (node (lf 13490512009) (lf 96766150443016) (lf 13490512009) (lf 13490512009)) (lf 1974449)) (node (node (lf 10805780631) (lf 1026927927893983260) (lf 10805780631) (lf 10805780631)) (node (lf 7084346957107568115856) (lf 8412553052910864777244) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8855446076609772716176) (lf 7231817309306648477710) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1711436585662906428))) (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 10551816850933027127310) (lf 1026927929907249210) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139101174472891) (lf 8855446054063609479208) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218653) (lf 8117504225823265783834) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 95118293082253) (lf 3539287) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369314437) (lf 837755302262030364) (lf 15369314437) (lf 15369314437)) (node (lf 12953526449) (lf 8855446060660679245876) (lf 12953526449) (lf 12953526449)) (node (lf 16175112361) (lf 108864805060676) (lf 16175112361) (lf 16175112361))) (node (node (lf 46732801155093) (lf 107214867136570) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243471) (lf 810731503863889944) (lf 4228243471) (lf 4228243471)) (node (lf 1679555) (lf 114358336749576) (lf 1679555) (lf 1679555)) (lf 137455329886418)) (node (node (lf 10404368998033204142098) (lf 1008913529518686238) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16443154581) (lf 9371900838335818137628) (lf 16443154581) (lf 16443154581)) (node (lf 64327135043605) (lf 108861181181966) (lf 64327135043605) (lf 64327135043605)) (lf 17114718399))) (node (node (node (lf 1220741) (lf 3375413) (lf 1220741) (lf 1220741)) (node (lf 35736342749213) (lf 963880284506996808) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084401006900703232156) (lf 9297942734051098345516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101304993) (lf 103364830920736) (lf 15101304993) (lf 15101304993))) (node (node (lf 96217938927759) (lf 3424615) (lf 96217938927759) (lf 96217938927759)) (node (lf 15503515811) (lf 837761899331797032) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115941660810297348) (lf 9298239993616737894484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856929895) (lf 120959567364166) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6641530511650192507012) (lf 878288798956634136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715618958) (lf 6862945485923151052828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 6936669403027247153164) (lf 14027432077) (lf 14027432077)) (lf 16443547829)) (node (node (lf 15944730714125) (lf 963877533915988008) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639541) (lf 9372026939125384740892) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 8117288049742616723476) (lf 121510330671253) (lf 121510330671253)) (lf 139654084690112))) (node (node (node (lf 13355901063) (lf 3440961) (lf 13355901063) (lf 13355901063)) (node (lf 106113677910169) (lf 1080981571400237142) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 8855446056262632734764) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 1310752) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559503) (lf 3449251) (lf 114910844559503) (lf 114910844559503)) (node (lf 11342766217) (lf 900825488254632000) (lf 11342766217) (lf 11342766217)) (node (lf 8486466154191170060422) (lf 76974940848136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8855513644349823500462)) (node (node (lf 10671546515) (lf 878294296783290396) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333661736) (lf 774704905868115996) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 13893165199) (lf 8117414146134136815628) (lf 13893165199) (lf 13893165199)) (lf 16980599019)) (node (node (lf 88521223397525) (lf 1080958477897957420) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094124059) (lf 1008893186003435550) (lf 4094124059) (lf 4094124059)) (node (lf 14295834777) (lf 108861583835156) (lf 14295834777) (lf 14295834777)) (lf 3260685)))) (node (node (node (node (lf 548883) (lf 3522841) (lf 548883) (lf 548883)) (node (lf 6936696433977169445004) (lf 1008913530995081268) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977645) (lf 7822257249148155150376) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555817045) (lf 96767358402586) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 319523) (lf 138551552344184) (lf 319523) (lf 319523)) (node (lf 106115691421857) (lf 9298113871936450363438) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040911015) (lf 130853695766576) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 107212585435160) (lf 10134659219) (lf 10134659219)) (node (lf 1351112876781576204) (lf 8855148807692109463576) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1646789) (lf 8117414143935113560072) (lf 1646789) (lf 1646789)) (lf 958563)) (node (node (lf 10805780629) (lf 85771236081692) (lf 10805780629) (lf 10805780629)) (node (lf 8855301943827497287824) (lf 7379562406379015110684) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6107619411) (lf 87970459942926) (lf 6107619411) (lf 6107619411)) (lf 16980549853))) (node (node (node (lf 1409359877) (lf 3506473) (lf 1409359877) (lf 1409359877)) (node (lf 88521357582479) (lf 1144021520219095098) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021037) (lf 1134999473396580392) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811344028) (lf 120956614574106) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 7526974222789667537028) (lf 3342685) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1026919682631073954) (lf 1008892088102420508) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1597507) (lf 9298113878533520130106) (lf 1597507) (lf 1597507)) (node (lf 131956832239784) (lf 114362363281476) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 83418980840616371454885892) (lf 117660831580246) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 91277957943850287122137102) (lf 1080947481506611224) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695939) (lf 1114120) (lf 1695939) (lf 1695939)) (lf 8121131093)) (node (node (lf 102815008776339) (lf 107212987891742) (lf 102815008776339) (lf 102815008776339)) (node (lf 516135) (lf 8855446047466539712540) (lf 516135) (lf 516135)) (node (lf 14832804051) (lf 120955809267726) (lf 14832804051) (lf 14832804051)) (lf 17114833121))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1006706695) (lf 1006706695)) (node (lf 53330676293663) (lf 1080973874818842696) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808193998979228) (lf 837764096744439852) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843409) (lf 107762877497376) (lf 1843409) (lf 1843409))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8486285992611741450374) (lf 954857688666898476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 9372081013107238862932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574767) (lf 130855172161606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957683957892) (lf 878307490654584856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622125) (lf 8486258964412544385052) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989720716) (lf 84671790792716) (lf 990906280989720716) (lf 990906280989720716)) (lf 206716307144760)) (node (node (lf 51129237069837) (lf 107213658980392) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825541145) (lf 7822176178857304195102) (lf 3825541145) (lf 3825541145)) (node (lf 188022327492630) (lf 8117360107336654782484) (lf 188022327492630) (lf 188022327492630)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 106113677893785) (lf 1035951072684589152) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 1080958476622889004) (lf 12819325103) (lf 12819325103)) (node (lf 15369789637) (lf 103365904662576) (lf 15369789637) (lf 15369789637))) (node (node (lf 97317584773261) (lf 3187075) (lf 97317584773261) (lf 97317584773261)) (node (lf 1515689) (lf 109960827437128) (lf 1515689) (lf 1515689)) (node (lf 40136939708425) (lf 78074452492296) (lf 40136939708425) (lf 40136939708425)) (lf 1974385)) (node (node (lf 14429642887) (lf 878297595318222876) (lf 14429642887) (lf 14429642887)) (node (lf 97318524493969) (lf 6862972507520915324956) (lf 97318524493969) (lf 97318524493969)) (node (lf 62128917192777) (lf 107761535320076) (lf 62128917192777) (lf 62128917192777)) (lf 17114816731)) (node (node (lf 86322065875085) (lf 1144021519279570988) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466222637210) (lf 7084324435803647606824) (lf 104466222637210) (lf 104466222637210)) (node (lf 123159665344664) (lf 120956211920916) (lf 123159665344664) (lf 123159665344664)) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 8117414155484147122316) (lf 107214464286772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 9297996775047603634216) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057693) (lf 7674728324857902694426) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1155211) (lf 3375445) (lf 1155211) (lf 1155211)) (node (lf 15235080355) (lf 756688309945958424) (lf 15235080355) (lf 15235080355)) (node (lf 12953575585) (lf 1008901982096457774) (lf 12953575585) (lf 12953575585)) (node (lf 1071983720075411622) (lf 8117459208518689669180) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161240211) (lf 107212988088350) (lf 14161240211) (lf 14161240211)) (node (lf 12684992653) (lf 6420241640352802766872) (lf 12684992653) (lf 12684992653)) (node (lf 14027399305) (lf 8117450172732132589576) (lf 14027399305) (lf 14027399305)) (lf 811091)) (node (node (lf 101715631349897) (lf 878294296917508126) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363716799950966136852) (lf 8265042150715703230492) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14698602707) (lf 8781442890692871716878) (lf 14698602707) (lf 14698602707)) (lf 1139548161054572732))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 7010483411371519295630) (lf 1008913531800387648) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 7084333445201925619756) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 7231916398394055458848) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 1026919682631073924) (lf 1134992877669023772) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1630403) (lf 9298194943326812946490) (lf 1630403) (lf 1630403)) (node (lf 131956697792680) (lf 8781641078763290329156) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 117108257235091) (lf 126456924602470) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458762415) (lf 7084261378811794538524) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794243) (lf 5682263784414951669772) (lf 1794243) (lf 1794243)) (lf 8389566517)) (node (node (lf 8043618172539944263818) (lf 878296496611885096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515687) (lf 8855464061865049227292) (lf 1515687) (lf 1515687)) (node (lf 121510330785941) (lf 5903651739295679725588) (lf 121510330785941) (lf 121510330785941)) (lf 17114603713))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 53330676293657) (lf 1008922877850550356) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 900814491527741484) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 108862389141536) (lf 6913040483) (lf 6913040483))) (node (node (lf 88520417992845) (lf 3457393) (lf 88520417992845) (lf 88520417992845)) (node (lf 1333091880732508168) (lf 900815592649981998) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 56630687899719) (lf 9372081023002843512934) (lf 56630687899719) (lf 56630687899719)) (node (lf 110620845065368920025317422) (lf 130855843250256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080579607) (lf 1026927927625547800) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446959) (lf 9371702679952213475356) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465167) (lf 7674566187574735667212) (lf 5436465167) (lf 5436465167)) (lf 8523849851)) (node (node (lf 51129505521685) (lf 878300894926897196) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622761) (lf 6420241643651337650206) (lf 12416622761) (lf 12416622761)) (node (lf 15101255893) (lf 8117414150532183326740) (lf 15101255893) (lf 15101255893)) (lf 3383707))) (node (node (node (lf 9740205152083657170950) (lf 3293509) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 123708011454621) (lf 1144037463741677664) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 2007269) (lf 107763951239216) (lf 2007269) (lf 2007269))) (node (node (lf 114909770817673) (lf 3416479) (lf 114909770817673) (lf 114909770817673)) (node (lf 12416524425) (lf 123154966970464) (lf 12416524425) (lf 12416524425)) (node (lf 13490512069) (lf 84671522357256) (lf 13490512069) (lf 13490512069)) (lf 1657386792661942320)) (node (node (lf 18143619751945) (lf 878307490923020316) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766697) (lf 8412499009715336232988) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085524113) (lf 114358605185036) (lf 123709085524113) (lf 123709085524113)) (lf 9372081034554964132026)) (node (node (lf 121506572230797) (lf 900827139535339566) (lf 121506572230797) (lf 121506572230797)) (node (lf 137451705688218) (lf 8264916056523206393896) (lf 137451705688218) (lf 137451705688218)) (node (lf 1794139) (lf 130851816718356) (lf 1794139) (lf 1794139)) (lf 3326223)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 18144022421519) (lf 900827140340645946) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919622172) (lf 954855488033030184) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12839492372788973043740) (lf 7674737332057157451802) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 147336437276676) (lf 3359063) (lf 147336437276676) (lf 147336437276676)) (node (lf 15369412771) (lf 83572548370456) (lf 15369412771) (lf 15369412771)) (node (lf 106115557105825) (lf 1135002771931463726) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175128777) (lf 8781641074365243818044) (lf 16175128777) (lf 16175128777))) (node (node (lf 46730922074131) (lf 95667176431662) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 8855220865286147522584) (lf 7449485359) (lf 7449485359)) (node (lf 876623) (lf 108860778528776) (lf 876623) (lf 876623)) (lf 2007251)) (node (node (lf 6789122479188201341064) (lf 878304192522305566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622741) (lf 8412670146501176623132) (lf 12416622741) (lf 12416622741)) (node (lf 51132995625029) (lf 107761669537806) (lf 51132995625029) (lf 51132995625029)) (lf 210015244730430))) (node (node (node (lf 13221568645) (lf 3178801) (lf 13221568645) (lf 13221568645)) (node (lf 855771900802154638) (lf 107215269593152) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103915996946589) (lf 8264925065921484406828) (lf 103915996946589) (lf 103915996946589)) (node (lf 193520556703776) (lf 96767761055776) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1216014783430647814) (lf 3457381) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 6912598055) (lf 864777999537930270) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 1144016568390189114) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007723) (lf 8117504250012521594950) (lf 1007723) (lf 1007723))) (node (node (lf 99516071190661) (lf 138548129915004) (lf 99516071190661) (lf 99516071190661)) (node (lf 855780697969049742) (lf 9297870667660967264284) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925259) (lf 8117234002149041668108) (lf 1925259) (lf 1925259)) (lf 16980549861)) (node (node (lf 18143888236565) (lf 878304193193394216) (lf 18143888236565) (lf 18143888236565)) (node (lf 1368215) (lf 1035913684256079900) (lf 1368215) (lf 1368215)) (node (lf 16443416773) (lf 84672327663636) (lf 16443416773) (lf 16443416773)) (lf 16175079617))) (node (node (node (lf 13355786375) (lf 3195197) (lf 13355786375) (lf 13355786375)) (node (lf 10625756967207516209176) (lf 116561319755860) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 9298113870836938735660) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 114359947362336) (lf 15369789603) (lf 15369789603))) (node (node (lf 97316511015049) (lf 3252619) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879653543) (lf 954865385248292922) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044231) (lf 1144052852273938552) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203907735727) (lf 130856648556636) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446953) (lf 8264916049926136627228) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448519) (lf 8117360102938608271372) (lf 14027448519) (lf 14027448519)) (lf 8523833403)) (node (node (lf 33537050976269) (lf 954870334929666092) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416524441) (lf 8265006123018195828766) (lf 12416524441) (lf 12416524441)) (node (lf 15101255833) (lf 107762072190996) (lf 15101255833) (lf 15101255833)) (lf 3326217))) (node (node (node (lf 110511187370119) (lf 3227975) (lf 110511187370119) (lf 110511187370119)) (node (lf 123708011454609) (lf 1135032463510175844) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356260913) (lf 8264979110216524578862) (lf 35738356260913) (lf 35738356260913)) (node (lf 61029808365639) (lf 108863462883376) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1342130966160048162) (lf 6198808653873847435288) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14027399367) (lf 87970057289736) (lf 14027399367) (lf 14027399367)) (lf 16175194289)) (node (node (lf 10330428900450345598984) (lf 954870333855924252) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751733905) (lf 9371729701549977747484) (lf 106114751733905) (lf 106114751733905)) (node (lf 8265082710607389065360) (lf 1146892) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1711436586065756252)) (node (node (lf 121506840682645) (lf 1080959577409585198) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 9297933724652820332584) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255135771) (lf 8117288053041151606810) (lf 8255135771) (lf 8255135771)) (lf 3195157))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 121506572181645) (lf 878307492533633076) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064438813) (lf 9297942731852075089960) (lf 33539064438813) (lf 33539064438813)) (node (lf 14698569883) (lf 7305703371390492999706) (lf 14698569883) (lf 14698569883))) (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 8265006124671624741008) (lf 131954482544752) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11806208975238511067168) (lf 9298059828740921819182) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040911075) (lf 120958090969136) (lf 16040911075) (lf 16040911075))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 3288702989) (lf 6641539518842936737816) (lf 3288702989) (lf 3288702989)) (node (lf 14027399365) (lf 96766150443016) (lf 14027399365) (lf 14027399365)) (lf 16174948529)) (node (node (lf 10268893321) (lf 1035935127148740636) (lf 10268893321) (lf 10268893321)) (node (lf 8855301943827497320616) (lf 837755300651417628) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167571) (lf 84671925010446) (lf 5839167571) (lf 5839167571)) (lf 16980599005))) (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 88521357615255) (lf 1080971125435793466) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665325) (lf 9298167911833444024360) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103053717661) (lf 114359544709146) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 112711552868493) (lf 3359067) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369412781) (lf 864776900026302492) (lf 15369412781) (lf 15369412781)) (node (lf 12953526433) (lf 9298059835337991585850) (lf 12953526433) (lf 12953526433)) (node (lf 15369576617) (lf 108864805060676) (lf 15369576617) (lf 15369576617))) (node (node (lf 46732801187861) (lf 107215269789760) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 8265006119719660945432) (lf 7449600047) (lf 7449600047)) (node (lf 1794253) (lf 8781587002582412951560) (lf 1794253) (lf 1794253)) (lf 2007157)) (node (node (lf 10404369013426501156891) (lf 1026927928028200990) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1098981675520925844) (lf 963856090218020892) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12544200348022960848916) (lf 114358739402766) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204578824383))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 53328528793629) (lf 1008916280780783688) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 8855247897879028072492) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101305041) (lf 7674728328156437577760) (lf 15101305041) (lf 15101305041))) (node (node (lf 96217938911367) (lf 3506535) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745419399) (lf 900812294115098664) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 9372026969911710318676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856929839) (lf 8781641079862801956934) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822122132367603810436) (lf 878297595049787416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1071961176664227982) (lf 7084306414808068325404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738501) (lf 7674539165976971395084) (lf 14832738501) (lf 14832738501)) (lf 16443416757)) (node (node (lf 33537051025429) (lf 1008913530189774888) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543145) (lf 1134992876326813724) (lf 4362543145) (lf 4362543145)) (node (lf 134705007206549) (lf 87970862596116) (lf 134705007206549) (lf 134705007206549)) (lf 138554573062336))) (node (node (node (lf 13356032135) (lf 3506497) (lf 13356032135) (lf 13356032135)) (node (lf 106113677910161) (lf 117660831383638) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575599) (lf 1008900882584829996) (lf 12953575599) (lf 12953575599)) (node (lf 195720855199842) (lf 130852622024736) (lf 195720855199842) (lf 195720855199842))) (node (node (lf 88520417976457) (lf 3473785) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416589993) (lf 954873081829687368) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 76974940848136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372026984762365821102)) (node (node (lf 14429642899) (lf 774704907143184412) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783085) (lf 9297933718055750565916) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714383) (lf 7674728317161321299980) (lf 16040714383) (lf 16040714383)) (lf 16980599003)) (node (node (lf 88521223397517) (lf 1080971124496269356) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751533025091610) (lf 1026907584512950302) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15101141145) (lf 8117504222524730900500) (lf 15101141145) (lf 15101141145)) (lf 3293453)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162395) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8117288054694580748428) (lf 1026927929504596020) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 8264979106917989695528) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555816989) (lf 7231970438291049119770) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 7379454317793297612932) (lf 3244369) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 811043) (lf 139651063988344) (lf 811043) (lf 811043)) (node (lf 12953575613) (lf 9371900848231422787630) (lf 12953575613) (lf 12953575613)) (node (lf 15503777959) (lf 8117450201319434911804) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403094675) (lf 85771571781660) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 711652312061558808) (lf 12685025453) (lf 12685025453)) (node (lf 13490495625) (lf 103363220307976) (lf 13490495625) (lf 13490495625)) (lf 958547)) (node (node (lf 101715094446217) (lf 107212853674012) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827363070096) (lf 8265006121918684200988) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14430150867) (lf 7674638246268285353998) (lf 14430150867) (lf 14430150867)) (lf 16980549821))) (node (node (node (lf 4630585349) (lf 3522857) (lf 4630585349) (lf 4630585349)) (node (lf 105014166282383) (lf 900827140743299136) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 1144006672785539112) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811278492) (lf 1261594) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1026915284316078212) (lf 1026906486611935260) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 565315) (lf 9371900854828492554298) (lf 565315) (lf 565315)) (node (lf 1080990369708572840) (lf 114362363281476) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 83418980840616371656237060) (lf 123154967126112) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524477583) (lf 6198817663272125448220) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794255) (lf 130851011411976) (lf 1794255) (lf 1794255)) (lf 8121131061)) (node (node (lf 120409073901723) (lf 1135014319085289502) (lf 120409073901723) (lf 120409073901723)) (node (lf 516119) (lf 1008892086491807772) (lf 516119) (lf 516119)) (node (lf 14295916741) (lf 1163278) (lf 14295916741) (lf 14295916741)) (lf 17114833089))) (node (node (node (lf 4764803079) (lf 3359031) (lf 4764803079) (lf 4764803079)) (node (lf 35736342732825) (lf 109964249989192) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 9297996777246626889772) (lf 1564735) (lf 1564735)) (node (lf 15101206689) (lf 8781532972581023940640) (lf 15101206689) (lf 15101206689))) (node (node (lf 7600842271574581174410) (lf 3309935) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1384489) (lf 94567664648236) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 1026943868396666976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856700463) (lf 120960238452816) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7822230220957885309060) (lf 900827138058944536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688749) (lf 8855193845887406506012) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 6936696424625011425292) (lf 1695823) (lf 1695823)) (lf 206716307144760)) (node (node (lf 51131384569883) (lf 1135014319756378152) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639529) (lf 8264898036627138740254) (lf 8120639529) (lf 8120639529)) (node (lf 14430134471) (lf 96766955749396) (lf 14430134471) (lf 14430134471)) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 3195205) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 123705863938201) (lf 1080987068958376032) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325087) (lf 9298239971626505338924) (lf 12819325087) (lf 12819325087)) (node (lf 1876195) (lf 103365904662576) (lf 1876195) (lf 1876195))) (node (node (lf 114909770817677) (lf 3219847) (lf 114909770817677) (lf 114909770817677)) (node (lf 1384585) (lf 1008922874427998292) (lf 1384585) (lf 1384585)) (node (lf 44535120453641) (lf 6493920521460625080328) (lf 44535120453641) (lf 44535120453641)) (lf 62129856716849)) (node (node (lf 7895918115861830975622) (lf 878300893853155356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783057) (lf 7084333436405832597532) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513262256791076936) (lf 8117459182130410602508) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17114816699)) (node (node (lf 103914386186389) (lf 878300895061114926) (lf 103914386186389) (lf 103914386186389)) (node (lf 137451705696443) (lf 7379472340983537303592) (lf 137451705696443) (lf 137451705696443)) (node (lf 117661972889752) (lf 120956211920916) (lf 117661972889752) (lf 117661972889752)) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 1597573) (lf 1597573)) (node (lf 8117414157133615890572) (lf 1135014320561684532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570810925) (lf 9298059825442386935848) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556701) (lf 8117450182627737239578) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1171595) (lf 3391829) (lf 1171595) (lf 1171595)) (node (lf 12148088995) (lf 810731505474502680) (lf 12148088995) (lf 12148088995)) (node (lf 106115557171377) (lf 9298167915131978907694) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175128805) (lf 108864268189756) (lf 16175128805) (lf 16175128805))) (node (node (lf 945840594210685075) (lf 107213659177000) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 103365905588364) (lf 7084324427007554584600) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027399305) (lf 107761266884616) (lf 14027399305) (lf 14027399305)) (lf 1666398940121808978)) (node (node (lf 10805780617) (lf 878296495940796446) (lf 10805780617) (lf 10805780617)) (node (lf 1387172460663054356) (lf 900805695434719260) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 14430134419) (lf 7231970431693979353102) (lf 14430134419) (lf 14430134419)) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 720663361889681550) (lf 1026927930309902400) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 106115557073053) (lf 7379481350381815316524) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555735073) (lf 7305703374689027883040) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 25840603750407) (lf 3514795) (lf 25840603750407) (lf 25840603750407)) (node (lf 1368103) (lf 1144000076923781148) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1080966173204283450) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 1605700) (lf 7449960547) (lf 7449960547))) (node (node (lf 86321931657349) (lf 131954482741360) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403519221903) (lf 8264852999531353325596) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925315) (lf 5903624713299868942348) (lf 1925315) (lf 1925315)) (lf 7852564565)) (node (node (lf 8043618171440365453450) (lf 783718703467708456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515671) (lf 1026906485001322524) (lf 1515671) (lf 1515671)) (node (lf 14832804037) (lf 6936669407425293664276) (lf 14832804037) (lf 14832804037)) (lf 16980517089))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 10625612834976808796184) (lf 1026937276360065108) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 8265096202707324796972) (lf 8523358271) (lf 8523358271)) (node (lf 7181475939) (lf 108862389141536) (lf 7181475939) (lf 7181475939))) (node (node (lf 97316511015053) (lf 3482023) (lf 97316511015053) (lf 97316511015053)) (node (lf 1333096278779019272) (lf 1026916382216585262) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 98530627489893313900199942) (lf 1135039055815180400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332567638062) (lf 130855843250256) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5838675991) (lf 1035935126880305176) (lf 5838675991) (lf 5838675991)) (node (lf 35737416605737) (lf 6420241642551826022428) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 8117288045344570212364) (lf 7449731143) (lf 7449731143)) (lf 8389615723)) (node (node (lf 33537319477261) (lf 878304193461829676) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622745) (lf 783713204634501150) (lf 12416622745) (lf 12416622745)) (node (lf 14430150857) (lf 103364025614356) (lf 14430150857) (lf 14430150857)) (lf 3178761))) (node (node (node (lf 9740205152083657170948) (lf 3342661) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106113677861009) (lf 1035953271707844708) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325151) (lf 8264952088618760306734) (lf 17114325151) (lf 17114325151)) (node (lf 1876165) (lf 107763951239216) (lf 1876165) (lf 1876165))) (node (node (lf 114910844559497) (lf 3441021) (lf 114910844559497) (lf 114910844559497)) (node (lf 3154485283) (lf 1135030261064368224) (lf 3154485283) (lf 3154485283)) (node (lf 13490512069) (lf 84671522357256) (lf 13490512069) (lf 13490512069)) (lf 202317723467824)) (node (node (lf 31337759285257) (lf 900805696709787676) (lf 31337759285257) (lf 31337759285257)) (node (lf 97318390276241) (lf 8855220867485170778140) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178546321) (lf 114358605185036) (lf 132505178546321) (lf 132505178546321)) (lf 2072701)) (node (node (lf 121508719730843) (lf 954870335063883822) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 8412490009113151242280) (lf 1548349) (lf 1548349)) (node (lf 6241869907) (lf 6936696432321592819738) (lf 6241869907) (lf 6241869907)) (lf 3391763)))) (node (node (node (node (lf 1204363) (lf 3211553) (lf 1204363) (lf 1204363)) (node (lf 34636696870927) (lf 954870335869190202) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557187765) (lf 9298113868637915480104) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839492374438441811996) (lf 8117459189826991996954) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 147337511018500) (lf 3408215) (lf 147337511018500) (lf 147337511018500)) (node (lf 12148121769) (lf 711654512695427100) (lf 12148121769) (lf 12148121769)) (node (lf 12953559217) (lf 9372080992216517935150) (lf 12953559217) (lf 12953559217)) (node (lf 16175128745) (lf 1540156) (lf 16175128745) (lf 16175128745))) (node (node (lf 46731190509587) (lf 107214061830190) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189316623) (lf 783709906099617816) (lf 26941189316623) (lf 26941189316623)) (node (lf 876635) (lf 8781541966586139164680) (lf 876635) (lf 876635)) (lf 2056419)) (node (node (lf 1269787) (lf 878307491057238046) (lf 1269787) (lf 1269787)) (node (lf 12685058197) (lf 8855392004271011168284) (lf 12685058197) (lf 12685058197)) (node (lf 46734814781461) (lf 107761669537806) (lf 46734814781461) (lf 46734814781461)) (lf 210015244632126))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 855771350710796430) (lf 1135014321366990912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971885) (lf 8412499018511429255212) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401323032608) (lf 8781442900588476366880) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 1216014783430770703) (lf 3539301) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11745435815) (lf 1080950781652107294) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910847266882) (lf 9372080998813587701818) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040943843) (lf 114362497499206) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108257235077) (lf 138551552508028) (lf 117108257235077) (lf 117108257235077)) (node (lf 1071961176731410598) (lf 9371657643955939688476) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8634058124478226382986) (lf 81373255860236) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980549845)) (node (node (lf 18143888236557) (lf 878307491728326696) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465954029718) (lf 9298194926834138529820) (lf 104465954029718) (lf 104465954029718)) (node (lf 14295802005) (lf 6936696429023057936404) (lf 14295802005) (lf 14295802005)) (lf 139654890127584))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 88521357631633) (lf 1135023667417153620) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228243487) (lf 9371900847131911159852) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 120957017227296) (lf 15772475619) (lf 15772475619))) (node (node (lf 114908697059465) (lf 3375481) (lf 114908697059465) (lf 114908697059465)) (node (lf 11342766217) (lf 1008908580776837178) (lf 11342766217) (lf 11342766217)) (node (lf 8486466157489772093634) (lf 7231754255613330292744) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203773452463) (lf 1949806) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 1144021517937393688) (lf 10268893331) (lf 10268893331)) (node (lf 11215908654132681343016) (lf 8412490002516081475612) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040730831) (lf 96766418878476) (lf 16040730831) (lf 16040730831)) (lf 8255266875)) (node (node (lf 51129237020685) (lf 963877534184423468) (lf 51129237020685) (lf 51129237020685)) (node (lf 864792845361676440) (lf 900806794946347038) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14430052505) (lf 8781532965983954173972) (lf 14430052505) (lf 14430052505)) (lf 3178765))) (node (node (node (lf 84122371432581) (lf 3342663) (lf 84122371432581) (lf 84122371432581)) (node (lf 7084274890716363292816) (lf 1144039662764933220) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221944865) (lf 8412553062806469427246) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808136231) (lf 108863462883376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1342130966965370924) (lf 6346382606463792283672) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912455614601) (lf 87970057289736) (lf 114912455614601) (lf 114912455614601)) (lf 16175194321)) (node (node (lf 88520954929301) (lf 963877533110681628) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 8855247889082935050268) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855378520966094717072) (lf 130851279847436) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1711436586065756220)) (node (node (lf 103914654638221) (lf 1080971124630487086) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 9371720700947792756776) (lf 68723839311931) (lf 68723839311931)) (node (lf 12765696388745191374874) (lf 87971265249306) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p30568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146c7d34ff78312022a7fac04101593fce06c8f2c8fd3217c3f44da38aaa368a7f8c5b70c55208646688209fdf23bc4544fed918a23944814feb812a015c06980ca9fd312cc2a480430cee13327f3c099021e3cd27f2c54b012e03547f1c20101593f86015809e9fbf14a4291868b0dfa1b927eec20305113f6e01580729fb312843e14fd7828e10cc0a54813919a204a7eac03d011d3f4e3c4878f0e493f26164833e9e1b15442a985551e1a3f2476480631b5d3f4618783849f933f247644fcf8df21f1a7e6c495094e0efa7e5c39907bd3f2676f85231f8f1a2c27b84e29e1b15442a985551b3a3ae4752852300c614942808f0c8dbb1f1c36e87c2908722bc4214fc5912622b42b7851b0c313e760198f9c9f87011c2a385c509953f0601881d101393efe116822f077d3ef615d8ee09f7715240594fad8092133a7d4c427074e0fb4022829b021e00a2736c03d0a1e133a735c7550d9a1e6a705c1391c070f5c1d34d5b8ca21f1a6a1c0710fd71fac47687d692e3063414448899112148249ec86f111924e6019809f0ade244e3f4885f1125202e23783ec8e9b14ec29580951f5a1d3413e82710c5e244c49c880b127a073c0e68d5a927b35740e58e6a9017026404a880a9273244c7aa8fad0e9a09c44b880991cda0f94705491389423eb2485c09f0fc601cc3edc8dd0fb5202e7018d4303c638223a6cfad09423d5449e89231f76202c130891312721d347de480b925e24f429d852b0c5e243c30a840b1cd51d3639484a11eaa248c3ad8fa9013202540d0890f04da242c0aa83d10e9a238447488f5116e23cc405817b0232085430583e50f013ef649e8099012a380c204831712313eee7aa8923013209d4134890f1226102c0d08e029f730cf416486e09f5b3ea471d4f7387b2023a47ecf7311f9213e42783949f533eb41208fa90e0614ac04a8533012e15ec2c0851501f5247617c891c9f6f06841f34fb583860f9a7d9c3b7076608d27d6c64d1f533eb41208099012e08dc7d44fb190c23ebe47f88fc9f53090404a80971f513eb604c80971c163eae10d8d909f5304044894fa7821206927d2cf9b013d3e8e3f6886f91de21ba7d0c5b709953e7e37d857a9f3b02742608f9b8fd2217c43b4f998962156402a84d901763e5e43e88dd0fdd3e5678180ba9f270644045484991ca21227c8c1250729215647f88549f1f11cc19e4f8d82ba22727c5c1cd1b713e262338f88847708ec1ca4f539ea60e527c4c2bf06d60cf27c3c5330a563e16289857a9f07065c0454f5d8e5e3d727c0c19705053dfe2d687249ebb0f147ae4f7d831a05127bdc4750dba0afc1a34f7788ea1b927abc1910295227639681370e9e3dcc44e4f1585a60ec478a88249e8f07846a44d539eae3d1a426c2b91ecd1f4e3e9884c912f23d444b4d519aa635442758d549eaf046404c80951eae026404a8f769ef307246fc4f7783a206f40ea8d489eeb10d41e98741074d1f4640587d111d21d3a7b9c8ff11bd3d9e1e78f669ee33d8c16c482b91ae20aa7b7c86511c723944714f6d82fa3dae7a188e89ed31b741a04f5581323d527b3c2d91ecb1d3c7b1c82b11ae239a7b0c3d3074d3d7e1e7872f1ebb1d3c1c9823b908e238211bc237077608ea7abcf5703be3d260e48d409e8f026404a8f471e913d6e3f0881f91de207a6dbcdb7039a37527acc3e51bfd21a63e988689e93026404a8f589e8f3d1c7a44f599e8e36ea7abc099012a355c6e281c51bf9201e47288069eab11941f64f5382f620164238804909f218c423c8f5108d1f563ea884f076120a64728828918323fc4604f5182f60ec478a880291ab235c46a4db583b236d27a7c7630e493d3628c8f4b832e023a7a4cdb503b234d27a3cf451a6e070c69e4f45839a06fc6e24f438fa2202a7a0c76f0e490d0e32a83429e7f06440474f3d8a32023279dc097012a03fc0cb81009e73230447f882499c323fc44e4cdf99c6337c2758ce086871354341434186820ee41a14f3785220b323ffc8cd0ffd3cd630281b29e671da41f94c0987960f146044f318e7e1e52797c201008602b2796c0411df53cae0fc8f29812a00fc05644a5894a124c1df4da79b62154c6d3487191ba21c2793c54b007e081c0564ef380863bca271c4b509c53c9604a80430a9202ba41dc311015d0cb6230879f065a241446b883a9e47025c066483f8fc223bc41f4efb812a3bea418c8ed10611f3604f87e30f9a21c42614f218fca20d646688aa8f9f1f3c41a483391de20ca78fc32101793c762af86fb0afd3c6e35d831d05f93c6600d80151e213c5e2e68717113e23d446c487991da21e278ac8ff109d3c4e18c86ed07113c46174808c9e1f009c00d8f0d8d16138a785c83111da1f7a784c05501793c1e177808c9e0b157c2bf451d8a3a0bf2781c7df1e0323b43f5418383060efa77fc8ed101d3bf640888ef0fd93bee2a280ae8b0b158406645838b06148c2c24ef98c221ccc3c048b5916e22d209bc5870b9904c6098813700513bde16083be9deb11c43b783f0854b159c068429985320a940144ef38a921332778c455049a121a777c6df1ddb0b2434a4ca3878a0f2c6514eeb8ba6058c2f94ee98caa199a773c0a504d6085a772c3c1081a0e4a178c2f105c60efa771c3c107f21202770c6550d01326e1ad834d19352c961e083c91649) (ReplayFast.packedGroup 6 0x282863c651218b1f1c3e287630f51430e791825f01a14306238876f0f511c5e33388a70e2d147628e9078a0f7156c83d4f0b9e160bf284fc0cb00be0efa2d7c55b213d06562d785bd0e49060e0ca8182a17f21dc3f4809ca17b010c2a484f70cee1332857d0af216d42ee0208311015542e632885f2a16f04240e481a48ee71dcc81550b582ca05a401450b39e0202ea409c8130fe202ea858c68b0d5542be4079090a15b006404550ab8d16137a854c86d0bf61fda853c59b09a142962ec84e0a14741c426150a18a92010c056509f809a3c7a343c2930d0d427632885f0910f221c461509b8b96136a84cc2910051425e42d8908a12b077c01880a2a127011c26850918b46131a0c5c0450315423e45786d4801b3bfc2fd800d0349423677f85fb0352003600687f6a03317ec80c508b821e06ca844c02b0139421e2a380470b8a1342842c0e1066e3c8a841c5630d161b92840c04d017541fe2b184e08d0f19bc3438662a0fb038419b8567019d41ee0268329017941e602680bca0bf159403180d0a0ab043c0a3504f85de023a816c76f08e20fba804c3211e11401e00380ba9f8f008c0a24f858a02138a7a2c68b09c53b8e031885e91ff159403180ca91eb01343ef8f01017923ce05e800905f923be78088ed86363c22472c31b01792376015905e903b06f440e47cd80661f3246dc55120a923662a8904e91af159c81648c98c9a3e1245ec1c51e8920ee04a883a898312bc26044c5895e1312263c4af098d12fe25784be898712bc26144db8962136a26cc4b109b1135e25884d69177114477148b7a01221ae2a8900690bf158c7e3485b90d6216a417c86b105d2036435880c876323941d8483790be20da40bc85f102d200642f88008feb217c3fa452191de1482007c8ef001d228e45b88a2913722dc44d48a791ae22f241cc8d71071220646b8880910f23d446c47cb91ea1f2a442c8f511e5220e47a88ba90af23d442b45ff91fe17fa40cc8ff103121f646e887c8fef23b43fb47c991da1f22428c8ed11911c5e46d87168bff229c2ff4521910a14823fcc8870a411fde4418520876321441d8410b8ff2042a3e5c7f70215003e3e5800e8f931f24007507783ce02b429381b29e1315647845075807a1332736c4b31cd93eee04a8fba9cd711847354fad89663eb279ac0991e6930261e78c08836b02640da41b1813206c20dbc099036d06e604c81b889cf12d427344df896a137a064c09701910a9604b82a481a3025c0684b2587962c920d9c0990365166625b85988163025405840b3812a02ca055c0950155132e25984ca9dcb1ce477244e5896a1392270c4b509c1198e25c8662899312cc26444d189661342267c4b3099d133625984cc9e1f158c78740cf812e033a065c0970195161604b8584815f025405740ad812a02b22e1c4b30b8503362b380cc9f8712cc7e14f27812a3c9a779c4b31de541ce2cd862a83170efc0c5839d028941c643787d88cf31c143e245c38092151c2e1867909a13fc63228ff0a083180c8204ff18a8e3fc2837c5230a5e18aa467c32f077d22be45788cea0db19b43398724a0d7159c19b86e4a0b7062482d506981e614648265067808a0aba832c05509621f643f6887b00e201cc05d80bd09ae055c22f82b920bd418e3ec87ed00e202ec0b882190501418602c9060a0b3039c82c506180b60efa82dd05b028d3f8e04a80ed0a963f8a82fcfdb00e23c561e68f14a0bb1ddc2fa8628a0b700640444f399e720b4a82cc0950a96080401b80aca0a713ac01990530ae141560159054a0af01c43eec85f0fb94156829904e9e5f151c04a8f2ea0a72234828c7e10139413e2778570a09b065c049c2f3012302440088092a09712cc2a385b70092132a824c04f1fb5411e28985f0856b0bb41df42ad856a005415640cd812e018419c80cca08b1cf43ca504384620efa820c6010e4940fe00581a8a01340242ab8ed49bf7146404542f585ea0efa6a3cdfb03ae351a6fdcd55039637ea40ac7cf102940f646f874a90a70ec44358852902323bc408503ba076073c0ed8dfaa07739640e08e24a073240c454c8e30e95207e40f88a88cb71ad4359865b0d293e8625985470a2200f47d05037896615042654df79bee353c6a281c31ac937de6fb81bf03b238426fbce43039a37da81ac7d90fc323bc3f050338c8e15ea818c4b300921332466c2670f8922ae45588cd10e5352e8178d79039e352a817c1cb03c638aa816c7a506761b9a814c469205208f2815c46f07e135066a081d70382076c6a44d41a056078c0e78d40a057355c0e58dfca0530edc25548c591ca2312813c58f0e49236646c8716a04b19dc75650238352002c180502180360aba6a3c1c11a8d407e76485511da540767f7888c8ffb1f6403bc8ef0ff901d603b800100e9406e28985829f0b1c0c7c25019821206a2458c8e31161203e40788ed10d9228647288a0a02f0afc19f481d82ea3e9c12b880f11da207280ac6f90f7d404e02b80d31e45404602b803701a60232411c85f1045403e36086bf0e49096e23f825aa01b0f4c255500b896600f428784cca0133afc803c5531d953fd60778545012a08047fa500582e2051a801c71b0e3e1e524b0c96104ce25d2800c76907dd3ffe25c87249ffb0c6c1b1485d91de21727fdc3db09553fe61ce814a9f4f)) (q (ReplayFast.packedGroup 6 0x1346a180bca4af1be435a52558406494e3c8862ca4a3222c2b850ff806643fa927c167005102e602680b8a49b1d548f68781110a2402925c5550ae1492601a84c0a48f15c401a9210a2d31cbc8b4524591c6234a921c85511e149060198fa5098148fe2a88570a47b0134039523b80ca138a91cc04502891f3625787cca323013c8ea501f86c6407c4219190a46f071c74c52359e023c22919d061011d3e7e2af8f9e9f2b01347ca5231806e039c0454f2183be48547908618a45f485c275922d911a21bc866463380aa1362316c62d0a4e18ca915c473067d48a62a280d901593e9e0de8fa6a44f00cc8d552258116023415f9148a44715842be522180aa135a90fd019025a101430e50b78bf642da456c8171159487626088ab0c31486e4898572a43300ac026907901763f6c038845f02aa0d2c15c88dca42f13ac8cd52158062077c04e5213809e135a908c93d0981483e019809ca41b004400c860503ea06dc79a80b30c5e11bc2169000a417159c791520985760b5a903c72b0e95481601482c3077d05f60aa824b02f91d9e3b287670a7d480e13180c504794806230879aa3ff0cec11780cea3fb0c7417f51fb89d615ba8fcc54b040218aa8fbc72f0e9d47d63ae83e6a3e711941f851f18e66185c3c051ef80c6159479151ed8eaa1e6a8f5c733079210447c851e980ba13842ee808a8fa31cb43e8817aa3cf115424151e58a8241d28f1c4411c15478639691b4a3bf1d0470551dd824a05ea815c1ab2055476e22a91d987961d3c7b78482a3af19442f651d58aaa15c43fa80bc816303b405851d3a32623628e8c4770f51473e7819166a39b3ef446388a3026d472e43c87db22e920ee020883aa3931bcc46988a1918a228434087150b99471e14682bd05f9471618880b2a387338409b51c1851e0a344135175809e45d28dfd1552115209e16988270ccd46f602790d9005e12bc3ec887b111a01c426b856f02e6094404e8f9d0fc644ac43887370985183630684c089471bf425151bb8cca19ec16786aca373181431548279106209a8dbc5390c5546d63a78f6f090146ce01f8207016544260169108a36307b484551afa35a244c8cd51ad805646ae0ec809ca35346642b74185833206141df50b3a1661f5a8d3c4a905114696254838ea34742cc44547f58fea224a8d0c5fb0fee222a8cfc0ed1e55467610d80baa33718dc2b751998fba224a8cbc04f21b300ac86c51958dda236a8c9c87d111d407680e861ea32322442b8518f9226027a8c6c5fb0a41462e018809ea3133c0441e51878032023a8c2c3b7076608f28c1c0e92175460615381489f4700bc2ac84ed21023e8c261508fa11e1fe28bfc0d7217545f63b483f0a1ef155c87b517b8fba01ca894c03f0a9244a28bcc0550ab202ea8bbc5d109c1401601784c1200a01c28bac5f90bee00bc27684d700e2055c8ba50058b3640128bac4c10986135c26c85a10caa3c5a8b9c519012145c61de823ca25314348944feb9fd611cc809516f864202fa8b6c1b7221a06ca8a5c05d22953c7e2ad8f1ea2d73c048b35169878a1d3a8b3c3291e1145961de833ea2c721cc43b87ff0fba45768ae8128a2af00d402784ed22ad4586317862b0e7e1d94392515f8a023d128aec00700e1456e2cd84c0a2b3199437686b4a2af442483890cca2ab11bc0db50cd806a43328a9c8850efd454610c80be9f4f00b402691090fb21f5c4088f011f4d13d62db84f50995453e02185490b6e1434265514d859e0aaa8a5c5051e8917d62fa87f685eb0b9417a51498336061c1df51478fc23f02467c0cb119e3c8a8a2c4bd146d450e04082b0919f11cc46740dd8076015c06e8f10a28307c489fc10f036d44f629f81b70ee20fba89dc7d90fc24222266c4cb099a19b40ca5139853a00a289bc6771f5944d63218628a1b3074486c91089ff3064c7fc51338ace032a898c05f00c20efa303c0490a4e1824303906d09a1410e1199042a25f161c32a85a9225b199c4538898a257161c2e685a9112e227a894c5bf0995204e2fd821b10260692893c18f20c1449600d82b0a247064c0c083be8fe320843f84f3f80723cfa82ac1f120a9448601d911f8116023c1748100a23b019c1df4fa784363e9c05d511b821204a288cc10f0072445e2dd8191028d445602a8559043606fc889c0bb1e060272888c67b0d61443e31881b7221b11bc800510b809a01c287fd0ff013944260ba80709e8b158c7a25107806e039c05651059f364242881c7ff0fc9139634784e4a1f300cc87c50fda1fa3c226fdc03b1bf50a5e14b8028a20305143a38146a10b159c84250ff9f36130a87ec7ed0fc2027a87dc4d9063219ec37250f9a1a6027a87bc6bb0a4143d61678072a1e7008c15750f185d61ad2833d067074d053e26c8f971e1105260a78013029143be7f090351fb543b63f690eb8fc243a6183809ea1cf08a406850e58c0e1c92251c0e120fa0cdc066822f045a3efc17884a30719438e027802b0fbe1f8c43c87db10e2136482484c30982230e32a82bb0d021cdc46188830ccd438602282af0046051a86fc10d21bb174c2f650db88da400282bd05710fd436681a809ca1af077c2d18f9ca1ab1f7c780907aa1a723bc3ef50d19e063c22867c0db00ae14447c148f38fce1f7c3e78f0111e543362d184c0a19723b4864c7ed0fc2) (ReplayFast.packedGroup 6 0x40660e49018a367152c8d952f78a964bda2c2c0df0b094a762199302a52b010c94e51e38a924a5235fc74123c51a1e35f8686927b24f42b85379893a0e3a833d06705594dde02e84ff26d124f649e84c2a6eb146435a511983e244629b9c16104794dc62ae9032a6df119c1a2536da5de49da9b5c2ef01213c6607b8f1881270644049536980763c427bbcf770dc14b1e02292c6a20b00cc8829214a6cf16fc89b5073a56241cc9075365895e3e729b1c54910753eee0218fba9fcf07c47f3507589f241d28f2c50b23c94d86027925ca45b48b48cd535f8aa213bc9564f1181ee3c427fbc0391fed425601d8f109f373e6c84a535da292023a88bc191222d3e0e02b80db1f054d6e01990e8a1d700cc87553598aba13829abc8e310b123be477888aa53f03ac94f5355836614bc0655353a2b641ba911c5132445418e0269062a6a304cc014515d80c6457a7ffc4b71ffd443e2a58207021e181488791b09f8b07b40879004900318dc278802f0b4605d40ea8fc50fba20048ae511b8a1a3fa2818c1bd22351426284867720614d3e2ea84de9e0b1c04782534d8c0a07ac7f844f58a8e13d28dcc86d10ee21c478087dd111e02f403983530ae11dce2a591b8835f06bc3b9534ba19a05ea910c4ed24414d2602185b725394d1e2aa919aa2f7166c95850dba2f621da374c64f0b051b8e21690da8a631ba429886e2a68b043c0d853438eb61e0239cc73907294ce639893389bef026404a8d419a8237da9a0c7470282380a10ac13904294cfe15e86cb1dc14cf6395933b879e1d3a99cc75b08121dfa99bc3d124d14cd61e78750a66721944718750a6630f2c3a843b188ba0ec2454c8a911ed4cbe3ad877ea65b238c3a74fb99f5e4c4a299c53d0a66025c7dc8340a6574c2c46f423f82d608fa994c15702f54c9e1e393258e5e46d2991c06d05b14c861e0873507261f4c98fc8fb0efd4c76394874ea6371cd41ca53198e5e0e4a98bc13904194c560b08234a6271d543ce531188da0fd27cacf9521114c3e430930d9f5e1e6a985cfaf0f3940fe4188eff05fe0bec28f903ea6131d3c983c781260b221447051d98e52476289dc7910c5d3d16015804d227601ca1d8c75d0f39014e27e8f4480a3014402983b08a3b1f7c78087e70f9e147287dc55921f54c0e3a381431ec14c0641482d2a3bf12943e0426f8fb601ba10ac099012a083413791df0429432e18390caa3bf04e429d852b07ae080c1d391df0e8e18a2497c931125e00a283bc22903ce41dc05680190a46032a77dc0eb1df53e4e01c8f92a5ff0d9441f80a0a22f00e48c39116a5fb23b473b52fb83b2028297cc361078e0d8a97bc20b10394bd60fa80b2a5e7163c2e952f181161aa404452efa1d62232976c7930e49488e0719222a5d707b4794525191ca462678092508fe3071c10d847f02ea1fc242ec8e523120d8240ec04110b91fc640e82570fe242028fec6370ae541760208315015d217618a80b2883b1aec8fe41a9821201dc408885d025206a420e859b20b94ba63c38724a5a3013c27792d111b14b9e02e808ca2d745ac44552e5866e035c8f7508d87ca1aec84652e38a6e00a2970c051043a02ea96fc19101214b76142804d02e20864859d0b300e14b6e10c81710505482e19b920aa5b335b41848e90a043004481052d78aae4ab296ac55d09fe4b4e02e84e2a55f157495752d1a33201ca967c4ef11b24664824458580ae161277dc0371df54b363f687e124293f7624e8fdca59707fc18980aaa4fb152c0fa927c844f044c11381b2a59307fc05552c7873e0aaa962c0631e894b0e90d92149e1b3c342b852c1865249628dec55123794afe01e84cea57b116c42952bb85764ada95cc4630f3d4ade32a8682a56b159c031869109c540c62a090308e2f154c2b846b98d721c5a952c9030f3943ee02a8f0110f243ec05e43a1855e0ab414983a10e49112e1c883e10eee112a078c54501e220ea8f4c515006e03ac2ae91e9254906962fd81c303494ace0eb80a2a44b00bc27884c09fd7404c7f59224a56300cc26044c98a1a16dc26450338a8640ca957c4fb0af94ab602784d8a0e706ec83952ab8c9a160a954c71b0b914a9e32685f2a54b151427f80eb0af94a8e07c85828b5713dc81845a78b561c3c2d351dd8786477209bc15d026d4a863aa8798a53f151493e44e580ce139288ec06522394a762a484caa37307d48dc529b81020f740ce52998b9605c42f64f5b84ba3d6c7e0529783ba07447224f5189e201342aa87df0fc63c043ed80bd017601cc92e815508be0ae41e68f50a52b010c2685293809a15548d4d1a900e14a460c885f2a51f3bac2f4528d809e13b4038528b804600540a552899eca0b4a8fbc0a5062d0e5e1cb884723ed161e2c385a8a3ef23848fb5287837e483a942c0630aca1382855c56321554a0e1be86b49ffb210c7fe528187061ad293fc88311c149f601b80aca4f713c42b75273821249ca892c011224949e628086b4a4ef154c3778570a4eb01140a58023056149ce1f281a2a4e31564910526f8aaa15ba936c1dd013913262a384c8955f2aa455584bd155d49ae1048148a4d31cb43a7413f8a96082c0594135827e04d40145267809a42cc039526580c63e12931d0a300e149860b0823ea4bf00bc851925d89e200bc038525b8066027a92cc5551a87))) (q (q (ReplayFast.packedGroup 6 0x4a6c35a507780660bbc87487e30fc221c444684c322b248fa783c03b1e0d3f6633286b49f9f4bbc91f4fc98bf642ba7c1c04125910e6e031856509c647bc164922a82930e6c0a448ad9f9e41da1d2c6511fb108be1f2841c819b033476941a98b820e940a540cd835235f4066909f09d613c427480d51f06004401b822f1a35186630c88ad216d3e0e84f84eb09e213a406a8f831a36018c117c56511fe47bc271822f1f91427e27884eb09d201047c1915d1a3503360d48d7d282e033474448aba19a22ac30c40cd808203327e7c0110026035411481e726a9033606684af1fca41dc76c8edf1c5e154c93b86bb2341033602080cc8c3317ec2d181c90c3103367f2941b0dda035406691ff0ace061484f8651094e45741db87c51f9e0a243d081ff0f2a3cc438e85d323ad506e36193fb11862362a0bc1a9282e35f2964c3152591506614f8148a82f34b401b85191f054d2e17a818301212296452880d269550560c6941383f60e7c0a451cd809e00bc8e6807291231f6c43c88909f0b15947c251cda42613649b081572399504630282268d730f945ac46b78d6e1ae2a07c52f0a464d0435f8628a81b4d041d387410c59502e3c887c69bf7036c02b81971bf506a60d48ed28253074c0945409895e21e48ba87f6a80f08141cf93b72803008c91c53b3914604da78bc5a10b3a3c5a93ac8a30b99458e0178175219a168c0ea9162a4d701c40398171059e49d27f5c5bb24d506a69d98feb035235f279ccfbd057605e479c41a983523a229fbc55124f6230e0278551005e2234445888f10de21e43ed922509864ab44618072835306a473253e1840e18aa9ccd3fb1dbd3a5e74b8ea0a53346cc6f850f58526198a448d21325324d820d4cd2d03525004a0293e121ea224442193f6a1eb00bc446886f0986199444787db062a43d49cc888f0fb62244457880102ea3b749b085530dde3b142b285010daa19ec2715401a802501693b8edea8034f84448884325ee4fde76f93f71d3d4fce18e903e835334b40d493f32801500e2cd9274a8034fec90b8ed8a7e722344379225005e130c39b888f0fb6222c43c86c328014e66446886f244a00bc26186650b364fcc6f841a99a5a152c0d48df1040e1a1c2dd8643273106a697b81751d3e11fc0e983050d0e152c01793fb0c864e9c9b08e2f0fb20f940d45401a7f64ffe2a8804f255a01cc9fec2d127d54e6631693990c554fee8ae8ec89d2f457c74b53f9988e3d7463653f380820c549f953f788fe4fd618e830506c54fce102839f27e3053401182b2823b04743e4513f83da44fa932c56524c94fbe67085cca7db1cdc9f5cee91dc2230445c53d18a321ac20c7c18f27a14fa621e82b0a09f00ec28c904ea7674ecc6be5165877645929f3c469086e12aa9f2c4111eb9044e0898028a7c73d8c16b53b38a324eca9f0c6ef1dbd4f7e3778936a7bb081405553db8dda4dd29ecc6650d6219ec36a53d78a323cfa2e3c5c70e494f560f781b6a7a705841df53d1873a48e20d6c51926b905960b281aca79f22bc36a53cda0863f9a25fc59b097d40fe182903e8dab1aec36a53cb80460aaa935c39f24d54f1e9e2905f08d211dc3e153c588ea119c3e153bf89da3afa9d8c5fb278d3fae7f593b1277e4f1240fc25d103e187a9e4c10d0222174a887c5bb25ee443a9e3c1c30c314f1675f84ed1a454e9e9d386430f0e1e347bf8772a773410c34693b8a78705840898f34a5eb152c97a53bf89d24ecc9df53c1916a18e29dfd3b11ae94ef6172868d0d654eee0fb864324a54ee682180c51e6d4ede18a92c6856b0b8415a53b189d613c47f593b11a354ed63028630a7634ec427493b385de40429d8c4eb1fd635c29d7c68d1e6d3fae7f58ed2a07f11fc0e083e506c640fc41e53ad821e07b40a353ab821e07bc91c53a98c0a06d29d3c54b03ea4e9632191409fd73fac2788d2ca747458429f522b91fe48ac8f74feb89d215947f58d7c8dab0c7436a53a188d212aa0d6c46f035a08e27f5c05701a600dc7f5539f83da4d12428c85110794e768a0862b0f2641029cdd14127331e3482051418c5e18b42dc90409bfb18148a04db58666033c234838a917b22f46da81d103be37f26dac8bd1b6a36ea89cc2a9227143ce00990f2a1eb012c87a90209c87075c0f18e58889b127422648cf80c2233a116c0e100c623fc11688ce9b7f390c0f181df1b7d390e72181dd1b8903260708333045e0322407d0cd101e42da7cdcf9b21994e5e8c78570a72b155c909538585ce4e12838c4f1008a0ab415982cf004648e40a681710b3601d48389224a72713ac2b8539189d648fa9c7c1eb04523cd400c80caa71b19342bd538b821e07bc022839f0299439630490e49fef015c06d8ff6a713063491c521ba43602729c3c017004e0aaa9c2c39905594e0e2329000a13f3efc84f538182d60efa9bfc447035611329bec39f055942360e7908ca3c30f2c8f044cd8a1a1332409c1c3102542be01a90aea64f0d74993520d8a96483290bc551242d497e278925e8fa30f443e851db8e52476a788c5171e2148862ac9220a4db00d4936537b8e561d3a959c02b2565480e2399202a1af12bc86b5091806a424278cc5171e314c661e29318a0ef035483b530388ae4c4a965c0ed259518ce2ac8632a4ab192c92a51f588ba47d28ffc56723fd) (ReplayFast.packedGroup 6 0x194c0bf4f1985921ab2236c17f08da0c0c1798f19258d11b60bf846d258206ec0fd8cff1e8a43fc1679424a58311b4175870706064b04a1e8cfea58303e49bc446d8606363407c846c82ff05fc96d92c11d3d4a46948926ea5830bcc14792c1037e07647168191259151be28284e0a8db146488b52dba5b605faa27d449276550a61cf92c7004606440a252dba5b641a472253898fda3c04437888b0982184c93752db85e60c0ca2752c1a84a43fa750c7e1280105fe0bf8ea11d32366c2aa80331a1e4384828d051280143862aa80332856366493d4ea18136090407e83032851366612382512165062e2808da482ff4b6c7228d991d321554181804505d600cc68794010fc221bc04e84c30376199487082af21e605c40bf8291258249640c58ea10632124437e8386a5b70e7c181803305d60ab433284c310da21dc4388f010fba223c96d938908da33fc72e8555243111b61cf804505d60aac14881fb27f63f4424e84450dfa11b29c4c2eb1b1a36a4a3593faa5b70e7c17580450556008c04d80fd03f64e22839d10b0aaa49bc05d81710c6a41ca789c04d247a155492580bd059e3c4a05cd10b25b602e2a35c6ed0dfa1c5c6d940b9809a02e40398319059e0e1aa34c7d72091519e2cd9254a24f00e4046912701215196252838ea8c718cc33d85190d5d44468888632a8c31f34a2fc66526e94ece319927122f23c2415e8ee12766231a788cf1100b6196a890c50500ba4482a2ec3bf06620e34a2dc46b0dcd4b7e28c92dea13342649e650e189861304332859b21c151667ec84c2a8a301749eb544b81ee5142198c33128954a4631a85192521515e0f7908aa8ab122c83054178066505a06ec51901b950a624f9428a8a71c2495554518a2a4b7a049c0f70a2e024aa05c49f2815513e963944d80364562a25c335077d489e9a389139226489aa23c4c3098219942cd9446a8933c243658632a88f0114187839f04124fc2686c1d703b23432a22c70726e313f49b853558a264d52a21c51320655106072922aa6db0bc41c4522b8a264db22bfc4fd0aba15fa886cfe71bfa4434915543fa5de0ac2a1ec03326fa0e7c96386650046130c91c887702e21f74885543b89fa15eaa1cc09f0fc222343ef8f010aaa5014840824b24dd50de7f5817124bd07de18781f721e63cd2a1ac3eb0e4950ce38286aca863179c31653af80c24ebaa17c7050d6950b624f8386a8571554446888b111e1f8478087db21124204121910aa4f30b3c93c41e983d209faa14c2eb0e0a0e3aa13c4fb09c54e161879384a84b19949be5289879e4a227e8c49d1fa1508e1dc8694a8430c3c1c3541f8e8a380a3c9c78b0f26410439285ad0b9e41bc2cc801909c142a685490cc86570cac04e49718c9e25c2236c46d068d42ce02690b2a0b70e7c82d541d9116223c78087db2431506e0118015029950063ec87ed24312bae3228aeaa0b7500496341fd83fa416aa02cfe1206a442a9bec30f26f94fee24e93faa09b03cc82653d98aaa4e5a195c55b009a1f7c3f18f010fb602ec05e832b00e1456e38285630d16501491d93d905e11e5e8ad92548db31f1435987970db1505e2ad832911e723cc04f54058e0a4fdaa01c7c50f8e1ea63b184750f51439687281b8a7ff166c908d2110ae14b9e28292e6a7f70c3c1c753f78d161aca9ecc3350f4a14c2839c21905050cae0aa845f0656237236cc67b0db1406e3f0886f20e5194e382865301f2406a9e7c52d0a4a16029d5c1930b8217ca7bfc5b91efd4ea62a193998c8e3e7a9b6c70325554d5638186b4a5930e7c9d5525380ae037c783522b83e24ed28ffc03309864ac43329402a38f072c0df8e44a31f082492951598322413a875c6510f8907ae0f593a8a1c71194212c425200141de2769048823b04740384ff9808a3fe2572d04320bd221e2e985e890d718140dc40cd9da63a240668ae50dde13ac9cc47618ea2167e47e879a851f06447f540cd95ca13c469680cd060e41dc76f8553019a2b9483b8033013e0a3c76f84e90aca015c271867b279e1f9a147cae509d60334019809f20ee21ac76687e310e21f9c3e788af0fbe015c257904f0322379487184c70b3e169435d8f1b0daa10748e387f7051e1a0c3b08886a1c70bbc3f388af09d24f6283bcae509d64fea7c2d18f247d2246019809f24821f7c3f1859b112137ee33d935e95cb2b947444aeb840618b2572c0cd15ca45748754ae595ca03346fd803315d621ac8ff86ed0dde3b34698865127ee013c871809f013a0c2c1ac8ea11fb612843ec87c710de1e4495886131db92bae0668dfb20ed2b966fd91592456134c57286ef27312b966fd80cd013604148ac922b11fe47bc239856500c600cc96483031f0a140434784e115d6174434f8697158e0ab41ab8ae525df0f4c1df52c9813e1f844469404a4570334019886b23fe1bbc7668d3121c643a28ffc86b006646869778570a2b337ec8ac80cca0ef0c1c83b5159860e457483bc6c30066027c92087df0fc621e43ed887109861cdc69693ff1d9137ee6fd8e89019a41dc875d40521d6223283bd15d20ee3a2285bc2930d29427e1779256a0ef0334019909f20ee4db47665077819a146483b509f9d92015c84f90af8a323c1a84fc551019a00cc28c8307013e490449c87e30b3618d443884c30df219942f98191030e)) (q (ReplayFast.packedGroup 6 0x38423cbcf3503be41ca0f4c22903d11e2e6db81cb03c636ea36cc1bf03a236f235bc913242d162e0b082388a631e2c976432b873e0caa28fc39f20e10cae022832a834f068c0d3800b0a3e0c0227fd02f1c26073474d43e1a38e384c0eb8e0085f70f8417d420381f2080a272d2971b92075c6eb43e98b5a1662115d41f055507ae11583e903d5069610d9007034911b623681d703c63982236ce4503b23a6a195c4c3098219942cd93f085ef06347f5420383f612744b8418b80ba13fc9ac411d8aa247ea05fc55124f61544019888d1116223c43787db1186130c26094090e6e167435b40b981720bcc05f8707023a145c019809f0fc621c4a2c411f83a23d6a05fc0bf1da5042e1848e98817f042c05c80bf023e37c486b820303163b62101c2f3006607dc3f187e110e22234261924b0cca4f6a0fbcfc124da39120c5c10b017202fc08f8df105e6062c0fb945f21fd07de17980bf1be2062c2aa809b037607440e28e010c0a07dc43a886d10e222bc7808879111e49bc92593bb0b5a16e4101846d289218cc8bc8f091cd219ec10c83190d0e06d47a08530840718d428c82f32296448473485d927861aec19484e5094a1b620fbc519006651620c5c55500661bb437e924b111a222c3f0886f1e023f0404e84c31cd207143328e0103ee0ca48a8411fa0d202e205fcd83017e36a438380f70a2e160c08f8f9b0c8236b208fc0bf1b52047628b870701ee0bcc048830307120e3c1ed846720c24da205fd0691b1a07441798fc10fc243fc44686650a3251ac35a40b99a5a042c05c8daf006612bc1a4804d017e047ca028fe124821f7c3f187db10e201cc26183cd0e6e04746f8411f8e0e013401984af069237c486c90d71cc2144c32090331a1e153c01981bb0f2e4d4a05fc04d02160d2405f811f21b2080c72e411f865637aa05fc04d006612bc1a480bf21b239746878555009a00cc25787970982048c08f910b05ee496205fcdc91bd615548708ea1211102e6329810b0172062c01984af0692027c92087df0fc61f6c43884c30e6e162c6928deb280a013405f923c8b1709041a48d2d040700cc04f92410fc621c426187370fb61f7c2579405009a48f41e68f51023b470408e418b8172042c6c18ced1b52366ca358033013e1f8c3ed8871098619940c5936100ea49e46d2418b9f3636b432292410b3605c485c858b031502e60858daf01723c641018deb21ae3b42101c0330aaa4144101849d1e6a435c839c1dd1d353cd66eb81e31bdd3c6667990d71a55080e0dd8555006612bc0269073098247fc2aa80331bde4e243099219233249ba05cc033095e0d2405c82031a4a37ac74c81dd1a1f43fc78c8f9c840700cc25783490aaa080c87f8f9d013a1f7c3f18f010fb6449c78c83091a1d3c6604e87e30fb61f7c39b804d1e8a442c05fc0bf0239080e1018d0f03ba33ca101c555006612bc02682030f2e47fc260479790de5002101c3091bad02e625780b9222102fe0bb91c0817347341018303093a00cc05f8d251bd607143228e291e321994261886d10ee3c043ee80b8817f47341018303093a00cc2aa879719e6071467b82eb1e320e1c332866f0cea0c64261886d1e0202fc10c8f3503d60454a1a51ff8246047c8858d4305ef1f6417b800e8f2f00cc24e82030f2e41ce026886d10ee21c478087dd111e41ca8e6c0330dda1bf48e6809d0fbe1f8c3f08f010fb622349258d251dae156c90c51cd8dfa00cc8e68d251bd63b5c2ad83292802350c43781230981473637e86ed00661554925888d1116223c4378f010fb6130c2608665224e0714091910b1a6233dc19480bf05d608640fb5127a43233ca888d4671f393c663028203044e1274175938503ee0e1c1158f19077d366e86b8dad0066223444787e110de1f6c936809d0982366c0dd81230b362bac9b0925d0c8a3694025906f0a02138c34487929d2f1574a1d48918aba2322404c513254d197683d8eca8caf063428090b88b171544448417f901a05ea0a9d23f0aa24d7c8e686c52811042e0bf810b02a60bcca2582f30066027c92087df0fc61f842cd887910e222342618665252214649eb805d22223b0228ec033013e1f8c43884c30fbe21e47809241289e4f62236d0691cad0bf67808879289d07f635d941682a7042c0bf815281e700e407981fc82a70bcca258da902a60bcc019809f0fbe1f8c3f0887910e22234261946b0cca14649eb86af0096017433d84d91b49054e2a985511b66452c6d2410b82fe36bc69682eb00660d24a028fe102e21f8c43891ff073e0114019940502e249042cd84af1fc21f7c02687e30fb648f443884c3079a1cdc8e087c9020e051c0a9858b0fce1f3c08c809b05fa16a4305846d1012042c0bd819f0482084a236c0331fc21f8c3ed923d10e2130ca0283cd24821cdc8e0882b05a60ae428e42fd879a470444c88a71056199c169865705720bf2195cfe1006650e47a8417f86121974236817f06060d246cd87070656343c07b82f3224d0cae181803325b643fc04e8f450cca1f841679401065640842ac8e96a5b706ec0ec92db1d35197632e809302fd1976175846d060636bc022839f258e4df4011865d0cca19d487f81bb037e0764a1e814d19ee34ac2da94351bf94b6e28985bb258319048379032a24f145c1c4838f08ce449a236c46d1c8a) (ReplayFast.packedGroup 6 0x1bfc1a05195a7d20aba8b9c013003202328b0c47324c1005600d801501194546812833ea28f11cc1a2513b88ae478285fc033217e131a32fc50722750fa625a809503ea181432083e90a7e48348b0865f09c544ee2df9036a25b451c3f643eb8c120faa797c0d51e5d449e069927ca20f079c883436386420d8a890c0cd01fd44460708158a21b1bbc780888b23f906964088f010349438601984af0bf6438277ec7ed10f6223477e50e18fee1f7c7f34efda892492a0d1cefd0345433e47e9168a1331bbc2a98572814700ac0515073843645e2838c1f901ce428282bc24923cd4156022839f056535166b28d3903923512812cf2308e6032a811c3570901044e01d82af07aa0bd483081129fd707e4883422d8aca08b27f3c1cd01393f1e2778551235d059e2cb8167022d3e7602091c4906f190c89d4817902e20dc8114f35a3a64d7a78dc0630aca138a78cc5491e553a6e93b86ef111a4e5c4198e91800a3c6a70fc0dd0171384e28093f69aef13c493b87f50b5d07f618381fc9acf16949f54d55832e146485c4d3b81ba03325c7c02f1e312cc631b8035245a168c28d921c960315449174ad58a322b5255dcb31014a2aea123c4ef2211090e123824b04862e3a123cb27048e2c02689c4eb017125c611e81b092170c240fe48dd8a0201a244cc54b107522561e087cb87f2213c45d47c98e6a1d6c4328861109221541ca83e7023219fe0cf820e8cfb042440945ff837e387a1f5c10f07d64f5227ac04909e916363a287248b1319dc35a44bf88ee417a1f4c5cf07d105660ac8e64862700ac277804f0aae12c4485809f272e1f7c3f188790fb64d7c9ca80710d8a055c1e687f702f616349f7880283ef199425f41f190de0caa0acce1303e207dc89481f103ee05642c480d71e4e00fc27783130aae45fc0f68e911c363acc4b8919a8b13056475741f183ee07c4267c67705ff011c2df850d099d07c60fb815905fe07c46b54587837e385a0f8c55709de46bc1a48eb303e216ec28f8e90864f011418782eb073e161a17fc15903ee0bfc1938eac8b0f053401192c687c700ac1cf8045009e412403882cf02e23f1c963432785d619dc9be42ff9d3205640fb83491aea07c427493671d5d07c635d804f0aae00ac18492b30fce1f7c3f187cf10f21f6c95680710cfe05cc46e832707c60bfa0acc1f703e2056406b839d807e0c4a0acc1f103ee056435d839c8a3f190c8c7439d8a3e0c3c2c3839d1af5161e276804f237a21bc2c3451f8aae16221cec30f009e082428f8665286d05660f881f7073a05622c3c39f005e130c260832b0cca166c0dd926b206a483a0acc30f0d7600bc276804f0232155c2588ed105d64b1c9be828b0cca130c43688790fee1f249ca85f70bf605643e5439d805e13b4a2388770fba00bc276804f00e205c47f541f183ee07c476980d71e4e1aec2ab85891db107c60f885870bfe1adc1ce83091d351626276858889cb0abc14984e48bff1aec27685571af616268cd888d1116223c43787db2811161e0f886bb09da07dc08c855709623a646ba8e431f3a483c87f87df0fc61cdc43c87db10e24ab49ca867d2812161a0f8c1f703e2182c35d802f09da04642ab84b11afa46f43f0886f0a42027491284c3037e1cdc2c485a9112a226445386670e2217fa0f8ce990c1613b40fb81190aae12c40f88d471aea3e7490790ff0fbe1cdc43c92ad272a19f42c3d12d0b0d07c60f88045012e043c7f380c10b76443482a8525032642621cec02f09da027c3f091bc83e301140878fe703e208c42dd910d029a148c1ce88cf2799338e8a78d1883ef07dc73244e585221a54a1941f781ba338c6788ce303ee035c41d854b26c63b4c2ab84b11bba13946f74ce383ee035c769883b0a96384c2ab804f09de44243ed888f23363b6236cc4e9269107de0fb80dd0db2338c69d802d009e35540ba8d130992359c2768d770cca498a1f4c11507d135de68986d903ee13246b380dd19c613b46bb8d549bf70f5ca064d7785d603746718d3b02ea00b402794330cf6415c96b4d1383ee1b6469d80dd19c635546b98f9b22ae359a36cc1f701ba349436c81f709da013c6bb46d983ee037436c8f9b1a251b6636c81f7204a13a4175942e8db30bac0fb86d91eb6376236cd1971cba07de0fb8d7c89cb485c35d888d1116223c3fb886f239507de79a8e1309d6013c0fb86b721b246f43f0886f211248942cd8def0db24eec27241f79b920bac275855721ae41442b8927b0c6a1bb4730940b09ca07dc87f87df0cca21e46fd86aca0a3223444787e110de1f6c844922502464d82803c2eb200d3cd679a8f9b1ad9401e286942e9fb3223c46c4f359e6a3f64803502f8c6e4b0a803c0dd1f3634627ecc4ef232e3f642648ddc9fb313bc8cb8557235e37ba79ac0dd1e6a33e47cdc2eb1eb71c147a84f359b920bac72684c91cc2077c8ca8f34899319dc2644f518cee143435a4f35a42a1f7c43c8e4d26be19dc33d8ea09e33013c275888d1116223c43788790fb6130c9af91bb00e53a8628686ae9c8b238c9034e1381ba34b26ebcfd30f8d36ee2779196913f13b48cb47cb8f96227c2e64d779cba35dc86c8dea9b6f043c9ea4d9b8e0a3f626c6c3cf05a5343e01e90ce92e34234445431386264f7240ac8150345244e28c86b291870bcc8b94875838a)))) (q (q (q (ReplayFast.packedGroup 6 0xde485d829b12320a9c7ba8741065e4d046a0862b236e14d4820866319f2129248cc5e704290cbe10a85e70a7614ac04c809503764d0431584a91a8108569a0832f0a5614ec10a891904ee248c6fb86310f7618aa491c91906de0df4197821506924d0448ec97b12c625aca06898c92330cbc0b28923172a0dec1b8891d12312b0ea278ac315962b3ca068acd080e2b72567cacf080e2b82565cad1080e2b2a561cac3080e2b12a2fc2b92511513e5508aab15462acca06c2b92819512e34a86b0865f1c1419748cfa68a06dc13288cf285550de3de862ca5832d6c5c084091745351e6a38e9897333c9c1bc91b2865f0cbc3a286b509260bc2197c3d7074e06341978b9585d61ad435982a728160e22197c3d705d64d04705832f172a4b041d3837906de46cc07e86432682382c8db906f07ae0e9c09986b50d6619bc820862b0a4a44e467c8063284a1b9c32d4b9587ae06441d34b9397262e643088b94865f0bac24983d7074e04cc7058165094a0a44a1b832f00c24d44296853501a206dc11c543787ae0e9c0c883d7074e04cc7059437027a1294a25944f054e50baa2cd3351ec63632a27c29107120abc16389112271512e70583d7074e1acc67c852d0a4a23247ce80fca86f0f5c252829109260e9c099813d1c160594a1d837928720abca1b943d1f3a149467c86b2a86f03740749436a87b03f46a08061036e14d489c543ba17635040db8971119f14bc46746079f76181c6a0543981e203949fb943792e23502a1ad25f1c9150ae23494088c0f181c0db542588d64bbaa0bc6cd2499502e23382c925dd2a165428a87227150264b88234a7ef11a424893451a814fc6136813903394f56736819ca27b04e410b486b842e21ac1064d4d9a9a07046ac4f47a27a3d1c69a81cf1a793d1e0e38f46a27b07743c5508b874e1c7408b4f5597722e142048b5e99f30b1467c4d0d8c2e185452a4cf985964d420d7cd0d19f105962328f5507ae4fc484583bf035e00740b24e9d8c2e185457747719b1a1ca4a0541afa7ee3d541eb846507de0efc89e84ab27e2422c38c83a7056e1dc48169001035e4f549a093510a4a18c438283d7095614b4178834926821b9ca048e9d14be273c546940d8e5a4a22a05cf630e953a76a058e9d131d502e394874b11be239c7d7882b1b1a26e44e58e6b13a13a7652e8a8f13d22a1c50086170d9a106c74e54098f7e0bc415394058bce1ad2a00c3cf26cd4fde1eb8465077e44f425593f121160cbc11e53f1a7e2382a89ec26504da422e9fb8465227a422c1f6513d8a5e14d489e51f38ed247ca9fbc3d708ca0e9c9f8c71907dd4fbe9f48aad0c222aaa9f4cab515e2184c57b53e782ba22761e7889c8d971b2c9f553e19afa0c2c74453dd96ba2d9c3088b5aa7b3177c27185d282cb11949ea8265047a0594255806101ba00a4022819ca7ab0a441df5351827a4d428a9c75b08ba47b48a98900a79b0afc0629146a7871d747d7831d24014ece06a8f18a4d7073493553af832e01742819230a29314648a45389805650aa8a4c2f5229109664118258a27b149c89e53798a5e23228d4c5c527c11b1636292ac914b154401784ed009e04748d4888d1116223c43788790fb6130490980730b3a055c1e688a50b99053e02a8559029d4db61fb877ea6d3048439c53678d9a11849acc74f11fa1e7a9a9c2ef25bd3c862d18f20a63b0bbc9aa52ed857e0d1280ec637203a466a96dc2f5011d46de29491b6a5af1cbc8b492c3a2a62382953c21b1b5d27f64fe874ea52f1d743cd52918d863bb23e5c3cb0e5e1f2a93ec6cd0f361bd493cc8d5120944f61f683ef021e182489e41a58aaa06949a3526b8aa200cc17e8fe6a4c743dc4465261809e46a2929c07120361f6217ed36521fe414c17e87dea2930244046805b2291426e02a909a899b14a426642a586760a924fed2450de927963ad877f0f0b490c1f3478385720d2c169471f8e3e1c842e983bd0d2912263c1870b0f0909a623482690479121624483a90909274e13e84aa825305d409449c996fa0d4c5e249b78e5e08ee11d9168936726cc4e989b7069e27224e9c359069627f24d9c9e513660d4c4e94f2d819a466479644f9807a13e402e808ea49707640e88dd49cdf0c2473750578792415a91fc2e1275d06a602281a8a45f09849f350f7896243da8ccc0d9233146fe08791bea45b145c9295223879e4c72901c161240541962ac9064a03f15a480f513d813244f28dec6b7237948763d086e0a43308a407088fea21b15448869008a14b3c0443c93b29027086c4094f938a063e4a409c555009a468c93d414f8dce1b8418c867b029d00360e6855b043600343ef91ab0002000c4094e6f860e39ba28ec4eb0a393e1601984eb1f0941d627c805d05de19dc7ea9075257e148c852520d80ba3c1a905c0e7032e14649b551ff8a223fa20d2c88d034a222a8ccc0d701991b062b891992215133636084cca3f712a43828d5aa3c307e485d51d3a416017c19b86fd1b6b36d49b6515b8a02456a8e6c02b2871472e33285010d553a867ed867b059e3a828d4c55109de46a28e3cf770679471627690fa8cbf157c4644047808e197a8ddc5430c92488a8cbc4fd1f3d45be2ad916e8a0f141c82546e98ba617c207ac0f50a2e1c0c37450ad802642b27dfc3d51f7d3e5e7cb92708dff) (ReplayFast.packedGroup 6 0x6c400c80d107ae4d141d387450e4e045430280131eea01a4a12820d09ba4f6433d869f12323a7c23d8317015a09dc0ce929f202a235c3b2cacb0eca3992565cbaf17062ecc47ec74b11bb23f41d848d79b563a1476d855b0c0d1d9631b8ed289bb4d042f4408782ca4bbc23483d7268a083404384950339021e1eb9345074e1d140d880130106021c056831712310dfe197816525de11a40da852f036200641eb9345074e1d1438d8f75284a1b9c3df85e70bba1372034d2ef08d20cbca12816507ae06ec03487bd06fe4d140d881b5074e177400c852f0a721c6c3a285e70dce137627084918d2a1aaa1bfc06904f6190c428406983764bbc234816506fe12449a2806907c30f8474f4069a5de11a4248820d06fe0cbc3b2806920be064426e485190a22b3474f44dd8376025409e810301560a9c25a93410a020a6c14f85e926a2137435848519d3e39840e08e2c819f478c1538fba80d312440c8876503764d04067862d012a0594977846909224d1409e837f041a235c292854910a20334081806901560a6c9a848d7837618b479480b302060a9c8f180cd10a3214446e8e490382385a428ce8f1c1e070c7204765819e509438187be819f02540b292ef08d206ec2489345027a08341bf832f284a4d0423d87410f72033c79391b3236e15342a5906f054e0a6c9a8862b21261b9c03c90410cc619ec3b2810326e201a23b2c1bb20be48a48cc88b71d3e214475d87651c0a070471a48519c2a070472347658dde181e36a885127e9033e0dd820d06fe1ee40b292ef08d21244099813d065e4d04067876501020a7c30388cf816615145654765865e4bbc234837f092205940dd820d0f72033c3a087950eca400c04a8133027a4d0446786070166148c292854511ae44e403c8acb82062b0e0668eb691bb076c0e78df891af1ad4810808301a2040a467c20d06fe1ee497782a70d6a020c28985010d5a040c46b8694819f06ec04a813d1e5202ac2918525054e0a7c14d80cf0d6a4d4403e88dc89230dfc0dd8dfb119e124474f48cf9d3e07840ed8dc68923397c0e98dec86ff1254977437b83763a749f44371a46e38921b5cd4b1d3d0cbe23392ee842b0cf4899833e841b2b2c467852b0a4a261c197913906d608344678acb130e0cbc292852b052212a4568420d86e20594106834926823a7c10a837b06fe2b0a10ac2eb284a233c29485230dce2b2c4c382150a4a14ac197913925de124456886610d592b461eb9351005200ec0ce46618cc2140434a4371919e149429583d71596261c1979139042a09dc1be8383010606749a886ad058a12921b5c37106d6502c356497184ca11a411c432f858e08344b882eb065e0d249a0944e92e3233c10a852302ca0834565898715a225c413b832f05d60de41b79021070614a434c86e51d3e38bc5998d8b1cce3d641948b6c96670f949538b3295a34d041a4832f041a0bac1bc836f131a45fc568498d96762d92163c467058e4bba4c3c3d70266422a4b8c2652855248e2048b5c923b25b415c8964919f248c4b8898d02660834197834926820bac4c38b95123a233c9a84b9586de0dc4a0586ad121e44e2491c2eb041a0cbc1a49341172a40841bc8922972b0a9c5ca836f06e20b1ca324b95854e26341068f9d065e0d249a08b3b15a33a7c1848d7c930f25944be8ad10e5a502c94482bb130d2cee5a08b5b281a2d5a568c96d12ca50344be498d92e2083419782150bbe2e9c4c69425179205945c3934117422b442348b3b026e228c48383b095a34bbc4c6c32f02ca083410a8b87131e26349a08ba10bbe2e9c2f38baf031a04cc08c829126a20184a158b3b02ba04dc451890707622f243d78bc70e661844895420d95960854136813904222b3c106854b010620ea567c3d727e12b2e04c816512e204cc09c9345036e0994234942b0a6a1294178806119f244e4a194971842a0f5c254897a92470d9ca27432f8e0a0cba48cd0f30361166614882ae8a9b149429a862a865f0f5c17589190cde1d141979041074e04cc10a81bb2682179c2ef862d0b324ba21f0c3e11a990cbe1eb82eb12321d141d381330552153419781bb042a059449180830a0225c41dc93f70166035c2928069227125c610a82eb07ae24643a283a70cee248c041827702ca0dbc09981bb28721a64332832f02e24bbca1e8f3701ae012c4b88e9f20762b2c566c1db039e3802565ce2b038250d467d4923826615340dd816507ae0e2423392ef031a50ea48cc6ad0a9a0cbc0dd821502ca0f5ca05838904ee020c0ce85130a0204f448c89230166035c29185250a5233e4a1280690dce42dc9a84923826606ec1eb8d4101fa4d140db90430a6a33e248cc3d7042a179c2a681bb268218b43a09067119f0a44252454d8952153243ac18d0f173d1c467878b03be21d2467cf471a8915361bc81bb042a05949a083d7119e149c48c81b702663dd40ce90bb054e145473685e70c5a153248cc3790376246485d8d409233233c292852306f60d9c1ba8379065e06ec10a89191bf604f4153829b26a201f428086ad19f250fc0348469019d233e1bc81bb1246233c85d8d41124606ec10a93412861233e0dd9341276a08541eb88cf12f714640ce48cf837605941eb81331e524fdc46792ee924706ec0b287411eea04cc4918dfd036e18243ca49238376)) (q (ReplayFast.packedGroup 6 0x2e844408b48853702a4153808700fa029c03492ef08d2113c1979425041a05949a0827b0f7a0a6c3038b7116fa2de45ba8737053e22045a14607a682113c153829b0c0e2eec5ce8bb5176e39ac26e90388c0f113c153829b0e62181c5e08bc511020a7c5a74881a6761ae67dc88de8c0f113c153829b0e62113c3038bc9167e0a7c5aa82b9079e4cec46f87d502ba17745d546078d9a39ac481890511c6235437886f30ad20d4c90384f395662d44040810485372e245e58b7b17722f0c5e3875d0d9a181c3cd40a9810e01f40538069065e509410681651d3e13cc05486b90f7a0a6c4408e6f1ac122065b48b630d9a39ac93c86f28d734d0496084f30c5a235c14d86111aba382418486b885372e2417c8b6681533a7c182829b26820594034808700fa029ca128e9f25821cdc977844f0151181e722890285370a6c74f454d96ce2d6c5b48b5916ae2d945a087332786237c99d429b810e01f4053806902ca3d54151934102ca01a4043807d014e4b04977844f065e509426e829a89e72db45bd840916ad0a6e054829b16da10245bd44dd8e5a1ccc5e3429b81520a6c5c38409178d0a6e3a580cf11be2d145aa81b19f5e0ec2054cb6716d22d9481c9312814f09b498b407d810e261c9778469089e0cbca12820d02ca4d0404a80a70c16152c054826d0d7e382c09c8acf0e3a1c9c3a2806b00763e84321913509ba503c29a901300fa2b4414d80af010617a42e984d31d3e153427989230c0e22040d88c6a910f3d8c16b48819c5e033c1a58be71b22086c71d4607993231fc2048c3e89e713cc4e48607193a320c2048c428c0f181c48288b30c762204717889706963eaa440cc4d076231ca303c2b91056220416a834b18b6181c62a44f38e96237c4738faf1056220455484f3097a246416b888717e10b5e1e782b905ad246648c931319192aa63a588e710562aa41e782d7057230dc63d8409190d2aa64438bee93932fec60984091859248e6148c1108122fda48ccc890c0e323a44bcbdf17c212f475b488791ce23844538881110a221c99c866b181612f46064887982e307c303c4bd09e515362a68607199e308c0678c908c0f181c64a82f91961181e3a588e711c220ac4428607110e309c60784092685221e1e787828c0f31f499c8c968a9b30f45fa8c6718c60ae41e793e32679033e1a5945e80fb017403e88868153029c054827b04ee3c9c6fd40a9814e4d0405487b9286d02a6053832f00d2021c4c3854b0c0e46cc054934125de113ca1281650c862e0c5d9829f0eba248a054c0a70c16025403492ef089e0cbca12820d02ca4d0431a8dfb0c5a153408c8f27236609dc153829f05361ee49a8807901522d145a4891916a102a605480cf0b4e2e1c5e4875d0659169e1e79268819f23844748897116a169c31c91990ad2040a054cb71174a2e845cf8b9d079e1cac9b340a780d24bbc227832f284a08340b29341014e1d0435f87951f9a1ee43a980cf0eca02a45b88ba517422e7c5a483b105720f3c1a993011205248e5d98b7317362ebc5d68b4b0e5a1b342cf933a819f010435f829f019e02aa054c0a70e821afc3ca87530f724bbc7e68069089e0cbca12820d02ca02a43b280cf12320cb65e48b7917822d441d886cd05720d4c481927d065a20a42b480b505aa01ac08149198e5a1d2c46f88e71f5e20ac1d88b7d16aa2724467c2b91b19033e35f80412682033c14f8081119d1d965c58b870f3a240c4719207266a2e141518b4481531afc02080ab053e2acc3968aa3156e2ac4a008aa0814f029c0c880a7027a4d040438fcd0152033c1068765053e24623b2d2ef1f9a029c09e8087015201a42349425041a05944918acd268202a406787bf0df24d543768e9f0eca2ccc5544b3b91ba481a554cd291d623b3c06684f102062aa2599cb931a5a3adc2788ed28ecb05c427485df0a0222dc5998b3b0ef61d9259dcd291d623b3c01780cd0d8236aa599cbc7167a2d4c5d493e717452b363de940492474d0406782a7123302cc055854502063cb475b48d79706248c5d840a787ae021c7e680a9130e01a4197820d02ca06743038525014e010404a807d010600a414d80aa814f261c30383d7033a01ac1d387450e361c9c0209341019e029c055829f011a017492b944a814f029c94d88d7168a2d0c17c8b4091af235c5cb8ba1176e2de45b284bd069639da46bc74b079e239c470882b110a0b5c15c8b7516da2dec99c8b568c0f0f5c0ce806b074e1c9c020809509ba02cc056829b00f22b444b6898f12ca06c615c874b079e4f8a054c1390421021e977846902ca4d0404385290a7206d40dc826d0d7e382c09c8acf00261d1489a913d09ba43cc773851922e5021e9778469041a05940438527036a06e47058acf0e8a02a418b81b086ff3a7c1828d60815302a40d8c2ef21e5021e9778469065e50941068165268211ec043826d0d7e382c09c8acf0e3a1d1401d89190f7e06c489e84dd0a3206c401d85e906fe4044773807901d643cc15781b90a5e174c9ec867b1e1e3a7c37688d71b4e36443038db091af235c7448305063630e462286111879235e37688d69233021c567813904da382c3a2803b0f7a179c321913d0d6a137614f929b015d0dfe2f4808d00ba3baa0d8c6050c51021e1bf87bd010e0dfc376832f02ca4bbc23481b50a5e) (ReplayFast.packedGroup 6 0x2fe4399845d282d22064408c4327ce2f52440c35318da312c6378c710e5a117444048bd98c230ec1a98bf28ff7179c3594607a8161aca2ffce530bfe35ba1bdc37b1ad10b1e23382c72409044e45e820d1a9234f40de8d5680ff337c6b984f11ad101ee03d814100d20f5c0898069086201ec03f85e50c0d166678087fa80ff01a4218827700f6050494d83d7033a01fc2cc848f25dd15362a68f791b8115360e181d51b710cbe06f8d3a80f725ec03d420d841a3d2469b420d83aa070c69a407b8a9a083403d8069124609ec21984351f060cbc6bd49238a9a083403d8069086210cc20f843507ae06749ea89791ab235ec6b68d3f124625da4bcc037015525de6ac8d7b1ada34fc2d181d516b5248e2d181d512ee2e722a6c3d704ee067403c807f2536153403448b18e96213698293428a9b10c42478599035914f627991f10eaa3142132c75b079e4c22106c8b100f601a42188433083e10d41eb826504ee08344bd929b033a4f5435a838300d611ec35886b528161ecc29e8b6516be2d045ab854d0e56213229ec09b124614f40ec81df0af21d946e049238dda026c4918e491b8a38e43b2918b0df6037c3f38e631b12210c1b14923813607446ed87030ecb041469d8100841b01a41cf87651162099413b83d702e20e4494d93d5041a4a041838dd0841b00c410685a31d6d1d964588265124609dc03d806912f64a6c2198431083e10d435886b528160e0c3d987651d0d248e13b892304ee25e44bdc39f00d1099603483d704ca09ec46b8069086222c4303497983b2077c6e4426580d210cc21a832f04c925de5d18b8117424ce4982920692330ba42c34265916201ec1328fad1d650996458807b00d210cc557891904ca248e03d80691cc207441cf8dee923310cc20f8923268a37bc0e88918924738b40df891989423982482c45d0d92493246bc39f033922ce0d888f091631e1403483d7073e25ea3c2c4a100d11b062aa86c08c07033473b453da7ba180c29e8c688c07185c30a8c568a7b184c62e45338e9a14cc4d943a380d20e8c099813d0862107c21a940b25de0b1416f83a10eea3ffc67c89b30e990e8629e92e285bf14ec29a8028822f045c35a429785f22d0a03dc64300f5045e77b86aa80f701a4219843507ae18b40a0807b022712840ce407b80d210c401d807b05be166203dc069086610d4316803b028210c42d681130a7614d43028603022e01ec1d0411380d210cc21a862d028216b4a128431083e18bc29585250a521dd414b81b7036a008c2348112852f00ec0348431022e0e84292852b00f700ec03d82968ecb0c1c2a6472182ce045c2c985e88c0f0bbc2c3d0211e0d0dee2c38e48865f0dec9f742e19cbe35e40df8e2a841b077c90a9103025d029e2c985c880d301a417083d7041a01a41dc84ab014e06347ba4165926e247c1a98916814f0f5c1068069077212ac13b8165065e181c57183d7041a01a41dc84ab04ee059457080a707ae083403483b9095609dc0b28ac507ae083403483b9095609dc13d816515be08341eb8069077212ac12086170536169a303c32f07ae083403483b90956029c13282770c0e185c399840b0eb613cc47b88f111c6215422d8721041a0f5c03483b90956099413b8ac088b7116c7db47218b4e49a41d483e703422ae2303c3d7041a01a41dc84ab04ee09ec57b80a7065e08341eb8069077212ac0c6820d07ae01a41dc84ab04ee09041d387270c260cb457c432f87ae083403483b9095609dc9a08af107ae083403483b9095609b413d93410c5a09dc57780a707ae083403483b9095609b41328165268218541978be11956116c0d0840b0eb60f9c708885b268a23ec1d3872709e50cbe053861507ae083403483b9095609940b293410e52181c197463da65a23da303c2770c0d18e623193128c0f1854394933b11c2221456e84f388164d0a197cbcd181a116c0d0840b0eb61e149a140a787ae083403483b9095609b413b934115560f5c1068069077212ac136827b014e09dc556877709ba09043088ab3065b1d2c14dc8b10c75029e106806902ca029a054c97312fa264c4c7872d11f9029e1eb83b9095609dc1369341156a1ebc2798904810f22c431e407d92ee25e40144069810e01f4053806925de113c1979425041a05949a080a905361c2c3038fcd0f721d942798639176e0a8c1964639a6821c2c3b286070e5a2e945ce83b10546240c5a488e3266913ce555872d15650a6e10680a90f763dd4043807d014e01a49778469065e50940b2829b1f9a13cc3a093410322041407d856920be1d2c56588e9116a18e430585130bd2174c3908794912f1b3490044f391662a9214dc06925de021c03e80a7284a2f240b28b870eba0cbc5bc80a9089e083414d8fcd0f722f0493e856909e62acc167832c85372e1c74f829b060a2d9214dcbc90eba0a7c46b82770f720cb2054c08700fa029c034942502ca4d0405482a705362e145dd8b9d176e137447e429ba68201a4043807d014e0a6c303c72b0e6e2e8214dd34102ca5094977844f00d2021c03e80a701520a6c44b829f2682248c9a089190c0e2e8a48cc987170e2f1c3ad83b10c22246448049878e9623f446f8fb91711248e5e48ba517162f2c3a586110eb6238448cc8850ef9241655288d7956622ce47e8ab6912f2e6c39b8aca8c0f))) (q (q (ReplayFast.packedGroup 6 0x123c08f85e902ce06d611e81b4852f00cc7d284c684f712dc25985250c5e1722134c983130244e2132c2a9053a1d1489c83a105be070e3ba8ffe834313743948ba282674c14279411f8c0e047c0d081330c2e09943da8069091e127c13d85e30862107c1fb92ef056e0a5c03582c70596070c1348c0d19560b5691183cf1ee109a616a8729199609a48fa8cc110ae502c4808e6b19150b563ad877f13ca23dc22e88e31996488c61041c3838638f2165c359069e30746108c0d18021ca4a0591530d923062163cbf118be316c91187550e524b0a14bc06904f60f5c46b426988ba1b248fa909723d904ce03485e300f610d409982690546307a134c069086a178c099841f195a1ed4440413384ca1ed40348431083e10d40998c4f197632fc3038533182904ce13287b500d2123c13d843504d23374396813325dd04f615d8f66826701a421a8cdd086231d403d83d7056e04cc151819d186201ac1ac8f66826701a421a8a91152610c463a83d7027a04cc16388b084d30994034848f00f60fdc22e875d0362237c134879b1202215c8fa829705461ef43fd42978342047c0e481c30f6a1ef4034848f093e09ec1eb8ef725de0b2c1d1819d1b96179c9de426980d210d436686c904d2169c64e940b19a509a603d8069086a0f5c13482a3185509a6a058ef7180d09960d0811f0f6a1ef42f18069083e10d4134826511be3ebc14b861719b60ec465c4297998e0ec4654426999ae185c661426580d2178c21a87bd0e961cb43948cc4834301a41fb84330f7a10d420f85e30f6a06841348bc1178a2f0c0d888df04c909a603483f7086a107c21984310bc61ed40d0826916ca2d9c5b487290eb6117414b88df1f5e1e6c73586c916ae502c5b042978e962d92134c26900d20fdc21a841f0866178c3da81a1052e2f1c5d18bcb09ba40f43ae845d1f5e0be43cd8b7b0d92502c5df42978eb61dfc26e8729174109a603483f7086a107c21984310bc61ed40d088f711f2238c46a8269052e0c3491182f916f2502c16a430d80d2178c2198435178e169c5d142d586b2488c5de8bc90d921bca14bcb6524462d9a134c8f11f5e0f5c03483f7086a107c21984310bc6123c3da81a1052e09a45b48b4108ba47b477b86c916c10a5e5a98bcb1dee11743ae879b0d922efa134c8f11f5e01a41fb8435083e10cc2f187b5034209a45aa829708ba47b4a0586c9169909a64788faf07ae01a41fb8435083e10cc2f1848f0f6a068477b8269177a2f2422e86c923d909a647b88e304cb1ca43a541a197122e2c5c08b870eaa1374454877e823f01a4219841f086a0fdc303811f03422e245c38b4510b2488a0d0c11f0c0e1ef42f18069086610d41fb81a117822e7c5e18265169d068608f860704d201a424f84330342502c321829706b23a120d0c11f0c0e1ed42f18069086610d41fb81a116a22d345a48b5516a61cb448241a1823e1ed42f18069086610d41fb81a109ba2e8431e8ba28343068499d88df11c23ebc4429343177e2f2c364845d252d06865de8bc7120a2f2208fc26900d20fdc0d0885b05aa1ccc342934311ee23c447c88e31f5e20e408f87b50f7a4cec1d88cd8823f0d641cf826900d2127c13d863507ee11ec0b88643061a026c08f468590b60b540d082690f6a1ef4034849f083e0fdc342940b0c863a1c1ac834b19011a163998685197a216499d46858e661d548f888f711f2238c46a933b196632dc36483590de50b5642d81a104d21ed43de8069083e10d416a8cb9197632fc299c359079e169c46f88e7118220ac46a8533190a502c65a82bb0d921a1416c86f509de179c653453386b2233a16ac85b034209a43da8069086a0b547d783b119ba169c473882b0a6622c617c8c9e8a6701a421a87b519ba1ef466d826906b2502c66a82bb1b190b5642d81a104d21ef4034848f04f610d41eb882511be169c66b83590a66067403592ef056e0b52299c069086a2a3421887bd0f6a123c24f86070a6609a41eb813d02660b1c17c8c9c90b706843da80690bc6107c21a885b195a22066668cc90362237c99a485b83421ed42f18069083e0fdc42d8cab195e1ca49118755260d216e0d087b50bc601a41fb863d199622cc244463d80d20fdc1e787290c7a4d0a0d0c6070f6a1ef42f18069083e10d41fb81a1183a308460d8c0d183e1174394924d0d921b3460c940b1801181e151807a834301a420f843507ee1ed442d8607033e06844b88bd117a61cb4458485b982a304c399874b10b34c1424446078c0e30bc618872d0eb622a48f84607a3ea1d7442c885b11c623ec8f88c2d0a7b1cb43a542698f6a1ef4034849f04f6178c31a807b086210cc20f843507ee11ec0b8897b0546179c3218269023e2204089819f0c0e2fc45fe8beb0a7a2ffa303c113033e181c62d8c5f18924cd49ab91f48c0f044c0cf8607189631bc638853d8a7a490c8fa46078226067c1a986070a7a23dc45e88e3266a3132303c607188914f6399853c917b23dc47888e310aa4cd48fa8c7291032d945ad8b6716b22d04132c72d04c9047e6e68d5d023e38e2134c3d704f625ec32185e700d210d421887bd0f6a127c03d82a3055206742ee85e30866107c1fb80b32022149c13481b50d66502c4408dcd1c7238240de898c910322f44408c5917e20d4c61c488191022ff45f58be917fe) (ReplayFast.packedGroup 6 0x1b2e15e86ca95670d7424043f583560fd23c2c6170f092ac63a385f288df189c798442f835611bc21745a78856169a557c26d1ff52ab61ec8375095519fe120867e9557114c240496187a610c4255480582ea0e5a401cffb0f270fdc7ae471b8796121c7b7937a8e1f0aec16c470d8a1e3f52336c3d102ae4ca4401880d19c223ac2e6870f0e9d19ae1e8857c8cd344c406842219e8605ea0adc3c3263502de05b815b044116164a1896112de26444be83c30b0a0494402931a8c93049c09189488a9b044c8cc854d1bb639240de8e168b670af403d45ad82aa4af22becf6d0e9d08ee39781210475153e231824b02aa05f442982d11c75151e7d993a08a631b8416486e68a3f07540ed8d38899711fc0eb92fe891b19a4386866a889b1d6c96b4385807a40da163c52f0a4e15f2137c2bf0dfd07162dd851e81f306342df82c6813f071404f80f919ed08fe13c808e81f303e40e881c520d237fa07cc5b701f207440e28dff03ba06ec13780cd0c8a3a7c3c884a1032e146484e8f810f8611dc11f426f8b6e07440e28dff03ba06ec325826e856b05ac2e9426f9d3e386c2a3803d0a22402c265866d0ce616cc82085310c5d03e60e881c51bfe03d40e28cf7013f07440e28dff0b6e03e404f91bb1b0d027e04f81c51c5103e604f81c51c4e077474f81bb038a07446ff85b70a86192407c9141273a16b429840f98b6e071415a850701f238842768e1a81f307440e28dff0b6e19bc2a185130c923e7c2838e1b03a207146ff85b7056a03e42a18649009a00c41c290f50cf6113443792b11c66048c13783211a8511363f6887b1e3e18cc71143858a72406c3f68f1f1c650ad60dd85b703a207146ff86490a86144c2ae87930e3603e40188f9f04de19bc344844d2476137c31585d90d620ad42468283043243b4840426f8ab638c207cc5130376071401881d11bfe16dc2838aab155a150c324804d016a153c55780f9061e12747ee828502e208648b080bb070a1fbc167826e955f38142768e069557150c3248aad0a9e2aac7064aada88a38323c9c79322812aae32480f9093a4b747ee454f8a9e15642be80f91c0d259e82093a28d833c0c78f409f813e16de0e281df1c55027e0ee8e9f03a207146ff809f0b6e495204fc1c51556027a226c52f0a72410434486630036138a04fc1d1038a37fc322844d038a00c40e88dff155a06ec04f8e0d0062071470d8d871202489409186c1069e496204fc56900d6026c55680ff013e1f844b38d86955b15a40668e18889b07440e28dff006206ec1878791093a356c24e844d0dda2aac5568aaf066e421483e80e1070a01847df4aaf8172386a556ce1b1c66154c9ff8aea955713c470d4aa9893a0c3c070838e954f049c1ca4aa582c211dc77b4aa187ba17c254fc5250a5a2322548c3c5136d1a6629b84b9096e14b433a8699243a1c924f2c1090bf6168c866886d10e63bfc3ff8835243d27262a884ef233526ce2a580b2931b0ae41a98d8c93130af43698ee0930f058c9ec498185720d44169497ba00240b43e1497788a647624b8c55501761fd49a3496b90e2223c43b87dd10da3c0478949678aaa418a4b1c2f325bd248e00091a292331454a29490f81da4782483c4a90f8900561748919002a024415587451c15241602e8505011d0a76188829c920301342aa802f09e246e20a9c4f110f2054a47cc3c72045116e3ad845a91eb03147b445b582220114104839f0b6a053246bd0250471233e01790a324791a4e033869309c522f693b93eb26bd22ce91680cc916303ec91540d38dde034a454c0eb2455226e7cf868b269d22262a288909103145c07585451e3921762a0865e90b70174281909490b3159c8e94857860e3a44874484b9e46017c6da483995422ac41ae8aa69017010405647fb824205ec7b591688f0b106409385568e9b1ca49844721848a479a389c24f23b11bfe23993d28deb1cd420883928d0b0954241463d84e6085e05282168c13118c09b93131146241a303c1ab0b53031411b45a78356202a0b6c16d249d16160aa824b23b910be217917c8aaf1ccc1ca884b0fa6226c47d85a90e261e0229dc0d7107514ce17992e68a57051c0a5839f0425060e0c1805b00b24d2a0c1c08b011a0b940c144dd89da02e21d1c4ed25590e8635d855711110c3609d819c85bf0b3ca1742cb81ee3c12163c50d21710aa60df821b153d0a7606b8f2484d323d47f041b589f63c6a08ac02b022a027a08fc3210ab6217208ad03520ed014602892a481a701542ac832110b9029e30a878080f7117c0aa87d480f313c43604069809a497a014c06900520f5c3c288d68053065c08f807b00d210c4219841f086a127c03c839f0546029c0698029012e14ac29d874d106e354c4b1896706b20d2c487898912d61bfc79d40d385460e7c3a283f7004a149429a883704f606dc089826912fa263c4c8897312ca13742d38611109900a60538069073e01ec154829d00f2123c24f811f0866107c01482a30e8a19dc33790af0a32034c39081150b0a34ec75b4115822a1c9430481b482cf37746b681d11c99034ea0586b30e061d9475b40a787ae01a4247906080f301a42188433006e02cc292897900f204fc7dd809500f61d141cf9139014e01a41cf8431086600dc059841f12f201e403d80950a4a44e4293808301a6)) (q (ReplayFast.packedGroup 6 0x24fc6008bf3097212d448689330e620eac77787bf127625043aa8b7b0ca22384255888526d909be1608bf3183a119c13743ab8e621b0c49a8ee912764fac44183ab11c21d42137c2bf003a09ba60ecc0105820afc5f9801d0f8211d41374bd198022f42137c26f04292ffe11b816e8b3f167c8b442c1980214b429b82c10dce2d9c49f8941123e24dc49a8e6b12062314471933f126624ec8b482a312410b06600893f05821ed45ff4c1b863a0ca46c74bff803a009c00b8025123e24dc497893b17fe1ca449b85370a5a1b0c37286a10e9624a4473856d11aa1bc25ffc729218224945b389350e96237c460933f12660be4150891a97f715b43784b67897212d45b342c1927e3004493891f126e0d5422985370a5a24ec39483cb17fe1b9416086a10d361d3c9228bfa97ff0f2c39490c117fe249260cc48f062d0e5e1e2839692af14d401281b915be06da3ccc95712be1e644ad4c1787a21d3a60ac3d1079228f2606c7350e5228523ccc72920721d5431c89450da6251c60686c30f311b4e369920098270afc9b74c11804e005c00e8025124e24bc12a890c9803300460887b312813046600893f0df2304c23286a50d3e2fcc3aa8c1125da24d4499891f13121b4c7f6920098232fcc6084c1398021a943d9894118262a3453e8b3b1455304e3528c010f6625043aa893b1266249422e932b240d304600e852d1e46409437c9016981f45441a04c0d857e451a605c3cb090e2194471874f0e521cac53e4c07896e12d415a4c018d4a1a7c49f8935127624cc4938729079619543a7927f0ccd2ffe1ff91b497fb105c7ae4bf385d62fca5fdc937097212d4355869517ef1b0c3794bf5897212d41d682b905762fc448f893512823bb436191ec97e724fc48b8349097212d438289371276488c46f88e71f5e23545f98bf5128239ac48f86f30d863bb45b04bf5922e1c1449b893b244623ac43488e1108e12e425b84b50f6a249c1c68ab31dde249435986ad1e82179c2f08745121a24ac8f5892097e724fc48b870512761ca41a487bf25122fc625c84b505720aec48f8eef12692fbe00b801d1e792fae5278a1d1412101454848d191a623444718faf244628047358a8e88c72a1c54589ab0e524cec3aa846326552f9e475886915652f8620883ff14092256514889514292ace1e3845107fe2aca5efc45107fe12025e9c9bb082226fa5e8c64d279d2f36230927c825300b40944bcb8e621dfa5e4c4ed2379070e23581c2954f00bc9464aa587ba2a92117c305045d02de22f80b693031cec553460784be181a459c0dd116523d61e3898086e70dcc47a4bc787863e421d0c4b107412f161e89328978700cc26145ab8cee16aa330c55d284d116e205845a858b0b143304bbf807e4eb2285c36d27990ce619c923e870b142c1c246938ac61a4a5dec51b22e902fe27580be977700ac83240c181824ee21f4c4fb07d11f2620287c89773149c9cd4bb78aa2414a598c1d516612ed60db8112976728a44f482f914012ec60668102910f2dec036888694f329e452a45ff8a4a12d474a881d0bfd192625984b70286188c3244baf975e25a420589d6975f106c204897297570af448f4ba9975209d413e89109753009c00b801d004a260c138892e974f107c13241c38a6e14d423281c2974b297c25e8a7c9747294c53f84bd14c127ee4fd84bd13ed268e4d384bd13451f561e487d50b660ae449a869f122d2e86525869f138110ae215902c973f2e6c2ea8a150bc6299c4ad824f02ae2ad25cec525103929e625e8a6a94b729e425e8a5a973712cc25b86498e8e1722093ca0d024e2952090c649141604844a84b85970a17225cbc99b024e268a5aec027002e1cf45ae4b4d87ca2d325cac2eb270d2e4e8168b44971714dc296846728b52e262928017015a0de4059408d802e00740468277011d2e0e292801717052e1e0568316970b005c01281450bc605325c1c0b304e202ba36dc4b9096a1b6c7764b81a05a28a25bec017003a3d325bdc3d126f52dd63b18ffe8deb0f0437a4b738c22260a5b8c30721f12db600b801d223d2bbe29a8aee96d33c0443c944896cf0b0434a4b61926a1b244a04b5d8e820ac25adc35b06ae293435389ca96b3281c2028a1a96ab45145184b5396a60fec1ff89ea96a727642048a3e96a32d444ec8401140d2d461fd83f913a92d364ce8a230496252a5a4cb4513aa285c2048a04968b2d144eb841714552d16200840513d52cfe2928017015e10dc0564b3d92420fe44924b338dde4e4a17ec4eb0ab20bf490742db879e0b6a0c2c18507bd2be651f8a1707f228aa4f2cf031fc1071e0e3803513c92bde4ba8a1b081628fa578c05d28dd2bbe01281b3085606e22dbd0090fea49da28fc5b71f16376a0f0c1e10a3e075c0ed81d31a791c2e385879c84df0f741374aeb91c2221447388a70efa2b8e3888666814f1ca43aa80a6868b0ecc1da80c5068a2b8636192a095bf11a413084aa82b704940ad4add8eaa47c2568cf6f15552b3e233836f15952b361ae82d3075a121a11dc3d104752b2e13b8ffa958b10542078ca083c336fc28f8d3703c2355a560c7690f290ebe39491d90e9e0ebc7b6451f9582492c28f8d64958336fc6a742db9eca0b6a072c0e52221213e42784848fab055422a87d4956f0f349bd4ab58786048439a84191ea5) (ReplayFast.packedGroup 6 0x1da42179045122a24cc22a871b127510060448925126e1b8c1aa891e87930fe4200828701120e5c33684430f2a1d8c49b8089072e19b41fc84350482250449083b10d7e0a7c4818909121a245c414886907922b32336c089097212dc7e9878f0e822b04336478f850e021c0448027002e1f145ba873d05650a1e21a839701121eac215878f0d3e24a4143487586ce45a43a7872d14150a1e0438089096e0074296880d085e0a1c1b38987127624544958875125924a604380890d7e0a1c151842f125124fe51683fb13d924c622b8451145924a649d8941124a2cec499478f8f1e022421a8397004e005c49487410d7e109415786a3217124a63c7938691bb27a44ee899713be21d61e58f8c8f3f301c2f6478f81120e5c2218316884b050c212477d88ae4caa21ac43512751ae648d835b126d19b674f891b07f62492310c6c30d923bb451c44359cca02241cb808718220d9c35f8931124e02241e5824d12562484934891511c210bc423892507f24c62200c0890e8224821cbc0870112005c0128401051210d4393873f0f1e1d0488081e1128625f44c7896f024a0e5a21ac08708020a24044891106eb12e425b8fd306e910ae043892688031004044841b897212dc7e94401811214d4012916d080221d448844019a82244214dc017004a25f40a3878a82f723ac3a84087883602240138017003a00944958401048210d40bd93411eea243408c893b0f721eec1e88937125e19b449685d7125215b4043875082f7009c0128017003a022420d892b02f61cfc20086270c4224bc305892104820a6c215443581120fdc21a89211eba24ea313c4b3002e12dc0128f7d0b911006044841b12561cfc0bd89110a4a005c0568401086a24841fb84b3096e1e4449d85c9078a04644db4401897212dc1bac7250a6a00943b48787036e35020bdc37502f602243be929d0e7e1094313893b02322434490892512360f4420089b68c4f022421d938286eb022420d837482f7022420d817b06eb24ac1b3c13b0c4d05ee04487b911ba106c0bd83671256243449b893b123e4a741e893670e5e24820bdc08902f61ae41ba88dd097212dc60c896116ba1c943b4879e86eb10ec1ba8c191559237604487af12811ae6044843b0a4a1ae4975877d253a1ebc8f9880d92821e7e490892511ba10aa3bec41b12551ae620d80891256189e39f842484db1cfc5ba417b84c209b41208089083624ac4868915253a1cfc2128155124204641e1817b101a23ac215d1691275109625984b70c4e1722093c1271305106e20d80890f721ebc49b894112760f3c396936711fa247c49284670849106e2cd8089122e106c3d78b67085624dc5b0893b0e5a1d2c46f88c11f5e1ae449986a7011200743dd84b70a5a17a44c385f28d732d9c49a80890f5e250477083ad0f3d10ae3dc8088883702243dc89170b36022429b84b70a5a12d420d86e10d421eec947441b8f5e0222137c3091d3d05962348161281102261378bef011209bc48b893f004e005c00e802512760f3c394874f11d222d420d892702ca2444215892f04a6169e30a863a88571054394874f11c222143d8894108ae2b74389892b0bc624320b2c26f122e022449f841b124e24ec0b289310f62250439483cf061b1d3c46f8faf26050596137891702ca022449f86b9123e106c4938357123624ec39483cf0e9e23844428bf30c6a1b743e185a7085618d4493893b124a1d6c2288ef923b22d648b2892b048230441da830c8b4f0fdc1ff902d1249106e49d893f0e5209bc48b83cf0e9e237c7d7808917e6009c00b801d004a1ecc3de8941125e18e448a83b1124a169c48d877d08360fdc20b891115be0f4c490477d8eaa1ca41e7874f11c222147af8ef9014e2484495929d1221169e29280170b4d1ae61a889270f66250449d8461079e1ca435c874e8b4f10842d38b86842b13b460f4165927e09bc48b893b079e2fd43a8408984de02240b28917127e24dc49383c70f8224ec3a888e711d623544348ab3124a2fdc8604165842a059420f80250a6a10cc0db8b3f01122fcc25089111c7a35840df8e0c82cb09bc0b28089122e24fc48f82b90ee224ea13aca7128be27e20b2c21507a62fcc23384ab011209bc48b893f0ca21efc49d8bf10ee102261378917127e08541378b7b07a62fcc29a8525002e007449b816506b2119c48d896108620a9c4998c0f1d3e1cc4492840b0eb624445d4929d245e2abc13a892b122a022448686290c220f34695877d05a216b447d4c0f8a4a005c1f6831703ce02b210ac26f122e24ec1e7893f181a248499d88e1108e0e4c610826f122e24dc1ac891b16f605942338921127e2fcc29b801d0a5a0fdc6078405124a40b42d380cb042a14c41a04c2184de245c49f893b124245a45fac8df1f5e2fd43b84c1f89d6340260ec72f072d303e49f8921083224425e9cbd3139d2be61608af8980329f45078411146d2ff6013801705612dee48b893706ba249a4f3c9e7082e284a5acc01d0a5a303a2c6c4b9096e16321d5d02d05832f845ac426f927e09bc15082a31276246c5fe892084df24fc1608c01097212d413783ab16f63bbc3e04bd18dde180a5bdc90d124e24cc49a83c90e623ba444188e126f624ea1d5cc0117a20b0415f8bf309660eac9b780cd1cee3aec9ef8eae87570b0423383d904de))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae65278a4d010e12d44e0865b05720f3c1da83b909562b2c4c68267129e209403d89a085ab029c043836f06f227d44ed90e305f22872053c087014e0b541b786f685ab0b54053836d0f6612e425b84b5068a27d4777871b0f423bac39287430d551c6e05387b3068a27d425a84b91dde11ac19f82bf0d650d1616a8a51014e293c394846b010e0d14565894f182e237c42a871b0b3e12aa38dc0870a6a009c00b801d004a099c13889a100fa06cc22d8ef51439167e25b84b5076e174a1a2ca51014e293c39487b3149a14b41b685250af611ac52383f709420d144a78c170b3e23844ed88851cca0d3c741863709110d1616a80a7149e11ac0b180291006282216aca51014e293c3d98a4d0a5a0db4292857b010e12e425a834514963bbc4fa85f104ee142c4e0835305720b540358bb10def27d40438379093e276c17c86b9a05a28721a2c0a706da1ecc29685250af60d1428585f08b3f0fdc0138017003a00944b08437141208ec03e450b810e0df4040827717610d1633d80a70f661aca053c36d0a1627045288a530eaa029c5258a4f0f7e0f3c36d875113ea237c230930a814f29445298755148e021c0138017003a009452787bf0e520e0c3a588df11c23ebc44286d30c7227d44d093c504ce0d1425583f70762029c50e842300f9142e5288a53059e167c5268ba1149e1ca481c8755010e1b4c31c92a113ea2684361850a8b3f0db437687be86db167c35c8a4f06da294c37b83cb07a20f14517894f14121eec2f1802914a2290c0b18161148a18244d046f7949e293452980870dee28bc1be827d0f760f6452887290eaa1d3c46f88e11f5e221473589f508ce4db425546f7949e293452984b9096e11ec3e0875111be23ac4608faf10d21bdc38d8a1d0ed21f543c78a088fab1c6c50e876907ee294c29b8027002e00742968025081e103403e89db0c4a1b8c82286e713ea29245b3898914951c6e1fc83fb14120a7c4ed46f788ae12041aa835b13ea276c37183b114390db635c8a4f0f5a1ed45288a2f0e520f2c3a788eb10d21bdc043834906ee0db44ed89f508262aaa37bc7d50b3e293435c8a4f0f5a29443da8a2f0e520f2c3a788e10e3623ac434888511ce23540438081096a0a844ed841306b612142448e7f0dee341c5c792168e37293c39483cb0e9e239c46a871a8fab293c2cf86b90f6a28bc1e587ad14a21ca44a787d514861d3c47388d50e36293c2cf87ad14a21ca43da8a2f07961d3c475886911c2221446f88550c6a12e425b87431e8228743ad83ff26862f7c22883e720ae2d6c30c89db054e2faa3eac94f145e2944527933711ce238446a884723d62824151871b949a12e425a86ab1dde2d9c4fa86c306aa1bca35cca4f0b3e1ad42cf8a4d13821ae451787bb0f6a2944529872924461d5446f88e11f5e221473589f50c9a119c043836f14a21c6c3bf477d8d660cf434683408e37021c13e8017003a0fdc565808f17611ae64e083cf0b3e293425c84b706ba1ae4528873d0f5a294c22b875111d621a424087250f0e0fdc39e871b14120a9c56089db07f6287238dc3f70e7a0fe45608a1c8d7311ec526877724461f044758869156628743b7858d141219e62088f5e8b3f293c3de87b70f6228bc5288a53061b0f2c394830c885702b452e4401931e103c50a40ad949e12f453d4089929e12f44aa4087815a022425c84b70f6e1eb4215871b0cf624ec1e584010e82021c49b894116c2115c2cf84810e4a1d4c3b4879b124a240c1fd88e312364dec33c459f90ca238c21593311275021e200842b011202b43db80870ef9100605680890f5a250449d871b0cf610ac05680890f5a1edc22b87d50d7210043ae893712422d842cf47d592761f5449090cf0856115c49d83cb0e3619ec05680890f5a1edc49b8b61124a1e6c8b493250e22237c20688c112361a043718baa8fab10ac22b893b12420f2c1fc93248e371c6c49d478f8e821c9238dc71b011202b43db89368e3724d438d878f085602b404487ad1282248448b845722d24c9c473840d167a20ac48d86e3131a247a3c7c71b085602b404487ad0f6e14dc25c84b70a5a2d9c3738fd30f1e248448d840d1eb91e3e21580890dc62cf474f477d96f60a7c35c471b815a02243d6842b0e8212e425b87250ed224c43a984b50e36237c7d78941112e1e6c948891e8e374cc421546218eba117425c84b5112e1e6c31089f28cdb10344eb40ad811202b43c3878d1ffd11be1e083f9072510d65138a2d112e27c21e4c3c914250a1e53f9297144902b604480170a4a0a1c05780ad0886021c25b84b5124e10d449d87ab0cda248440691690ed210bc37188df08de245448f8ce1125604dc3ea892d121a177c775466d850e10d40448525002e02b405787ab1282021c493844312761d0435f84250f2a243449587530efa4cda21ac027004a005c00e892f010e022421a89210e822dd43e24435810e249c21a8089002e149405780ad08860e5c20042878cda0a1a33cc2a7126519b60138025002e007449780870692022421a89210e822dd433c4435810e249c49d83cb011245a447588691de222ec48a8925085e2444129840f09090f2650c84b9096a225c3cd89ef0d861b247768a10872f0fe474f4287810e249c1cb80890cda110c74f83970cda0a1c21a8241079210040448443124a) (ReplayFast.packedGroup 6 0x4f603e813d147e09b416c8b54827b28d403e8a3d014e021c3bb8729068a28dc25e92071462238447488eb108e22147a1813d14360ae499c874706da27641fb8af706ce382c12f894d053e267c60a817d0b5a0b444df413d946e12f451884b9096e1dbc7a084710e8e04f21a2ca350e521ddc3a588e1108e2214242876f08e2163409eca0726320fdc1f740a780fa14d429284b9096e12d40538a35147a0d1434b8a3905b228fc394874b11c2211c44284851e821d0c51886290c221a9438289bf1cf613b409e4485947e1ca450d82b906da0a9c5a9436d8eb63be49a18a310c1618545cd814312e90d160538a3500fa28f404384b9096e28dc25e872b146209b451f86f9240e238447488851e860d143a384851e82286c99c89d906da0fdc57b934104be0a7c4a6899f137e01b460a817c868b12f4518826d240e23844238344890b09b451f8a3d0e5628d425c84b70e8e3d0450d933913b20d9c1b6d3431d3e185421e897486cf021c01283f715ee4d040a180a510d6301c2f84345947e430415cca0705824c6211ac0870ede40b4988837315dd029e03e84b9096e029c12087ab046a29c453983cb0e520ae4535874f097a23ac52a886917be288c7a0874705ab4f9450642b994e21eac53987290796021c15c874f14aa2384475884710d22f7c511876f08e216345068411263647ac2408aab024e254c22a89f9134a03140d59314846b01f40538241010e12e425a824d04aa0d144d6895b08ee301c0b08a6705aa1a5c54084d50e0a1c0c06687651cf208d49d386371cf50b561a280a7049a26b412a895b02c2094c4c78241010e0b5409d929b08ee021c25c84b50e0a1c0c35880cd0eca3bbc11a80a503562eca1a2c0a704aa093412083cb0ea223ac4348343068a0db41b3442f810e005c00e87050e061a940668103047a0584047436d88ee1c1438180cd047a05842f8436787961eac4d78bdf133a1be48604345980e17644a24343896e12d494742d580fa029c12682158d72268a053c07d014e29c41e5821505722954396874f11d621a416a42d98e7a2dd216ac485090e0fdc228902d14450ae653883cb097212dc136874314e63d043948a230e9e3dbc5ef421594e20f2c53584bd0e5629541368c0b0e9e0eb422a845311be26944fc88c1180e1b6c531834314d9029e3d580a7078e0f2c1e089cd151a285409b8a2907fe12144318885053e0a8c4f4933914f504de25c84b70ede3d042c687470855029e3d580a7090a3bc424383f708a6114409b8a03133227c420a876f205625b209bc7ab014e121c2288ef1010e1b74860899d180e480c2f840a780fa219446288e310521d44053807d14f612e425a813715021a7c77789cd11ea280209bc21509da4aec09b42158e1e04de4e6808707021c0c0668f7b14020af495b82ef0429029e3d5886511c61d445468867116a20a425a86971502029c09b870f0d4a273209bc4f109da1c0c72840a7810e1a944e682bb26460b644ad84f104d618fc30a898e80fb0db452380a7145e0ae409b8a4f07960b543d58a51068a4ccc0138017003a00945ef84851de228741fb841513421dbc815807c868b29445178a4f0796009c00b801d004a094c126807d134211dc3a888eb10d22f7c50e876f07e90b565178a47149e0f2c0138017003a00943e182d504a6093412a807d1342253c35f842f141221d450e8f6f11750b565298457149e0f2c24388611f5e21944718a4f0e161d3a09bc36d014e0ae409b8a2f148e293c1e587ab14a20d141b3875111d621a437b82d51342479c1fb84112682282216ac36d148e029c51782b9026e293c3d58a51068a0d9c1e587510dee23a445a8027002e007401282d50b4e01f216ac161010e098c09d82d48def021c0138017003a00941208253049a01f44d0813b02c20b5694d89c106a20b521b3ca4f14a228bc1e58a471486184493488e9116a0d9c12689a10d73301c2f443678c76291a1a2c5f3145e1eac52884b9096e0d1420883ff141228743a38f40868b291c5278a2f0f5629444a78255010e476c4bb89a105ab0dcc4fa4137945e1f0c09b84b9096e3f4c74f4137949e0f2c25b84b505aa0d14521926911be33841b386bf14120fe450e842f13423bac09b8a4486cf0fdc29a8525004e005c00e802500fa18ac20783fd141228743a08ac0868b0fdc0138017003a00941b3934100fa103c50442d58972009c00b84b7003a00942f9873f0e4a1da450e83f907fa2824212807c8573029c1b687c50572029c1b687c68573029c51784b9096e2dd47e9874114120e5c35c40a7814e1ebc05387b914a6293452785370a5a0ae416a89f50dce1b341a9834f1382276c5b3829f1496282415e916911be23047d786810e22225a16ac0a705aa14b41b685250af6293421d871b0dee0f641a2443b810e149400b843b087212843eac0b30ec91bde526871b014e0db429685250af60b5404384b9002e12dc00e87d48573029c529836d149a14b4292857b05aa021c25c8017096e007415c871b0dee1f567e980cd159e0d1404784a702051c6e25c84b50d861b247768a4a8def0f6425c84b71fa60d162338a4f010e2b3c255894f04ce0f443a889a111be3ebc95c42b9814e294c1b68a4d0a5a14942bd82d50a6e12e425b89f50dce1b347e980cd1b2a0ae41678b670d56199446782ef1a11)) (q (ReplayFast.packedGroup 6 0x4dc21b842112de281430a84f2826f128424f83f7010e149400b876501661dfc211875b1409047e05380b70f6a16343d084b50546047c32d871f077a00a42f840b7815a029c05b8a070b1a1dbc50d82a7023e2d4c09b40b7815a02dc153858d0ede029c08f813708260ffc4eb413d876a0f5432d40b7815a04f4053814307560a8405b414393aa104c74f413d815a04f45038a15097212dc0a1875b042b281433a8f4082870fdc1a240b7942a284c25c84b513761acc1ae8eef016e27ba09ec3f7014e047c09bc58d0f4212e425a8eef16ce04dc51d8a8713fe272c1a880b6826f16343d08b67096a12e4777876f026e27cc50089f113722f9c91141378b1a1e845b3813706aa0d4c4df4137896a12e42c687a10d2a0adc5b3876f026e28f43b889be826f02dc51482f9054e27a205bc72907962b443a740ad814e12e425a8a89151a285c2c680ad147e1e841e580b707ee047c7778b671406273c1aa8aab1ede4cd208fc2a30d6502de2c6876f14560a9c5a98e9e815b16343b78a2b014e2a2454684b9096a02b415382a313d6273c359840706b23bbc4c88a03253a503452f40ad814e2a2403e80870a4a005c29687b514e615ec2b68e99093e128421884330fa9029e3d987b1027a0ae4056841107fe029c50a81371451029e03e82b9027a02b420883ff082a085420980a708fe11f41fb87ab0dda050c5f089d50b5a1dbc77a902b046a237c0cf899b13de230440c8351016e2f4c34f8a11057a047c77086a51801047e08f8224828712dc25a836d05aa1d1c0a1934106cd0db62c6876f054e275a16ac72900fa29e426a82d50c220cb216ac9dd046a27dc1a8829f1385085625c84b712de25cc3b78f410b1a1d1c1f740ad857204f410a80ad06da0dcc16a43e78e8609ea1b9c13d00fa0ae410a80ad06da0f2c29a85250f5618bc60686ed095a12d43a888df11c223a44608885116a0dcc4b782530c2a47644bb863f0f020eb44f784eb0ad61c443ab87590dba1a0c8478ec686e704f415c8215015a4f941b6c08714e2263c50a82530782121c3908483135a114c1b98a00815b0ae410a8c0d027a02b41b68a71142a0f041f38a290ede11c41fa843d090f162c43243f588e21dbc09e845507e910f6241824d07eb0fd44d643e78782021c228875b087a29ec24385b326864ce430589e90dea0294422884710aa218c1f3867f090516ce47b858b90921bd2243c3c1023204ec39c895b108e218c243443d88a212cc25b87430dea211c3e9886311f6121c9a1895b0c1604ec2e4436d85720854606813d07961d3c05682b9042a303409e84b9096612dc47088eb108e2214434836d0e863d0439287530f02182c37a85c9141a281409d8451090e25221b6c8e1110a239c453813d05720854606836d141e2b8c3bf40ad85720854606807d027a1eac25c84b7087a12f42c5874914f202b46518f410c221d4442684d48b17029c09e82b9042a10f4043858b11ee212447185ad23d645a44ad826b0692021c3528703139a0d5c4f480a50ec916b69988a148b1704f415c8215087a162c60684b9096e1e043a985a78cea1c922c5c6110b4629c45488a0c887b303452e8a0b07961d3c1b6c8e1108e1bd210ac2b900fa04f4053836d042a10f453c85a714ba0f2c394874f11c223ac4428869265e13543b7858a8b4f01f4056872d07961d3c47088eb110a21a49978ef909aa1d4c2c5c4292056268c12691e689ab287c25e8a24887b12e425b874702863d043928b9b0ea61e8c3d0860b087a0f2c3a6443d82862e6c30587470692009c00b8a71145229ec22887310f0223ec434848712b6382c21e919513d2405c1a68a00890f3054342421586da0ae409e87ab0a6a1494317821514e2263c09b8a29015a29ec129861508a229743989343028223ec4ad8869182a120a10ac13d0f560db415c83cb0e521d3c4758869042a2ac425c84b71e821c943a98486842b0f2c29a85250c5e01f40a083ef0e4208521f7c97d097a26121b6c2b900fa04f43d585350a4a12dc00e852d0d2e16343a9876f06da18bc1f783cb0e52121c4c384d50ea223844428ef90f0218544be814182822e6a26ac7290796009429a81b70ea629b4511898314c6114426a874f23b2237c12088551f6a17fa243c4871446254c4c184510e25121e39483cb0ea2238444287810c2a25cc4a1845104aa47621f7ca71131e28a4129861508a20fbc4ad8c150906218c242c88509110fbe54084b7003a14b425a898714ce1354761436d827a16343d087450572029c1b683ef0272380c151843d139a0d5c4f443ef869212dc25a82a30be227342e9835122ca28021b6c58d0ea60d161e5872925861d3a15cc13d0f56029c5468a7307961d4446f88e111d62154423886905720db41f78a2b08a2120c12689af08ee4c6450b858d0ea60d121f7c7ab0ede16347ae8a1686db1eac1fb836d145611c44bd436d87f22d4c1538a16857301f43d58a8d14e60f2c3a888eb10d2238442388df10aa12e425b84b514fa12f452f82b9142e1d1c7a0872514561d4c3d1834507ee0ff49a0899102860d9e1d383b70dd10d1622883e70906067c120824d04aa26bc2c5895c85731eac77289eb263223041e58087003a14b41fb847f081e0fe44c88a2b0ede08d48158a03135e03441a889cf0d3e2a0c15e85b31dc22574190826b1b15) (ReplayFast.packedGroup 6 0x3ebc0be87550d3e29dc369834113f505f603d80b7085601f45d287290e96237c7d78ba30eaa022435886db13f611843ce40b781121edc1a140ad82fa10ac03e80b714ae1cb4361808900f62e8c3dc80ad16a905f621580b714ae1cb481c807b00fa2e8c5708ba4816f1b0c044807b174610ac03e84bd016e2e943aa920711be23047d7879b24020eb44fb8ee10db6296205bc07d011201ec5d1842b016e1ee45aa40b78e561b0c056c3cb08ae4d62044c07b174610ac03e85370a5a296c04480ad16aa0f2c22b80a70d861b9c05b84bd26f6237c4708faf108e1e6c3a9875d0286135450586e31dca277205bc4570796295c29e88df1f5e1e6c14387530dc6050c4f18a0f06b6103499240ad811201ec3dd852d0a4a15ec0438537014e1b9c1b7843b159e17ca053c6b516ce1aaa044c6ab085601f45d2872900f62e8c3aa87bf0f82021c35a83d906fa2d9c3618b8b13a60fdc0448a570efe23dc47888e31f5e4dec1d491ec81132e943948755258614f203dc17d015a01ec215807d014e296c05b8087097212dc25a86b50d563bbc5b386c30356268c3da87a116aa0f2c22a89fb06aa302c39282490e4e02244fe80810ad208d2044c08912a106ae60380ad014e1aac35a807b154a17ba0bec07b014e02dc292852d0af60b043e3850b0be501ee05680a70a4a02dc03e84b9096e14b425a81ab0af61f1c23582b9019a0b041ec850b0d56045c7778b670d861e8439287270e8e08542f8806b02d605f45388a6f141a27e44d289530e960f1446f88e700f6235437886f309d60c7c6d2417d85ca2a1c50a89ad12b62fec1e1817d100e234a172c74b11ce23a446a8f4317f625644d582d987a205f216aca7b12aa29ac4d383d1049615f2160c0ad014e1ad215cc0a7016e1f1c056826da506021a0d5c0a7015a12e425a826d03560ee43d2849084db021c32685e30ca208d406e80e916d908d603e84b5042b085427684eb1a49085668e84f11d8106ae0d583b7010e005c00e864d0bc6194406692db020506ae3da80a7015a02dc04384b9002e12dc00e84b50356193432185e30baa1944066810300d6023c11a826d0d560b9477786950f421c943a385c1042a28f45cf898e842b1cc43a588eb10d20ae44ba898b12de25b4592841104290ae6398874b11c2221442382b9140e25341e2841926d10ae620a8b2509120ae412781d51522252215cc977075e251a136ca8d147e2644534895d240e0f2c0ab824f1ed908d653e8a3714f625544c283cb082a093c1d741ab8bc6192404382730f6a029c05680b7003a009432685d5019a1d94052811702de08dc9bf81ab1d3e0b045a28a1682b712cc25b8643170902de3d680b7015a029c03e8525097212dc296857b02b609b47e98a5b14f215b474c83f9205a13520adc763028602b403e8a0f097a09b45054143897212dc3c740b7815a01f413687af16a902b616c80a7010e14d425c84b3096e02b41c880b70f6a050c1fb815b046a2a1c51e8a8d14ba0f043a18f411452111c2248451014a09cc2f1862312b61f242e49057042a36dc4d685a9140108d60568793028508960628f8e82b7050c1fb80ad016e1ed40ad8225147a45a454888e10b461212112c0a7015a050c0ad822527ca2a1a112c0ad0286056c1fb82251eba0f0439d83f7046a256c15c886510c6212444283950b46122215cc087042a12045008455240626b211ac3c10e760e4404391eb024a211c2ab884f112a218c30b8249042a263c4d6860714010896056814306ba0d6c3c989e90542273210ac3551555050e05680b70f6a050c51f8e9f07f240b451541438f6a050a0dec4b50606199404384b3002e12dc0128e9909d613c468586431d2a06f452e82970bc61d0c6b185c9014a05120dec017004a12d42cd85a31eae374a0a1c39107563a7a05bc0ad014e01f4292852d0af61f1c05b8a8914e615b40a1815b8f262a320a1c46b1d322e4c1c88087002e00941bc8acb026e04fe0a2811f0be504de04383791596005c00e8234816f029c3e3846b0a5a14942bd80ad00fa021c00b801d016e29c41e2916911c2211c09f814306f22b2c4a981370832260c5d48224826f0c0c39a83910cca021c25a8e99072a056c2758137052e02946b1414393c2105c74f413fa2d2238442383c50e6a0e441fb8395026e108c2268a22826f046408f8126816f02b439a80a7027e2a1c1e2875111c2211c09b80a7027e2a1c05683c50ea223a47a187c7072202dc0a189e71d3d050e03e84f1014e11ac0438379159625640be89ab04ce12ac2cf85f0827f029c29685250af602b4332807d0ada050c09f8e99080a2e0209fc56d0f8e14d42928025096a127c250813f086e108431781b7131e185475e8e591c4a13b412881bd1a42256c0c88de6827f021c2928017019a1d9409f80b3040a07cc72e8ed11c5236a46f5821b1f91050e056873500fa45a44708847078a15b405b813787ee0e4a08fc53507cd02de05387c708d614b4292857b015a021c00b801d1d3210642028b9306f22b2c05b823512e502de25c84b71e821d0c2f940ad814e01f429284b9096e14b405680b708d61ed42bd811f142630345068a150ada1d2c47088e9110a22d409b8e990286275420482148287021c00b801d06f22b2c4a4814312de08d61388225814a2ab4047810482871854128863e826f))) (q (q (ReplayFast.packedGroup 6 0xbac03f807d010e14dc25c84b70a5a4e1c4e689d113961d14359872502a21f041b786e713721b3409941518ea6272c1a480870ed226f40a887bb06de271c4dc856d1799054622e89b5069212e425a8387137e3bb41e583fb0d864c3c240413780fe009c00b914c80ff0204332807b00fa021c29b84b9096612dc00e852d096a0c0c0a887770e7a0a9c15086b3026e1f1431a816506920da418886e70e4a1a543a987870ed20adc32882110b3617240ad82970c9a046479f81bb19be354403f822500da06ac40f42118102054439e84b900f604dc0b284b505421acc2968537010e0da43738695056e12dc1a487250ed21d4c15380b7042108964e689bd137e1f2c4dd4211842226f44df8397137508460d58a3d146250344f941ab92620f1c169882510523ebc432843511760f220b2c07b026e1f1404081510e7a0a9c05b8087062e02940ad8651010e02040a880b702ca01ec29685370e7a12e415084b50772196c3738317014a11cc19d86c3096e1c943a9844f077604dc3e282a700fa174c0b58a9f020601ac0be83c7037a1d440d588df261a29820dec401037906ae29e872d11be0b6c7d7835d0f362a2a0bec211138505ae51e8a31146606ac4cf416580f604dc04081510e7a0a8435982a7016e01f40438537002e00742968165011e0cbc0b5877d0dcd05ae04387c504f20cbc25c84b7004a12d47768695077a1c943b48317014a03aca0485d30bc605ac74084eb1cfd05ae0b5821102fa2a1c53281ab135508464e689c5132a06ae6048f8c82fb0d4c1ae89f282d7270c518835113ed059603d81370f8a02dc043831723322a7c3288102826f02040a8873d05420a9c05b807b010e14dc292852d096a1eec1bc857b019a04dc32d86e717161df209bc08706f212e425b83b507721c9456584ab026e1e1c31390b882a302041508087016e01ec3e087bf06f2054413e80810a6e005c2968025096a1acc089865b0dce2e2c4b08165029605ac0be85370a6a12e425b83ed0eea169a0bec0870a6a009411281b282d7021c09b86470c790596043837902a214dc29a8525097212dc29680250e861c943ba83ed067a03140d988c9026d05461da83b913a5044e0438537097214b425a8acf1ff61b9ca1140b7810201ec03e80b707ee044a099c5250a5a12d4464817c822714dc29684b505460bbc34d86e102663d745478a8702262a02099c52d0a6e1b8425a8a1914262844089c6c91d9a13b469840b780f6106c3e0849f091e1efc043827d010214dc29a84b9096e009405b843712c210840db87750e4a1c9c3a18133002e00940a685350a4a18c44c78b9d022504ce210843702a2282c50b8a0512de14f430b813282a310dc00b8025029a14d42928631084206dc1fb808709662a448b483c511be238442a8847110a05044c081210a9a287c52f816508b62e5a0a0c97312fa26442d19342816f01ec20d87c1016e020209dc0870c9a2ec205bc021003a00945d39386814f033404385250eca040c40e831505de029a056c087002e00743b2823f2241029e220938681130c8401990fc81030204381852d010214949c6408180fa12d410a808901021cfc25c84b3096e0074392878722b21722046c70501590206046807b010e12e40138017096a029c3df87c307061be409d80ad016e02043588695077a00a415840b780f6023405387c30276050403d80a70f86023409d80b7091e3a7a09dc4a11d3d02de03d80a70f86021c3df83830df2033460983d90d3e023404485350a4a005c01280ad0eca12ac03581ab016625840a2827b0e4e17c417a816b02a20b5410880b7151a256c4c78a15156a094453840b78e96237c47488c11f5e3d0c05b813a842328044a389ef047625b20d5c06b0f7e1a7c3e18087096612dc10580a5040a108c2e487270be20bd40b5815105aa2ecc3a588df11d223047d78f43027602dc5018639133104ee53a895f05b226c205bc989150618e44d440a780f614dc29680b70f7a04ec35a80a7019a3e2437340db884602ca05bc0890bc601ec32881410f821c1432881aa811b01ec043808d01b61f0405b8141070206ae17780ac82fb3b5c2758ecc8283005c00e808f285e02b205bc0b70bc6022206dc0b7011a0fdc04487bd0276178c06d413b8f7a09b206dc087002e00740668103011e0f642558b8b014d02de04683f700f602240438017096e007425a87bf0f860e0c05680db016e021c1ed8acb027611940e189570b72084206dc07b011a1efc04387c3070602b41fb80890a6a149401380170c5e036c0a0914281b71efc04387c30706005c25b801d096a02de04783d909560eec37440ad9762021a046c07b00fa021c29a8525096e12d412086510f7e1f0c13b82710c5e17c42e98151011a25745468a7d07a21cac2be84f1277d023629a808704ce09dc138802503660fdc00e8235246202341b5898e811b021c328838300d6036c046869f0e5212d425b807b010e09dc2f885d302a209043358798811302243288342811301f403d8ba3011202dc3828ba50856021c00b801d015a1c0c0668103061a2d5490388df11c23ebc4428639134611a40be83f71ff63dcc255417d8eaa2f2a056c42b00fa02dc5d287290112021c52b80ad0ad215e453c86110e964f0447440ad80f602dc215807d174a1ca40448ba3015a1c143a580cd11be) (ReplayFast.packedGroup 6 0x2dc07380ed09d204ec376808701ce34b425a8ec9005e154446c9211111e166c3ed91d702e24d8209dce891a5a12d4764807f014e14b401084e9010e14dc00e80250f8a2e3c13b84a7092a49dc0b783bf0a623b7a09bc8cd010d04ce25a901f1a0a39f48c88d9081b7036c04340b7816e0084089c0870a32036e3829120816f01fc0538907016d01fe32881130042179c0438525003a01fc8cc8f9d209e040a03fc535004a044c03f802101b610fc3a085e10bce050c3b481b70f0e0a7c3db87bb010e0dd43b2829b131e259409b83690e5a24749444113810e008406d80a50c4a09cc0dd87b70606179c31a80a709d21ddc29b801d0a5a12d43b283690dce22dc8278ed3127215bc446888b111e3fbc43788790fb635ec25a861b1ae22ef467240db8042029c03f80db02261edc01285e7002e17840a38f750a4a02cc3a0853508360e9c1ea81430ed21e1c0db829b0f16264c4b48137131e25cc1fd913a822701fc06d8021002e149405980250bce005c2f081471eea1d0451e81130bb628ca089c94d02ae25d451881230fa209041ba40db80fe1d0401085e7014e10943db87bb01b629045188a3d129a28ec99b88df1f5e188450d87690285036e312807f08821d0404382730f6e2b043dd84250042176c03d8bb11d3e0bac1c380ad0d32036c23980c522e20d1a06dc8dd07f628a450f899d14424f9c4de40ad804e005c157407f8042179c0438017004a01fc2f0814b015a1894221863c815b008400b802702264e1a040c4b5015a34b42b78b8f1d9101fe01085e70f76020406d87690bc225f44b7897512861cec03f8bc7108e23848b4898e81b700840128017028a1784090808102661e243c38dbd1d3e073c6f7408182661eec05380210a6e14b43db80810dce1b843508519010e007401286510bce176c5d883df06620cdc5ff4081827604cc3dd8021010e12e425b80db077a0ee47ff8fd30e7e01ec32885db176208e4171816b01023a7a06dc651097212d434a87b702761eec09f864302a2056c06d84451d3d056e0438377176105463569045010e11145d88369284104fe25c84b50d2a00840438085027e1cf47ff413f8f6e1ab209dc133097212dc7e983f2816f008405b8086826714d401284b9096e3f4c8b6411f81a2146407e40ad9da2397469291631bd5029e0538763028600840138017015a044e35382b281b72d4450d866d140902de28c9120815b029c3b18143270d029e3b18087014e029403d912106ee2d747ff40a788361ebc3b18143205a3a7c0408a071436100c4ba408180fe25bc1fe8a0480ff103c1fc897280fb12dc25a85ed056a0a0a03dc519004101b64b4896d05f225ca010c0870a4a005c00e808100da1c1401086a50e0601ec153807d011e01fc35f87d480fb02040368705004201ec153873d0e061edc0438525002e448405986bf084a17ca03dc06d01021c1438186a5010e009c00b82ab00f601fc89080a500f901fe03680810d4a2df203ec07b00da0204382802109721cf43db84b7096a1c943c38627251d01ee03680810e0a00843528027002e0aac38180cd0df21a5c3dc807b010e14d400e80250eca029c052916d06823ccc79b807d00fe11e203ec06d01021c143528017003a021c381935d17610086292852d119201ec0408021026602dc0438525002e00743b28bb1011e01f405684651596108406d40ad816e005c00e808f00f6021c3e185e3015a029408f8a3f147a28c4503811312e9047e05b811f078e04ec50a8a5d151a1e144c7413b816e047c1e3807b0ea22384442813b1432285c505896f0eaa10548f8413b878e1d4447088470cf2297c4c8840f1301047e4e689cf1376270c4b2811398121e1203ec08700f602040108133176202dc00b801d011e3cfc3b280cd004e044c155807b010204cc036807d010e14d401280a5036e047c3e185e30bba08dc0be816b037a0f1c3a888e1108e04ec4b78973034211ba09dce9f07fa2b1208fc4b7096a1ef408f928e8267021c00b80250ca21f0c13b8271027d044e03d8113074a021c18a876482270084056c0b7270d0086040807b00420074012826501020a9c3a280b700f6021c00e80ad0f86070c20f83d3159612ac8278b83224102b60438525002e007432880ad176202cc04784291c1502de03686a5010101fe03680810a6a00942179155046d01b603d8087002e007405b806d02661acc03f87c10f7e09f4089808f027504f64f689eb13be265c30489dc826f25944ba835d131501fe03f85370266020439e93870d6601b405b807b010e149400e852d096a23240a886e7027a0e9c9eb813721d62ec20a8c5250a5a23240668087003a0b2419e83b308ce0e9c3e293d70ca22ec2099c06d00fe02dc040807b0cea0bbc1768133026e1f14328813a826f021c292852d0f7615ec06691211706040a099c0870f821efc0e189d280db0d2403f808100f612e425b84b505d604cc09b87450d661c943a9806d0f820e1c3b48eed0d8605441e7817b10d220bc6c6815b075a29044f6893f11f1056e1e78d8d075a1d820a8ca8f147a27a4514893107f61e6c7d888f880db020409981370e8a0d2425c84b700f60bac39287530d6601f40438537002e00742968025096a0dbc3738695077a0adc014808f28b22a145478a0112b61b345e6806d09d6347a099c07b0102)) (q (ReplayFast.packedGroup 6 0x14640428267092a129c0b783bf059a0c640998ed2810301ec04380210aee044a03fc08700f60e0c03f802080f701ec014806d010e00843df808104e24a7404680a70109020629a807b00da14943178029004217942eb80810f7e02a4250849f010902a623580871d3e02a44bf898f12861ca460b88e91e8602b477a8baf12e60de4202896f1736258408c8241178902b629a8025205a06da054ce9f010e14d425c84b7004a106405481b703663d041338747141a18544a482511cc102a674f840b1dea288c30a8ed8814f0df41b7942d1d3e40b45a4408d810e0de421b91f6810301b4546806d00f629cc014802101021aa42f289cf12ba02343518a7d156e23a47a18bfd253a2e6c4c885d7023209445e28a68811b01b403d80290a6a1494317929d142e45a403688e9116a3d0c473882b11be3ebc47580290a6a01ec292862f253a285c397808704e2182c5398021010217944ae86a9139e0f3c1c187b31526153c1d8863b135e28ac402860705ae280a040c02100f600a403680870a6a149425c84b7004a12d43df846b0bae1794534895d07a2055c3a888e711d60204415862f0b7616e4138929d1e82285c515808d139e02a41bc8437014a12ac4358f7f076a1e8434a90291506031415d8a0308b2214a040c06d005200842f2895d0bae29a403d8a7311ce23a47a18081142e4a745cd8991023209445e24081905601b401080290bae29a42f2895d02ae0f4403d8a73010e02044c88271011a02a40538119183902a603689cf010e27ac3c1808506de280a046c08700da01ec5398029004217944ae85d714d2055c040899104e20df4042408187a209443fd407b80521784010402981021ed4040806d015a020c046802914be29744be87290e96238444284f3143e107c8164029810200a403685350a4a18a4054846b00f602b4041808d1bde12e425b85a5016e26444c7853d11c22bac44289850e8a3d047b083f7028102de091895b0a7a25744708885097212dc3998aeb12aa13cc3a28f4112950236056808108d600a4054806d016e0fdc04684ab076e12dc25a90dc811b0fdc235807b0a6a14943148087004a099c0d98ef5011a37bc0908943024a25ba05bc0ad010211ac01480a900f601b429a85250c5211ec04380b7094237540908585024d02de0148085004102b60148021010e01fe138808480f7021c00b802500f601fa054c021010e00a413b8084814f10dc10b408d94be25f42058a1e810b021c292852d119204fa014c081010e0df41b7837900521ed4254849f1d3e40b403685350a4a18a404283490f3e02a43bd808d0c22029a054c0250a6a06e47308b4d1c59029e13a89c6811b29744ee89c3019e27da042c0a7151900a60438379004e0df4040806d002e127c8168e9f169200a40c0941f055d020e0418a5f1322184c53940839a1a2dcc4be40818106021c010857504fa020409f407f802e00940a5807f201902060428083010e01b43de827d0a6a14941a4837d06de0de424f8493011a44d404040a7939e297c50189eb0e5a033a040c5370a5a1b9c04380210aea01b4053808115262a243668a02810301b401084b5010e15d429b8e9f0a5a1b9c05380ad01d2176c06b84e90c6a22dc04081ed046e04f41f680a9081228b2054c0210a6e021c2ba852d0dce029c05680a913961b344dc40ad8a32021c2ba84b501fa056476440a9810e00842ba85370a5a1b9c0538e9f09d218d403684b501d2035c2ed88b7010207b411b83ed027a118c20486cd13e1029e04384b51dae39a47668edd242e1adc5c78d7f01d234c2046c9651316264c4c8896d11a21b3437940858106021c03680210bce09f429a8525002e00940dd81470c62021424f8b8903c102160418087004215d413e813e810700840368087010a029c0418277011a1efa053c08509d201b429a85250c52021c00b8025096a029c12084a104e2129c1338495028e06cc80a88b7015a0e9c393871907e202a405b8d0d14562a3447e8a92816f02dc6f640a9810e09c405440b786e201b43df86ed027502b603680170f7e1a8c35480270561029e043806d010a1efc1c1813e810b01b404385770f7d01fe00b80251fad01ee138814680db01b4289802080db01fc05380850f8a008435186a900da021c013801700f6036c05282ae810b02143dc80ac810b01b40438271004202141be8bb0815b021c0368271015a0d2409f8020815b01b40438271004204fc29b808706f20dbc29680a70dce01b413881bb00fe00842748777096a02dc07488b7015a19949c386bf1eea4a745cc85ed0b963b4c08f8cfd1a5218dc80e8a71138e50344fc411f896a00bc261886d10e221e444792130ade3b1431b8e56815b021c1bc80ac816f021c1b7806d04e2008400e852d016e301c08f40b7810e0de4036807f016e17b435f8b94816f01b439f8425172901b603f80a7010e14d401280b7026e1f140a18b8906de0de424f916d21c60f840364143816e0084043813f8a322ec209bc0b700f6023205bc025004202dc09b85df002e175c0a38525016601fc0538535027e06cc14184391eea47cc05481211be104fe6038136827715c4446886f006a492449e87370246256c1968952826f3b4c03f80a7096a008404380b701ce13a409d8263026e1bb42f6859b0df222dc908802f1a5904ee7698021010e) (ReplayFast.packedGroup 6 0x69444582191e0221e47848633063219ec0bc815502a2063c58092fc831f23b46e8417985de0c4437e80e9071105468d88151273e14bc29c902d0dd505564768e0c804313ac01041259a5a18dc0bc8eb6803b446c0928e6504f218dc3618d9f1602485c6c1888d1fde082c67682ef02aa3a7c00e822a82ab08141cf8151276e506c10f8d86803b0bbc90b88931046222c43c888d1fde2c046c184eb0c6e154425881db04b611fc10c825d02e2055428c91590386012c02c805b003a135c0c78d87231a17ec9d886590c361de478b418f83da4e7c0c78b8d08ca0efa105d217111e1f6c4458879111a21bc2758637009e082c017922526be130c03985a127f9049688d827d0622049213ec569158509e66d6911b04f109ee3fe903084f315a4759827723320c4442c4277819a3aca0a8c1ed062a054209ec2eb027907860f0827704f2154473286771afe35ec699910d1ac20bac8b38f01111627248fe93db19cd09e60f082771cca35fc6bd8d331ada45ac90b4277a2363b647328edf1d6e154425884eb1602485c4458f0110f236bc02a81a512e23c243198e2f043237c436885f5236109d63768912815b199405641e183c235f210bc63702f235aa0f0d11b03c2399410b856902b23ada10bc56904ea085c75d42758c6e2724446888b111e21bc43c87db04ea0d241058eba84eb15a4139c0cd1d75078688d856903c23aca09ac09700ae04d2138c2ff1a7d09b62a48eb283c302d40f080cc82f3047444787db111621e4446886f09d600bc11a8263244a130c2d08178849713ac121910b049605cc8bc912b1f2d09ae4088833034d099e8c78e9e84cb03346d74263805e029a121c05509d644240ba87d90fae497c43790a5249108fe8a78e1a847b453c6ee41bd806a04ac2758055221206f408940258a96009211dc4eb00aa07dc88489010fae4294912415982b2033211cc207222d085e69d8217019908d602784ef0aa200bc08e801d24c22234445817510de21e491284c309ae1cdc897422f91c2481a115cd931b0603a44b142259b6634ec75d421f8b364ec210bc1591a61084635e8520841713ac027802f24c24d7c0398f39098507de7d1824b00d1078676e81591b59070e0099186837b2da43eb41b986a630d20bcc4eb009e49849af807302f2195415d93eb0dde209a053c0a725a106ce0b88bbe835716fc0c8928a8317366c882403d8a1e00f40c541a18a2216220cac6fd0d69062e2df81911cda024485682a30295005e00b896682ff005c85a416d802e05b20bec0170ecd05ee00b829882df005c29f4131802e04c209ac0170a2200f4177808f0cee4afc09a82910526512a0b5c1cd1bfd01b628886770d0e0bbc0b2936b20164afc2c391250a4e14a49a0806d07ae10fc83081950f4e1dd20b4c5110cee427a0b2c5111e0d056e174803b215e258c461801b045640820a8c0392851050e80487ed02831f844198856827f13ac70f41378dde04da095c555025504f69be81f7064d04ee9d28bb90f0e3dfc315413786424752028c3050d760c8411787cf106220cc3f987f9107a232c8b78f1f0bfa4be436b821f00a104ce34393a6825f4624476412ba0121fd459941278d7617ec1f288170741049606b88588247152c8d44121801e19ec43d935e823f1544258888d1116223c4378f0110f21f6c784935f177a1b443fb40ad85d60abc35682c5285d0236017855109de459c04687ed015a49ea089c55109de24f490893911e6a4b4432a8737111e0aec3ed8827079a2a9a06dc4ef00563f3a067d1b30b8a081c8c09086817724f49f69210816f0b4445e40ad90de183487b40a9805e1544277939125a224f49088f351116223c39b85a30caa21e43ed866724262a9c45f8157079a05fa053c55109de4e4449e92111e6a222c44787370caa0aec43c87db0cce4fac9ca8aa71172055c8e1408d809a1554445888f1e021f6c05e80bb247a442c192832302aa3c52043c6df0f510216121824d0492091458140838e86409a040c18b25aa47941c2869b0bb213e203fc02f098d01f673a80cd1b2101ee00b810f007e44fc0d991bf047a46140b0816922023ea40a24003825e000c095407989f64a12036c427268100a62089320804f05342f28144804b082c41b4017802e12cc75b402189de346200bc021002e1464696401d8aa204748c984d8802f12d4764801d00da005c3e38021005218d42748ed30aa22e3c2b7401d80421c1400e86510109007603680170df2021c0108577096a22dc00e8705019a13a437687c32182021428c80db004a15c444787db00f201f405281ff004d01e603685350a4a18a404384b502e209ac04180791b422a9c67440799a5600bc03c4025802e009403d807c804b021c05281ff004a3a6203dc06d0a6a1494314808704d6020c767401d802e01b401085e10f86021c2bb851901b61c1404285e50b36033437c84e90dda149425a801d0506086445b881d00f6484403f802f19d901ee06683411d323b5460d807b12d901fe2b88923242100760f381ff03f2080477a8b9b003a3a7a03dc01700da280c20a89f2805301b400b8087004215d43e340279d3e009600b806d16a6286c515841313ad007600b806d15f1005e014807b0042021c2bb85e50d5213a41c186ed08f614940138017003a009434e80cd00fe020405983030bae)))) (q (q (q (ReplayFast.packedGroup 6 0x3c43c888f24be169414688bc824f0244093413b9c5e044409d8fa1028f12ec671413b869215a45618daf014e399483987ed1066204408892f71d3e0c1409240a78222029c09d84bb047d04ee053811104020d242a585691c3603346c3812b0c8a38cc343813a814f04448a780a6828b12ec048823c814f3adc0a28111040201047f2854b021241640a3814d014e033c6d9414d8d0e191409d4147819e33b20a2c11120b202440208fe519e6049e0938ddc82230444096d11b1d6d044604d81110039048e6798d3b1b05047e8bc8f090c6649c422f82bd02ba088c450881a82233b64088804125963a7c08f81c71c5d047e0488df08223090404885510ad212c4088804f005e02a4066812d219a21b443b88790fba484c9af925d00e6055c0bb82bb0246361c0e4811e825b15a40668dd1024f04846c1412390da21e49af802f009e21dc3ee8073057649742a8921302ae24045b491c8823f433443988350ffe21b477f85a30bf6042440781c72152406430e812d257a1d7c39a931e822338bc2fd8111006a43342d181090392071c43688731d3e3bfc3ff883503fe0c5480c812d08961872088c091241633ca067c0350256015425888ed0fda1fbc437800f10fa4924261828d1ace18ca048c091019e13a427584ef23663f0c10385bb1a2e0644a0c8238819f0244103854b1f3a047c0a281270222024473b8fc3210e170c06786712082179c091412780d6049a0a2c03f012204447f18e88824f02441038f270a9615a47ce8bb0823f04440488f271a5a03a47444111823e02448d982070a9600fc04a8eb71f86171484385c3019e19c4153814d0bce04448378016824b086c1f281c1034d047e048811f1e4e46646d78121805e2404476922509861fbc78087370fb621f444580b72479047e696811f01223c9c8cc8dae823f024447687ef1e0221f44459271023a172c31a85190b7606442f5409181360074090907102aa026c00e812120e23adc04d801d02423fac294852301ce02440fc803f0ad234ec6d78189023e222c9c8811d0dda18d40a7828908d614640c141218136007409080ed1e32008404d801d024203b478c8eb70136007409080910dfa467c2948523094607e40768349048200fc69681271b5a063409288a4824f00bc0278551096243ec3eb886d1116497491e9225200a130c08e83cd0e6e041c31a91c1001e418a090c12109d613bc0a24121824e048404d801d02ca34b40fc8241007e134c0c7811d0c6a3a240c68901244a166c2f693c9028d063e017888d111621bc7808879015248942618f090c6616843654165824e048402a80910d86026c269801d03f200fc6958e87120200bc4779225098604742cd90a50c6a1f5c92e900502e2044486f4145a2523462093d1291d6d04862b482650136007409093b31d6d04868948d9c823f0624780887921f645e4784863325e2086418c867b0032016402d827f0dd650940a240d3819a33aa055c4eb09de3452048c09b003a15a404880ab20e2039c1128ebb09d602d48348e8d06820c6c56a40ab812202ac698409181360074487809b003a07e489481270312039c4bc8303023e13a42758ff7012239dc0698d9e823f026c00e81271fd607e4073811f225204840b2818f0682459c19487ed1e022a8c87b888b0c1e04720c7c0e71b260d0418e8ad482cb39dc2db8d9e824322b40904127a25202ac2b48d191a0e03340958cec823f44a4055809b003a15a408f8e8704ee04ac6d6411f84da3fac68a40d3859e034a06ac63520c502ae277809b003a07e401f91291dbe047c45680d51e5602ac1818121073a3a7c76c8e2f039e049a090c56904ee03345e88e1b1e1a17ec931411f813600740fc8241007e0594487804f09de12c47438e771b2600bc08f93910dda2da43eb886d26c2401403992250986041c16783cd0b42199435691c10241059627786ef24ee222c78090091b3e02a46d641258c6a469a056d14f01590306027802d02ea09ec12340ada5ee01042a5860b01820c4429d8f9d23664bd40dd8e651d3e02b40b284ef024a37747d38e1a82cb34c467b8cf322ce0f9410d810903450496175823503ee199427240ad869233b46cf8d83009e00bc0ba811324be1bb405640c19cca15a406080b502063c9c0928e771d1a341c0de8dd0824b3adc0958df5048634c2060ce650182364c6768d9f1b66029e01786ef014d030603685690c0501b62b480cd25ee3a7c68c827300da0c740278bd1108240fc3ed8e1b048e443c11e406d9d3e11fc2b48e9f04e62f449fa401d9cca078400e812502f2063c17786770a22065403685690202154402b83390cee0bbc01d863705fe0304386820d02e23d4437681ad23fa0a94449821904b10306177803b0672015c0b2870d033606b406082a4831f05e4732812503c200740c792171ad5063e10582050dfa063c44588790c6619ec1778912840b0814105c4eb1ad508160c780b50ad204044458f010aa24b8443c82ef0c6e49c428c809115d22b1c2f18aed113a2b9a0c7cd33116635b20bcce65024a078400e81791392339a0bcc88f0fb639940f0801d02f219dc673804f048e09c20bcc1e1003a33940f0801d1cca085c0924151846a00bc91281f70e6e092a092c1e11af2007688d8e65003a3b64092815102ab13ac75b415185de01542a8919b12e2) (ReplayFast.packedGroup 6 0x374404f81dd03a23a7c0a68e648277039c7d081110086002c0a28ddd02ce027c0ee814d1d3d044607380a700d6010c2a88fa102ba053c73b40e7822219dc17f8111014e010c07381510266399468781430275039e088867705de144403580430aa2374474392150fbe21e49ba93d10dda19ec8178e65032e039c84d909c8277360c0ef8dac8223029c03580430aa204ec73b8111029d04ee053804302ba051409d8e8682bb010c2b48bb705fa1bbc03e415589d2445a0a8c0a700d6010c2a8814f8dde1aec183831d01421f9c42188af0f9e0d8497c86d50dae107490481b11049051e0218551027b0c1c74d413583ae3a7a099c1d903a237ba088c1331d65029e053813500860d240358111027a133c6fa413d814e04d4021834900d6044409e8043014e0d24035811105d21544287904d1cca40bc37681a0826b04d405382e90cee14440ca41358086029c06ec0dd1a263ada093ceb503be377a079c5bb01e5029e02180a7024e051c09381351d1904ee0ef81d9039a078c6e88e650276383209ac0432196049c09a8db2828f04f40ef81d9039a078c6fa8e65027638ca09ac0a7026a04f67d08edc826b029c021855109a619dc17781351a1e37d473293db205d049e0b480a79d6e04f402181470a3a029c7468e6f0d0e010c17e8033024e39941478dd1013e05360f582ef007614640cb904f2466016c24c83990309049e88a81d11c1a049c6e840a78086147401984eb014d051e2b4807d028b0bbc0a286ed09d6010c1839460828b010c1838f848267078c0ec81df039a3a7c7328ddd0266386a09ec13d1d6d04fe0f18e9e827b010c2b484eb019a04fc7438d93027a489c732413f808600cc27581450a3a029e053834f1e121fb44378bc30cca04fa0a2c5690086134c04686b7011e399209fc0430a3a00cc27582ef014e1bb41a78f090fde21f4a31413d80860bf42758e8724d6435c0f18e0d1ba204ee74f813383124b22097ce0525923a7a095c2090279049e2da938b07d6171a090c4ef0241023e01d82ef032e146404780590a32065c09d8d54824b16fca09411f8f520e3208dc5f9042104466988e8d027e3aea073cd931a1e341a06ac4ef0fae1f6c5b48fd8819f13ac2a887df0fc621e43ed8871255a41dc9b092b117860aec1e686550e6e209a060c1bb009e00cc2759051013e0474114938f0c0a18d4140852302e2494a05dc4a9218d02de38e928e80db12c403640ada4b61f8444687e30fb61f7c43c84eb24821f3439b80b720ed029e27585512722222c78088791e1218cc18f80ba812311ec3e3406d8fee21e43624043801635f201bc35321a100b67e38e65005613bc02a8551005a00d42b7863520c61f847f38fe102120d64a344035911a223c3f087db1fc20d647ed402d805613bc2a892cf11b24e5c445834b2469008693a88c6803b0354732400b803a152c005803500820c4441d92f501d20084016403580160074021831125ea1b64016400b8016055400584e926920072005d11b0ad2002c03e801d005a07d401a803713660c0c26990591cca449c088800b25ee3a7c6d9847f063a1bbc80f40358122044400e802d03ea152c2b4880b006a39940368102806b00742a5802d03ea0244088800b0c0a154445680350c8a18ac2cd8d9f1b661bbc9234091803a00b426980911e5e449c08880ac812300747d080a6806b02446c1400b9d12002c01a40ab9ffa1fca005c091003a00b40fa803713660c0c3028df123fe23b418d8eb70fda033c419810700160bec0db4035816a007401681f50c0a067c2a585690156202c081824101ce046c73b8d07006a0304089411b815634b42a8811102423aec37791890b5d044601681330039039e0488cf3024e3742060c6450c56166c924812f10d902ae05a80a7803a00b40fa86050ad242847f88102803b026c055811102360072046c2771b59007688d80c1015604440468041013600740f3811f01ce441c7438eb30a46149c294812b044e029c76e411f915a36b2060c0ab0222023404d801d115a03046d68e871a56446c0908eb28157023404d801d241613a47f480aa82370074060c0ed03ce42ea046c09b003a482c88d809b011a05e407690bb03ce0084088408d813605e488d8021011a04444568dae811b446c0108111033e090488d80910182046c73b8d07219a023408f411b833e015409b81251d6d03066ee8cf301823742007c11b001d04ee979909c825f2da40844125a19a047e43681099e0221e408f40c1920202be8668df0814f154409786ed029e1e948a4402d9c5e0424088854b008202bc016829d26c603a4053812519da030433b90a6824b3e9c0a3402d815e0424020802d0222152c0488dd123fe19dc0a384d10b360302057c1110212152c057853b1b5e152c41d80e91f3a06ec97b907304361fb43f7881110de1f6c74f92730482134c30580911bba33cc05686c302a102be016856900fa00b4088810904824bdc74f854b0ad202d483987ed0fde3c04408883310fa222c319867b015e040c73b939105de09d2057c041015e0c0c09241099cca0444100802d0a963e74744402d805a453c08840a7828a0442016c11125ee04ec0538e650c16024474f8109005a36f470d8d87037a08ec11a4109869209f2016c04f1cca12c40938109005a05d406082470fe21f643eb87db1b3e)) (q (ReplayFast.packedGroup 6 0x10c036802d211200ac00e856f1b3239940078fe1061201f2007c0710aa2034c277804300da00b4844802b003a15bc6cc8e651fc215c401a86ed0606029c027800b009212c46f78e870f2e127433b82eb1776508415783190516003c92c406d815a002c264800b0cee01b405390071d0d01b604f80a7001619dc054806d0dde132476e40a98086034c2778551027a37d204fc0a701a6002c02180c10cee033c6dd8e6500da1bb405490891fc206ec0ee809f06063a7c06a849d270a0bac1c38337066250446d6406d8086034c015804f09de002c024855109624b3c46d8571272e0b3c446888f06060abc3ed828b00d903569a68e868183010c069802b018243a4054c6ed001619dc02180d3009e13bc2a880a8819f13246f740c18086036c06940bf80564682053c0a7015b133c005407d80fa3a7a053c0d309de1544021804f001619dc6f881df242a236c3ef87e30dda029a054c7df0fc6029e43c87db1d424ab2046c6fd21e101f60c6812480e31324005406d801e01c201ac359069e41243f58f08805b010c02784ef0aa21f7c3f187e11e021f6c4468f091fb615c41a98bba803b010c7f084ef0aa25072005ceb701a613bc0218035016a02e4021803505fa06ec05a80d3005613bc053800b0aa215a407f802d111a2f2400e811c805b010c3f0925b1cde010c06984ef10de4ac42cd87e124b60c0c01a82fd024206ec015802d065637449dd809e806b034c277802d00861544036834902aa00d43ec887b179241dc9b09213255a39941e682bb0172055c07082d30182023201ac043006a1f84137925a80db00d406980430ad201f43f0806d24b501f627780430aa21f6443d8bc920ee4d8490992ad02ae0f3415d807d1d3e033c169926d011b0884416407d8aa2010c277888d0ae21f6483b8359015901b674f830b00f900d602180d3005600d41a48d1302261bb4036887710de1f745e490771cca0b3c554406d80da034c1a481550376010c01581130dda0c3c0168d1309de2f0ca238665270a023408e86350152038424e93fb1fba0a141c582dd0dfd02a62b48e6502b236ec6fa408d80da010c069802b0692044c3768155005a344c305905102ca37d473280e505d64fea036c0431a26034c19b806d10ee21bc3ee8bc920ee399416780e11fa101b6021802d1a260cdc2b380d3069205540dd802b02261bb418784ef0aa24ac42cd806d023a18d48db906b0cf6212c95680e110fe39943ee815c80db034c1a481550086344c016860b02ca128c7324035808600b4069804f09de15a403e8263015a0d6401a814720ee04740dd87910fb218d4316886f22f500de3329054805b0234097802d1d62048402180b51a263a1a016c12f09de02340218551235e00dc0dd81cd00da00b418780bf07c61f5c06a8108805b02340978037037602a42778551008646bc7328055016a029c005856901fe02fc01680e6817f0234097803701520542036c043011a04bc09f8036805b04dc016403789de010c84488db00da00dc7a240a989de154402182fd029e049c7808f0909de154402191af017e02a41a78142825f023405a80a7008604bc68a8d130086029c5b88d02825f02340538d17016a010c6898551008613ac17e814f03c6435c053812f0275049e275804310da222c9588613023902360998eb1008605142778133011a0d242a891af1cca01b40f181cd03be049c6cb8d8502a63602093c043011a0d240a2806d03be06ec2778551235e3994015804f0266002c070814d111e049c3ed83131fb601c418182cf02e24b6424e905b03d2147a0a6c0e1039a06ec2b78635027e127414282291c31049e046814509de154402191af1cca03841a4806d03c6013c099800b111a223c3f087db1fc23f6c18182cf024e0cdc7e892d880db010c015804f09de154484488db0fbe1f8c43c87db24264ab47ed807105760f340ab82d3104a230467085cd0e2a17dc0368680824f06ec0a284ef0266010c09383e31d2505160a28133811a0d240218033029a044c37681551a2604cc07080cf24b60bac18191a4826706ec27580331cca11b40998bc9061e07c20b2c88f0fb608d40aec25126c1055602180cf241d05360a680a71a510536046834901a602fc0a1c0430aa2050c35b80a909d6183c30992b110da21dc43c806d0fba484c956907726c2055c15d91c8825f055474f40d3814e34b2046ceb701a604bc0218569027e0232069c043241e029c069814d1a51034e05385690286034a0a6c1470299039e0c680e6825f04bc75b41519d66010c0ef8ddc825f04bc2b48151011a0556021803309d606ec05385510d6e07340a78e6506060cac43b87dd07c633d40a9c18d259105462b4808d09d6010c2b490d7019a360a05fc0bf0085053e9208613127104be0978eb6828b029c68c412f808613ac9b2859b025e3994a0a8569028a02320a6c0ad019d051e021920f0fc61f6c5db84eb009e3f6c1ac80ce828b010c27580a721ae33cc0a1c4eb0086483c3ef87e1111a1f8c43887db21fe054c9b2413b860e33ba097c5690d6e0232088d0d11f81039e0f181cd025d03761cf81fb2471029e05382e91eb6010c06e80a7814e010c2b480e702763e8408881bb028639dc03e84eb00663bf428e886f06060cac7374143822206ec17780e7027605540a380a68277039c02181110276) (ReplayFast.packedGroup 6 0x13dc7798f1b0d2e020a038c063012a01040a383490ad201c4082885f015901c604a806310be025427b904b012a13dc78d8041028e0d242b480af0082051c1a4809509ee4a1489b85d50bb2159403185bd0cee0bfc2e785d11e361a2434785691f9a02c419f81332186027c7e5831700e204743c58b5f16ae2d0457f888716c902c61d993c71fa60c5c1d382ac815f1a7c00b40ad869204fa04ac0411d6d01c60a88041028e01d405f8d7c808334b40208071009a1554278807524a101c6020834900e215a4066813d1b6101d61a4814e80e334b402085691aee0d241324051857e19a2004c791093e1c1432180db2189001e10d826b0fda46740048007102a0c02020ce8900e201040aa800b1d92051c0388041012a35f427880511be23f040ba81d10fc643fc3ed86650a020b7c03a405189e245740a8805124f622343f0886f025604d49074051a2ba18d42dd92650a021c1434792850be6174489184a5066601443e291d120bd025673282eb0946038404a40419b5e055c0388147015a0c4427891b300824bd46f88fa71c5d02b60ab831100e2055c732854b040202c204ac4a923f61c1408f407d87ca38b2038c07d015e002c03892e51d9101c603e80af028e02b40a68ed909e203242b280d7012a00fc8bf81ed00e103260648e64815b053403e80af115a051c76c80d7005e13c411688ff22fe0c444878f8305ce054474f80ad0dda48442b885a3111636f48468df480e3018c47f814100e2138427382c502fd02ee4558d86815f36bc76c807d028e02bc0a3804d09e239940d293471c5e2234447886f0fb602ec064cb311be102ee01f8fc4815f03b401784f10622243c4b580ae80fb051c278807d017602e48ae814c817701f4005915b1ae101f60ab81471afa3b6476f84f10aa646bc732800b1d9200bc27880632432032405d888d0fc221bc90784c10292166c03e84fe817702ec38b4157828e13c405c8d7c82ab152c29d4153837e42220a8c5531dbd051e0a38e88814f1be4053414f8ad21bb400b407d845a066403e4149839a077c6de41479f363ada0a1c30f20b502ee37680ba8283159403185d100e1047e08f90ea8207040ca2b40a5986a2dbc0528ad2827b1be400b4137801635c208ece6f06fd0006190855b0d760c1c0a088f30fda0002084c83f06bd040e8df9373259103e617789048003000478f40d58be603542f840e78322501a06dc7c708d61efa06ac58f0211029e345813c810f1f1c04387c480d331041a88c52803b14a400e40518f461f12009c0230025009624d848f01a9005e74480db00a20094769800b1d923adc32580cd1b5e01a404a820120b2152c69684f1005e24046bb922509863b7c2cd86650ac647e431691b70c021e34053801680d3002c7648d7d00d234b427889011aee01349588edf0b36495474f93e121de0b3c709408f8632420a02ec05d011d036e2648051804a3b4c0288ed9029e3adc0668daf00163b2406d8d2d09e2240491290cd0b36195c6f840db80164ebc7644051804a3b4c028800b1d9235f476c8d2d0056036c75b80cd09e236bc6bb89011dbe130c34591ca81b734b46be800b1d92036c6d7804d01f2050c6f88edf0d82485206dc4f71dc64a1478d868f0ca217447e68d5b21d6431404384be80d3002c02e8ec880a30094028805d80760bbc0734051811e009674481471da6052402e811d1cca36bc01281031a5a3c9c6f88175229e140475b8d7700d23b7c33290b0804b36bc2aa914b1dbe1bbc8a780251d6e3a7c25782ef26ea19bc9d380511c5d009632180250a5e036a08ec14d1da501760a481471da6053408e8e651d6e3b646d7863700ba34b401784f1100224049128813252637c42cd81b31c5d017631b805d22963b7c84c888d10de0bbc8ac9375026e37c20a7d0bd029b002c7644149819a3adc08ed11b028d020e04a85490aca13dc94a8ef300c6138c344928501061764339817d0baa1efc3b5811d02dd051e7448ed31cca35f40a48daf0202051c76c814d1d6e051469684f1120201349129389239a49bc86c859b27c218d41338df0828b002c0a28ec8829b002c27a8ec8828f15540058ec90c6e07640a38eb70066489c278921b1a5a1bbc8a58ede828f15540058ec9028e1bbc0a18ede829339940058ec91afa033475b8ee31dbe154c377814709ea3b620a3c00b1d9218dc0ec921b005641d469641458a0a483206dc50115e24b4c2e7868f0d123f4c3e3848f0936036a0a1c50d10be42ac34585630022173c35584cd243a41b209fc4f7073504f6349801c8277072c84441378cca4242099c50101a5044e2e784de8027004c089412f808a14aa093c55d07d1049618584ca802b00ec00a41219b463afa08ec76d0e4a16542c885ee8227165c084c16d0ba5039e02e85031e9503966ce8e4b0436386206dc50301a503562b1869301a744748bb83be819f004c9e540ab8d2602aa065c0cb17222d3c1a88b768197032c1aa8353168d032e5a1835d16dd030639f8f4e815b097c130838e81574e0488e907e8153019c00e40a78ac61a4433182950039027e03191ef21ce041203ec1fb029101968af806505e2384a038c8d7019501b602e8f92809f18dc10d8618809319942624043a1a643a201acfe7235637fa016c0ab11c900768e386e4801f00bc86d84c28017002c2a880d309de))) (q (q (ReplayFast.packedGroup 6 0x3e6c09e40038006004401980b509f6193c07480a8802300cc0018025011e004405a809b00390046019800300861c042b184fb00a61a2c85580650032004408983351eee3f7c8079197024e17743558745029500ce001915b027900968a58002803700946eb40038df2000a00bc09b06f6040c0b540038006144c073855f011e010c00d8017031a03d43278f9f0a4e14a485c909d0b62174c03d84ff1d6e483c3ef80331d91006e00180170036010a019d1c51a59006e289864f1f0e063402280dd0046035200bc0170006023c0218513013602d400d80fb2555006e2898039032219347c3944d01a9005e00180e7011e026c0218653002e024c752803300361f7c96c8fe1035e0282019c0030ca6157c02180b5004e000c00b8653011e039c02180931d4a02d4072809b0ab245e43f687e11a2e00ac7ca803506f5005e001808f0086005c32980e708da483c3ef8ec9003721e4780855f119214a4326855900aa3c2418c86e50dce19ec34687a509b6448c2e59046802f023c02180030066194c073855f013602d4175802726fa199400b859b098e42fc43b87e9006a0b8200bc30f073e01141558291019e3fe4097818122460cc424594208007005c04780b5000641a405f82150171000e0478043017e02d405c8215016a0bac05c84e9003603fc01980a50d0e06448ac81c30096016c02c81a9000644640829113043243948168ac123bd000e04d80710006444a052c0b50ab2048200dc2eb01360e7c187937d258e199400d829122b203f41c483352246050c94581bb0b3642fa03dc1e5044d009e087804503de0e7c964938b00f6009c2f180a4811f35f404780f101f1023e0a6813c810713b42ac802f21023e8c93387ef0cca0b3c43e80e10d5d010e75b8df1010603e40a68d7d011e194c05a804321ae13b40a28ec8808703e4041814d1afa023c0738653005e02d4743814500863b12047c14d0df601ac05a851301ce052476c80fb242a435c78e85830fbe13b429486351e023c8428d9079011e3b220a4c0b5017213b48ad8ec881d31c0495140e18cf60e8a046d01b1775020e0418d1701c2020c0a4808d16e2346a046c0e10106036c68280b5017213a467887010abe40cc69491050cca0232070c0e101d205362a2865e81d3020c67240e78abe1beca2140e181b6020e75b8149010603e407080e71bc62dc46e740e18292020c07c80e901c23b0c8828665263903a604180f901ce14549d480e9220a199484f40e996e23a12073c0b501721c0407b84e9059614a42af80e68107020c4408d7c81cf0bcc461819b030e4ef4a2e40e18a8614549cc4083827a039c074831105d21bf4857808302b501c603880e08293452c69641458c9e02a20a0c5450c9e03bc95740a98df6465c294855f0d1602a4029401d81f61bec2af868b00a615fc033801c826f021457d8137166904fe8658e8a826f05c412a812a826b086c7184133957e2ae41ae8abc82572c2c5ee824f166d020e1878082824f157c27e889a8247432c06b4071843601c208fc321060e09a2081c09b03b20dea04cc90b01fd00ee9bb82e90076145c3838f1080f707bc081401f83da01ea009c01f002501ee04c807a80cb1bf4032411d8a96049a08dd2cd20f50296293857a80170fdc120821b0382002c2a380a48007000c6a3410b8006042a082c0031c8503fe0018e9881f3000c76940f3800639c2076c0031d9d039e0018d7481c3000c72d40db8006348a06bc0031d4503260018eaa817f000c75640bb8006391a058c0031bb102be0018de8815b000c6e140a780063b5204ac0031a4d01de0018e8080eb000c70a40718006389a027c0031c3901060018de080530ba40794015800239d2005cabb17a90026a1786650159000e2b4804100120d2402e80710006026c3b28144800701042b480711a7636bc020803b00e20024257855500160bbc6be801525ee01d4073814d01f205c46f88ed90c6e47f42d181d5111a224c7f780771046187c001825d023600a200ac00900ea005474f804f0c6e3b62027c00908fe1554020803b0ae6224c411814d01f205c412e81db1db10056004807500820bbc00a820728d900560048e9f08fe01042b480711a760d240a6914b1be20d040e98edf06420c149f980a51c5e005c3de87b9013d002e020805d1cc9002674480410ad201c469d8daf00820ba400480bf002900260058071008200548a58edf0162242c0048e9e802b01c402085691a76002c6898ec88017029c020856900e234ec035800b1a6603a48c18311012a216c6d68da50c6e13ac9a9815b024607cc05d400b80820ba40058519002a013c0749353241a3792027c041026e514469f4015808200ec053800b019202bc28c8071009e35f40749183002a48340f98e208193010404a8d7c815f35ec07480ae81630104179856900e234ec05c84e9016102fea288df08163062c76c40af8a663b12053c0a70082017471e407180e23ada056cdf3220a3b6a04fc54b0c0a027a053c0a71cc9020e041838e802b03a48c183110029029e8348040813f07d4317409581d22262038c00b00e23b22002d2fb000a23ca041c49728a900160028f0a80e341d4020c14d1a5a025485e85690082051c1a4807101fe02546d7834909ee16ac33b85230a52029c1a4834106362b5c2468883045e2b62038c09500e2) (ReplayFast.packedGroup 6 0x3fd4005847f002e33dc7108e33009a4dc42ad83050dda00b200bc001001a001c7fa800b0c820fdc008801503ea443c302809f0ee645b42cd8107023a34746f28ecd025216642d7400b9bfe047472b4007833e0fdc008800d000200240058ec51dba01f40a083050ab61aec7308851000d002e18d800101e23fd405a8011068239940cf80b508fe002a00ac00d000247a4764400d800203c42a2800d01d6417474f80151fea03ac00a8efb0606145432085830dda3a2400b847f1cc9005e02a8559005900560048ed8801b34b402a800101e2002476c8e890022144c88d8ff525ee190476f80651d6e399474f800d0fe61fbc276847f0dda210c3ed836322120c0c94c400d8fde21f402a855909da1364910867b0b9600bc3f687ef10de1f6c885807302e20032005c305001500362f582cf0b3601243574009800203e400488a91a5900260048e2f01f2193400682410002151405a870311923a5c2978ec9002a37c48ab812c802b00fc0f6801f0165002602680f90c9a0034004855b0002151410d867d1be2011c75b85130e06020c74b8ec8801f1c0c35940098012004400080f901e23a2a004c011001a03e40008545002e002410c813526f246c2004c0090046003c00a84ed005e156400691791f323e8c85987ed0fde3ef40b9886f10fa231c2609221114616742e6400f802a1564004804d001a00bc276800f24ce01cc10e87d90fae21bc780887909823c241d192210b3a0c7c32a80210d01005e00a8009001a005c8ab80238002446c0214017802237ca00ac0111d9603e44448000801300440048d2e801b000473280f901de48aa004c001115203e2002c0670d1e1982000c0011af9000e27684c2800300040088015014e000c8348017002a03b4002800305d200540049451015d0016011800d0ab600540048041009e39940c883290d764b240858004804700540048023015e06440ec800d00060ba42ad801506521aec8b380050fda0c0c18487e101fe483c1cf92c9258e06ac03a402380aa003400b855b002a00240568dff03220ca496480ff020a0c2486480bc801b1aec02e8023001a3992011c01501da005e00a8017051e026400a828f01fe000c1749451005244647d080d700ea02ec83987ed0fc200c200bc025002b014c001ce89000607f400a4003802a12ec0018ede802b005400b80470069005600a8022802f002402e8027016203cc00b80ba804f017404d80b50202002401e80ae8047004405380111d72004400480471be5005e00b81bf03b201d488c80c8802f02d404d805d020201b4091400180023a2407c8653002e38bc01b8033004603e405a8d2d006e1374764855d006a1c1c013403781f200d40238eb6806b00246f8402392163a7a000c0010065005e6968033002e435409d8e9e802f34b401990d501f2008c32980170012371c0a98d2c802f07140118d2d00563f9c07c8035002e4a1c1018e5e802f03e401a8047004634b4015819f0ca6005c04e40359a5a00ac7f38036804734b40158fe7006a008c01bc0091bdd008e0198d2d00563f9c01a804b0fda21bc01d80f9008e3acc0c68d2d1fc20c0ca0a80dd0b36008c01b807e809716bc742403b806a34b40158fe7033e03e404d80b501f608dc01d804700964a1c0df80a3060e39ca025ce4926b638e201dc19f0012026c6e2820f055100d601a80b50136016a01ac2f701f2141c01980091ba207f46ee40318396483c05f4025815e0026004804b1a59002601d8fc10fbe3c0483d8025002200d407c8009288a3b6a004c025002200ec0ba804d00623f043f187db00de0b3c07c803509f60464305864d0e123a5c2a080091d71009607c8025016a026c02588b080cb3a242d78ede809700d48a58edf006a03e40408eb701f200d49bb81fd1d1100ee0128e64806b004401280351cce00d403280f9009600ec01280b500e2394c26e85091c9101c608d803a80cb009405a809b007601ac02dc0fb00b348ac07c404b8ab600ec07c80590a12047c0254059807600d407c8025016a142472b84dd1c99012e07c8543007601ac01a8025013602d471b80fb1c6a144c32084ed058e023201dc025006a33fc025803500760164012805b1c9a38f4183808880b700440128e3f16e2393a02cc0251f42398490a87df1e02459c0ef8011004a432c71f403b81f2004401d404b804a395401ac035008b142407c4035808a00d4021c0031d7100d602180030096011407c8ea900a600d4688405381ee2462025c05b00a6012c018806500b23a12032d1cf2355016e02980011cf9014e0088ecb0022074409f404b8022011407c8053009601642838ea680b30c84088404b8096011475c404b81f2009404d80b50095014e02280f9004a026c05a8e7500973e8445840458096011473e804b008a3f043ef8f010976000c8b38e8a8097012c44f84bb000603e401d8d2c80973f043ef8f010976000c07c865d0076346a022c31b03fa3f043ef8f010976000c7848eca80870ca408840358652156c8969078804b03e401a8025006500d63298e888067004476f4025804a0c1c02689e51e3d009601280f50066142468c403380ba00cc32980da8067017468281fd0976000c019805d012900ce07a8d2e804b017406d401d86164aca00cc47f024a00641af86cf21c100661af86c706c90046001885d0006)) (q (ReplayFast.packedGroup 6 0x1f9c3f2884310420004404859b217e199435a82cf003a006418c8e2f00ae019c02883d921890006000800702e2095c10c804f159e021a006c0f9000a13ec02e848f09360092005c0451d6d00260218d7c800f008c07c400181f21c0c3268009003e0464034847b001a009c23f800103261f143e38763000e0d54005800f07aa004412a8c95152231da008cb1f15222c6a005c009003e0034013800706ba0d6c326847b00021f1c3e28763032601a423f811900160044129824d002e005457e8013007900561ea8a910029005e587802d15390056583802d152d0046005800903260ecc034847f0232006c59583d515222c82005c3b300d211fc004811904aa092400d83d5001600b45f28a9117b1002e57a8a9115b5001e0048001032601a43268007001609541248032801701a45948a9b049a00b458640078c9a11ec00087c70f8a1d8c004819300d2007c006802708fe0464007802907aa09545918a911659000623d800708f6002400b8001006e01a400f800d004e11fc326800b02321d8c0088477002a00d41ad8355005e325461e8a91053e31da017c009023201a412a802f18862c545488139186500d60048119002a01a423f800b005209540178035069a326c58e8a91027231e201ac11918da2c645488139188d00be02d824108864114109802f0a26045a014c06908fe33446498a91069a329414f8c64802b01a400a829f005200d41298c93069a319201acb77069a2d8a014c06906b60d545ab825318790056034847f002a0d540148a91192a094c5bc4029807201a200ac069002a2a44652825316fd005601f8068802300dc3b1847b0012005c0008069003e0034013847f0c9a04640118241009e0124289805f002a00440148443006a0d5401d8c1d007f2f041298cd0807701a45ed824516fd00d60348035152200e663b825316d500d60348bd7048a2de2014c06908fe4fe41aa8c43152230ca000c0232456001c289804d005a000200bc0370012007c006802708f6193403487c50ec6003c23a801b04a6093412a8035005200b401d8039002d00a60348253049a00d4004847b026600a40268039807e0b0c891403588f620e40168b3906ba2cba009c05b0071003e02d80690012007c00680270c9a11ec00982530196003c01a8039888641149aa400f86ae003a014c06904aa093401440378c9a0242014cb0d06ba2c1200fc0310051006e00d801f06ba00ce579802d17c5007e5e7802d1591006e004806908f6092412280472246012c161803f16960d745d6401380260d741aa8c028027324c1a88c24801f0d341ad8c04801b1934004847b09f601b403185cf00b61f143e380870ec6015c23b91d10156006c9d58794801311ec381864d000e1f1c3b1800900aa4744a0180568013016c034806508f6001c32687030f8e144c284824100260034060858f0be2002486283bb076600e2004c05b0c9a144c0098509001a11ec00387030f8e03042c785f12456008c03482410f4a002494d8aa1003e0584030400980b61424009800d08f6001c32687030f8e03042c9806900ca010c00787630a26017c013852704820022009c06900ca010c23d80072456003c32687030f8e1d8c289805f004e149c12088090bd24a3c0b180130e464a6c004c0091dde00dc00a8033085a00d2034c0f900e6399202fc05b0f2a3cc405b405d80ba173c326870300be375a032c031245500de0658443002a00d601a806906ba06e201acbf917d20d545f64029806a00a2019c05b03762ed2014c037006600a202dc4c900b601942a180be80cb003c05f405b80e2016a02fc68900bd014e1838114808f2c9c594835d1625010e03b8046802b00540218047a23601ba021c0150606019200acd7d060e0102008c44107320e7c01c8010800311d4000810d0029007e23a804d005a0f74000815f002b007c00a86df0d5500f658c8b1706ba2c4201cc06b033900a60148d2c806f064469640358a2e34b2019c0391a5900c601a8d2c80330c2c00c401b80a6006a012c02501a5001e3268006805300cc0454027804e01d2001c6650005009e01e803100f2009c01b80470086051c8d687e30fb641dc16784ed03b243fc33293550079009e01e8027005101e6038803c80ef009c9154075a45600f202ac4fd00a901ce018922a80e3150c007401d88fe0c1c084801c80df016c05f400f80462322000c00f000101b60da80008017002c000406795ca0002032cff30001018e03c8000803f007c80b40618cd2000202fcf1b00010176942800080b7000400f80cc80af417c0004055a58a0002029d2b5000101461198000802b00540bd404f81a20002026c0c30001012e03080008093017c0004047803e3a1a021c01f1c79010600f8e88807f0054098403d803e01da01dc0c7000100de00f8e7c806b037c000403380ae0002018c0e3000100be1188000805b03140004029803e357a013c0d9000100962b2800080471584000402180c6000200fc0f92882000200bca9b15320d7454a4015812e0002008c137010a04ac12882531611003e02883be801b1c8c9544001800236ba005c56101b215142c040098a26003a003c7030f89000607c800d000203c42a28007112239fa003c009000e3a7a004c00100124bdc76c4007801a00042a28009000e22447624007800e004400a800d0002) (q (ReplayFast.packedGroup 1 0xac029935b059e1f8c9aa88710005000676480f900aa003476f805b01f2001474f8009001601cc236806d09f600840208e651db2483c32687032456) (ReplayFast.packedGroup 0 0x2c8001006203e2000c0090002002c07c84d3004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30568 : (runProg 6 (evenMask 217) (s30568,get4 s30568 0) p30568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h54 h82 h85 h108 h111 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6677 u47 47) u54 54) u111 111) u118 118)
  have u89 := (R (R (R (R Z6678 u47 47) u54 54) u111 111) u118 118)
  have u59 := (R (R (R (R Z6679 u47 47) u54 54) u111 111) u118 118)
  have u123 := (R (R (R (R Z6680 u47 47) u54 54) u111 111) u118 118)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z712,(R Z4412 u124 124),Z712,Z712⟩,⟨Z1505,Z5331,Z1505,Z1505⟩,⟨(R u101 Z2307 101),(R (R Z7304 u54 54) u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z184,Z3656,Z184,Z184⟩,⟨Z825,(R Z4700 u124 124),Z825,Z825⟩,⟨(R Z1628 u64 64),Z5528,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7662 u47 47) u111 111),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨Z403,Z3882,Z403,Z403⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4910,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6821,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2895⟩,⟨⟨(R u108 Z595 108),Z4162,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1246,Z5129,Z1246,Z1246⟩,⟨Z2061,Z7043,Z2061,Z2061⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z745,Z4484,Z745,Z745⟩,⟨Z1528,Z5389,Z1528,Z1528⟩,⟨Z2367,(R (R Z7367 u54 54) u118 118),Z2367,Z2367⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3719,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z922 82),(R Z4752 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u128 Z1648 128),Z5596,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2683 116),(R (R Z7730 u54 54) u118 118),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z471,(R Z4000 u8 8),Z471,Z471⟩,⟨Z1158,Z4984,Z1158,Z1158⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6857,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨Z621,Z4216,Z621,Z621⟩,⟨(R u82 Z1351 82),(R Z5162 u124 124),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2134,Z7139,Z2134,Z2134⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3547,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z777,Z4552,Z777,Z777⟩,⟨Z1545,Z5427,Z1545,Z1545⟩,⟨(R u108 Z2472 108),Z7434,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z331,Z3784,Z331,Z331⟩,⟨(R u91 Z971 91),(R (R Z4781 u8 8) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),(R Z5808 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2740 101),(R (R Z7773 u54 54) u118 118),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z501,(R Z4048 u8 8),Z501,Z501⟩,⟨(R Z1197 u85 85),Z5073,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1932 101),Z6917,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z674,Z4276,Z674,Z674⟩,⟨(R u27 Z1395 27),(R Z5187 u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2159 108),Z7192,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z806,Z4620,Z806,Z806⟩,⟨(R u27 Z1571 27),Z5484,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R (R Z7476 u54 54) u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z387,Z3859,Z387,Z387⟩,⟨(R u116 (R u82 Z1019 82) 116),(R (R Z4846 u8 8) u124 124),(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1813,Z6722,Z1813,Z1813⟩,Z2853⟩,⟨⟨(R u91 Z544 91),Z4124,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z5097,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1988 101),(R (R Z6979 u54 54) u118 118),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z3124 57)⟩,⟨⟨Z690,Z4344,Z690,Z690⟩,⟨Z1447,(R Z5282 u124 124),Z1447,Z1447⟩,⟨(R u108 Z2260 108),Z7257,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3436,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z716,Z4432,Z716,Z716⟩,⟨Z1509,Z5341,Z1509,Z1509⟩,⟨(R u101 Z2322 101),Z7337,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z188,Z3670,Z188,Z188⟩,⟨Z829,Z4716,Z829,Z829⟩,⟨(R Z1632 u64 64),Z5550,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2623 116),(R (R (R (R Z7679 u47 47) u54 54) u111 111) u118 118),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1103 21),Z4926,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u116 Z1856 116),Z6827,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u128 Z2905 128)⟩,⟨⟨Z602,Z4174,Z602,Z602⟩,⟨Z1250,Z5136,Z1250,Z1250⟩,⟨(R u57 Z2070 57),Z7076,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z752,(R Z4504 u124 124),Z752,Z752⟩,⟨Z1532,Z5406,Z1532,Z1532⟩,⟨Z2376,(R (R Z7374 u54 54) u118 118),Z2376,Z2376⟩⟩,⟨⟨Z293,Z3743,Z293,Z293⟩,⟨(R u82 Z929 82),(R Z4758 u8 8),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u128 Z1652 128),Z5676,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u116 Z2692 116),Z7739,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z481,(R Z4012 u8 8),Z481,Z481⟩,⟨(R u21 Z1164 21),Z5038,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1892 101),(R (R Z6869 u47 47) u111 111),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z643 u5 5),Z4236,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1363 27),Z5170,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2140 u44 44),(R (R Z7149 u54 54) u118 118),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3566,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z783,Z4568,Z783,Z783⟩,⟨Z1549,Z5445,Z1549,Z1549⟩,⟨Z2476,Z7447,Z2476,Z2476⟩⟩,⟨⟨Z347,Z3818,Z347,Z347⟩,⟨(R u91 Z980 91),(R Z4792 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1759,(R Z5814 u124 124),Z1759,Z1759⟩,⟨Z2811,(R (R (R (R Z7788 u47 47) u54 54) u111 111) u118 118),Z2811,Z2811⟩⟩,⟨⟨Z508,Z4072,Z508,Z508⟩,⟨Z1201,Z5079,Z1201,Z1201⟩,⟨(R u101 Z1938 101),Z6926,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z2998 u124 124)⟩,⟨⟨Z678,Z4298,Z678,Z678⟩,⟨(R u27 Z1400 27),(R Z5191 u124 124),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2168,(R (R Z7199 u54 54) u118 118),Z2168,Z2168⟩,Z3317⟩⟩,⟨⟨⟨Z139,Z3619,Z139,Z139⟩,⟨Z813,Z4644,Z813,Z813⟩,⟨(R u91 Z1585 91),Z5492,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2564 u18 18) u52 52) u54 54),(R (R Z7486 u54 54) u118 118),(R (R (R Z2564 u18 18) u52 52) u54 54),(R (R (R Z2564 u18 18) u52 52) u54 54)⟩⟩,⟨⟨Z391,Z3863,Z391,Z391⟩,⟨(R u82 Z1027 82),(R Z4861 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1818,Z6742,Z1818,Z1818⟩,Z2857⟩,⟨⟨(R u91 Z555 91),Z4132,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1230,Z5101,Z1230,Z1230⟩,⟨Z2011,Z6995,Z2011,Z2011⟩,(R u121 Z3138 121)⟩,⟨⟨Z700,(R Z4360 u124 124),Z700,Z700⟩,⟨Z1476,Z5313,Z1476,Z1476⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z7267 u47 47) u111 111),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z720,Z4452,Z720,Z720⟩,⟨Z1513,Z5357,Z1513,Z1513⟩,⟨Z2341,Z7347,Z2341,Z2341⟩⟩,⟨⟨Z192,Z3694,Z192,Z192⟩,⟨(R u82 (R u65 Z859 65) 82),Z4730,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1640,Z5566,Z1640,Z1640⟩,⟨Z2632,(R (R Z7694 u54 54) u118 118),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z441 65),(R Z3980 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u82 Z1133 82),Z4937,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u116 Z1860 116),Z6839,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u108 Z606 108),Z4184,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1307,Z5144,Z1307,Z1307⟩,⟨(R u121 Z2096 121),(R (R Z7113 u47 47) u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z761,Z4520,Z761,Z761⟩,⟨Z1537,Z5417,Z1537,Z1537⟩,⟨Z2380,(R (R Z7390 u47 47) u111 111),Z2380,Z2380⟩⟩,⟨⟨Z297,Z3760,Z297,Z297⟩,⟨(R u82 Z933 82),(R Z4764 u8 8),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5690 u124 124),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7754 u47 47) u111 111),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z486,(R Z4024 u8 8),Z486,Z486⟩,⟨Z1181,Z5059,Z1181,Z1181⟩,⟨(R u101 Z1896 101),(R (R Z6881 u54 54) u118 118),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z665,Z4252,Z665,Z665⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5176,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2147 108),(R (R Z7165 u47 47) u111 111),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z790,Z4584,Z790,Z790⟩,⟨(R u27 Z1554 27),Z5453,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7453,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨Z352,Z3826,Z352,Z352⟩,⟨Z995,(R Z4814 u8 8),Z995,Z995⟩,⟨Z1763,(R Z5847 u124 124),Z1763,Z1763⟩,⟨Z2819,(R (R Z7805 u54 54) u118 118),Z2819,Z2819⟩⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,⟨Z1206,(R Z5085 u124 124),Z1206,Z1206⟩,⟨(R u37 Z1959 37),Z6936,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z682,Z4312,Z682,Z682⟩,⟨(R u27 Z1404 27),(R Z5205 u124 124),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2205 108),(R (R Z7235 u54 54) u118 118),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3337⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3635,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z817,(R Z4664 u124 124),Z817,Z817⟩,⟨(R u91 Z1592 91),Z5505,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2577 82),Z7644,(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨Z395,Z3873,Z395,Z395⟩,⟨(R u116 Z1033 116),(R Z4874 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1831,(R (R Z6759 u47 47) u111 111),Z1831,Z1831⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z565,Z4142,Z565,Z565⟩,⟨Z1236,Z5106,Z1236,Z1236⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7004 u47 47) u111 111),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨Z704,Z4376,Z704,Z704⟩,⟨(R Z1496 u89 89),Z5318,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R (R u108 Z2274 108) u124 124),(R (R (R (R Z7284 u47 47) u54 54) u111 111) u118 118),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z4468,Z724,Z724⟩,⟨Z1519,Z5385,Z1519,Z1519⟩,⟨(R Z2351 u38 38),(R (R Z7357 u47 47) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3712,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z913 82),(R Z4740 u8 8),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1644,Z5575,Z1644,Z1644⟩,⟨(R u116 Z2676 116),(R (R Z7707 u47 47) u111 111),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z459,(R Z3990 u8 8),Z459,Z459⟩,⟨Z1148,Z4962,Z1148,Z1148⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6845 u54 54) u118 118),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u108 Z610 108),Z4200,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u82 Z1344 82),Z5155,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2112,(R (R Z7123 u47 47) u111 111),Z2112,Z2112⟩,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z773 u111 111),Z4536,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1541,Z5422,Z1541,Z1541⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7428,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3775,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z941 27),(R Z4768 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5703,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),(R (R Z7761 u47 47) u111 111),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z497,(R (R Z4038 u8 8) u124 124),Z497,Z497⟩,⟨Z1193,Z5069,Z1193,Z1193⟩,⟨(R u101 Z1901 101),Z6906,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z670,Z4260,Z670,Z670⟩,⟨(R u91 Z1387 91),Z5181,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2155 108),Z7178,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z799 u8 8),Z4604,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1564 27),Z5477,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2499 57),Z7462,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z383,Z3835,Z383,Z383⟩,⟨(R Z1014 u52 52),(R (R Z4823 u8 8) u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1788,(R Z5870 u124 124),Z1788,Z1788⟩,⟨Z2832,(R (R (R (R Z7834 u47 47) u54 54) u111 111) u118 118),Z2832,Z2832⟩⟩,⟨⟨(R u27 Z528 27),Z4108,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1214,Z5090,Z1214,Z1214⟩,⟨(R u37 Z1971 37),(R (R Z6943 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3111 57)⟩,⟨⟨Z686,Z4328,Z686,Z686⟩,⟨(R u91 Z1425 91),Z5240,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2253 108),Z7249,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3352⟩⟩,⟨⟨⟨Z172,Z3642,Z172,Z172⟩,⟨Z821,Z4680,Z821,Z821⟩,⟨Z1603,Z5517,Z1603,Z1603⟩,⟨(R u82 Z2587 82),Z7652,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨Z399,Z3877,Z399,Z399⟩,⟨(R u21 Z1044 21),(R (R Z4901 u8 8) u124 124),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1848,Z6783,Z1848,Z1848⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨Z582,Z4152,Z582,Z582⟩,⟨Z1241,(R Z5112 u124 124),Z1241,Z1241⟩,⟨Z2057,(R (R Z7022 u47 47) u111 111),Z2057,Z2057⟩,Z3168⟩,⟨⟨Z708,Z4396,Z708,Z708⟩,⟨Z1501,Z5323,Z1501,Z1501⟩,⟨(R u37 Z2284 37),Z7297,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3407⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z713,Z4416,Z713,Z713⟩,⟨Z1506,Z5333,Z1506,Z1506⟩,⟨(R u101 Z2310 101),Z7332,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z185,Z3661,Z185,Z185⟩,⟨Z826,Z4704,Z826,Z826⟩,⟨(R Z1629 u64 64),(R Z5529 u124 124),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7664 u54 54) u118 118),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z404,Z3883,Z404,Z404⟩,⟨Z1095,Z4914,Z1095,Z1095⟩,⟨(R u108 Z1853 108),Z6823,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z596,Z4164,Z596,Z596⟩,⟨Z1247,Z5131,Z1247,Z1247⟩,⟨Z2062,(R (R Z7050 u54 54) u118 118),Z2062,Z2062⟩,(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z747 u47 47),Z4488,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1529,Z5397,Z1529,Z1529⟩,⟨Z2368,Z7368,Z2368,Z2368⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3722,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u82 Z924 82),(R Z4754 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1649,Z5602,Z1649,Z1649⟩,⟨(R u116 Z2685 116),Z7733,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z472,(R Z4002 u8 8),Z472,Z472⟩,⟨(R u21 Z1160 21),Z4987,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1889 101),(R (R Z6858 u47 47) u111 111),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z639 u5 5),Z4220,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1352,Z5163,Z1352,Z1352⟩,⟨Z2135,(R (R Z7140 u47 47) u111 111),Z2135,Z2135⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z778,Z4556,Z778,Z778⟩,⟨Z1546,(R Z5428 u124 124),Z1546,Z1546⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7438,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨Z332,Z3786,Z332,Z332⟩,⟨(R u91 Z973 91),(R Z4784 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),(R Z5811 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2806,(R (R Z7782 u47 47) u111 111),Z2806,Z2806⟩⟩,⟨⟨Z504,Z4052,Z504,Z504⟩,⟨(R Z1198 u85 85),Z5074,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1933 101),Z6920,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z675,Z4280,Z675,Z675⟩,⟨(R u27 Z1397 27),Z5188,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2160,Z7194,Z2160,Z2160⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z808,Z4624,Z808,Z808⟩,⟨(R u27 Z1572 27),Z5488,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z7477,Z2537,Z2537⟩⟩,⟨⟨Z388,Z3860,Z388,Z388⟩,⟨(R u116 Z1022 116),(R Z4847 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1814,Z6723,Z1814,Z1814⟩,Z2854⟩,⟨⟨(R u91 Z548 91),Z4126,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1225 u8 8),Z5098,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1996 101),Z6983,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z691,Z4348,Z691,Z691⟩,⟨(R u21 Z1449 21),Z5294,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2262 108),(R (R Z7260 u47 47) u111 111),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z717,Z4436,Z717,Z717⟩,⟨Z1510,Z5353,Z1510,Z1510⟩,⟨Z2329,(R (R Z7338 u47 47) u111 111),Z2329,Z2329⟩⟩,⟨⟨Z189,Z3689,Z189,Z189⟩,⟨Z830,Z4720,Z830,Z830⟩,⟨Z1634,(R Z5556 u124 124),Z1634,Z1634⟩,⟨(R u116 Z2626 116),(R (R Z7680 u47 47) u111 111),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z429 u25 25),(R Z3974 u8 8),(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1109,Z4930,Z1109,Z1109⟩,⟨Z1857,Z6830,Z1857,Z1857⟩,(R u57 Z2915 57)⟩,⟨⟨Z603,Z4176,Z603,Z603⟩,⟨Z1251,Z5137,Z1251,Z1251⟩,⟨(R u57 Z2074 57),(R (R Z7077 u47 47) u111 111),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z753,Z4508,Z753,Z753⟩,⟨Z1534,Z5410,Z1534,Z1534⟩,⟨Z2377,(R (R Z7383 u47 47) u111 111),Z2377,Z2377⟩⟩,⟨⟨Z294,Z3746,Z294,Z294⟩,⟨(R u82 Z930 82),(R Z4759 u8 8),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1653,(R Z5677 u124 124),Z1653,Z1653⟩,⟨(R (R u116 Z2694 116) u124 124),Z7742,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z482,(R Z4016 u8 8),Z482,Z482⟩,⟨Z1167,(R Z5039 u124 124),Z1167,Z1167⟩,⟨(R u101 Z1893 101),(R (R Z6871 u54 54) u118 118),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z647,Z4240,Z647,Z647⟩,⟨(R u27 Z1364 27),Z5171,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2143 u44 44),(R (R Z7158 u47 47) u111 111),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z784,Z4572,Z784,Z784⟩,⟨Z1551,Z5450,Z1551,Z1551⟩,⟨(R u128 Z2477 128),(R (R Z7448 u47 47) u111 111),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z348,Z3820,Z348,Z348⟩,⟨(R u91 Z982 91),(R Z4799 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1760,(R Z5815 u124 124),Z1760,Z1760⟩,⟨Z2813,(R (R Z7789 u47 47) u111 111),Z2813,Z2813⟩⟩,⟨⟨Z509,Z4076,Z509,Z509⟩,⟨Z1202,Z5081,Z1202,Z1202⟩,⟨(R u101 Z1940 101),(R (R Z6927 u47 47) u111 111),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z679,Z4300,Z679,Z679⟩,⟨(R u27 Z1401 27),Z5192,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2170,Z7200,Z2170,Z2170⟩,Z3319⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z814,Z4652,Z814,Z814⟩,⟨(R u91 Z1586 91),(R Z5496 u124 124),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2567 u18 18) u52 52) u54 54),Z7637,(R (R (R Z2567 u18 18) u52 52) u54 54),(R (R (R Z2567 u18 18) u52 52) u54 54)⟩⟩,⟨⟨Z392,Z3864,Z392,Z392⟩,⟨(R u116 (R u82 Z1028 82) 116),(R Z4864 u8 8),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z1819,(R (R Z6743 u47 47) u111 111),Z1819,Z1819⟩,Z2858⟩,⟨⟨(R u91 Z557 91),Z4134,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1232,Z5102,Z1232,Z1232⟩,⟨Z2016,(R (R Z6996 u47 47) u111 111),Z2016,Z2016⟩,(R u121 Z3142 121)⟩,⟨⟨Z701,Z4364,Z701,Z701⟩,⟨Z1483,Z5315,Z1483,Z1483⟩,⟨(R u108 Z2271 108),(R (R Z7269 u54 54) u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z721,Z4456,Z721,Z721⟩,⟨Z1515,(R Z5360 u124 124),Z1515,Z1515⟩,⟨Z2342,(R (R Z7350 u54 54) u118 118),Z2342,Z2342⟩⟩,⟨⟨Z193,Z3696,Z193,Z193⟩,⟨(R u82 (R u65 Z866 65) 82),Z4732,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u128 Z1641 128),Z5568,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2639,Z7695,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z443 65),(R Z3982 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1135,Z4945,Z1135,Z1135⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6840,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u108 Z607 108),Z4188,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1329 u18 18) u25 25),Z5148,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u121 Z2100 121),(R (R Z7115 u54 54) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z764,Z4524,Z764,Z764⟩,⟨Z1538,Z5418,Z1538,Z1538⟩,⟨Z2381,(R (R Z7395 u54 54) u118 118),Z2381,Z2381⟩⟩,⟨⟨Z298,Z3761,Z298,Z298⟩,⟨(R u82 Z934 82),(R (R Z4765 u8 8) u124 124),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5699 u124 124),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R u116 Z2698 116) u124 124),(R (R Z7756 u54 54) u118 118),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z488,(R Z4028 u8 8),Z488,Z488⟩,⟨Z1182,Z5061,Z1182,Z1182⟩,⟨(R u101 Z1897 101),(R (R Z6898 u54 54) u118 118),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z666,Z4254,Z666,Z666⟩,⟨(R u91 Z1379 91),Z5177,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2148,(R (R Z7170 u54 54) u118 118),Z2148,Z2148⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z793,Z4588,Z793,Z793⟩,⟨(R u27 Z1558 27),Z5460,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u128 Z2481 128),Z7455,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z380,Z3828,Z380,Z380⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z4815 u8 8),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1765,(R Z5866 u124 124),Z1765,Z1765⟩,⟨Z2824,(R (R (R (R Z7809 u47 47) u54 54) u111 111) u118 118),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z515 27),Z4096,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1208,Z5086,Z1208,Z1208⟩,⟨(R u37 Z1961 37),Z6937,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3105⟩,⟨⟨Z683,Z4314,Z683,Z683⟩,⟨(R u91 Z1421 91),Z5206,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2222 u111 111) u123 123),Z7239,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩,Z3339⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3637,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z818,Z4668,Z818,Z818⟩,⟨(R u91 Z1596 91),(R Z5507 u124 124),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2581 116),Z7646,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z396,Z3874,Z396,Z396⟩,⟨(R u116 Z1034 116),(R Z4885 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6761 u54 54) u118 118),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z570,Z4144,Z570,Z570⟩,⟨Z1237,Z5108,Z1237,Z1237⟩,⟨(R (R Z2035 u8 8) u38 38),Z7010,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z705,Z4380,Z705,Z705⟩,⟨(R (R Z1498 u85 85) u89 89),Z5319,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R (R u108 Z2275 108) u124 124),(R (R Z7285 u47 47) u111 111),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z726,Z4472,Z726,Z726⟩,⟨Z1520,Z5386,Z1520,Z1520⟩,⟨(R Z2353 u38 38),(R (R Z7359 u54 54) u118 118),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z247,Z3713,Z247,Z247⟩,⟨(R u82 Z914 82),(R Z4747 u8 8),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u128 Z1645 128),(R Z5581 u124 124),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2677 116),(R (R Z7720 u54 54) u118 118),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z460,(R Z3992 u8 8),Z460,Z460⟩,⟨(R u21 Z1151 21),Z4966,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1879 37),(R (R Z6851 u47 47) u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u108 Z611 108),Z4204,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1345,Z5158,Z1345,Z1345⟩,⟨Z2117,(R (R Z7125 u54 54) u118 118),Z2117,Z2117⟩,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3540,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z774 u111 111),Z4540,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1542,Z5423,Z1542,Z1542⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R Z7429 u47 47) u111 111),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3776,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z945 27),(R Z4770 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,(R Z5705 u124 124),Z1712,Z1712⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7766 u54 54) u118 118),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z498,(R (R Z4040 u8 8) u124 124),Z498,Z498⟩,⟨Z1194,(R Z5070 u124 124),Z1194,Z1194⟩,⟨(R u101 Z1902 101),Z6909,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z671,Z4264,Z671,Z671⟩,⟨(R u91 Z1388 91),Z5182,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2156 108),Z7182,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z801 u8 8),Z4608,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5478 u124 124),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),(R (R Z7463 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z384,Z3839,Z384,Z384⟩,⟨(R (R Z1015 u18 18) u52 52),(R Z4831 u8 8),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1791,Z5871,Z1791,Z1791⟩,⟨Z2839,(R (R Z7835 u47 47) u111 111),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z529 27),(R Z4112 u124 124),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1216,Z5093,Z1216,Z1216⟩,⟨(R u37 Z1974 37),Z6971,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z687,Z4332,Z687,Z687⟩,⟨(R u91 Z1426 91),Z5243,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2254 108),Z7251,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3353⟩⟩,⟨⟨⟨Z175,Z3644,Z175,Z175⟩,⟨Z822,(R Z4684 u124 124),Z822,Z822⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨Z2594,Z7654,Z2594,Z2594⟩⟩,⟨⟨Z400,Z3879,Z400,Z400⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4904,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z1849 108),Z6787,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u116 Z2891 116)⟩,⟨⟨(R Z588 u44 44),Z4154,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1242,Z5113,Z1242,Z1242⟩,⟨Z2058,(R (R Z7024 u54 54) u118 118),Z2058,Z2058⟩,Z3177⟩,⟨⟨Z709,Z4400,Z709,Z709⟩,⟨Z1502,(R Z5324 u124 124),Z1502,Z1502⟩,⟨(R u37 Z2285 37),Z7299,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z714,Z4424,Z714,Z714⟩,⟨Z1507,Z5336,Z1507,Z1507⟩,⟨(R u101 Z2311 101),Z7333,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z186,Z3663,Z186,Z186⟩,⟨Z827,(R Z4710 u124 124),Z827,Z827⟩,⟨(R Z1630 u64 64),Z5530,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7673 u47 47) u111 111),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨Z405,Z3884,Z405,Z405⟩,⟨(R u21 Z1097 21),Z4921,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u116 Z1854 116),(R (R Z6824 u47 47) u111 111),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u108 Z598 108),Z4168,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1248,Z5132,Z1248,Z1248⟩,⟨Z2063,Z7058,Z2063,Z2063⟩,(R (R Z3184 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z748 u47 47),Z4492,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1530,Z5399,Z1530,Z1530⟩,⟨Z2371,Z7371,Z2371,Z2371⟩⟩,⟨⟨Z287,Z3724,Z287,Z287⟩,⟨(R u82 Z925 82),(R Z4756 u8 8),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u128 Z1650 128),Z5634,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2686 116),(R (R Z7736 u47 47) u111 111),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z475,(R Z4004 u8 8),Z475,Z475⟩,⟨(R u21 Z1162 21),(R Z4988 u124 124),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1890 101),(R (R Z6860 u54 54) u118 118),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z640 u5 5),Z4228,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u82 Z1353 82),Z5164,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2137,(R (R Z7142 u54 54) u118 118),Z2137,Z2137⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3563,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z780,Z4560,Z780,Z780⟩,⟨Z1547,Z5429,Z1547,Z1547⟩,⟨(R u108 Z2474 108),(R (R Z7441 u54 54) u118 118),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z334,Z3787,Z334,Z334⟩,⟨(R u91 Z977 91),(R Z4787 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1736,Z5812,Z1736,Z1736⟩,⟨Z2807,(R (R Z7784 u54 54) u118 118),Z2807,Z2807⟩⟩,⟨⟨Z506,Z4056,Z506,Z506⟩,⟨Z1199,Z5076,Z1199,Z1199⟩,⟨(R u101 Z1935 101),Z6921,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z676,Z4284,Z676,Z676⟩,⟨(R u27 Z1398 27),Z5189,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2161,Z7196,Z2161,Z2161⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z809,Z4636,Z809,Z809⟩,⟨(R u91 Z1580 91),Z5490,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R (R (R (R Z7480 u47 47) u54 54) u111 111) u118 118),Z2541,Z2541⟩⟩,⟨⟨Z389,Z3861,Z389,Z389⟩,⟨(R u116 Z1025 116),(R Z4849 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1815,(R (R Z6726 u47 47) u111 111),Z1815,Z1815⟩,Z2855⟩,⟨⟨(R u91 Z550 91),Z4128,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1227 u8 8),(R Z5099 u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1997 101),Z6986,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z698,Z4354,Z698,Z698⟩,⟨(R u21 Z1455 21),(R Z5295 u124 124),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2264 108),(R (R Z7262 u54 54) u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z718,Z4444,Z718,Z718⟩,⟨Z1511,Z5354,Z1511,Z1511⟩,⟨Z2330,(R (R Z7340 u54 54) u118 118),Z2330,Z2330⟩⟩,⟨⟨Z190,Z3690,Z190,Z190⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4724 u124 124),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1635,Z5557,Z1635,Z1635⟩,⟨(R u116 Z2627 116),(R (R Z7685 u54 54) u118 118),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3976 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4933,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6833,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u108 Z604 108),(R Z4178 u124 124),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1252,Z5138,Z1252,Z1252⟩,⟨(R u57 Z2076 57),(R (R Z7079 u54 54) u118 118),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3514,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z755,Z4512,Z755,Z755⟩,⟨Z1535,(R Z5415 u124 124),Z1535,Z1535⟩,⟨Z2378,(R (R Z7385 u54 54) u118 118),Z2378,Z2378⟩⟩,⟨⟨Z295,Z3749,Z295,Z295⟩,⟨(R u82 Z931 82),(R Z4761 u8 8),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1659,Z5678,Z1659,Z1659⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7743 u47 47) u111 111),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z484,(R Z4020 u8 8),Z484,Z484⟩,⟨Z1173,(R Z5051 u124 124),Z1173,Z1173⟩,⟨(R u101 Z1894 101),(R (R (R (R Z6875 u47 47) u54 54) u111 111) u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z656,(R Z4244 u124 124),Z656,Z656⟩,⟨(R u27 Z1371 27),Z5174,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2144 108),(R (R Z7160 u54 54) u118 118),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z787,Z4576,Z787,Z787⟩,⟨Z1552,(R Z5451 u124 124),Z1552,Z1552⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7450 u54 54) u118 118),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨Z349,Z3823,Z349,Z349⟩,⟨Z985,(R Z4804 u8 8),Z985,Z985⟩,⟨Z1761,Z5816,Z1761,Z1761⟩,⟨Z2815,(R (R Z7794 u54 54) u118 118),Z2815,Z2815⟩⟩,⟨⟨Z510,Z4080,Z510,Z510⟩,⟨Z1203,Z5083,Z1203,Z1203⟩,⟨(R Z1957 u118 118),(R (R Z6929 u54 54) u118 118),(R Z1957 u118 118),(R Z1957 u118 118)⟩,(R (R (R Z3075 u44 44) u59 59) u64 64)⟩,⟨⟨Z680,(R Z4304 u124 124),Z680,Z680⟩,⟨(R u27 Z1402 27),Z5199,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R Z2193 u44 44) u47 47) u59 59),Z7232,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R Z2193 u44 44) u47 47) u59 59)⟩,Z3322⟩⟩,⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨Z815,Z4656,Z815,Z815⟩,⟨(R u91 Z1590 91),(R Z5503 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2570 116),(R (R Z7638 u47 47) u111 111),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z393,Z3866,Z393,Z393⟩,⟨(R u116 (R u82 Z1030 82) 116),(R (R Z4865 u8 8) u124 124),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z1822,(R (R Z6745 u54 54) u118 118),Z1822,Z1822⟩,Z2859⟩,⟨⟨(R u91 Z558 91),Z4136,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1233,Z5103,Z1233,Z1233⟩,⟨Z2028,(R (R Z6998 u54 54) u118 118),Z2028,Z2028⟩,(R u121 Z3143 121)⟩,⟨⟨Z702,Z4368,Z702,Z702⟩,⟨(R (R Z1494 u85 85) u89 89),Z5316,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R Z7278 u47 47) u111 111),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z722,(R Z4460 u124 124),Z722,Z722⟩,⟨Z1516,Z5361,Z1516,Z1516⟩,⟨Z2345,Z7354,Z2345,Z2345⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3707,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u65 Z872 65),(R Z4735 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u128 Z1642 128),(R Z5569 u124 124),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R Z2646 u123 123),Z7699,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3984 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1138 82),Z4952,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u108 Z1862 108),Z6842,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2926 57)⟩,⟨⟨Z608,Z4192,Z608,Z608⟩,⟨(R Z1330 u25 25),Z5150,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u121 Z2102 121),Z7116,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z771,Z4528,Z771,Z771⟩,⟨Z1539,Z5420,Z1539,Z1539⟩,⟨Z2435,Z7424,Z2435,Z2435⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R u82 Z935 82),(R Z4766 u8 8),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5700,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7757,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z489,(R Z4032 u8 8),Z489,Z489⟩,⟨Z1183,Z5062,Z1183,Z1183⟩,⟨(R u101 Z1898 101),Z6901,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z668,Z4256,Z668,Z668⟩,⟨(R u91 Z1380 91),Z5179,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2150,Z7173,Z2150,Z2150⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z796,Z4596,Z796,Z796⟩,⟨(R u27 Z1559 27),(R Z5470 u124 124),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2490 57),(R (R Z7456 u47 47) u111 111),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z381,Z3829,Z381,Z381⟩,⟨(R (R Z1012 u18 18) u52 52),(R Z4816 u8 8),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1773,Z5868,Z1773,Z1773⟩,⟨Z2829,(R (R Z7810 u47 47) u111 111),Z2829,Z2829⟩⟩,⟨⟨(R u27 Z518 27),Z4100,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1210,Z5087,Z1210,Z1210⟩,⟨(R u37 Z1962 37),Z6938,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z684,Z4320,Z684,Z684⟩,⟨(R u91 Z1422 91),Z5208,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2250 108),Z7242,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3341⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3639,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z819,Z4672,Z819,Z819⟩,⟨(R u91 Z1597 91),Z5508,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R u82 Z2582 82) 116),(R (R Z7647 u47 47) u111 111),(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩⟩,⟨⟨Z397,Z3875,Z397,Z397⟩,⟨(R u116 Z1035 116),(R (R Z4886 u8 8) u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z1846 108),(R (R Z6774 u47 47) u111 111),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z576,Z4148,Z576,Z576⟩,⟨Z1238,Z5109,Z1238,Z1238⟩,⟨Z2055,(R (R Z7011 u47 47) u111 111),Z2055,Z2055⟩,Z3155⟩,⟨⟨Z706,Z4384,Z706,Z706⟩,⟨(R (R Z1499 u85 85) u89 89),Z5320,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2276,(R (R Z7290 u54 54) u118 118),Z2276,Z2276⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z729,Z4476,Z729,Z729⟩,⟨Z1524,(R Z5387 u124 124),Z1524,Z1524⟩,⟨(R Z2354 u38 38),Z7362,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3716,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z918 82),(R (R Z4748 u8 8) u124 124),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1646,(R Z5584 u124 124),Z1646,Z1646⟩,⟨(R u116 Z2679 116),Z7721,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z463,(R Z3994 u8 8),Z463,Z463⟩,⟨(R u21 Z1152 21),Z4975,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1880 37),(R (R Z6853 u54 54) u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z612,Z4208,Z612,Z612⟩,⟨(R u82 Z1347 82),Z5159,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2122,(R (R Z7132 u47 47) u111 111),Z2122,Z2122⟩,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z775 u111 111),(R Z4544 u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1543,Z5424,Z1543,Z1543⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z7431 u54 54) u118 118),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3780,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z954 27),(R Z4773 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,(R Z5706 u124 124),Z1726,Z1726⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7770,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z499,(R Z4042 u8 8),Z499,Z499⟩,⟨(R Z1195 u85 85),Z5071,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1903 101),Z6911,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z672,Z4268,Z672,Z672⟩,⟨(R u91 Z1390 91),(R Z5184 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2157 108),(R (R Z7185 u54 54) u118 118),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3599,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z803 u8 8),(R Z4612 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),Z5479,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),(R (R Z7465 u54 54) u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z385,Z3854,Z385,Z385⟩,⟨(R u82 Z1016 82),(R Z4840 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1811,(R Z5872 u124 124),Z1811,Z1811⟩,⟨Z2841,(R (R Z7840 u54 54) u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z531 27),Z4116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1219,Z5095,Z1219,Z1219⟩,⟨(R u101 Z1985 101),Z6976,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z688,Z4336,Z688,Z688⟩,⟨(R u91 Z1428 91),Z5261,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2256 108),(R (R Z7254 u54 54) u118 118),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3359⟩⟩,⟨⟨⟨Z176,Z3645,Z176,Z176⟩,⟨Z823,Z4688,Z823,Z823⟩,⟨Z1608,Z5525,Z1608,Z1608⟩,⟨Z2606,(R (R Z7655 u47 47) u111 111),Z2606,Z2606⟩⟩,⟨⟨Z401,Z3880,Z401,Z401⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4905,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u116 Z1850 116),(R (R Z6788 u47 47) u111 111),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2892 116)⟩,⟨⟨(R Z590 u44 44),Z4156,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1244,Z5114,Z1244,Z1244⟩,⟨Z2059,(R (R (R (R Z7028 u47 47) u54 54) u111 111) u118 118),Z2059,Z2059⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z710,Z4406,Z710,Z710⟩,⟨Z1503,Z5325,Z1503,Z1503⟩,⟨(R u37 Z2296 37),Z7301,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z715,Z4428,Z715,Z715⟩,⟨Z1508,Z5338,Z1508,Z1508⟩,⟨(R u101 Z2320 101),Z7334,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z187,Z3668,Z187,Z187⟩,⟨Z828,(R Z4712 u124 124),Z828,Z828⟩,⟨(R Z1631 u64 64),Z5549,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2621 116),(R (R Z7675 u54 54) u118 118),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨(R u21 Z1098 21),Z4924,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z1855 108),(R (R Z6826 u54 54) u118 118),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u108 Z600 108),Z4172,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1249,(R Z5135 u124 124),Z1249,Z1249⟩,⟨(R u57 Z2067 57),(R (R Z7065 u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z751,Z4500,Z751,Z751⟩,⟨Z1531,Z5401,Z1531,Z1531⟩,⟨Z2374,(R (R Z7372 u47 47) u111 111),Z2374,Z2374⟩⟩,⟨⟨Z289,Z3733,Z289,Z289⟩,⟨(R u82 Z927 82),(R Z4757 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u128 Z1651 128),Z5670,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2689 116),(R (R Z7738 u54 54) u118 118),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z478,(R Z4008 u8 8),Z478,Z478⟩,⟨(R u21 Z1163 21),Z5005,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1891 101),Z6861,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2946⟩,⟨⟨(R Z642 u5 5),Z4232,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1356 u89 89),(R Z5169 u124 124),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2139 u44 44),(R (R Z7147 u47 47) u111 111),(R Z2139 u44 44),(R Z2139 u44 44)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z781,Z4564,Z781,Z781⟩,⟨Z1548,Z5439,Z1548,Z1548⟩,⟨(R u128 Z2475 128),Z7445,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z343,Z3791,Z343,Z343⟩,⟨(R u91 Z979 91),(R Z4789 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),Z5813,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2810,Z7785,Z2810,Z2810⟩⟩,⟨⟨Z507,Z4068,Z507,Z507⟩,⟨(R Z1200 u85 85),Z5077,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1936 101),Z6924,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z677,Z4288,Z677,Z677⟩,⟨(R u27 Z1399 27),(R Z5190 u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2162,(R (R Z7197 u47 47) u111 111),Z2162,Z2162⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z811,(R Z4640 u124 124),Z811,Z811⟩,⟨(R u91 Z1584 91),(R Z5491 u124 124),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R Z7481 u47 47) u111 111),(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R (R Z2563 u18 18) u52 52) u54 54)⟩⟩,⟨⟨Z390,Z3862,Z390,Z390⟩,⟨(R u82 Z1026 82),(R Z4859 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1817,(R (R Z6728 u54 54) u118 118),Z1817,Z1817⟩,Z2856⟩,⟨⟨(R u91 Z554 91),Z4130,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1229,Z5100,Z1229,Z1229⟩,⟨(R u101 Z2000 101),Z6993,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z699,Z4356,Z699,Z699⟩,⟨(R Z1470 u25 25),(R Z5300 u124 124),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2267 108),Z7266,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3441,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z719,Z4448,Z719,Z719⟩,⟨Z1512,Z5356,Z1512,Z1512⟩,⟨Z2333,Z7343,Z2333,Z2333⟩⟩,⟨⟨Z191,Z3691,Z191,Z191⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4728 u124 124),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u128 Z1636 128),Z5558,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2630 116),Z7691,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3978 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z1132 82),(R Z4934 u124 124),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u108 Z1859 108),(R (R Z6836 u54 54) u118 118),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2917 57)⟩,⟨⟨Z605,(R Z4180 u124 124),Z605,Z605⟩,⟨Z1253,Z5141,Z1253,Z1253⟩,⟨(R u121 Z2093 121),Z7110,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3515,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z758,Z4516,Z758,Z758⟩,⟨Z1536,(R Z5416 u124 124),Z1536,Z1536⟩,⟨Z2379,(R (R (R (R Z7389 u47 47) u54 54) u111 111) u118 118),Z2379,Z2379⟩⟩,⟨⟨Z296,Z3756,Z296,Z296⟩,⟨(R u82 Z932 82),(R Z4762 u8 8),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5679,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2696 116),(R (R Z7745 u54 54) u118 118),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z485,(R Z4022 u8 8),Z485,Z485⟩,⟨Z1180,Z5057,Z1180,Z1180⟩,⟨(R u101 Z1895 101),(R (R Z6876 u47 47) u111 111),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z660,Z4248,Z660,Z660⟩,⟨(R u27 Z1372 27),(R Z5175 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2145 108),(R (R (R (R Z7164 u47 47) u54 54) u111 111) u118 118),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z789,(R Z4580 u124 124),Z789,Z789⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨(R u108 Z2479 108),Z7451,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z350,Z3824,Z350,Z350⟩,⟨Z989,(R (R Z4810 u8 8) u124 124),Z989,Z989⟩,⟨Z1762,(R Z5840 u124 124),Z1762,Z1762⟩,⟨Z2816,(R (R Z7803 u47 47) u111 111),Z2816,Z2816⟩⟩,⟨⟨Z511,Z4084,Z511,Z511⟩,⟨Z1205,Z5084,Z1205,Z1205⟩,⟨Z1958,Z6935,Z1958,Z1958⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z681,Z4308,Z681,Z681⟩,⟨(R u27 Z1403 27),Z5201,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2198 108),(R (R Z7233 u47 47) u111 111),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3326⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3633,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z816,Z4660,Z816,Z816⟩,⟨(R u91 Z1591 91),Z5504,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 (R u82 Z2571 82) 116),(R (R Z7640 u54 54) u118 118),(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩⟩,⟨⟨Z394,Z3868,Z394,Z394⟩,⟨(R u116 (R u82 Z1031 82) 116),(R Z4869 u8 8),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z1825,Z6752,Z1825,Z1825⟩,Z2869⟩,⟨⟨Z560,Z4140,Z560,Z560⟩,⟨Z1235,Z5104,Z1235,Z1235⟩,⟨(R (R Z2033 u8 8) u38 38),Z7003,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z703,Z4372,Z703,Z703⟩,⟨(R (R Z1495 u85 85) u89 89),Z5317,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z7280 u54 54) u118 118),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z723,Z4464,Z723,Z723⟩,⟨Z1518,Z5380,Z1518,Z1518⟩,⟨Z2348,Z7356,Z2348,Z2348⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3708,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z911 82),(R Z4738 u8 8),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1643,Z5570,Z1643,Z1643⟩,⟨(R u116 Z2674 116),(R (R Z7702 u54 54) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z455 u89 89),(R Z3988 u8 8),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4955,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u116 Z1863 116),(R (R Z6843 u47 47) u111 111),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u108 Z609 108),Z4196,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1331 u18 18) u25 25),(R Z5154 u124 124),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R u121 Z2106 121),Z7118,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z772 u111 111),Z4532,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1540,Z5421,Z1540,Z1540⟩,⟨Z2450,Z7425,Z2450,Z2450⟩⟩,⟨⟨Z317,Z3763,Z317,Z317⟩,⟨Z936,(R Z4767 u8 8),Z936,Z936⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5702 u124 124),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),(R (R (R (R Z7760 u47 47) u54 54) u111 111) u118 118),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z496,(R Z4036 u8 8),Z496,Z496⟩,⟨Z1184,Z5066,Z1184,Z1184⟩,⟨(R u101 Z1899 101),Z6902,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z669,Z4258,Z669,Z669⟩,⟨(R u91 Z1381 91),(R Z5180 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2154 108),Z7177,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z798 u8 8),Z4600,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),Z5474,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2493 57),(R (R Z7458 u54 54) u118 118),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z382,Z3830,Z382,Z382⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z4820 u8 8),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1787,(R Z5869 u124 124),Z1787,Z1787⟩,⟨Z2830,(R (R Z7815 u54 54) u118 118),Z2830,Z2830⟩⟩,⟨⟨(R u27 Z522 27),Z4104,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1212,Z5088,Z1212,Z1212⟩,⟨(R u37 Z1970 37),Z6940,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3110 57)⟩,⟨⟨Z685,Z4324,Z685,Z685⟩,⟨(R u91 Z1423 91),(R Z5232 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2251 108),(R (R Z7245 u54 54) u118 118),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3351⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3641,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z820,Z4676,Z820,Z820⟩,⟨(R u91 Z1598 91),Z5514,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 (R u82 Z2583 82) 116),(R (R Z7649 u54 54) u118 118),(R u116 (R u82 Z2583 82) 116),(R u116 (R u82 Z2583 82) 116)⟩⟩,⟨⟨Z398,Z3876,Z398,Z398⟩,⟨(R u21 Z1043 21),(R Z4887 u8 8),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u116 Z1847 116),(R (R Z6776 u54 54) u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z579,Z4150,Z579,Z579⟩,⟨Z1239,Z5111,Z1239,Z1239⟩,⟨Z2056,(R (R Z7013 u54 54) u118 118),Z2056,Z2056⟩,Z3158⟩,⟨⟨Z707,Z4388,Z707,Z707⟩,⟨Z1500,Z5321,Z1500,Z1500⟩,⟨(R u37 Z2281 37),Z7296,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z738,Z4480,Z738,Z738⟩,⟨Z1527,Z5388,Z1527,Z1527⟩,⟨(R Z2355 u38 38),Z7364,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3718,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z920 82),(R Z4751 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u128 Z1647 128),Z5586,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u116 Z2680 116),(R (R (R (R Z7724 u47 47) u54 54) u111 111) u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z466,(R Z3996 u8 8),Z466,Z466⟩,⟨Z1154,(R Z4976 u124 124),Z1154,Z1154⟩,⟨(R u37 Z1885 37),Z6854,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z618,Z4212,Z618,Z618⟩,⟨(R u82 Z1350 82),Z5161,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2126,(R (R Z7134 u54 54) u118 118),Z2126,Z2126⟩,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z776 u111 111),Z4548,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1544,Z5425,Z1544,Z1544⟩,⟨(R (R Z2461 u44 44) u64 64),Z7432,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3783,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z967 91),(R Z4780 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1733 u38 38),Z5707,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7771 u47 47) u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z500,(R Z4044 u8 8),Z500,Z500⟩,⟨(R Z1196 u85 85),Z5072,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1904 101),(R (R Z6914 u54 54) u118 118),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z673,Z4272,Z673,Z673⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5185,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2158 108),Z7191,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z805,Z4616,Z805,Z805⟩,⟨(R u27 Z1570 27),Z5480,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R (R Z7474 u47 47) u111 111),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z386,Z3858,Z386,Z386⟩,⟨(R u82 Z1018 82),(R Z4842 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1812,Z6721,Z1812,Z1812⟩,⟨Z2850,(R (R (R (R Z7846 u47 47) u54 54) u111 111) u118 118),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z541 91),Z4120,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1222 u8 8),Z5096,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1987 101),(R (R Z6977 u47 47) u111 111),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z3123 57)⟩,⟨⟨Z689,Z4340,Z689,Z689⟩,⟨(R Z1446 u124 124),(R Z5274 u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u108 Z2258 108),Z7255,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3372⟩⟩,⟨⟨⟨Z178,Z3651,Z178,Z178⟩,⟨Z824,Z4692,Z824,Z824⟩,⟨Z1620,Z5526,Z1620,Z1620⟩,⟨Z2613,(R (R Z7657 u54 54) u118 118),Z2613,Z2613⟩⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4906,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1851,(R (R Z6790 u54 54) u118 118),Z1851,Z1851⟩,(R u128 Z2893 128)⟩,⟨⟨Z592,Z4160,Z592,Z592⟩,⟨Z1245,Z5123,Z1245,Z1245⟩,⟨Z2060,(R (R Z7034 u54 54) u118 118),Z2060,Z2060⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z711,Z4408,Z711,Z711⟩,⟨Z1504,Z5326,Z1504,Z1504⟩,⟨(R Z2299 u47 47),(R (R Z7302 u47 47) u111 111),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30568 ok30568)
