import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s26126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 1116978477548830748) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691421873) (lf 108860778528776) (lf 106115691421873) (lf 106115691421873)) (lf 110621361574202983892762670)) (node (node (lf 756688309946753158) (lf 107214061240366) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 61027123585039) (lf 837765193034842158) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695943) (lf 6493992588950267789338) (lf 1695943) (lf 1695943)) (lf 1693419988264583224)) (node (node (lf 5838725143) (lf 756688309945958424) (lf 5838725143) (lf 5838725143)) (node (lf 11363716797751741530148) (lf 9298276029010826690656) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1794139) (lf 7231970450385677025328) (lf 1794139) (lf 1794139)) (lf 116061638510497148122693696)) (node (node (lf 999903581552459918) (lf 1144039659342381156) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738222026781) (lf 846773490995847216) (lf 35738222026781) (lf 35738222026781)) (lf 13208400238163494748198) (lf 3522875))) (node (node (node (lf 1597587) (lf 3309953) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 1144001175227007006) (lf 11342749833) (lf 11342749833)) (node (lf 11953940559313576148996) (lf 6936714439023520940044) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 958563)) (node (node (lf 1171471) (lf 878307492936286266) (lf 1171471) (lf 1171471)) (node (lf 16040583343) (lf 1144013269854912564) (lf 16040583343) (lf 16040583343)) (node (lf 15034073232) (lf 107762474844186) (lf 15034073232) (lf 15034073232)) (lf 17114816731)) (node (node (lf 1253527) (lf 1008893187614048286) (lf 1253527) (lf 1253527)) (node (lf 1515671) (lf 12013600776) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 8781650074967428808752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293453)) (node (node (lf 1335331) (lf 783709905562746904) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899516968988) (lf 1062957276212330564) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 136354878750888) (lf 3375433))) (node (node (node (lf 1351813) (lf 1144021517937393688) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 1008898681950765096) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035941177349128326) (lf 8191246158425383026700) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8389599349)) (node (node (lf 79724190736521) (lf 125357412614216) (lf 79724190736521) (lf 79724190736521)) (node (lf 11215908654132681343016) (lf 963875880890449984) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1745107) (lf 1062934183045595162) (lf 1745107) (lf 1745107)) (lf 2089087)) (node (node (lf 837756402579759250) (lf 1026915282704957484) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639541) (lf 98415686975500) (lf 8120639541) (lf 8120639541)) (node (lf 1859683) (lf 130855037943876) (lf 1859683) (lf 1859683)) (lf 3277089)) (node (node (lf 95119098552483) (lf 1134990677303492632) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472861) (lf 15973376110) (lf 139101174472861) (lf 139101174472861)) (lf 1958123) (lf 3359067))) (node (node (node (lf 13355835527) (lf 1026927928699289640) (lf 13355835527) (lf 13355835527)) (node (lf 15906349229) (lf 810742495758942252) (lf 15906349229) (lf 15906349229)) (node (lf 1794243) (lf 8781388847497343172622) (lf 1794243) (lf 1794243)) (lf 16980549813)) (node (node (lf 12147957907) (lf 1117015865977405536) (lf 12147957907) (lf 12147957907)) (node (lf 864788446912544912) (lf 123152819290184) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798001593970114710) (lf 8191237164420267802660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023808625)) (node (node (lf 2080595983) (lf 123154966773832) (lf 2080595983) (lf 2080595983)) (node (lf 16711622809) (lf 999883787658313754) (lf 16711622809) (lf 16711622809)) (node (lf 130307497681093) (lf 129757271130206) (lf 130307497681093) (lf 130307497681093)) (lf 3309873)) (node (node (lf 1368103) (lf 9297969746852769595420) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 8707556831907562078216) (lf 12953575611) (lf 12953575611)) (lf 139104127590573) (lf 3178861)))) (node (node (node (node (lf 286727) (lf 3506553) (lf 286727) (lf 286727)) (node (lf 31339370061833) (lf 9372080982320913285148) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115624304816) (lf 122054918258696) (lf 106115624304816) (lf 106115624304816)) (lf 140203773255855)) (node (node (lf 221195) (lf 1116999921649516590) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1026916379263565870) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 90170288537626) (lf 14966972615) (lf 14966972615)) (lf 2039993)) (node (node (lf 14429659287) (lf 1116976280136253464) (lf 14429659287) (lf 14429659287)) (node (lf 134702591025317) (lf 1144050653250650224) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070931) (lf 107763951239216) (lf 14967070931) (lf 14967070931)) (lf 3252619)) (node (node (lf 6509813789) (lf 1135043455203901560) (lf 6509813789) (lf 6509813789)) (node (lf 33539064438813) (lf 12013928496) (lf 33539064438813) (lf 33539064438813)) (lf 15504007335) (lf 3408193))) (node (node (node (lf 2483101701) (lf 116561319952468) (lf 2483101701) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 8412490009113151242280) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 954875284410613892) (lf 6936768482219049484300) (lf 954875284410613892) (lf 954875284410613892)) (lf 2056437)) (node (node (lf 9961593105864873598986) (lf 107215269199936) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8781505959783715618958) (lf 1144016568389795898) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933395) (lf 108861986488346) (lf 5704933395) (lf 5704933395)) (lf 2072701)) (node (node (lf 1515673) (lf 1144001176435408926) (lf 1515673) (lf 1515673)) (node (lf 1466519) (lf 1112511162878771208) (lf 1466519) (lf 1466519)) (node (lf 140202833862863) (lf 8707746011679214305340) (lf 140202833862863) (lf 140202833862863)) (lf 3244303)) (node (node (lf 1368227) (lf 864774696171208728) (lf 1368227) (lf 1368227)) (node (lf 139101174472891) (lf 135802840416324) (lf 139101174472891) (lf 139101174472891)) (lf 16644866216) (lf 3195211))) (node (node (node (lf 1006706695) (lf 1116999920441557020) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 9150593959243499175976) (lf 59927477723173) (lf 59927477723173)) (node (lf 180324806475784) (lf 129751768203276) (lf 180324806475784) (lf 180324806475784)) (lf 8389566565)) (node (node (lf 9731940489) (lf 138551552344136) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333661736) (lf 9371954901322555981888) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16443416773) (lf 7305703376888051138596) (lf 16443416773) (lf 16443416773)) (lf 140204578824415)) (node (node (lf 981886983952621714) (lf 1144008873016803372) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825541145) (lf 882803942785318926) (lf 3825541145) (lf 3825541145)) (node (lf 1876069) (lf 1062957272789778500) (lf 1876069) (lf 1876069)) (lf 3375401)) (node (node (lf 95119098552453) (lf 711654507863588892) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100905906333) (lf 2023552) (lf 139100905906333) (lf 139100905906333)) (lf 68727060930667) (lf 3342687))) (node (node (node (lf 1122313) (lf 1144021519011135528) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 864785691287486508) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679557) (lf 107761669537806) (lf 1679557) (lf 1679557)) (lf 9298276040562678857908)) (node (node (lf 14295474329) (lf 1117018065000661092) (lf 14295474329) (lf 14295474329)) (node (lf 483379) (lf 1144039658134208584) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 8191246171619522560036) (lf 15101255833) (lf 15101255833)) (lf 70927023743041)) (node (node (lf 6375596047) (lf 138548129792072) (lf 6375596047) (lf 6375596047)) (node (lf 94905178124558541550665754) (lf 882803944261713956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 15838740588) (lf 15906676933) (lf 15906676933)) (lf 3473717)) (node (node (lf 6912598055) (lf 7822284264148849655836) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 8707601867903835865096) (lf 12819325103) (lf 12819325103)) (lf 1067481769849749676) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 774706002158518302) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 8707863076682223829000) (lf 581699) (lf 581699)) (lf 1144045712696787118)) (node (node (lf 1206988891270258698) (lf 107214463893556) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318524477583) (lf 1135002771931070510) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 738675009874329626) (lf 14966972559) (lf 14966972559)) (lf 8389615675)) (node (node (lf 14429708439) (lf 864776900026302492) (lf 14429708439) (lf 14429708439)) (node (lf 16443154597) (lf 806221308240166920) (lf 16443154597) (lf 16443154597)) (node (lf 16846119067) (lf 8191246178216592326704) (lf 16846119067) (lf 16846119067)) (lf 3178761)) (node (node (lf 4362313753) (lf 7084252369413516525592) (lf 4362313753) (lf 4362313753)) (node (lf 35738221977629) (lf 1112496872717058108) (lf 35738221977629) (lf 35738221977629)) (lf 131407143526599) (lf 3178821))) (node (node (node (lf 4630814725) (lf 136352529252472) (lf 4630814725) (lf 4630814725)) (node (lf 128654538801314) (lf 864783492264230952) (lf 128654538801314) (lf 128654538801314)) (node (lf 56630687899719) (lf 7231970430594467725324) (lf 56630687899719) (lf 56630687899719)) (lf 2056439)) (node (node (lf 96217938927759) (lf 1026927930309902400) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695688749) (lf 1035933474257174592) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 122056126218266) (lf 14698569875) (lf 14698569875)) (lf 139105067180221)) (node (node (lf 85231410240267290920763402) (lf 1116985076229275688) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1368215) (lf 135798813884424) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 129754989428796) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391763)) (node (node (lf 55528357437477) (lf 9371810764144247308312) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399599773) (lf 1112519963132674118) (lf 103916399599773) (lf 103916399599773)) (lf 7449960547) (lf 3424597))) (node (node (node (lf 2617368583) (lf 107212987826206) (lf 2617368583) (lf 2617368583)) (node (lf 11879686309) (lf 1134999473396514856) (lf 11879686309) (lf 11879686309)) (node (lf 12175328519692063621130) (lf 1071933685718958092) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 7852564533)) (node (node (lf 1204243) (lf 1117009268907638868) (lf 1204243) (lf 1204243)) (node (lf 97318524493969) (lf 1116998268758130752) (lf 97318524493969) (lf 97318524493969)) (node (lf 12618104419007622332438) (lf 8781442902787499622436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1148555360443678910)) (node (node (lf 33537051025421) (lf 954865385248292922) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 1062947927880466446) (lf 12416622761) (lf 12416622761)) (node (lf 59930162274341) (lf 130855172161606) (lf 59930162274341) (lf 59930162274341)) (lf 3391789)) (node (node (lf 125906229502117) (lf 7084306414808068325404) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 76974940848136) (lf 4362592303) (lf 4362592303)) (lf 68726792429613) (lf 3457381))) (node (node (node (lf 9740205152082650513412) (lf 107213927022636) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 9371810775139363586092) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 891790800135438350) (lf 13758931085) (lf 13758931085)) (lf 974935)) (node (node (lf 810733705035399300) (lf 1135033563021803622) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1532083) (lf 138546787516488) (lf 1532083) (lf 1532083)) (node (lf 16711852185) (lf 122056797306916) (lf 16711852185) (lf 16711852185)) (lf 70926889590849)) (node (node (lf 105014032031887) (lf 1135023663994601556) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845873339) (lf 11006828580) (lf 16845873339) (lf 16845873339)) (lf 15369543845) (lf 3408183)) (node (node (lf 15503532199) (lf 9150449837458353291292) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 8191147077034557440008) (lf 17114325167) (lf 17114325167)) (lf 1957999) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 864777997390446622) (lf 97318121808009) (lf 97318121808009)) (node (lf 1859779) (lf 639588121490604044) (lf 1859779) (lf 1859779)) (lf 62129856946225)) (node (node (lf 918820095555379332) (lf 107214464221236) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 131403519221903) (lf 864790089333997620) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034073292) (lf 8707655920994969059354) (lf 15034073292) (lf 15034073292)) (lf 16980599019)) (node (node (lf 1677910025) (lf 810734804009386014) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123072213014) (lf 846751500763291656) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 129754184122416) (lf 53332690001951) (lf 53332690001951)) (lf 3178765)) (node (node (lf 1297071879068287000) (lf 8264852997332330070040) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 68723570810925) (lf 891820490371940420) (lf 68723570810925) (lf 68723570810925)) (lf 15504023721) (lf 3342661))) (node (node (node (lf 13221568645) (lf 107212584845336) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 864783494948585512) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 8707745985290935238668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056403)) (node (node (lf 927828394321764486) (lf 1135014321366990912) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605737) (lf 1144019866924679232) (lf 35737416605737) (lf 35737416605737)) (node (lf 186924762046546) (lf 8707863086577828479002) (lf 186924762046546) (lf 186924762046546)) (lf 139105000128700)) (node (node (lf 120407194837147) (lf 864785696119324716) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 1112496869495832588) (lf 1515577) (lf 1515577)) (node (lf 9371954918370892693662) (lf 8781541999571487998020) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162395)) (node (node (lf 88255274414894044227608610) (lf 1008889886931681304) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557138589) (lf 14899634270) (lf 106115557138589) (lf 106115557138589)) (lf 16846266603) (lf 3408215))) (node (node (node (lf 11208302727) (lf 878307491728326696) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 9372080988917983051816) (lf 12684992677) (lf 12684992677)) (node (lf 1925325) (lf 6936714440123032567822) (lf 1925325) (lf 1925325)) (lf 16712114389)) (node (node (lf 1728659) (lf 1135024766928781398) (lf 1728659) (lf 1728659)) (node (lf 106114751766673) (lf 9372062987713613070400) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038151) (lf 8707709969688055742500) (lf 14967038151) (lf 14967038151)) (lf 70927023841401)) (node (node (lf 103914386186381) (lf 105562780860480) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 846775146571595802) (lf 12953526425) (lf 12953526425)) (node (lf 13134604257418382180388) (lf 999907977518104646) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3522863)) (node (node (lf 8412490009117514285188) (lf 783712101901647900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 8781289765007005958152) (lf 8523341883) (lf 8523341883)) (lf 13429788193594314358828) (lf 3408231))) (node (node (node (lf 92919001391241) (lf 1116999921515298860) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 1135001672419770412) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 9530507278) (lf 5302181903) (lf 5302181903)) (lf 2023639)) (node (node (lf 954862087519223940) (lf 139651063988336) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 33538930286629) (lf 1144052852273938504) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117015867253227672) (lf 8707863092075386617892) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926621089889)) (node (node (lf 122608365592719) (lf 1026943870007279712) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224227824150620029082) (lf 1062939679999754276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9003074083391570215076) (lf 3359035)) (node (node (lf 15503581351) (lf 1008892085954936860) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567473) (lf 7305793433487435923464) (lf 70922862567473) (lf 70922862567473)) (lf 110621361578709332567834702) (lf 3473779))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 1134992876326748188) (lf 26940786663433) (lf 26940786663433)) (node (lf 869299194305118384) (lf 8191246156226359771144) (lf 869299194305118384) (lf 869299194305118384)) (lf 140203773485287)) (node (node (lf 756688309946753156) (lf 954870335063883822) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11142112670088899641358) (lf 864786790799114286) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1827023) (lf 6936714446720102334490) (lf 1827023) (lf 1827023)) (lf 1693423836756623416)) (node (node (lf 10268893331) (lf 774702708455473176) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447589) (lf 9372063005305799114848) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255168603) (lf 103365904662576) (lf 8255168603) (lf 8255168603)) (lf 116061638501487749844697152)) (node (node (lf 999903581552427150) (lf 136349106503792) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723839311931) (lf 882803945067020336) (lf 68723839311931) (lf 68723839311931)) (lf 13208400242012120989734) (lf 3277117))) (node (node (node (lf 1597603) (lf 107213927612460) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 1008893185466564638) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115941660810297348) (lf 90169349013516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 811091)) (node (node (lf 9961448981879698046982) (lf 107214866874426) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16040452239) (lf 864793387868880954) (lf 16040452239) (lf 16040452239)) (node (lf 15034056848) (lf 8191237158922709663770) (lf 15034056848) (lf 15034056848)) (lf 17114816699)) (node (node (lf 10268893321) (lf 1026907586123563038) (lf 10268893321) (lf 10268893321)) (node (lf 2023609) (lf 9127780360) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 8781713125362212110384) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326221)) (node (node (lf 11208532131) (lf 9150368770466037219352) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187765) (lf 1112518863486812228) (lf 106115557187765) (lf 106115557187765)) (lf 15436906664) (lf 3457353))) (node (node (node (lf 1613957) (lf 878307490923020316) (lf 1613957) (lf 1613957)) (node (lf 59927477755949) (lf 92366493515816) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035945575395639430) (lf 8781541968785162420236) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121131109)) (node (node (lf 9731956877) (lf 126456924258376) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795126824) (lf 1008911877164236864) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16443416773) (lf 1071941382300352538) (lf 16443416773) (lf 16443416773)) (lf 70927023726687)) (node (node (lf 981871590655615122) (lf 94567664582700) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543145) (lf 135799082319884) (lf 4362543145) (lf 4362543145)) (node (lf 6913040483) (lf 13154385988) (lf 6913040483) (lf 6913040483)) (lf 3195173)) (node (node (lf 99517413499043) (lf 1143997876692451352) (lf 99517413499043) (lf 99517413499043)) (node (lf 103915996946589) (lf 16577839214) (lf 103915996946589) (lf 103915996946589)) (lf 1925347) (lf 3162463))) (node (node (node (lf 13355901063) (lf 107213658914856) (lf 13355901063) (lf 13355901063)) (node (lf 15906218125) (lf 9297969755648862617644) (lf 15906218125) (lf 15906218125)) (node (lf 1925315) (lf 738668412804562958) (lf 1925315) (lf 1925315)) (lf 16443547861)) (node (node (lf 12147990675) (lf 1135030264486920288) (lf 12147990675) (lf 12147990675)) (node (lf 864788446912512144) (lf 1117015860944044104) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101255893) (lf 8707745998485074772004) (lf 15101255893) (lf 15101255893)) (lf 70927023808609)) (node (node (lf 6375596059) (lf 125353990062152) (lf 6375596059) (lf 6375596059)) (node (lf 9150449853405299277976) (lf 135800021843994) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307497681061) (lf 130856782774366) (lf 130307497681061) (lf 130307497681061)) (lf 3326257)) (node (node (lf 2751782947) (lf 7084387479601361141788) (lf 2751782947) (lf 2751782947)) (node (lf 12953575599) (lf 6936714436824497684488) (lf 12953575599) (lf 12953575599)) (lf 139104127393965) (lf 3195245)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 10920724719606218145828) (lf 6346436652957855711262) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115624272048) (lf 129751499767816) (lf 106115624272048) (lf 106115624272048)) (lf 1144045712696983758)) (node (node (lf 1155085) (lf 1135014320159031342) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1035923578652524590) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 8191093043734633545754) (lf 16040714439) (lf 16040714439)) (lf 2056315)) (node (node (lf 10671546515) (lf 1134990678645768216) (lf 10671546515) (lf 10671546515)) (node (lf 12685058213) (lf 1144052852273938544) (lf 12685058213) (lf 12685058213)) (node (lf 16846151899) (lf 8191237171017337569328) (lf 16846151899) (lf 16846151899)) (lf 3514795)) (node (node (lf 4362330137) (lf 1144050654458658936) (lf 4362330137) (lf 4362330137)) (node (lf 68723570860077) (lf 16577331248) (lf 68723570860077) (lf 68723570860077)) (lf 16040911047) (lf 3440961))) (node (node (node (lf 4630585349) (lf 125357412974692) (lf 4630585349) (lf 4630585349)) (node (lf 12550791341) (lf 9150359772062875484200) (lf 12550791341) (lf 12550791341)) (node (lf 1026932878448541828) (lf 96766418878476) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007267)) (node (node (lf 81605370723245044522893318) (lf 954870336271843392) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 954868679756546112) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 8707755000186771390490) (lf 14430150867) (lf 14430150867)) (lf 70926889492541)) (node (node (lf 12416393353) (lf 774711504548495400) (lf 12416393353) (lf 12416393353)) (node (lf 1564839) (lf 74775381041160) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 8781532987974186729532) (lf 140202833862815) (lf 140202833862815)) (lf 3260687)) (node (node (lf 1859747) (lf 8265006119719660945432) (lf 1859747) (lf 1859747)) (node (lf 103916399665325) (lf 13288128563) (lf 103916399665325) (lf 103916399665325)) (lf 1925227) (lf 3342667))) (node (node (node (lf 2617319431) (lf 1135014318951071772) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 9298167911833444024360) (lf 59926403915789) (lf 59926403915789)) (node (lf 180324806459400) (lf 130851279847436) (lf 180324806459400) (lf 180324806459400)) (lf 8389566549)) (node (node (lf 11879456909) (lf 139651063988296) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 1026926275673751616) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 96768029491236) (lf 1761367) (lf 1761367)) (lf 140204578824383)) (node (node (lf 1286173) (lf 1026919680751468596) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 9529876494) (lf 8120639529) (lf 8120639529)) (node (lf 59930162520133) (lf 1071964472044535876) (lf 59930162520133) (lf 59930162520133)) (lf 3408169)) (node (node (lf 125905692598437) (lf 8264852999531353325596) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697964) (lf 1071986465699643500) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 68727060930661) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 878297596391964716) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812916909) (lf 864785693971841068) (lf 130304812916909) (lf 130304812916909)) (node (lf 1941709) (lf 8191237152325639897102) (lf 1941709) (lf 1941709)) (lf 991351)) (node (node (lf 12147957893) (lf 1135032463510175844) (lf 12147957893) (lf 12147957893)) (node (lf 417827) (lf 126451354222664) (lf 417827) (lf 417827)) (node (lf 16711868569) (lf 8707755005684329529380) (lf 16711868569) (lf 16711868569)) (lf 70927023611969)) (node (node (lf 52228882915343) (lf 139647641436232) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819341499) (lf 1112496871106445348) (lf 12819341499) (lf 12819341499)) (node (lf 15906676901) (lf 15972958318) (lf 15906676901) (lf 15906676901)) (lf 3506485)) (node (node (lf 11342766243) (lf 8265006121918684200988) (lf 11342766243) (lf 11342766243)) (node (lf 12819325087) (lf 738665114269679624) (lf 12819325087) (lf 12819325087)) (lf 1135037413930401964) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 837756396941819934) (lf 11342766245) (lf 11342766245)) (node (lf 1614019) (lf 999873892657643528) (lf 1614019) (lf 1614019)) (lf 1144045712428351662)) (node (node (lf 9887652997285959254020) (lf 954870335466537012) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403519221927) (lf 1144009971320029230) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 7305703371390492999706) (lf 16040714383) (lf 16040714383)) (lf 8523833435)) (node (node (lf 14429642887) (lf 85771571232796) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 806222407751811080) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331868826) (lf 8707755012281399296048) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211529)) (node (node (lf 6509797401) (lf 8264843990133075312664) (lf 6509797401) (lf 6509797401)) (node (lf 68723839311925) (lf 891816092325429308) (lf 68723839311925) (lf 68723839311925)) (lf 131407143297191) (lf 3195205))) (node (node (node (lf 9463472261) (lf 138551552508028) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124076) (lf 7822284270745919422504) (lf 128655344124076) (lf 128655344124076)) (node (lf 98531217821735768226848834) (lf 103363488743436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2023651)) (node (node (lf 113810124972175) (lf 1035935129564659776) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416622121) (lf 105560633049152) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 129752707727386) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104664527037)) (node (node (lf 85232590831888008332066826) (lf 1134999474738790440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023591) (lf 806234502648332300) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 130854501072956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375385)) (node (node (lf 55528894308389) (lf 1008889885857742872) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021037) (lf 108863664685126) (lf 139100906021037) (lf 139100906021037)) (lf 8255299691) (lf 3473749))) (node (node (node (lf 4764852231) (lf 1135014319085289502) (lf 4764852231) (lf 4764852231)) (node (lf 12685025453) (lf 1144006672785473576) (lf 12685025453) (lf 12685025453)) (node (lf 1695949) (lf 7231817309306648477710) (lf 1695949) (lf 1695949)) (lf 7852433461)) (node (node (lf 10109185075051814371347) (lf 1135023667417153620) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 106114751783057) (lf 1135012667536048192) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248573974) (lf 7231970443788607258660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1148555360443547838)) (node (node (lf 4093878285) (lf 1026922979286351930) (lf 4093878285) (lf 4093878285)) (node (lf 12416622745) (lf 98415821193230) (lf 12416622745) (lf 12416622745)) (node (lf 13134604257418382426148) (lf 13288603718) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3359023)) (node (node (lf 125906229436549) (lf 756690506821730332) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 630578723212591112) (lf 8523358271) (lf 8523358271)) (lf 13429734148749317144620) (lf 3506533))) (node (node (node (lf 9740205152083657170950) (lf 954870334929666092) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 94565516771372) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 122055320911886) (lf 15906480269) (lf 15906480269)) (lf 2040055)) (node (node (lf 954848893111255172) (lf 1144040762276560998) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1466531) (lf 139646433361992) (lf 1466531) (lf 1466531)) (node (lf 16711950489) (lf 129753378816036) (lf 16711950489) (lf 16711950489)) (lf 70926889525345)) (node (node (lf 122606218076303) (lf 1144030863249358932) (lf 122606218076303) (lf 122606218076303)) (node (lf 138001394393243) (lf 16577232932) (lf 138001394393243) (lf 138001394393243)) (lf 134706081079493) (lf 3473719)) (node (node (lf 11745419427) (lf 9298023790048298139676) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 8707655911099364409352) (lf 17114325151) (lf 17114325151)) (lf 69826572574823) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 9298023791147809767454) (lf 11879653541) (lf 11879653541)) (node (lf 1613893) (lf 84671790792716) (lf 1613893) (lf 1613893)) (lf 70926084202545)) (node (node (lf 918828891648401540) (lf 1116999922052169780) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745419407) (lf 864790092018352180) (lf 11745419407) (lf 11745419407)) (node (lf 123159128408208) (lf 8781442897289941483546) (lf 123159128408208) (lf 123159128408208)) (lf 16980599003)) (node (node (lf 3825410057) (lf 864777999537930270) (lf 3825410057) (lf 3825410057)) (node (lf 1515699) (lf 882803942382665736) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 130853695766576) (lf 69825498701855) (lf 69825498701855)) (lf 3195149)) (node (node (lf 1297089473536049180) (lf 8264898033328603856920) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 95507501207548606221221916) (lf 13154803780) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16711999657) (lf 3162439))) (node (node (node (lf 1155205) (lf 107212585173016) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 9150449844055423057960) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821735768159698950) (lf 8781532961585907662860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056371)) (node (node (lf 927837190414786694) (lf 1144021520621748288) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 62125695672361) (lf 954868681635692608) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531287650685304900) (lf 8781650062872800903194) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 139105000063164)) (node (node (lf 120409073885339) (lf 94567664255020) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543157) (lf 891811141905858572) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 891820486949388356) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 88255274378863047984037892) (lf 9150593950447406153752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472885) (lf 15839158380) (lf 139101174472885) (lf 139101174472885)) (lf 1941739) (lf 3473751))) (node (node (node (lf 13355786375) (lf 107213658587176) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 783720897994670124) (lf 11611185293) (lf 11611185293)) (node (lf 1695939) (lf 7305649321597894688782) (lf 1695939) (lf 1695939)) (lf 16712114357)) (node (node (lf 10403111059) (lf 1144031966183538774) (lf 10403111059) (lf 10403111059)) (node (lf 106114751733905) (lf 9372081002112122585152) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038103) (lf 8781496945983028166692) (lf 14967038103) (lf 14967038103)) (lf 70927023841393)) (node (node (lf 12684861581) (lf 1116998270368809024) (lf 12684861581) (lf 12684861581)) (node (lf 16711688377) (lf 882803943590625306) (lf 16711688377) (lf 16711688377)) (node (lf 15906676963) (lf 8781713137456840015942) (lf 15906676963) (lf 15906676963)) (lf 3178801)) (node (node (lf 8412526037914533249156) (lf 783712104586002460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 639585922467348488) (lf 4228243487) (lf 4228243487)) (lf 139104127639781) (lf 3424615))) (node (node (node (lf 684626317392527492) (lf 1135014320024813612) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941189316623) (lf 1144008871808729132) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 999877191192526862) (lf 7449862223) (lf 7449862223)) (lf 2039929)) (node (node (lf 954862087519273092) (lf 1135043458626453624) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11363464596172608782372) (lf 1117015860944175200) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 136353804877976) (lf 8781650068370359042084) (lf 136353804877976) (lf 136353804877976)) (lf 70926621089857)) (node (node (lf 855771350710796430) (lf 1144037460319125600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 1112518861339328548) (lf 1548349) (lf 1548349)) (lf 1892455) (lf 3391803)) (node (node (lf 15503515783) (lf 9150593952646429409308) (lf 15503515783) (lf 15503515783)) (node (lf 8657575997) (lf 107761266884616) (lf 8657575997) (lf 8657575997)) (lf 110620845065368920025317422) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 1144000075715706908) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118384) (lf 8781541966586139164680) (lf 869299194305118384) (lf 869299194305118384)) (lf 140203773485231)) (node (node (lf 106507) (lf 1026927929101942830) (lf 106507) (lf 106507)) (node (lf 11142328850567662002214) (lf 864786793483468846) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1958095) (lf 7231862351899992031258) (lf 1958095) (lf 1958095)) (lf 2040053)) (node (node (lf 10671562903) (lf 810731505474502680) (lf 10671562903) (lf 10671562903)) (node (lf 12685090997) (lf 9372081019704308629600) (lf 12685090997) (lf 12685090997)) (node (lf 6376087579) (lf 8707709976285125509168) (lf 6376087579) (lf 6376087579)) (lf 3162371)) (node (node (lf 2080612377) (lf 138548129792112) (lf 2080612377) (lf 2080612377)) (node (lf 33539064504365) (lf 1112496871911751728) (lf 33539064504365) (lf 33539064504365)) (lf 16040911075) (lf 3309885))) (node (node (node (lf 873787397950718084) (lf 107215269789760) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879653513) (lf 7084324435803647606824) (lf 11879653513) (lf 11879653513)) (node (lf 11953940565910645915652) (lf 8707601870102859120652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 111830139851395718072385586)) (node (node (lf 9961593097067773902854) (lf 1135014320964337722) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 9298023806540972556346) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 8707745992987516633114) (lf 5839167571) (lf 5839167571)) (lf 16846119099)) (node (node (lf 12416393353) (lf 86871083188254) (lf 12416393353) (lf 12416393353)) (node (lf 1564851) (lf 16577003528) (lf 1564851) (lf 1564851)) (node (lf 140202833862875) (lf 7305793462074738245692) (lf 140202833862875) (lf 140202833862875)) (lf 3162383)) (node (node (lf 1351843) (lf 9297942723055982067736) (lf 1351843) (lf 1351843)) (node (lf 106115557187757) (lf 1071964475467087940) (lf 106115557187757) (lf 106115557187757)) (lf 136354878750888) (lf 3490121))) (node (node (node (lf 13221798021) (lf 1008913529384468508) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 1144006672785145896) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466157489704943750) (lf 891789700623810572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121131093)) (node (node (lf 9731956873) (lf 13087146056) (lf 9731956873) (lf 9731956873)) (node (lf 11216124835161333678124) (lf 9150593972437638709312) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1745093) (lf 6936768495413189017636) (lf 1745093) (lf 1745093)) (lf 115457138711704186634747966)) (node (node (lf 981886983952629915) (lf 1116987275252531244) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543129) (lf 806234502782550030) (lf 4362543129) (lf 4362543129)) (node (lf 15504023779) (lf 8707863109667572662340) (lf 15504023779) (lf 15504023779)) (lf 3227941)) (node (node (lf 125906229436579) (lf 9298275989428408090648) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971885) (lf 1048627) (lf 139100905971885) (lf 139100905971885)) (lf 2056427) (lf 3277151))) (node (node (node (lf 13356032135) (lf 1116999921246863400) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 7084387488397454164012) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925339) (lf 96766553096206) (lf 1925339) (lf 1925339)) (lf 16443547829)) (node (node (lf 10537345157) (lf 1144037463741677664) (lf 10537345157) (lf 10537345157)) (node (lf 864788446778294416) (lf 1135030259721961544) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711868629) (lf 882795695508586532) (lf 16711868629) (lf 16711868629)) (lf 70927023808577)) (node (node (lf 2080563215) (lf 9664593992) (lf 2080563215) (lf 2080563215)) (node (lf 1531963) (lf 792723697793630244) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 14899216478) (lf 125909316706469) (lf 125909316706469)) (lf 3375413)) (node (node (lf 3154452519) (lf 9297996768450533867548) (lf 3154452519) (lf 3154452519)) (node (lf 12953575583) (lf 7231862342004387381256) (lf 12953575583) (lf 12953575583)) (lf 1135037413930598604) (lf 3244397)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 10920724715757726105608) (lf 756691603649003550) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115490054320) (lf 130851011411976) (lf 106115490054320) (lf 106115490054320)) (lf 1144045712696983726)) (node (node (lf 1206980094170578948) (lf 1144021519413788718) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702671) (lf 95665028399150) (lf 11879702671) (lf 11879702671)) (node (lf 13893165199) (lf 8707601877799440515098) (lf 13893165199) (lf 13893165199)) (lf 8523849851)) (node (node (lf 14429642899) (lf 1143997877900525592) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 9372081032898448162936) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 8707746005082144538672) (lf 14967070875) (lf 14967070875)) (lf 3547567)) (node (node (lf 6509813785) (lf 1144052853481914492) (lf 6509813785) (lf 6509813785)) (node (lf 68723570860061) (lf 1112518862144634928) (lf 68723570860061) (lf 68723570860061)) (lf 16040911015) (lf 3522881))) (node (node (node (lf 2483134469) (lf 126456924602470) (lf 2483134469) (lf 2483134469)) (node (lf 12550774947) (lf 9371720700947792756776) (lf 12550774947) (lf 12550774947)) (node (lf 1026937276495052932) (lf 8707655913298387664908) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007251)) (node (node (lf 87420906365063) (lf 963877535526600768) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189365801) (lf 1008911876090298432) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 8781541976481743814682) (lf 14698586323) (lf 14698586323)) (lf 14020102025499227619388)) (node (node (lf 1269787) (lf 864783497096069160) (lf 1269787) (lf 1269787)) (node (lf 1564823) (lf 98415418540040) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 108864268189756) (lf 140202699612319) (lf 140202699612319)) (lf 3293455)) (node (node (lf 1351717) (lf 864774698855563288) (lf 1351717) (lf 1351717)) (node (lf 103916399665309) (lf 13289021510) (lf 103916399665309) (lf 103916399665309)) (lf 7449976939) (lf 3375445))) (node (node (node (lf 4764803079) (lf 1144021518205829148) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 9371954888128416448552) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 9396289548) (lf 745551) (lf 745551)) (lf 8389566517)) (node (node (lf 11879456905) (lf 1008922877850550356) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526737) (lf 9150611986836148224064) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232641470535) (lf 8191147092427720228900) (lf 52232641470535) (lf 52232641470535)) (lf 140203773386943)) (node (node (lf 1946378253) (lf 864793392700719162) (lf 1946378253) (lf 1946378253)) (node (lf 8120639513) (lf 12013649934) (lf 8120639513) (lf 8120639513)) (node (lf 59930162520101) (lf 122059079008326) (lf 59930162520101) (lf 59930162520101)) (lf 3424553)) (node (node (lf 125906229469349) (lf 6346436651858344083484) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 129754385612908) (lf 1564735) (lf 1564735)) (lf 62129722662957) (lf 3375461))) (node (node (node (lf 9740061028098481635332) (lf 878300894926897196) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 9150449846254446313516) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679501) (lf 882783600880680974) (lf 1679501) (lf 1679501)) (lf 1040503)) (node (node (lf 14295670937) (lf 1144039662764933220) (lf 14295670937) (lf 14295670937)) (node (lf 417811) (lf 1144040757645852744) (lf 417811) (lf 417811)) (node (lf 16711950549) (lf 8781541981979301953572) (lf 16711950549) (lf 16711950549)) (lf 70926889590897)) (node (node (lf 87421577519247) (lf 1008922874427998292) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559963) (lf 11006271524) (lf 105016045559963) (lf 105016045559963)) (node (lf 16443547845) (lf 1071978765695696990) (lf 16443547845) (lf 16443547845)) (lf 3522869)) (node (node (lf 11745435815) (lf 8412580074508629049372) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 7231916385199915925512) (lf 17114325179) (lf 17114325179)) (lf 9298226494919463764140) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 864777994706092062) (lf 11879653543) (lf 11879653543)) (node (lf 1630403) (lf 1062924287440945160) (lf 1630403) (lf 1630403)) (lf 9372022478413690945710)) (node (node (lf 95118293082253) (lf 1008913530995081268) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015240155279) (lf 7084387492795500675124) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101190289) (lf 96767358402586) (lf 15101190289) (lf 15101190289)) (lf 8523833403)) (node (node (lf 7895918115861830975622) (lf 954848892573876252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466995) (lf 806229004821676040) (lf 466995) (lf 466995)) (node (lf 1826911) (lf 8781541988576371720240) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 6510092317) (lf 7084261376612771282968) (lf 6510092317) (lf 6510092317)) (node (lf 68723839311917) (lf 12616958003) (lf 68723839311917) (lf 68723839311917)) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 1122437) (lf 139651064135806) (lf 1122437) (lf 1122437)) (node (lf 128655344107682) (lf 8265006128515753967656) (lf 128655344107682) (lf 128655344107682)) (node (lf 98530627489893313900199942) (lf 107761535320076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023603)) (node (node (lf 113811198713999) (lf 107215269527616) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688745) (lf 1116998268757803072) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 130852219371546) (lf 1744981) (lf 1744981)) (lf 139105000128748)) (node (node (lf 85232590957989897477251082) (lf 1144006673993547816) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023575) (lf 846775145632071692) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194654) (lf 12617515068) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3408153)) (node (node (lf 55528894341157) (lf 83570400493592) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021021) (lf 135802974634054) (lf 139100906021021) (lf 139100906021021)) (lf 16040960235) (lf 3490133))) (node (node (node (lf 9597689991) (lf 878296496611885096) (lf 9597689991) (lf 9597689991)) (node (lf 11879686285) (lf 9298275998224501112872) (lf 11879686285) (lf 11879686285)) (node (lf 1679555) (lf 84671925010446) (lf 1679555) (lf 1679555)) (lf 16980582645)) (node (node (lf 1237139) (lf 1144030866671910996) (lf 1237139) (lf 1237139)) (node (lf 106114751766697) (lf 1144019866925006912) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038163) (lf 7305757420083579682852) (lf 14967038163) (lf 14967038163)) (lf 1148553160883421374)) (node (node (lf 10537361549) (lf 105562780532800) (lf 10537361549) (lf 10537361549)) (node (lf 16711622837) (lf 135799216537614) (lf 16711622837) (lf 16711622837)) (node (lf 13134568224772871192612) (lf 8707863110767084290118) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408175)) (node (node (lf 6641602578041397330052) (lf 774704902646890524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 78074452492296) (lf 4228341807) (lf 4228341807)) (lf 13429788193594314407980) (lf 3539301))) (node (node (node (lf 9740205152083657170948) (lf 1026927928967725100) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812884109) (lf 1135001672419442732) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 129751902421006) (lf 6375989319) (lf 6375989319)) (lf 2089207)) (node (node (lf 954862087519273106) (lf 136352529055856) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466515) (lf 1135043453861691464) (lf 1466515) (lf 1466515)) (node (lf 136354475983060) (lf 130852890460196) (lf 136354475983060) (lf 136354475983060)) (lf 70926889525313)) (node (node (lf 122608365592731) (lf 1008923973939626070) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325083) (lf 1062939679261089828) (lf 12819325083) (lf 12819325083)) (lf 134706081079461) (lf 3506487)) (node (node (lf 15503515811) (lf 85769423749148) (lf 15503515811) (lf 15503515811)) (node (lf 1581121) (lf 7231970428395444469768) (lf 1581121) (lf 1581121)) (lf 62129856897071) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 1008893184392626206) (lf 101716168319113) (lf 101716168319113)) (node (lf 55531042054213) (lf 8191048000041778364428) (lf 55531042054213) (lf 55531042054213)) (lf 70926084186161)) (node (node (lf 918828892453732493) (lf 1135014320561684532) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452263) (lf 9298023803242437673012) (lf 16040452263) (lf 16040452263)) (node (lf 13826097296) (lf 7305757414586021543962) (lf 13826097296) (lf 13826097296)) (lf 16980598971)) (node (node (lf 1261038683667218440) (lf 86871082860574) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564857) (lf 891811141637423112) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 11812208688) (lf 69825364451359) (lf 69825364451359)) (lf 3244301)) (node (node (lf 1297089473536049176) (lf 774702703623634968) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 95509714830349899919622172) (lf 999906881429028932) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16711983273) (lf 3211591))) (node (node (node (lf 11074117765) (lf 1116999920173121560) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 9298023796645367906344) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575865442498) (lf 882782501369053196) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1859763)) (node (node (lf 927837191354318991) (lf 117660831105096) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 62126769446957) (lf 9150539929242110165056) (lf 62126769446957) (lf 62126769446957)) (node (lf 186924762046532) (lf 999883788262293530) (lf 186924762046532) (lf 186924762046532)) (lf 1139548161054703804)) (node (node (lf 102815008776339) (lf 954857688666898476) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639465) (lf 12013633548) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 122058944790596) (lf 8657838175) (lf 8657838175)) (lf 3178785)) (node (node (lf 88255274414894044026257412) (lf 9298167903037351002136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557073053) (lf 16577822828) (lf 106115557073053) (lf 106115557073053)) (lf 16040943843) (lf 3490135))) (node (node (node (lf 10134610055) (lf 954870334661230632) (lf 10134610055) (lf 10134610055)) (node (lf 15906218149) (lf 6862999537914772619308) (lf 15906218149) (lf 15906218149)) (node (lf 1794255) (lf 90169483231246) (lf 1794255) (lf 1794255)) (lf 16980549861)) (node (node (lf 14161240211) (lf 1026943873429831776) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544936) (lf 1144030862041055304) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430036119) (lf 7305793448880598712356) (lf 14430036119) (lf 14430036119)) (lf 70927023841377)) (node (node (lf 103364630364300) (lf 1135012668878323776) (lf 103364630364300) (lf 103364630364300)) (node (lf 12416524441) (lf 10335182874) (lf 12416524441) (lf 12416524441)) (node (lf 15369789637) (lf 1062958372301406278) (lf 15369789637) (lf 15369789637)) (lf 3211569)) (node (node (lf 8412526040113556504708) (lf 6862999529118679597084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 84671522357256) (lf 8523341871) (lf 8523341871)) (lf 139104127639725) (lf 3457383))) (node (node (node (lf 756683911430455428) (lf 1144021519279570988) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026184060943) (lf 9372080991117006307372) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 1062927585975828494) (lf 6375989263) (lf 6375989263)) (lf 1693423836756623476)) (node (node (lf 2080579607) (lf 1144050657881211000) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337380) (lf 1135030259722092640) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136354475983000) (lf 8781713118765142343716) (lf 136354475983000) (lf 136354475983000)) (lf 70926620958785)) (node (node (lf 999886538786652302) (lf 125353990160484) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222026805) (lf 98417297588260) (lf 35738222026805) (lf 35738222026805)) (lf 13208400242012121219142) (lf 3440955)) (node (node (lf 8486285992611741450374) (lf 9298167905236374257692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8657575985) (lf 8191237149027105013768) (lf 8657575985) (lf 8657575985)) (lf 110621361578709332567638062) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3473785) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 9298275991627431346204) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624304824) (lf 891787501600555016) (lf 106115624304824) (lf 106115624304824)) (lf 140203773452463)) (node (node (lf 122891) (lf 107214061568046) (lf 122891) (lf 122891)) (node (lf 11142328850567594819598) (lf 1008901980485648430) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695887) (lf 7305649328194964455450) (lf 1695887) (lf 1695887)) (lf 16712114361)) (node (node (lf 10268893319) (lf 864774701003046936) (lf 10268893319) (lf 10268893319)) (node (lf 12416622757) (lf 1135043453861691504) (lf 12416622757) (lf 12416622757)) (node (lf 12765696389844703002650) (lf 7305793455477668479024) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227907)) (node (node (lf 4362330141) (lf 139647641436272) (lf 4362330141) (lf 4362330141)) (node (lf 68723570860085) (lf 11811577904) (lf 68723570860085) (lf 68723570860085)) (lf 15504007367) (lf 3350935))) (node (node (node (lf 872488965) (lf 13087408200) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 774711499716657192) (lf 12416524425) (lf 12416524425)) (node (lf 1026937276964839618) (lf 738667313292935180) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2023669)) (node (node (lf 9961593105863866925062) (lf 1144021520219095098) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 102262098165818) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 882790197950447642) (lf 6107603027) (lf 6107603027)) (lf 9372081034554964132026)) (node (node (lf 1253513) (lf 1116979578671136798) (lf 1253513) (lf 1253513)) (node (lf 1466535) (lf 999897532694511624) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 107764756545596) (lf 140202833862871) (lf 140202833862871)) (lf 3211535)) (node (node (lf 15235063971) (lf 9371729699350954491928) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187741) (lf 107764153057348) (lf 106115557187741) (lf 106115557187741)) (lf 16644882600) (lf 3162443))) (node (node (node (lf 1105927) (lf 107212853608476) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 1008898683024703528) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 122055186694156) (lf 40136939708425) (lf 40136939708425)) (lf 8121131061)) (node (node (lf 11879456911) (lf 136352529055816) (lf 11879456911) (lf 11879456911)) (node (lf 11216124835161333678120) (lf 9298167925027583557696) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 2007253) (lf 7231916400593078714404) (lf 2007253) (lf 2007253)) (lf 115457138711704186634616894)) (node (node (lf 981886983818403986) (lf 1135001673762045996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120705081) (lf 846754799298174990) (lf 8120705081) (lf 8120705081)) (node (lf 8634112179769926238370) (lf 999906878006476868) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309861)) (node (node (lf 99517413531813) (lf 7084261378811794538524) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971869) (lf 1466496) (lf 139100905971869) (lf 139100905971869)) (lf 1941613) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 1135014319756378152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398220994) (lf 103363622961166) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 16443416757)) (node (node (lf 12147990681) (lf 125357412712548) (lf 12147990681) (lf 12147990681)) (node (lf 434227) (lf 1144037459110920264) (lf 434227) (lf 434227)) (node (lf 16711950551) (lf 108862657576996) (lf 16711950551) (lf 16711950551)) (lf 70927023743073)) (node (node (lf 4228112399) (lf 136349106503752) (lf 4228112399) (lf 4228112399)) (node (lf 11585104751533025091634) (lf 846766893926080548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16443613413) (lf 130857722298476) (lf 16443613413) (lf 16443613413)) (lf 3391797)) (node (node (lf 6912548903) (lf 864776895194464284) (lf 6912548903) (lf 6912548903)) (node (lf 17114341567) (lf 90169080578056) (lf 17114341567) (lf 17114341567)) (lf 1135037413930598572) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724719606218145800) (lf 7084324430306089467934) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 565315) (lf 9127854088) (lf 565315) (lf 565315)) (lf 1076488969238724782)) (node (node (lf 1206988890263601156) (lf 878307492533633076) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040468655) (lf 1116988373153153070) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 8781388854094412939290) (lf 16040845519) (lf 16040845519)) (lf 8389615707)) (node (node (lf 10671546503) (lf 711654512695427100) (lf 10671546503) (lf 10671546503)) (node (lf 16443220149) (lf 2023475) (lf 16443220149) (lf 16443220149)) (node (lf 14698569883) (lf 108863462883376) (lf 14698569883) (lf 14698569883)) (lf 3383707)) (node (node (lf 6510092319) (lf 5829873772398985314328) (lf 6510092319) (lf 6510092319)) (node (lf 35738221977645) (lf 882808893070671932) (lf 35738221977645) (lf 35738221977645)) (lf 15503777959) (lf 3547567))) (node (node (node (lf 4630618117) (lf 13087408240) (lf 4630618117) (lf 4630618117)) (node (lf 102266259734690) (lf 783718698971414568) (lf 102266259734690) (lf 102266259734690)) (node (lf 1630279) (lf 792710508821479436) (lf 1630279) (lf 1630279)) (lf 2007219)) (node (node (lf 96216999387271) (lf 1008913531800387648) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622125) (lf 1026926274868215872) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 891797397205205018) (lf 14698602707) (lf 14698602707)) (lf 14020088513050675347516)) (node (node (lf 32437673631771) (lf 92368640999464) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023615) (lf 74775381598216) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 122058407919676) (lf 140202699579551) (lf 140202699579551)) (lf 3326223)) (node (node (lf 29140078370853) (lf 9298023787849274884120) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021045) (lf 1062958375723958342) (lf 139100906021045) (lf 139100906021045)) (lf 8255283307) (lf 3391829))) (node (node (node (lf 1543626759) (lf 878307491057238046) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865974057410596) (lf 1116985074618597416) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 876635) (lf 1062926486464200716) (lf 876635) (lf 876635)) (lf 7852564565)) (node (node (lf 792713258540826760) (lf 116561319690324) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783081) (lf 9371972915721065496640) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104422856248672278) (lf 8707655926492527198244) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1148555360443678942)) (node (node (lf 4093878299) (lf 102264245649466) (lf 4093878299) (lf 4093878299)) (node (lf 12953526453) (lf 16577052686) (lf 12953526453) (lf 12953526453)) (node (lf 64328745918533) (lf 129755660517446) (lf 64328745918533) (lf 64328745918533)) (lf 3457321)) (node (node (lf 99517413499013) (lf 6420223628153316507676) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592315) (lf 135805524770924) (lf 4362592315) (lf 4362592315)) (lf 68727060930605) (lf 3391845))) (node (node (node (lf 9740205143286557491204) (lf 878307491996762156) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 9298023798844391161900) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 108861181181966) (lf 15906480325) (lf 15906480325)) (lf 974951)) (node (node (lf 14295670941) (lf 126456924340326) (lf 14295670941) (lf 14295670941)) (node (lf 1482931) (lf 136347495825480) (lf 1482931) (lf 1482931)) (node (lf 15101239449) (lf 891802894763343908) (lf 15101239449) (lf 15101239449)) (lf 70926889590881)) (node (node (lf 122606218076311) (lf 1117009265485086804) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107355) (lf 12013830180) (lf 12685107355) (lf 12685107355)) (node (lf 16443547813) (lf 1071986462277091436) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 11342766215) (lf 864776897878818844) (lf 11342766215) (lf 11342766215)) (node (lf 12819226783) (lf 96766150443016) (lf 12819226783) (lf 12819226783)) (lf 1135037413527748780) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 8265006123018195828766) (lf 11342766217) (lf 11342766217)) (node (lf 1728707) (lf 78074720927756) (lf 1728707) (lf 1728707)) (lf 70926084202605)) (node (node (lf 774704907479523460) (lf 1026927929504596020) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131404458762415) (lf 9297996781644673400884) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101173905) (lf 8191147086930162090010) (lf 15101173905) (lf 15101173905)) (lf 17114833147)) (node (node (lf 1253401) (lf 1026906486611935260) (lf 1253401) (lf 1253401)) (node (lf 417831) (lf 806234502379896840) (lf 417831) (lf 417831)) (node (lf 69825498701911) (lf 122057602613296) (lf 69825498701911) (lf 69825498701911)) (lf 3326217)) (node (node (lf 6510092313) (lf 711652308840333336) (lf 6510092313) (lf 6510092313)) (node (lf 68723839311901) (lf 16577429564) (lf 68723839311901) (lf 68723839311901)) (lf 16711999717) (lf 3293509))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 128655344124066) (lf 8412580081105698816040) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217785703672605851654) (lf 8191237151226128269324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056419)) (node (node (lf 783713206245908614) (lf 1116999922857476160) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 62126769446959) (lf 1135012667535720512) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531287650685304900) (lf 10335813658) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1139548161054703804)) (node (node (lf 102815008792731) (lf 837764098355052588) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 882803942651101196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161129118) (lf 108864805060676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490073)) (node (node (lf 88253503491431971867082756) (lf 1143997876692123672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138605) (lf 14898937907) (lf 106115557138605) (lf 106115557138605)) (lf 15906726115) (lf 3359063))) (node (node (node (lf 10134560903) (lf 878300894658461736) (lf 10134560903) (lf 10134560903)) (node (lf 15906250925) (lf 9372062974519473537064) (lf 15906250925) (lf 15906250925)) (node (lf 1794253) (lf 693632416530776078) (lf 1794253) (lf 1794253)) (lf 16712114405)) (node (node (lf 1269907) (lf 117660831318102) (lf 1269907) (lf 1269907)) (node (lf 97318390276241) (lf 9298276011418640646208) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134471) (lf 103365099356196) (lf 14430134471) (lf 14430134471)) (lf 9408965512754617893054)) (node (node (lf 12684861595) (lf 1026926277821235264) (lf 12684861595) (lf 12684861595)) (node (lf 12953526441) (lf 846761396367941658) (lf 12953526441) (lf 12953526441)) (node (lf 13134604253569890156580) (lf 8781650087062056714310) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457327)) (node (node (lf 8412526040113757855906) (lf 7084333436405832597532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 8190993954647226564616) (lf 4228341791) (lf 4228341791)) (lf 13429788191944845590572) (lf 3359079))) (node (node (node (lf 92918464454791) (lf 107213927350316) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709976289488437388) (lf 1144008871808401452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 130851414065166) (lf 7449731143) (lf 7449731143)) (lf 2023655)) (node (node (lf 954862087250788484) (lf 138551552344176) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1482805) (lf 1144050653250650184) (lf 1482805) (lf 1482805)) (node (lf 123159665344664) (lf 11006902308) (lf 123159665344664) (lf 123159665344664)) (lf 70926889394241)) (node (node (lf 122606218043535) (lf 1144031962760986710) (lf 122606218043535) (lf 122606218043535)) (node (lf 16845856923) (lf 1062947929356861476) (lf 16845856923) (lf 16845856923)) (lf 130307497435301) (lf 3522871)) (node (node (lf 11745419399) (lf 1144000075715379228) (lf 11745419399) (lf 11745419399)) (node (lf 4362575921) (lf 103363220307976) (lf 4362575921) (lf 4362575921)) (lf 69826438291503) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 86868935376926) (lf 12416524453) (lf 12416524453)) (node (lf 11953868501719538221060) (lf 6493992581253686394892) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1657395039200706608)) (node (node (lf 918828892453707908) (lf 1144021519816441908) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226767) (lf 98963563282484) (lf 12819226767) (lf 12819226767)) (node (lf 123159128408208) (lf 103364428267546) (lf 123159128408208) (lf 123159128408208)) (lf 17114816747)) (node (node (lf 10268893321) (lf 963857191340261406) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 9127223304) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 8707863098672456384560) (lf 69825364418591) (lf 69825364418591)) (lf 3260685)) (node (node (lf 1297089473536032792) (lf 774702706307989528) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 95509714816837451367415836) (lf 1112511166905303108) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16644882660) (lf 3227975))) (node (node (node (lf 13221601413) (lf 1135014318682636312) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 9371810772940340330536) (lf 59926672416805) (lf 59926672416805)) (node (lf 963883583311200390) (lf 108861046964236) (lf 963883583311200390) (lf 963883583311200390)) (lf 9224480056518695862450)) (node (node (lf 927837191354310790) (lf 123158389325896) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 62126769446953) (lf 9371900858127027437632) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916741) (lf 8781713113267584204826) (lf 14295916741) (lf 14295916741)) (lf 139104597409980)) (node (node (lf 120409073901723) (lf 963864887921655852) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 16577036300) (lf 3825639449) (lf 3825639449)) (node (lf 1843423) (lf 129755526299716) (lf 1843423) (lf 1843423)) (lf 3211553)) (node (node (lf 88255274414894044227608580) (lf 1116976278525575192) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472877) (lf 15972810803) (lf 139101174472877) (lf 139101174472877)) (lf 16846282987) (lf 3539287))) (node (node (node (lf 11208351879) (lf 1008913530189774888) (lf 11208351879) (lf 11208351879)) (node (lf 12684992653) (lf 7084360466799689891884) (lf 12684992653) (lf 12684992653)) (node (lf 1925327) (lf 8707601871202370748430) (lf 1925327) (lf 1925327)) (lf 16980549845)) (node (node (lf 10537345171) (lf 123158389456992) (lf 10537345171) (lf 10537345171)) (node (lf 797232803100295312) (lf 1144031961552699464) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976533143) (lf 107763145932836) (lf 122609976533143) (lf 122609976533143)) (lf 70927023841345)) (node (node (lf 1302559) (lf 1144019868133081152) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 16577151002) (lf 16711622825) (lf 16711622825)) (node (lf 15369789605) (lf 1071965571556163654) (lf 15369789605) (lf 15369789605)) (lf 3260721)) (node (node (lf 8412526040113757855876) (lf 7084360458003596869660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341855) (lf 8191047997842755108872) (lf 8523341855) (lf 8523341855)) (lf 139104127590605) (lf 3539303))) (node (node (node (lf 756688309476966532) (lf 878307492130979886) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 810743595270570030) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 1071934785230585870) (lf 7449731087) (lf 7449731087)) (lf 13872528070710259515448)) (node (node (lf 5838675991) (lf 1144052856904466556) (lf 5838675991) (lf 5838675991)) (node (lf 11363716799950966136882) (lf 1144037459111051360) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 136354475966616) (lf 1062939680603734052) (lf 136354475966616) (lf 136354475966616)) (lf 70926084087873)) (node (node (lf 999903581552459926) (lf 1135032460087623780) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738222026797) (lf 135800692932644) (lf 35738222026797) (lf 35738222026797)) (lf 13208400242012121219110) (lf 3473723)) (node (node (lf 1384489) (lf 9371954881531346681884) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241712) (lf 882780302345797640) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 110621361578709332299202606) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p26126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4419b47ef8f8e1fba2b6c55d0ada18fa77ec6c30bf9396e2498e5a9df701040ec4ef9805e092c2a887089def1a7411a4ef380ae3bca77ac54903fe15ec2d14ef380b20cda778c5ad0bf9369672c806f069236926f6cded04153bbe01980988e2f1e1c38b4083844a0206040801101053bb62e0828f04613bae0268e5883bf087c19b41d783be00540eb4ee98cba1af2773c35901e13b9625685129dc705b419b4ee18e7a066a113c227066d1dde18c878f0eed1cee407873a9dbf007c07b4e8d8b863a3276ec33700be0a6c05f4edb8b52169c2a285949db3104c23484289daf30cc76ac14d193d3b4e389871b901e1c6a768c3fd15653b3e29f84989d9b12d427f4045882601142154d8585e23612765c6a10da53b266fd86109d8f295452586e314b13b166e782c49d870a7c19b437985e20fac1bc4ec182a6053c60d4ebf8546360a75ec6a907393aee17883789d730a8c2e082309d6f1aac63c4eb585ee03da759c3f705893ac62e2863e9d5f069411a4ead8b8208ca3b1c7870ec53aae18381d49d5312ac31f47f78fee1892753c03b02aa035c07c4e958546170474a4e698d9218fa03ac1731cd101ce03a800100e53a96064849a9d4710642e184669d3f171474f4ea180aa031405c4e9f8b8618fa74ec01b045d3a6e151881c9d3316fc2de863e9d2f0fdc0cd4e95846e006c05f4e93882600e42154e91803608da3d7c27902be02fa39ac7350f5d3a3e08b80f2828b14340a24e8d835608da73bc03d1ced3a2e20c863e9d13096c35f4e87834a08ba742c1a503a93a0e1ab84049d030c1c07b4e7f8026051a6eec25b1bb939c601e81a51ce139f60618ddc9cf714340a44e7980aa031425147838fda1e0a391c7870e4539de12d809e8e831fb43a04e758b82395611b8e55046520762e086108fb71f6c402881c9ce717042334e7184b60752737c2a30b821afa736c1010f6d39ae2e082369cd3035c28681429ccf009c0474e6588ae114c731c6790cea14c2730c17907e202fa72fc45908a639762c5860e9cb70a6405d4e59804e01c272bc0f3077203da72ac1a504ed394e0d282369ca309640d281d89c97392c0474e4f898a03ca726c2f505e60092725cd910ba906de10281b69c930a843084e478b161102722c2a301751d863e387609c8711cc04f4e41844e049403f4d7183ce35c271fcd910ba51f9e3e387e68a7311c404f45358a72117429a4dfb8cea0fb46fd46d38cea1b4a71ec03908591c96392880d0e211eae3d584509c770f9c20247158ffa1c523f1c7270f13203c3f143698f120bfa097c2e9025e0da271cc321063a05ea40cc81b103138de282816b026538d6196840a9c6738b40474e318e4e1e4e40787929c5f1ce438c4e2d8e461e1c3cc4e2b877603c2714c79f0ffa1ca2713c66f1ae13896093807a8ef3206c3bc4e238ab618fa710c18105fd387e1e485e89c3b161431f4e1b89b214ca70cc3e50815381633583411c09384e1f8860e8f6f19ac3228d890d02384c3db4da584161db618c8da50e911c36386876c85ff0b9c17f4e178cea1a5c3674e1590261eba709c81b0ffd382e1a5866b1c151d3e3f9874e9c231e2c401c8051005383e33080f69c1b197435c4e0b841e1a04704c74f0fe6201a703c34b0cd60b9c32381af1c0b1a0417e81818ece20020bec17d065a0602701c71b101e1cfa700c6370d6937fe33086b88f1b1c343c64dfd87ce102a3fac7bb0fbb1fcc3ee473590261cd2387c70f0fea1892399cdeb0e651e263c4876790261d9a6fdc6a30da51dbe387876f06311d36402874c8faf206c3eb4df98c760cda6fbc6970c7d37d62c683368e6f07542bc470b8e161cda6f9c2f10cea1a8c31f431385de0c4a6f8c12700fd37be1ea869106cf0ba41b34ded8fae206c3a44deb90361eda6f4c6970da1379e2dd86bf834a08c235dc6bf0c521aea206c65f0d791026206831d081128d651f8a350dc628ea6f2cac915fe1bec5814de395a22c1c36f8b089bc3035c0a14ddf87ce1b4a6eec03d1b1d376e01d80989bb3136421f4dd784e611cc01e809a8f2b1ff43ca4dd586561012269c67109a5110620a844084cf099c04d47578fe61d5a6e9c02d047a023c6e8c2c31b9f1c6c407875c9b9b0a3c3074709811e1c7438487950841372e2078551084137262078551006210826e3c1f503e6183a6e2c5bb08cd370e2da84669b8306ac31f47978f2e1d1e3e387469b7f1a6c35c4dbd8a1218fa6ddc5b50bd136e613e80a69b6f121c24e4db58a1a119a6c6c02d1b1a023e042808e84ab032c12a4db380620814223804d00e1029e04380a69b63121c6d7425584aa363a6d7c28d017536b600d80151b57089403e4da986b2102a3cdc80d0f35369e30c85d29b4b206c3b74da3843201f26d0c053014d367e110807c9b3b11ac6cdc485093936661f9869701c9365e38c8d95901a1c9239cc80d0e71364e39d880f0e4d36463f387c70e41363e236809a9b1b06ec38e87458ffa1d12251c4870175128625084530945362e32586ac9b13129426740e58cea14ac36940df81be03940124d878cee07c419b4d8587da1a8c1bc4d83892602fa6c0c6750c0e35fe0fc85949afb17d40f482849af7138408484fe9af3150c2a94d7785ae025413b4d758446085419b4d7386760df41ff4d718a8615fa0e4c1c10392009233ec66b0cf9) (q (ReplayFast.packedGroup 6 0x1c427f7c6730b413d9e2f785e90d323d9a383c00f0e39034e06987069fdb36440474feb8cce18fa7f4c2c301523f9e6ca875a9fcb11f40b480a89fc736547e847e5803201fa3a2c50d030506ee260863e80db1f943f487150e8a1d8c0dd82c9001206440364fe18b6a18427efc7911d1d3f7639787aa9c6300ac23c84471c8e38c42104fcd8cca3f327aec5c11eb93f6e09480f29fb300240384db3888e00ac6d94fd78d3a3aea3cbc79703753c0e38b80709b6736cc2a88f029f77142c7dd4471807611c478a4fd5806215442124fd180a63f427e9c47f01493f4623c80a49f9f137421f4e8f8056107c03784b51d1d3f360e883129f9709f40544fc980b63f026dcc47f1b713f1e1a0867e9f8b04ac7614fc380c23f0620a87ea87db1a8c1f686d09f7f0fac0a34fbd84da026a799c5c51e651586288850f0ac215cc31f4fbb8b8a119a7dcc5fb0fde1cb27dbc1611c8d369e2a882278b5a369a10bc217044d3e6e0958f9a852302e414880ba9f6b10744584ec385363b0a7d9c17702f20cda148c3ef05213ec6389871b1d3507160e280249f5f0c740bf4fad82c614140994e8182523a02771c05d00be0cda6f6c1711dc518963da86248f73079c6f687f2899f129426784b91c2a1ee2791c46f1e453eae2378f149f5304947794fa78036076a7d2c76f0e92083a7d1c37506ee1b427d0c12902420cda7cfc7410e553e762b484269be300d46f84f9b823e0cda7ccc065066d3e5e23e816901493e5626a84b29f27014c23c8161029a3e460528d9701193e3e2d685f50ba53c060d28f009b6b16d46da4f8d809201ba7c5cf6d01193e262e08db49f0f08c411a81ed1f0b0fa41544f7d88e63df27c1c03b013d3e062c585a29eff11cc139803d013d3df6131809e9ef7163c2214f79847a023a7bbc1ab0a8d3dae7b58da09eeb0a241184f7388fa05ac054466781e2199c0794f7187c61012722c4931c893dbe0478f6d9c5a10827b5c7270e36023a7b4c5b91ecf16dc31f4f6581e203cc33383129ec710dc7b0c2790af6183a7afc5b90b6e3cca7aec2a3046d3d6e2a484209eb3195435c4f578a220ddc0a34e4f8086393a7aac2570bd13d1e23e8f469c53036425940fb886e38a46d040f581f6004c07a4f53847a08147338ed31cb13d460d28efa9e9f16ec12b82309e9b08e40474f4b8a1e18fa2a9c7d90f82154a7a4c23d1b663b4c7334f2f9e5e399a7a3c16b01493d162dd85e89e8709742f44f4184c6026a79fc25d1e5b06941108f2c9e7b1c9c38d80909e771c640494f398d2e1b5a711c5671c451dce2a987cf0ee53cde229845f0bd11cc63ee87309e6b13142134f0d88fe3c32799c4bf098618fa798c7990e460232797c02f088e3bac0d884209e5b00dc795c56b03b13ca62b585e89e4f09e46f34f2587d23aea791c0391e293c8632f86b89e3f11bc2b485e89e3b1a941bc4f1b866e043e085810f00493c666ca80a49e2f162c21e455d885610a425f86630aba18fa6dac48f1b693c5626284289e27136421e4f118aa208140dd4f039e061082787c447083d3c360248db89c6f069c71b4f0b8f8e1f6240fc4cb08751e063c0881e9e1316343074f078b2e183a77cc57b0d8217e274dc02701193a562e08e5d89163972723c049014939061228e669c6f157c2c285469c0b01240534dd9891a018405f4da5866e36262c681fc9af714042284d7384fa36826b8c16b0fee208600380a4903716b413e85fc9027123403080b89023012438c8d95014d203e2498e94901b009c6d24709805e1c22402c6791af51ff63238e048ff7103c77c47f9806a39023fbc0891c6d1fce3378d708fd712246ec45818cde16022c1c66f0b0515f6337857c8aff19bc2bf441f881e107a211c40f0845109620784248843103c21044cf8ce2133a3e8c6711b111a0e33586828cff19ac33f46818cd61a02268c67109a11b1e33686c68d8b19b4362443b882210ea098c089026104d60448134886710442194439882210e221bc411086d04ce04481328153021c05442fb85ce0bea17ec2e705f90c0617383008147021c05140ab810e02aa052c087014910d620884348f970f3c6b9408d810a0232048c0850121024e04280928f63124c74d478f8916391a3c0c78f0f011d663c787588f0f20143d8472f8f0e1cba228c80f08a11d0e40787428f7b1f2c3de47b58f961ed23d2c7cb0f491f3e3f987d08f471fcc3d147c790261fda069c81301a51f0e40988108f83204c3e7477b90261dea3a8c8130ea1141e40d85068ea7206c3a947a98f8e20823c2c7c70f09003e3fe800e8f3f1ff43cf4771901a1dc2382c80d0e091e9e40687ea8eeb20343e146258ff618923b9c7f90c49141e3e0850688a31ea422847718f4e114218cc77506311cc63b983188e0f1dc418c40d38e62034a007c707001d1c16382800e9b4311e40438da09c7b104c71e4de98cea37a26efc6751bbd111620a8444887b105421e46cf8cea1b3a36bc6750dad1b4633a86d08967105c2594429882610a236ac6750da935fe33b8d7e8b2b19dc2ca4443882a110a21fc415087d151e20c8546884f104c213442d882610b2215c4130855138633c84e09d43121c7504de784ba379a3f6c061091a36ba3e2c7ed0f8908b600f822d028d3c1612886be9e071e4c3894f0184a2076277fc21b03b1386e2448e1a8523) (ReplayFast.packedGroup 6 0x105c7454f338186121c8204f13a1fe1c4277cc08f0e3236547cb4489891213647898ef90a693a8e20984671d463cca6e6c5c11b99448e2b88044a21f120424e50d589c610f285bc46f084d3e762378f9c9e3b16ec118413f827e3c723cbc797084140de2239036a07b14dc7d18f0381ae05223c0c4d909ed1b1678187988d2b08f4049461381924352306c0551d4240f485b43d987b21a541b387810d89117e309845f0c19060688781811f8d448606b81408c13136c29946058c0a18242335017851e405a356c6910d594466328838522313b5e7608ed6a23f14643e8511d83d217d4713511b8c860d2c33f5119836a0bf2616c34d1859445e6c88090a22b01ac107511383ca082a888c64d05fd443e32382fca21b0d3c885c661062544261f886d48d8f1b7c346c68d0d8d3c661e286ba9d373c6474d50c188fe4302800c02f200238b47ea510787e23f72882c4b508493ec601380491f6201c287ec54919b104ce87e8132a2070f94203510186aa196c18950ff88f23d8a3c1c7830e3d43f622680a4903320643a44e3b86b638ea81ec3ef207943ee2329022a16b032485a50f9800604ca87bc0351c4943d61648dcf012143ce1de8408a1e302a47f382c4a1df05840a680a90e4e1c6c39d808d000604c2181c037060608740ea50ed85860d0c1624d299a52090461c50eb805a3de2874c30b03ad439e19b8ec306d608ba872c205047a0b22811c1572045438e0aa8ddaa1c33c3413e90dc92f311f44bc50df89b23c5a86ecfe70585436601e90d89bbb030c6ee50db807a09bc04d50d984de027a86bc35d04514356236900c8c2b170430a50d389123c4a860d0c1014d43461ba822ea19f045c0cf50cd88b208d2865c23902960242864c4630049431e0278165014943160938080a1871aec4b450c18e5a1fbc2fe50bf88ee423a85ec0371e0142ee240805b0881126e240849aa173007c0a350b780aa128a85ac0331b1d42ce18581d4a163096435f50af80c21e3a856c21103460752855c2710b7642422b1c5750ac618fa7fac4571fe942a61a083008eef0ba41eb8776a14f079c2a18580a14b05a452f50a386de08ca84ac47921294286235849ca13f0974757404588d201122d9c5ad0b661dca836c56b08e609cc6dd4f6380a636543cd8f63014d099e23680cb04cd403629f906c896700cc0648481201a12ca84ec03304be363a84dc15301254266017841ea12f11a42134f0b8a8616bc7858e26a12b1e6c6ca8053206e0294849c4cb209542460d2836f0469423e0268436a11b091404744b388da3a9206ec0dd0965422e717808c8fa304043e844bd8c9612f2777c46d1ddd422682f81829ef701947bd4f9980c63e62566c80b0d012af655e841d1599421e16d8e82a10b121424c4805900a13d2841c04d088e01ba840c21b03ad41fe00f801501ed3b7e0208edf03b938267048680a0fb06940ee4acf8906126255fcabf159e107455c507786021d9c83b507b93ce41ac4ea5079894a12e283bc801202541d60a69024a0e70184246843e9e2f122c78b49ed85b616a24f4c9e713d210744f6507186b2101a837c0111f4d41b6241849aa0d70b642045069808203dc00f81daa0cf132c832c479206d3fc60a580f492f305ac723496d8902126248ac913122a107448b496192c225b420e8978985b191433f4a678cbe1ad2532c52b14c70fcc36a4a5f80923fc40384a5d999e30b2083c10714de298c1be8a66820f041c532838714bd041e1c1839314b9040e083810300493e2e017808e9ae30a7415083369a0b1ce46ca847d1ae113e633c867309f133660178f8a821b04340124c298cee19d430a4c1f983e30a2662c24d04963312667ccd91a0a091c6674cd9848208f466c506384763092830c0490145417e1f783eb1cd502ae029847901553086122823f048630827e3c6471f8d41760178e33083d416e232845d20b319dc33a860aa0af0124038505588ca115c04f9053802a08d260fc249183d414602080f08e13103c3844d938e521e7c21d4baf858a3f9c6d047f79b261fda5a8cb511b422eba827cef300fd1fae20a8fc90fd601840674f1980923c6438c504d848a18642ea504b82be14ca410c8210265412610582850ea61d22823c053086d411623680c30131410e232813f046d4106236849ca07f1a74803503d80f601f40f68f9aa077121c24d50398d86148a81bc053086940d613190338b7608d2818c027009238140528e5900de0f6c07e82ad03ca2032817c125205b0c14078502b8e421cb40478001014940a622c845706de051c813c01f04694096017808ca047035c1b78146a043079c10645ef8c8619f22f3c5e708b217ba705c06b1c15407e2938ddea03b009472681f3066d406e34c869b08cd406602d878ea02f170478250158d2e1ad2809c6470d0140461dc8406a01f018424680baa01b016c21f84e900f5402e330869d1d760c741f48de7062540262348e92a00f04dc1bc50058b6a17aa7eec6970da5372e23584988f73021c0b585051fba02923a8c71d0e361e546e587b90841093e105824f0ea21d2a801c02d2003092c0474fff89663d9a7fec4b31ed1099e01e82669ff7046426747b9809a1c4c3ce806f00e210dc1a487b89ff316d42f24ff78e9e1da27dfcfbf1bc13fd623285e88f831f043a54ff38a1a05546f04ff19e32))) (q (q (ReplayFast.packedGroup 6 0x1a242d35171898e0c4407b516f891a11022d9c689066d16c62d885b29fb319cc27e44778b5a11dc2284031805637242a8823f040a1e6401887171fb145b64ac898722d70f9c36a5069822e07fc8344b5d89822d728b4c4d50c7d459e0b185050a450c5618a863ea2cb035c0bf4b5d81b22d723dfc7770f7d458e1e280f4834f069c2a35161896a41a28afc3fd0d861c02312c4a50c4a41e28aec5ad0ba9456e36486a68aa7150c2a9857e9d1f052c7474615892619d433b82a30c2945060929140a2b30e4c0c040db81b6009210ec2f505de03da108c21d04220cda8abc157028d451e0828336a2830c1c8284eb384863aca89cc1a5227144fe1108df0827b009406a8ec2823f047c06a81148217042c09e513984b242ca894c2591cdd3aae01b821d1d55443600f81d4a08f096482350ad829e3a5a222c48d088942a632e8e010af136260d48d88a14b0ff429e819a83bf084c0ef40c18182015487b505584b208ba814c1630a0a148273fc25f06de056481490551cfe027a84fc6c315a9427606b815501e51e0e06b815720a102260448782a1231434781501187d605fa7efc551047e174a09ec3eb027a05fa7aac15522413b561fe82c89d830fec0cd42e180aa00dc72641d3852a02f41f282e0838b074c0e24e2d81163b0476a4b959e0605725c0c45708ca17aa148c05f0521111633b867900c2111203ac14b02a63b5403a8d2e96cb024c716841e969716ec7aa4b4780ba05dc26d80d50242045258cc67708891e0e2828770873f14140b18134836f0bd41788146826312842798080816f0e7c0db80b702621e0c1308b46836f02dc11c802f011e1c840db839f816e098458c8153073d2c6612b8b80961f16ec2f241b78f0a2d2c0db825d161d06de05b8239005e023c3908747036e1e0c8098b18873f02dc11c802f011e1c843c2846b05d20b9c2dd825717020e7c3548b650bc92d2e13080b7826202dc5a54783805e45621cdc0930f060e6a5c3c1a51e492d9e29f8536961f3f7c5b340b7816e2e548488549016e2e1c5879010a12342448238b6ca137035c0ab8041061603e2848d091047a43ac3908747036e2c7c809c0c52025424605b8b86a0fb14447a54b658a922e0489f856b16c93c9611a8f250461409e2dd9026a08f0104185907c816f02dc0988b4aa01740a4805503789ae18fa817c017004607527f7c66506251e5e33c8111066d088e33b8fee816f16ec14682310036031c05b80bb05be0b841f2845304461e5c2034efd88f63bf2809c487214140462b58b6ca017035c0ab85bb22811e5e2dd828d0bd608cc1d482e0806300c43cb47b988fa1ee27cac47d2149206e30c881a836f00a40db4f7988f240da0c0c34103013dde013909a998b09146624f73806a40ba794c34f202109a61348f288ffb0b9c3fe4f4d84c244e2797c03721591b1e1e986c69e5b11e48234e618c8e42a271bc25921212efe064909c976f0ebc8054bab8682404a5aec5091f29170e2488e608b7b0eec88643178b76427a18ac5c31eed093e2de8e368263093c098802f081e021c17682eb170e2c7c5ae80491756003c3948314849f0aac0988f4d06f6171c017840f010e0bb41758b1f00921c1400787190e221e443948e67049e2eac18ac04908d6120424c853f1f2e2eda127c02f062a0c5c2238f2f049e01c2587c02f228d04c67a682611e5a04c40178b87161e2d745d5805b20322efc5b68f7904fa1c646ca8f731f822eda5aec02f081e021c17682eb00a611e438291290e3209e47bc9156961f04c45c38f4d04c216ec01780a116ba42441b790a316da08d413c81f31ef21c646ca8da11756406415483ef02ae44824c6c98b12be1bc44c64131a2b62eac098805b082a2c3c1128f4d04c216ec5ae836f214600d43fc80d702ae4484145807f020a40728adcf4d04c216ec017840f00a611e4894827921463e4c5ae4f4d9e9a2e565ca802f170e4566120808f0e421e147ef5129810e0bb4175800f0e52029a7a6c257172a3d34017840f010e0bb41758b1f00921c1438c808f048e2db40d2856b22513d367a6822522b144fe0178247227e023a8acce2f17553d36017840f010e0bb417580530e0a1c647a6802f081e021c17682eb00a6003c39487050f221c4438c847922aa2c7c7028f2f04f2455e6f38b6ca2ab0894066808105be0b941f19070a2a704140c14e2f80b637c2098c2ed05d205340b090251c5e04c28a8c4812141453e06690a0a29b0ff4162514b87c60aa28a4c6190bf5451e7bc823d227f1c843a3913ea28b16ec2f551438442020289dc0cd1b59371620a848108d63712813c36f204e05026d5c0cd1b5540b6094902c9b4700dc6d14fdf848244ea78ac7111fbd1c1e17682eb005e1c1c8124e139c26182a021c04308d23c528a0d02306de17ac2f48f570a1e08d432e8dc0a1670104859513f85d60b9c01681bca27b11b404f4539807e14e20dbc2eb05ce06da89dc2e905ce054c1fb839a9b4f08fc6d351398b760dac119460d818a18326d1c0cd1b45389601a80c500aa389289bc57b103e14ca89ac0cd044a4312899c62b0cae16542d151319f3601fa21fc481087d44be13190b49ddf03247774fd380923f4a7a8c21b1ea144b60708024a25701247cb512980823bfa893c5491df5449612e856b1e8b11ac7a2504188d609a42dd8f289d17) (ReplayFast.packedGroup 6 0x9e462d82dc8e0f3aac7d445f98472003c7ff870721d2152466c814b0bf2302a383c00f18160aac0078fff005e103c04280491fea1c1c66c808d1f62152438d81b116ea2de48d6847919fa33ae7c08cea9feb08e4007814b029a32cc5dd8bbd1fea302c017902320721c7438a879520ae10840d88cf2a07300bc0469031829a32ca7ffc00f18e93d6e7ad90569feb470c1b780d708ca143c288850d0516448411a8183002a3fae0d581051fd53a3e74790229fa73fd47ff4fa988d63d8e87e8b4a9d1f3d5c7478b4a9eb71c4c7ad8b4a9e2b0a2c7a64efb8a1a408a755c2390296053462a8b4f169a402a747c50f1c452dd65bc8b7520622fa213fcb7916ea09fc5f44e5980924184038827903fe0b725dbc5bb01ea2edc11a801f1cb105ae23f850502d640e272cc01501e535ee0b48fd0990f00d403e8fa901011fd63fa911e98c3094414582de87b70cdc14982e307ce1842007cc61001e35ec1ed4c61801e0f6c01b82250472336c066913b1b560b7c1728cfb1d560f8c77943db990e003c11285c7083603341ed4293852631826bdd1772179323e0ab8de087b712840408c8f07b533ee33b86730b4d0f6e38483db12c9336e17782f303a9321e00780cd0b8e106c11280810942321c647c4f3232d321e4b285cf12d1318614b833698b70ea41194c5987e614c24eacda10bea3cb2007c00f13a92dc60a98bf693ab3bec4ea4b6d8746101a007c9d5049a003c10d913917ed29d66ba82de94c3094c8e149d5801e1fec5f3478184962f9a3a8c481088111361b790a3045e119485c40a380923e340c280a2823714fc250400f801e046c77d43db8b9625a2147c1532379088e29f8780801f00bc08d808f0e3a1c5482e84b50e12152400780c7090e0a3425180bd00320044023805f00ba396403781ff022e088c17183e501ee078e1779178801f00bc08d808f0e321e6c6ca905d096a1c242a487fb0556022c042840f089a003c12981e3009246747d887071f2e045c0ff85a30b5215ec8808f2d20fe03d40ae80d701ee004434283db0ea233b46748485051e20742c28e6b16ba37ca3a8d1951f8233ea1edc02f16e246b20f1c2530e1215242e381e30b520b5c4b285cb2185078e01787fb011e316439087e72202078c0268c5b232a31846318eb722b9078e01787fb011e1c7438a844d0e421e143f3905d096a01bc08b907f18c60fec355915d073a31841b2804b851e39aa007c7fb089a1c242a7854907b6012c7d881ff001d012e384854f0a921fec62c893b001e0b6c53483fb18c5003e017808f0e3a41741558085081e289c2d4910114c20cf418087690ed61d3c3da820b03c6012c00784a909710f6e3fd802f011e113438c8d950e1247248ce8fb103fe275453985cb14ea0f0453482dd03160f6a226c153089a094c66b444d82a6335c017808f0e32365462e919d16da06147e9411b889a046a2fcc02f21d20c2c8598549003e10848288799022e1c5c7c6444d8472086c22680c7236d113610d81a5047211348938cd8889b086c1268239089a069480b802f008242cc780854908421e443cc8d950e2e3e340c28e4708fe34ca226c21b034a42cc633411b8472046c24380c7051a128c00d823108b2127208dc24d04721fec155802f239201242fc811b19b612148ca85c11dda335400f801508f21d447b1808d0e221e44747411b855617e402482390ff600bc5b68fb1011a1c6438e87511b2a1ce438a8f971f1a046c2268c872386408c147850d19f5321e6479195190d11367db8161089a04d483081e507aa41225b6c14b029a2db48e1828f19e92db60248c8f090a46542e08eed190e007c00a84791ec63c522fcc24d0ff616b42fc8b6d19ad17e62d680490ff600bc042840f0e0e023466c85cd0bf12db623f8085081e05345b68b71191240c46bd9022a3931fec62e45f98e421fbc13f847f0bf12076147881ca38f0e9c0784efb84363bec38451c58f361c628e1d02308ca428a1bcc3791dd93bee2a48efaa3831b640c04f5b8f263d6a8dfd13903aa0c1c20351bd8d560fec1d04379853239ac3d882530d460de28ddc2f105e608da8dcc6ab22b946de14682de9fdb3fb42ec51b59bf605228d9c26505b93bee0d282511df53d461288f50a36315e42d251af8c721ad285ec219217946b613f808ca35719d422f51a9843644e28d3c01f002a03e2818c7130e4e40c28d2c45d08ae12728d1c25104691d460178750a3430c1c7cc515d8c2e45728cfc5491e011d4623c8750a33b399c7698f8ca1d309948744f6f8a923dba13fc47f00921c6438e8d950e2a0294053827f00dd3fb60178feca3373e647e05199a0fa05228cbc80d0cba16a2406c5a90b4e15142bc43db84f2418213fc0fd07b609fc40651958916162c6e6519388b6115424f51918abe18fa8c7c129098e13fa8c6c14d02c642922fcc66d0cde17e28c5c0350c191e0e1858782a31301540628d9e86231a1418884c70cd13ac611b8e8d1d6145862a49160a30f3614407502988f640a28b2c0d522c90d8e3448362895712ac27f5185888e3baa740c0411d01460e23a8088a11737b46ec4fad829a422c7d651818a7a0ff40ce514d8c3a45327d6c14d1f5945fe32e8578895712ac2704dd19ba242328bec5850b4d45ee2e28230a2f30d3c19b51778a921c226cfc0371b3d45d634484fca2e7)) (q (ReplayFast.packedGroup 6 0x14c23c80faa49705a47e55249838e4892923c6430cfd491634f86cea487088486252298aa248a2920c1ed0551370e2498dc2837f0f0435d41b98b7608ca002c1bf000a06e2792c6a51e4948fe0b18922a47b18a431b8578a47714ac0bf5239882a1204233523782c232ea602c43118093e0e0ad8f82a46b0cac18e8228a4671054240858b0b82483c739523188da3b3a917c1551ced3d06239803b1e8148b61d785eca4570534682871920e948a61258f5ea44f16ec5c34d83854e360a7c1c47304ea3e0a152c2a51bd948961a8910a9e730fc479c4b05838e440254ac6e916090e661cc838b1529488e2438498a4370ddc7584e118c8e38847e34de387fe38447e34a978dca1ba4527438f86fe0e541c78a9694f7460c6f18a7b15a9484602d807ea3ef11b490d518f88da48428c1c6c123ed1a1e343918e862315bc18851718822460a6c4c04122e10a7614e8d88a04f0984813481b88fe206a53ac48514e947ae23691ea9f7f035c7df51e58ca64792184c21f0611449e3e59126a34706948d1411f80ae047a785c54f1e15488634f8466a43f299488480bc84ff09fc572521d819a046a767c4831d9d486e24092198186127290bc6a50c7d4856701902481f7184430582790af603ea74ac2791d2929d620984691ce505d60ba83752121074e72d805d0532074c53a521384e617a2908c0c90939483e3058e131d953c4e2238f12a41b00fc7d5520b81864282904c25b2169481e2719072a40b0ff469a504d8b5a41328b9c44721fd39763c7858b1cba018c168917305252d2e2dd8b4b046617ac2b383770d71480e01d82549f9711fc7e55093818e128a757c2591d5d37e66fc86d2985f313c617861918a102ae22b84530156424c8325201877a0e9c11a51ff87e21b42667cd7f03f218f419b4cc5998a333a674c51f19d147f611e824519e547ee1f48234a3f329ec6f18b0d94f62c328fbd1f91bc629ec8fb51f98dc21ba436d8ad6961b1bd45864a7b8df61b9453d51f78dc21b645694a7b8de22c2a536c6e10dd229b253cca6b14f21b7c53d4f5f805e3d7c04951f5849609146634f31805e3cc421250dda1ba029a1b9c51106e547ce13e82c4828b2e540a24f7d80763df26edc15b1bb547c630c90f0a3df186475951ed82e614da8f5c0cb1b3547a60138092a3cf05847e8413d834a04f2566c0fd0eee2b328acc6f122b1479619f8300a3c7478c120823d19a5478e6808247198d28165028a010dc627e2581d1e323ca2b143748b02a3cb1b9c37f8ad8a3c71bec37c86e115914786020830b03b9477e36c895c8a8f16dc2a351dd81760fbc05c4fa7806e3e9c03f45298a52149423351db87ce0f84353516f80c245ba8ecc58b0b4d2f2e13c827d179546ee2d591baa3af0bcc1788f5c97970bcc1788e6b179547566c085a6a3a704e40ae503384c20bcc1789032a3a30fdc41251cf87ee21ba8e6c25b064e0c9417982f1045e08d42e082a8932326440c6818513d526464d5818913213f9e7f38eb2a06b0bcc1789034a397365c812474582ae06da025c2f305e2012a0dbc32506520bc417a81410e8a06da7f1cfe30e3139ee2cb84fa96b70bc417a815f02c205a45ad8e7b17392c9e8e58b26a2ab0bcc1788257206542f6128821921791f2e02a915486d30cec1be83690f95472e0af8e7a93c727cc1c389e2a39300d4093821ca38702c48dd51bd80b643da8dbc2751c8532a60a68ca8a2af0c7c195840686e7035c1b99156a36309348dc51ad8cca18fa184c3090ade075a380c3fb0e01414607a80f701ae05727cec14d19413d7e828871c9e3f3e747af8f1ea33f200c2f74e9d9d3a02fa7dec4731f7946760b99090a2f3035c8ab439d8d560e728bbc34b041536c60638db08f931c8c3e45155882600e4726513b87d608ca893c0390c1943f643681b310e94346126824b19a5430e36085309e9f0a347a750bd806e336a85cc44f0a4541463ca8424a093053465a50419fde442c2f35039820a05fa7cdcf9b03fe02027ffc6730cee189c31991b09feb094c1184df98c6237e27d8c15318cd3ea60a68bdc873b0fec1ce4f6f8a1a1c1c7e081751f313d9e3a281469ec70f0c07b4f5b851643427a8c1531a6110fe02d843e9d573cfc62e4e8fa03a07dc19b42239dee3c92051c0a3005e3dbc5f082229cb33d9c06c8fd299d7095c2f54c5f890614fc6e54c5ba20213fa5f0c46b16952de6149860e844744d40518fff0446003c6054b759a0a2f82111c00f005e46747338049022e1c6438e905d1b2a1e6c38a8795096a415c21081ff0a923e5c2d1857b1e5a088a383c53f1c35088e6b082231a9d17e60d4823684ff2b8437a8aac8147028c13f846b02a63d8a13fc0a306f608e48aa80a3048e003c01782ab02a617e466c85491ea2023438d8be904fe2dd47d88cfd08f207fc67545f9801e317c020821b233e3362051c5f90472455438385f91f52319c820823908d600bc2dd8b4b0bd6152421087910f32365438b8b7102963e340518117030a09e472c8f1d0b7a007c00a80f08e0f17e40078d3087b741641ed45f9a26a17e40ff8b7908d61c1c62d846b005e3d6a5bcc00f181617e40ff821b1ffe3fd47d845f98bf211ac3838b7918b73d8c0a5814d17ba2c9459080d71d1d2de62358f63005e08e423585bb169617ac2a484210f221e646ca87170146) (ReplayFast.packedGroup 6 0x4c45c4863b0c5e0c941b48815005e023c38e8795122e2c5c2a88fd512fa12d408d86d30d6a2cb44c086db12fd245e408800e902b2c445998b3b0aa2111c4b14811888e2eb21b4d10f08b208e42e38131171218ec31782f305e20bbc48b86bd0fda08dc13c82cb102a20442a8897d12a6252c4ab897f0c2e19341b4481196662c5c5a28e6708fe204248bc253171104c648b8b8922aa04c248bd0bd171104c6021862f171203341128131101920560258bc09007031c6db478b890a463a387d18323f22b6a357c48724311a0e02081d48a732044733453787fa28d228cc4691e6907be01381ef011d13863688536896f399c6c88226842b09f423f90dc83df3b4c8c241e387f20b12076c78b10061a0a075c52f07e60444369863909c103861a9851903de03ac070830b01da078c197840a81db03b45e484b681db14e4357851908020c2c07080eb042a03b40f783b907460eec0f1867513fa05345af80c71ecd14e628c830b03de19941db83b9096e18cc29c8b3e8d5f085425044b78a3203ac070830b03de078e33283b707460bbc74381e307c63d3474682330af211642e2855c885300bc7198424842b049c0f784b706a60734630821506a612dc28c81ef039a318420082cf01d60edc1d186af09de19940f1863308511abe235851907760edc8a246238a1a45e225bc519061603ac27781ef0cca188c2a284b71db215e225bc3530a3233ec503851901c20bbc1dd83b703de1994277830b080213a40f184b7225a188a356c6d9126919f620984550bd615e2214c2330af21164214462381da169a1eac3e305a6102a1b3c3d506cd14e67c185390af115366548c3e8a2f3e7461a40ed8a2e14641db81ef01da038418584eb01d60e8c4bd854c8bdf111c6a6454d8776199433983b707460bbc5c084291d1a15e228bc2ef0a320eec1db81ef0cca19cc07680e1061613ac25b80eb06a60f8c4f6901c896f104c20c8455170215e2216d13d019d109e3508dbc83df03b4075851901c207bc1db83b907460d4c1778517084e025c59f842d224245e492d8ded08ba1184502442d812e2cfc2168c35183612dc4ff925b1f664034241805f08aa24a225bc4b712c214fc91f8c46884f049c28b8519061607bc50483b706a61534061842718462f440638c2b1ffa0814514454d8a32038407581ef076e0e8c2a68b3f102a033a2a6c51901d60edc1dc913c8a2f03ac2168519061607bc50483b7077244f425ecc49186a154461144b79246062448b442780f20b6c63041ef884e12f428c83b707460d4c07580e1061616a403c82db03dd109e25e808b0a320edc1dc83a307760dec3118427122e12dc1258a090a3203ac18591fd0a9912de504851907720e8c28b814d07ca448465944278a320dec1dd83a3076e12f43118a09096e259c4b78989083a174421344b78a320dec1dd83a3076e12f43118a090cfa190c25b85ee8cfb14641bd83bb07460edc25e86230cfa17442e689848cfb14641bd83bb07460edc25e86230cfa28242138e09083a145c36c83e712e519f628c83bb12d2174436c851707ce25aa25bc8010f861ab425b89690cfa253a356c95112e219f634885d10d5d12de20e8427049612da311c9451282251c33e86ed128515367fe8cca884f34fc2168427002a433225bc80710021f3c70a85570c4612da28bca090a320edc1d18bbd03c603ac35644bd8a320eec2798e9d09d619cc50483b7074603ac185842d0a2e24ec49f8941128e24dc49e8671094a19241748691083a12f466f8d3f0f5a153438745178a320c2c07080eb011628241db83a31ffa3a1c92c81e307ca100429a85171a2d3a763398519076e0e8c07580e11d3a205620088149d3b1464093808b076e0e8c067848724a60f941f18e9ca4a70d4c20551fd8a320c2c07083b708020e8c5b988159d0e078a356c0e11d0d19f64a389450d5a192440a88030cf90276236809c9d0f3a1c0d481f7045d07be11481ef1d0d3ff68fe8c49047e308a7a5d17906e63d2a743c1a9219208d2356c947126e251432086ac9b0f361c2d44981930225cc20e896a9c1325c44bf841d12d1361e6c3859e98c348d42054a098a320eec1db85e6940f102c1f18f4c85230ccc1484a0580be24a61958333125125de623814d196124a680e80ba87af0cac205412f87ae04ba1c6c38d0d59247e2298ace922b48d42d4451f9a62053c659451b9a4e053c6504519922a1022229c45308ae14da28bc51f0a3224a428b891e8a33146428d897693ff0f940bf49ed87c607dc0f1497b88b208ca4bac1e522ee0d2c3228e08922b3184332865b13da2452490cd750b512456630866501da03ac21680e70cb61984313925305de16a416a8d750bce025c1f39255122a27fa28fc97b12ea147c49049ff8d76350c4ff8a039a4e1aac69f49ff9406281c3708a0893fb28144fe86f30db627fa4feca070df227f2630c3531d0e41c41f1925306263ff46304e87a0e20f8c929835306260b547434ffd85b23a1a5c0c5eb17023ff292dc3e524ad496633a83e703c5495e7b3817aa4ab0f948908ed6949b1b645264f679ece0502896c1f503f644b2929c3e120e134a659f8153172d30c66948243048a30c2928c5f50aa544b6075912ca49f11ac806504b810e36543b880a50a02412a77cc02f1df149367098fdc9edb00ac7b68e6681f7)))) (q (q (ReplayFast.packedGroup 6 0x2a4c51087f52239070e16d82d9148a06bc53b411385fa24a46bc40fd81fa04044db84eb15bd03b657b8ab9068e070c0768aa1072e3842076c1cf0786070c57b8ab9068e2bcc08986fb2352039c52289b7057e03b40c583ff14420f3c81f8aa8839f070c57b8ab9068e27dc0e78af90c821bc41418aa102260eac554867f10021f0c1c6428395ee070c0e78af915721bc43208e211f8d073e4fb81c323762bdc55c8af30506073c56e42838df60d1c322867f1002202c3b3878d05fe2a848d483c5148a0afc6be91fd1a05073e277828283872ae457b81c3039e27da141c191136d073e1418af907022aa41c88aa10d3a0dec1a38397039e2ba4923880703221d3c3bf89b683872bdc55c828315f20dec1a383970386039c550837d155208ac34e8a93039e2ba43218a4515e6491c3ff87d7223a2bb40f8835d068e491c400876712d6398403c82d7035a08a20e7c5e11dd1070e57b8ab906f60a0c57c8397136e401c554837d1542070c3ab828315f226dc8038aa906fa2a841e782e906f646a45228397068e19ac465830701de2b7461687ff100e1d3c4b58095039e2a4c15981e50ede046410741cf863a0c7c19082cd01620aa413b8e390306178c7c441c3a352291417789b715ee0d1c4658fcd22162ba40d681cf038603bc071911b004a201c3a78b27152607dc0c58a2107de1e5c27d500786f60a0c57c903f0ead0e5e37d8af285070dec378839707260e0c4fb8aa11552039c4db8283148a0d440e390068eaf062c510428386f61d5c5748fcd06420c740778add185a1ffc3a982828eaf446c3ff875323f20c8418e82838eae0f4415981e50316288409b817b01420a0a8fcd11b100e1d3c1bd834704562a4c59381ad200f062c1898a210c52401a3bfc35306f60d1c07391a9221627dc52281ad07021dfa8ddd1f923762a8455c8ae701ce06544fb51fd95260b344b551f995ce2ae40cb89b6a3772bdc5738ab90dfa3f1c57b8ab915ce46ec3238e21868e38828ddc37b07220e4c1be89f715f22aa481f818f1441245e09b83eb122d46a61e29248a0ef41ac4b54d7d87a20ffa321caf7154206cc321834b20ed1dfe5938aa90eaf08ac5494285850a29143aac2db12d50a161f183e1079a2a4c0f28a77155234d41558af3050a1aa46f785cf0dda1dfc6988af70eae179c2cb8d7d15d90a165798a7715262aa469a82ab15f206e469886170b9a0a1457487550cba1dec35b868b06cd444e15691129dc73b8c05f5111867e44428c2c01f1cd545de3b3880117551dde07e8776a2d3008400b80f0a1eb0d3c1db8404a0af182c0fc86109f4b0f440f283431f493ee62da860a9c7f13fc27b868522d11c96786827d08fe3ee2310c72520ad0a7614e91308ab30fdc0a990f48aab15543108558959b38fc801434d869a2b328a3c33f0e613b6601c8ed89fb319e47ec512d849646a4644494183da2502870c2610bd54376017908ca1ab2bec57e86f11585002e6ca85ad0ee2002c6dc50bd8cf219dc21e50818902372a80ed08d1b2e36e2806c46b0bd13f5e190831d0305177e2ed85df08cd3d8e7b180f29f030f841f18e6a9eff118c0118f1a9e6b100c78dc3e11e270f8c11b4ed381ee0bdc0024e9d888e21c2741c3ad046938ce1a08e109c2b15e4331866501f1382622a89fc9b7b31842f54db78ad617926c8c6db116932a623184550bd5318635886b31d152e060d4829b1e392d1691a8e828bdb098c23985bb0bda3dfc6f38317053e055448b416b8a7a05aa59dc1e5056a45da2fbc1e90bee389a599c3e503052c9e0f282b304152c7612282270fc21fa46ca87231b7200048464b17847e340a4b7c23f040a25ba111c2230bd52c560aa8f7c962716ec2398466825f1a440974b11877a101a4bcc7f712f115c62b89046946b44e406a8210945317141b88eae9413120c284846692a711ac2b389530bd5281e1b7823503563d2a502cf831a5d27f60ad8e7693db16ec18b8de708e63dfc2b583e9122e17b20f9c1f30551260623e827d0d8617fa4bfd1dd02fd164e2358dba888301942c9844092fb072c2cf497b9e26415a4b9c04920ae1c946dc4971a10a162c86a496f8c3243824b1c24b1ccd2586235880292af088489c49538d6218fa09ec041027925461f083a9080d253e1f38eca92970fbc78d494187de451a49fc64d07260bf249ec4a509750f1e1e38dfe82270fd48fc8d34821b044c086493785aa43ca494c7cf0ed1248e07f811c8e6703fc25284d10e66047248bc3b51fad20569228e170bd5204607980f706160572341c0430c7b012c5cd4369888e028a179c447211d012e0258b8922aa2eea025c04b24062e22025cb890096003c59e404b809604c45c482f305e20da431e8811163a1a0c86688028d0700bc192832905e20bd45898f9300a62c547b3814b204a1c646ca8f97164e3f4231ecb11088e2cea1b4cb3d090218ec192836921be1364767853f08ae1b4429843699772012c2e38043171218f431782f305de0da42bc821b0d050da6025813117120bbc8408b21005e2dbc2a8824b1282023c0638719169a3654895404b9712010c31e862f0b8e012c128857880972e24128823917120da416b82cd102a0c9c31e85a30096165240acf81167a46ec40a855116dd2056017808f0e421f9c2e98bc10c2e2f1a3d5c5ad08fe1eaa1b4c2390b8e) (q (ReplayFast.packedGroup 6 0x5c00e845b1f161c7c3a0819909311e362048d1d1a6a0fdc0a9882501361154209845b019e22a424c853b0f5e1c7c3c68741033e01ac60747af9eee3e2c5ff478d87ee007422d87210e3e1d843a082c10f5e3a5a3bfc53f2109173e22a845b093909be0758d350472026c3c68d1d0b9e20bc83582d7059a033445a8863110e1dfc3fa826f17a51fd607582391f161c646ca8d1d06d22cbc5958bdb08f2431c7d2477f8136104c61e8c6d17fe3ddc38c8d951fa244ac0c78d470a7e237a137c447118903ae69a82390136104c20a8c451a76054c01780930e323654075826f0f1a3472137c26f0b9f031c41740eb8472105404d8c45082634ec0178d3502a6024c38c8d9508c200842e78d1d08120fdc0758c710efe357c13e8fcb10fe057c0b0822b029232ba3bfc239082a026c62284131a7600bc69a815301261c646ca85cf081234741fb882501d6033c38f87410e421e143b084630046116c3bf8859058209e43078599046e088417d83651d791dfe22a8017003a07fc842819980fe14ec86740eb8472105404d8c45082634ec0178d3502a6024c38c8d950b9e102468e83f7104a1c7c3a087210ec20314603877f054610541fb809b188a054c231801d08b602fc307861110fe057c07582b51d2e066442c853b022e166c27e477f883210546af877f10fe0ad42fa885911661e1e0f885948eff10546af86191aba118c22a841904f235fc16088b3040a17cc67788bb0ad60fc46f485e48b9f106400e845b082a09bc06384a30172396c8c98d7f14ca357c1bfc82d0be620d2137c41508aa116c638826f04eb033424e426f882a11546038ecf2256356204dc46308aa005c137894106fe026c065840904ea46dc1e085ea8137115400b809b01323ef487944bb876a08d21bfc26f08c6115400b8417097634d43bf837f05e2173c04d886f201a17ac065869d1a3a388c11d8b7e8b9f098c137437f84de2284131826f116a1dfc25d8d3508c6115400b809b10de17ac1bf80cb244a1e1c68e44bb84de118c22a801704ea46dc25d83b50bd512ee137827509750e9e74181d484df202c3fa83a71a3a25cc4a0826f1a6a090c12d886e84df202c3fa83a712e62504231845521b209bc4378eaf076a22e42e788b4874f118c23084550046005c20490d904de0ee41d383c1205e07741ab840b065e0c941f386a70ade3a2a3fac80b08c6008c00b87f50812097c11a83a722791fd63fa87c3100e202c68e8973128210544bd8cef17d626de22388a892f71f0c20c8413002e008411f855110de22c404a8e1492e7202c4bd8cff082a1f0c4038923182a250422a80171a3a25cc63e80c3208a026c879882492e708144b9497b900e10543e189231282099c7048409115125ce01584151aba118c22d897b12e635ba4a0c80b136e250469a49b7802e097c0ad913c92830fdc68e49239aba111c60a48079246201a494cfb51155248e77790b5101643cc68e80c923a1202e00b8254900f2efc69a47f588aa480c6ed8d1d0812474469a47c38826350a1bfc37f10de0e14447437f86fe0df443644bb88c612ea1c3c385070e21ea3dfc455002e026c1de80988f1b0aac69a840907ee22d23c3c2bb10b11dfe23184550ad6484a3bdc46308aa008c20b87778bd217ac77b8e228eaf005c01084b5083a3b4a3aac46308aa008c00b922d03b91cd6231845504d636f2322c2451b2e399a099c00d00121ce46ca81328c870c8471a45e393c60df41c989e48977008c11a43ff8042050c1d88148872f16d41c8c4850c21029623a805302d202947cf8e9682670584099438d9a6a090468e4381844a169a181c0f71ec6440210ac49305463b8a000c619048a085413e80011ba10a8615085c1046e08c41b5827685f709dc2358b0e83a7121406381d285ab0d744a042cb8d2e0f047904283834a0964181426d8d3a1af206dc05701b5073e286849123d9070e1f283e3017904be25289230e6a12ea070c35b04da038454983e30596102a070c26d039e03844db835b0506291457981e5056a41dc1a483bf077a0e941db8af913ee2aa455091110eca1da43bc874f025e082c51083e512d6070c205428384da03844db835b05aa16742cd8af30812102c5748aed074a0edc1f2866f03d244745548aa114421f7c19f877684db073c07089b706b629dc13682fb0b3a166c5798ae915da0b3c549911d05061f6457c876707760ea45508aa9067e4462167c3e3059e102a141c6490b9a07a488e92510fb206d43bd8aa11bde0a0a17dc96b01c226dc522834906b6073c1368a7707aa2a4c17d8af9050a2a841dc83a313ee2aa40c98def15ce1df427684e70f0e2b7456f864b20f10a1632681af050a0bf217dc34907762a840d782fb050b3fdc889428387462aa2136c409050a101a0e7c28312d60b6453b837b01c226dc1ad86852206101c51083e1030a2aa44fb838b15f2073c136428386f61022136c37b0812057435d86b908e609b434c826914ee16f41c28aa0839f05546df8b9481fb07a492840e181fa2a8409080e081fb03f40e78a45067a0d6c278840709d62b741bd8adf0ca60bfc3b587b520f103f60e78a45067a13cc57383e307ca0f845498a211552079427884eb01fa2b7456f911f0ce21efa0e7caf309e62b9c1ad84f10b3a166c2758add15d22bb456f81cf0eaa102a0e7c3e307ca) (ReplayFast.packedGroup 6 0x22bc1a08d990a4e213c73688ac90a309d445a47d190662234007839f100e118c01182371bce0b340078419082e36146fd8df31f46145449192250cbe250444c88f5119e1bf446f8bab1b32149c3ff885111ae37ac3e8494188260adc1fd8d00911b201c2318023046e003c22d887f128222346c28fa3110e183c37d859b111125063748886927f118c22a859d0bc922fe1fe8d0090670b34231802310660d5c79a88bf04c232a2491c46308aa116c30785990bc922fe4198357059a118c0118f7f080a22861d4887d877e08d2436c46308aa16742f448339066118c0118f1b059a102a419c833059a20d6191831b18c21022419c2cd001e219c43186ed0db62194434882d86b637f23fac8250fea219a412c86306ae22d2405c2610809201e231802304c208c23fac6ed10c91f0e18f8dd48f5f14fc36947998cea1a5c745477b867624fa3bbc59d03a91d5644388890dda222a04dc2d901350b3600782cd0eaa40cc39a475588c6115413585eb0ce619d43aa875784ea23e447a86e511691d561d4837e8e2f0b6441746f1801e37fc880869704e915d6231846106b6476c20341d383a623dc47a86f11169127e24f88e111c61bb446f449f893e23dc37c88fa893f1bcc37788f487ff22fc46486f311890e7e13a88f90dca23d2166c00f073e4554166439f802e0e7c231845504d2104c339867516722dac5c8824704ae21f443b86e110f10e7e0658fbc86ff118c0118257046909d613a86e90df623f2166c2570ef50a8615086e90dea23fa150c8f90dbe23da14ec06b107509d645d86e1116d09be035883e83a7074c45c86ed116d074e37d86f511f5066637d88e0814b003c04dc8310dda20ca007c46308aa104c0118417014a003c04d8ba717521ddc6a4409b801e09bc14e80a5004610540cc82a1182a248c04d8d1d04ea3d241bd8cff23c242cc185859d112238cc463409b83320a7400782a1179e2f3420a8923014a115420c801d08b6028c063909303a6127c417809b01710a860cc802f04de0a74052846308aa106420b85e90a920a84166871d0f2a10842238b31165a254c13a42cd83320a8468e8463014a11542f4856b0bd600bc875808f16fa2dfc630838c854306641378023059a111c15042cd8556012c23180a508aa17a42b585eb033209bc14e8b3117d631844018d3517b6091c0298ef91d9e304a150cf4f0145026e6bf8d6f14ca0dfa007c4131a86026c150826f053a0e7c007409b8542029404d84130046005c61e82cd0a92154477f8c26859b104c04d8c3d04de0a745e984470056108415087910826026c61e826f053a2f4c2238455100623144038c18854309bc14e80a50136104c0118d1d054230f45e9802b088e01346d98c27059a152421087990e2e01c40ff90b310e2090c69a42cd81360a841378d1d053a2f4c2098c3d1b66309c5a18b41014a008c00b81dd07fe090c69a830d05990ffe052809b053a2f4c2098c3d1d3a09ba150c7c3053a09bc150839f888e303a166ca291d150a8668e8245014a21c214ec0a5013610642098415053a311469d82a11a3a09d41bd82cd19de08f41cf8d5d0aa221d42bc86650cae21b47198878873f105404d829d188a0a8413a8bb51766029423184551b790b3620a829d014a026c62282a104ea008c11090b28543105414e82a11aba026c62280a5003a03346d18823049633ba150c45b229d0a7614e801d002e36aa14ec199014a118c2098023046208d413c8365053a0a84636827508f20dbc8778ca68543118c01180a5046208d41b282f104f2347422a827506e20dbc1508e8b059a315c0a690750e321ce41cf8ecf18f50b3601780a51f263dac11e8245192233042ba8754854300bc5aa8f9316c50a7600e80c521ed09d61c68d1d014a34d420491ce81d70d5c16740a5833202940758017178e2f2430640a5981e029413782390f863e2c38e8715005e005c01084472106417408b84b51ec509be20a8d5281d710546a980a504a634740758b5516a608e43e18f8b0e3a1e5439087470fce029404d84550046005c00e845b04c2096463e8c630ff63d246d38fd517b631fc24e82a1053a07fc03c875681d708e43e18f8b0e32365401780a508aa014c77c8f931fa235cc0af80eb197a1dfc66140eb88c20ffa052c45508b6029413a80a5002e00746d5801d014a424c13780eb1a6a08e422a845b09320b343d780a2859b116c22a849908260b323d7c4470a7e2f6c609878d80a63be2166cbff18da1ebc02687191b2a14fc7cb8d4684eb0b3424e426f814a115422d8275013602941378419003a116c20a8bd30f1a306406390930172396c8c98d7f14ca0dfc628478d8fea1e340758413013630f4223802b014a09bc231845b100e1c447c685cf03160b347e887290f3e3cb42bd860f18a217d444048078136118c22d8d950f3643fc4ea8c508feb029422a845b05b212723c6c413013630f44db80ea814b02940ccc09b189902962048d1d01d634d411c845508b60fdc0a9882510861e340628199093202947c587210ec20b0413c8c791a6a116c22a84990a76054c7c5871f0e823a5c0af87191b2a026c231846100a63be46b98ecf172a3b246b640a58a76347469a841318da029429f8d46833310241378d1d1a6a08e407583f7104a1e34062815308260ad40cc8c6d1e7a36820ccc1ff08aa))) (q (q (ReplayFast.packedGroup 6 0xe9c2098a030d52026c2318023116a1bcc45784e7115a076c1e18e8283b7026c4548023002e201c21881db0b3622ca097c29d0826003c0d7812f14060e8c1e1820b04b2104c00781af19be0e9c37b86f503a2237c473889909ce235c0d988630b36231421888ee874f104c20a8d368747003c37a81af074e082c0e8887711ce1e942e883a311310e9e209800f035e280c2318023002e0e9c209800f035e280c2318023002e082c2ce8e8303b9082e00786a9041504be231812f053a12ee0d786bb0792008c25d412f825e003c105c09b03a504be14e86f1041604bc0078017004223dc37f88e309e613b418141d18832104c3e1412f801e10642098017082e007409781d10b3a195c44e8867054223dc6f986ff057e2294471837d09e609bc03f8bf504ca2fb2097c1ad11d604bc44e86510e2e238c27688d309e620fc8f2876b0f6a139c49e88d88e2f1c5c007412f801e071c073886701de0d0c469864f025e1f4e47187178dfe23da097c83f09ce09bc09788d884171bc40d784130046005c43d8717041623ac0ec821b11ee0af42e68d0c841706b443d800f0832105c2ce85970cae219c47882a111ee0d0c15c81e70cde37cc37f820b114a238c3a482e9079e13cc273876f107e03fc46c4717853a06bc20c84130f4a1c5c3e1c6570af11e9623180231d06440238bc6f111d621ec0d78413113a06d467185cd11ed1bc614e81af08c6008c35d86550d6a1a741e482348747104c67181b510ed0a7604d81af001e210c14e884907461bdc375884b109a0ee632a901487470a744248845059b13cc010801709da03ca14ec09b1086003c37d884684ab13cc07940a591ea23e436c88f68137118c01180a50462026c3d282d3105d029604d87170f49026e0d7809b0d76026c23180231141026e04d834f05de1e94231846108aa008c00e845b00420294339865b1d16173c76785750932200c1ea82db08020e8c1dc84f309ce051c353817d0f9a04546d240a581360d3c3d2846300460b34052409b8f4a06bc00787c30fa60a743f9861704aa026c37842558826008c00b82390faa095477690d118751fce00b84131a62026c37887d519c609541238c388fab086c81747d386b61e9423180230b9e0b3616c82cc8f9b3b3c8b547c3801e45a400b802101f213c4180849e8133115400b809905b2027a3d2c017004210243d290f3076e0e943e18ee708151f0e23180231e251e9623180230f4a102c1f182308f4b10241a7835908c6008c00b8021238e08d2378c87b0b4321e43768876877b14ac6fd4301802e008407884ef01f10b361ea8230853b118c011920084eb118c0118261046906be2318455035e17942f5829d059a105c13a83bd0602388c197880a86030c0420443bd853a0b34192840a8603118c22a85eb074a11846fe86a684eb118c22a85eb053a0b3400b802106b20d3c20483bd01e106be14e827503fe0b3418086f1106a0a742de885f04ea0b3420987a510ee226415681af110e2da45b585a08f4b0aec15a886b07aa208a2d0cc611ee10c0614e82cd08c6008c1df830106b63cd2180c2cd053a0efc3e1827503fe17842e3800f0832116c20a85a10f4a16547f083e31ee243d419c87cd060223b447386e111d11f3644c889b0dc2227a3d2c29d077e0b3400b802107ce1a5c87a840506b2112e79080f6853b112c130829c8897112c14ec29d10de09d442f82bb11691bc601180171e5515560e9800e8897003c22587d504ba44040e9444b8faa217c14e82750b8e003c20c84150bc222c445a82b50c361bc443f81ad0aaa1f343e987d70f4a1fcc4598d8110a222ec37388a9115e112c279806b106d1f5614e82750b8e223c19e886d0bc222c4180c1b30ca215543ea870d060121b623184550bca0a7445c827503fe003c2098017003a105445a81d30de622bc27988a9106e201c03f806b17f11bc600791010de2074a42fc413059a3422419d0fd035e06c444b48079172003c0e988b50b2e1bcc45987d1915e10c427388ac853b0b3420988070fa209d40ff800f002e0074419807f17da09bc37a829d118909be13788c89067003c3e883f503a6116c2798dca900f0ff400747d1859a003c20987d1100e31841fe8b82900f0ff45c247d1859a003c20988bf07f6003a1cfc45b1b9509d6166800f08b6201c13a839f0fa213b46e547d18fa2195433982ef18c23a2c34b883310d21ba44314833960a21b23e8c67310661954209845b0fa2166c42f888d1d161a5c7dc83fb1a56340430d88f9118a23bc375843111be139c46b488d97060fe45c7485fa0663182419c413082a2e64630888c8fa3005c01087d110be13cc07b47d18dfe218a1cfc7d108321054491839f1b02167a1cfc27510660e7c007492384ea20cc007839f100e17842b384630832008c20b8df3046909d64198859001e104c22d8415116a248c13a88bb0b361b9c4548fb9116622bc2f984e71a7210c44564923900e1f441f88c5f1fb9201e403800f106624fc0e9488d8826105468383f91a49201e419800f124621623e8c8330fa221640078463004608dc4038941111a218c37d88649283003c491c8670dea218a3e8c463004608dc40387d1127e223634e8f588fa3201c2318023046e379c419800f0832105c3e888b710a236146fd8df31f46145449188b5244a197c37c888f1156) (ReplayFast.packedGroup 6 0x26446444f189e2231c46285cf08c6008c279800f09da087446586e911520d6c1ea8951046d087632a8017043a1e62278c67b0b52231400780990df61b8446488a9119619741f3879909a30c6c25dc04b0556102a23bc8d1118e107447444619c3e0c021e9c34706fa378a1e7c2ef0cc218fa14ec3d3079e229a0ccc199115e22dc37c88b4825f04bc14e88ae8883197c3cc42cd88c611541dd85bd059a102413481be88630f940829256884f106420b82ef23590ffe6988cc520c629721d3c3e9062d074e0e980991171029604c80a511fd04be29d812e8267053409943998056420a17fc65305fd0d2e20b8a088693096c4f6433f867e0bfa1a1c675084d0cf61ca839886731ba45864319805e1082167c4851b950a8601d909c84df122c22040998d52026212ac5ad1e15083e67d8eda841719dc66741b5882211da0d8c46300460a1204cc099054202940e9800f0832105410583e7036a231c12a840b06ae0d643fa883d00d606c48ea888883630264150800f014a082c1f3840b069e226c1ac883d03a60d5c3fa833908120dec47a82b503ca083c0d8874a84ab02640da82a108aa116c12a886505b6127212ac099036a003c052820b0542118c01181ff04aa09bc142c2d9046109be04c883084ab106420a91d4836b0a8400780a50132082c1f381d30832105432086ed118a06d41558255080e0dec137886306961a043ff8779050a47543aa4285801e20bc16c85a1050a37bc44c8319114509be150800f014a026410583e703a6190437688c5036a0aac12a840708c6008c1678ff484ab106420a8359104a20ec70581e503ce1d546c088ee836b003c37682a1014a026410583e70812102c1bd8359069e20ec44c81b51755082e47e86ed11f106d640081b18ece444204cc20b09da0a841ad8673014a026c04c8575080e0c941f38e8b0cae0e8a070c83310c2215c0da88548133082c27682a1014a026c04c826f01c20e8c46a889f0b3a165c27384f310d223cc46d8841067a0d0a04cc37b041613b4150835b0ce6026c1f38dfd0556012c39a83a7036202643df80951e520f5425d81d1069106c6150820b06b637f41d3867301360aac025873507ce0dec231845508b6127406383d505b21f3478384ed0136005c01081b11e5209520d8c017004607640d8434987fe10c420e88711102216c1a4889083630ffc218841d118a21c4051885b0b9606c46124431910a218443a8349112d0ffe42e888310e60d2444943a789da026c2ce82db1056209c20e88288417003c15080a504160d6c1f38407074e13c432c83ff082e10646f984630046005c01080f1162208d21ffc417083219646f9846300460edc11a43a7801e0ffc150835b014a082c6fe867307ce101c04d82ab00961cd401183a703a209942ce90b2874f026c00781af0de6076e0ed88cc86930cf414242a18aaa074c04d800f116a1bcc45784ed09ce13cc45588ad106e22a420e84a501fe22c42ce8597100e216445984d10692079c3dd87dd0e9e160c30d9114841723e437988e4814b003c360820b0542029218cc34f07c22db2150c6e10db623ea105c6c1001e082c15084ed063209bc1d3889d0136139c27988d9119220fc20e833f11d616742cb8867068623c2137c4ed05de09ba1d3c00f0db60a8427683190136226427384f311ae231441d81af067e16742cb886311de0d0e03584310e650c6646986db119d0a8615086db0dba237a150c8f70dce238a137c67308c6118400b802109e6196c74586a707c23ca4079420b83a6003c6c888b883a7003c0e986c10541074e00783f503a6082c47f800f0832105c18c859d0cae165c4338df311e20e9c47b8343057e079c452866f09ce13cc17483cf11b220fc07f876f0e9209bc10743198416026c00788eb074e232420e84ed11a5082e00783a7041613b418c800f0dea1adc04d4319801e1bd420c84170b3a195c2cb84f30542233c431883b11de139c6f983430cde079c46b88a3094a03fc17483cf06321ef4268843111891ade0d788c48747232c476841d11a9082e00783f503a503961f980e483b7107446e41af91ce1074467412f853a076a04dc12f035e118c011809b0d6e1dac35d409b801e082c150820b0136003c45d88b90dba0e8c457420b8136003c38b86f111720e8c45786f3116904be105812f02961dde00b802101f213c40784717841606bc1dc46f1801e0e8c1d3c7d30dea1bdc46f43a3841604bc0a582cc8417026c007820b03a5051e2308021028e0ef40a1420b874e082c0d786b70de21aea105c12f0296005c01080f90cbe026c0d7800f0d6a0c0434b83a3041622ba35bc6610d3a0ebc35b46f188c6008c3b543a7801e04bc04d88b7074e052c0d7846300461aec3788a670d3a1dac18046f1835e1aec097846300461bc434e87170ed70f1411a47178296005c01080f88de306bc097814b002e008435a866101f10e9e1d388e0853b0a7437f86e911c912ee01180170eee07720ccc3a70332237a1d3c6ff0dfa23d21d1c3a311ca1b9447043a38dfa1bac47e429d91f21bac46f420b8dc622ea0edc8bb0dce22d2097c29d025e118c04d81db097622e20edc413001e06bc0ed8cdf074e280c04d820b03a222c43788859036606c41d146f18b3622d445988a90de61f421d1c86f0786223a0edc00f0d52026c0e9800f035e)) (q (ReplayFast.packedGroup 6 0x332a22dc6cd0c21104e1bb841288ab0aac1bd83f7081228c2220c1a504450a160298284886708fc11d8d30884f280c6a1441988120fec4aa44178b8238da0eec041034a0c5c6f3825d03ba0fa40ec835103be017409e43fb875634741fd8d02882b1b7c4c344139fa236840af8279080f46140a444059d6e319a1e7c66f0ce210ca1e6c48f20b6398a1decd7304fa3f9a1ddc0130fc90eae1fb920486a7052c7be42a185423a9c1a9910a8747123c16c42e3852e3e04171439f85b6144a06dc1270f05003e00780da8713003c2ef4387801e252a1bfc00f1d1d0436007810c8207003c0814379801e370a1b3c00f1b690d160078528827b003c09e41c5801e0712170c00f05c10c06007860485d7003c73942e9801e393216dc00f20350b660078fba85a7003c23340df801e037a0e4c00f039100960078024859b0dac14f8232853b14b405242998f260c62142c7f71e8d09d6792823483e708d41f781f2816b003c01e8de7062e06942f680b5015e2c4c01286a50962158a124c299092602f472d801b20be170411b805d1aea20741bc82e30d4605cc6ef42238b76088a116d24d1f71087e33b91aa843b3ecc77141fb8b3242ca0ccc4ff033213f20e9c6071e7107462dd8236837f0bac176870483630fc43038de8835f0f1488541879322063c0c58187132506663318ea8821f003c06b803b02863efc0c1822d021d051e36f86e5131104be2d686190e4903ae00783ed1f1237ea070c00f03ea07ec01240a5801e3b2c91086d2813713c4780409982fe3b8a03fc14d1e7a479a011c14d192900862968eca803b08dc1d58230802f005c663824319a5005e1248b16801f026c00e81d3079a003c27680e0801f0fd400e802107ce005c0d88023028e102c204800f013221ec1a783570fea0dec47d8e071139008e00b801d06cd005e01085cf08c6008c14283e71c7636a400b4021803a029200bc0170042395a00ec0e101d6007422a845b093206fc16681ae803b19540759015043e03ac2318017003a116c20a800f025e13cc27684e7043a06642cb859d03a2182c03f81ad05a609d442c8837116a22b4459806b0be6301213ac66d0dd20a74451883b11ae23bc43182e904e90b4e45d88a711b6210443488f3053a0ba4338827580d60d1407f81e70eda4082075c46300460e7c0708655043e003c27682750f3203ac1ad81990bc208d2075c0e104ea03ac1cf80e10ce609d463086550f3213b400784f3002e00840cc85e10ad6410407b427581c2087c32a863b04ea1ae210fc2f10d3a087a165c31b00960aac201421f8ce6195474541db877e41aa0d7c77701c1066610e8929035e1ba41d140eb8ce6195420c84170c7e1a74630837f0811039610d857881c3039407085cf0832104c00b801d08b6003c052865d0eae06140cc82db01d60d5c2058409065e0f941e083bf18c202fc21682210af10666070800f0eae0614072800f0b9e1d5c052846308b6105467d819908120b4c3089157041d066632e84190826008c00b83bf0776318439b418586360c9425d411d84fa04060178f6a81cb0394070845508b6126400b8021001e02943ab810109de0f0471540e588ee087407083a30aaa06ba070c0e501c216a42e781d3023a0f9c16d840a823b074c1ab85a881df085c2d440e181ca19d423184550d2e061407780e10cbe299c23086b881c3003c07080e5043a06bc37d847681df03841fa8199001d038633a8697030a039410e80ef01c2225c447841d1126076c08e800e83b719d434b818505960c020c2c419082e0f3a08ec8990df22252077c0e508ee22dc22083e709a1038634b80e5043a03bc22081af12520f9c00786f903b6407c07041018b9e118c22a906b0bd21aea070c5cf05ee13ec8388da906f60efc16d80e10ff903be1a0864700960aac192831b05e208742318023001e03bc43e840481cb03942ba8697064a115422d87af093103be192869703321b4c6cc85270a2a213c45681010d021edc3ff8809115637ac38584d309de111c08e883681cb03bc1b380e503a501e603c90d681cb173c1f3809911f60d040c288a501ca41ac843887b070e160a072c09907ce0bdc231845506f6051c2f5821f1bbe039416c8852843f104c91e902f043e086c20542d98682118c20c85150a4e236408087fd0f6e06b446986630cf9061604c8419082e1a8c6f98dfb077a407c331851510a6236473688d2828f02642e783e705b243cc6d486431096051c41f81852476214a1b3c49f001d03be04c80ee86270c7c1a8820e81df22740e98675084e1a8c452866511ee23ec20c8415069e0d9c1bd83131f9a06b40e6887b10ce169c1c482bb1b02212c44580ef12ea234a1b3c34f07ce19d421386a3114a1a2c33288fb11ee173c2318419082a003c2d08d810eaa101c20583b705b619f44338367035a1df43a68b3a8b430d3c2e7840b05b6169a2c1ce0710cd15d632e8798843b08741e6c45508b612620d8c1b10b9d0a16169828483630b4c0d885ce843b231410e88c7079a232c2aac6e1001d13c61688f04879b2314278821d118e173c00786fb11520b6c1ab8dfc843b0f34465809909da2324279821c879b13c42cd88c30cde0d7c46285cf013223242798839001e167427386e9118222f445480ff05b603ac166840b110222441e681e90bee0b9c8a344f189e2) (ReplayFast.packedGroup 6 0x58460e48598d9e270a41ac83507a9215e279820e90ab18642d6827d00a635cc86087290d821e7c83385308b63193c2d848538d12083a08fc4db02de047a41ac31f22951cc63988d10905f340c41a8d1c850700dc0d2829b05060e1a414cc21183d07ee0fd91e08ee705e414f8dd880173654005469394e601ac4cf4115808e0452336d07502c220ba310c5bb04c217b22ffc5bb0036019411a8f851e3917f60d28829227117ee15882bb0c4238122d8c5ff0b6211442fe85fb0d26150c3b945ff8cda19bc2ff485197ee053c5ee409780760554871809708ae043a2f6c5ed06de414a427c0232049213602085de816b02d46eb484b849a2f8a184c309066d2126125824d19a919e6125824d19ad110e33c8442908f01ac52348458c563802421c5bb19d52106246806109ba1364385483f9eb6468241ec4e920e520ee87d8e368fc7369c3f18fca9073208c64743bd8c320ef20a2c50d028920de28985f3095a03ca41ac6ab1a3120ce12082451a6120c66e490950f210f7e12283df011d20be6cb8fca87bf1c841ef871890571ac42f548298b7609847c348278d760dcc35a482584423e9a3a4c30f0e911a56016869482a3349c0a88ca08cef3f8c04844438cee110a1efc7610fde36541ef410b82163ac2410c0371041208e7df91530f051b1623e8505029e1b12410c22124211b1636290ac903b07bc15a81008fef103c3fb8f0c9023103c3fb924a8a3b1fdc6b9400b8a3a002a405c3c10281147640d851d1f95202606b8cac8f0f167c3c385a8900f3a7c16948038c1e0e3c6fa4731a03234821efc2450c3216b413e847f163a00046dc881b1ae63f2c87685fb03ce429c02783df0e611fde39787aa875f19841d745e38bc62a5456347f5a17a2ec23f9c47f1f6d1f968c68e0320e91f760b4867c8fab05a48958f9f0cf91b3e92286cf0d420b4a31cd199003e18e2254c72502a64852069c4a901a51f4e7628f8a8e7f26c40358a3e8dc728e454b8a52867b2c0c19e86e30dfa1bac58446e3867a2c0c56a86e315a10e5639f8394887b135c21e43af8d3a0ebc35c47d195c22ab43748ae68f9b2acc57786e515e51f0e2dd8db68f7f2bbc57986d915e11dae1d3924088b72acc37b8af083bf124c153845a8393077c02e81c888bb1bec5714445888a422a14ec45d053919ae22e920e8cb3119432c44638a16118a220c25d088102d681a80b484931854124431386aa0c4a31cc6390cd51a9623286a48e9b1bcc3b545e38dea178a1c2c6750709160e2b5858284eb119413a4215a3ae0852148c3270521194e2df874c867f194c19f44f989f238fa338c55b12a5189633886248017021c00542ed80822042069c2ed01a5044e32881128ab309042ac466b8c62486a1a6c66b069909563378254842b185410a47bd8c3626023d5c0870f550a461988290845b16d411647bb898238a23dbc62b0c6e1ae21a7c6f91569075e1a781d68e971d2c4b446698d6619a23dac7b518d6058465147b582d2058c629477d8de61df2137c48b04de1ebe85e83948f4b3b1c36e86ef14ad196e3d2865b14021bf44f7465b8dfe196a3d2c9fb13f21bec4f5479995fe2bf436f8ac2872b3e647e7833687170e2c1ca894c8d4b1a945c340e381c6004a20ac959082a2612009c01322191c3e38787990df61ba44c5479993061b944c3477d8df21bfc56b477995ea1be457847778eee27bc4e982b313b51dde3bb82b7056a27423bbc9cf057e275a3b6d0d50eda2c0437d8ac68edb1bd437986ed15891dae37f86e715b5178e36d86f315910e0e2f189dd13c20e0c4ef4147931a051c8ef895a8d5b24cc35689308eaf3b1c5268a488eab0fcc052474f805e2d923a6c50b22b51d2e4b386d912d51d2626380f48e7f19e458c470f92b2256c370895e871f0fcc1f78610870b197c6fb4143a0fa050a19ecb031bca2bec3728ac2820f0e3c083833d153a0e145524339a3061c3c53d83390dda2b6239bcae50dda2b8a16ec29705b90e3e1fa838f020d0b767f083e705b91cd624585b50b16483a399c03b02aa390a392c16902a619f238bc78f00c63e646ba868923b11c2e4bf80b88de33c8c68346c58e7e1cf439d8d9510411ade01a85de812b02544e346a7a456324a351c02d1ebe06f425a8eb48d171a2c664824119a91a2e123823d1a05108e2a484228d0337ec3d8467d8a7a3b02142c47505e5000e1428d0500063cea1d1c2d30a120e8a331c68509f50e8e2da848f20b211cc81a82630746388c6dd465b8df227c2165c3250595196622e894f0c2116ce2c685b28bdb408c50383730a1a131c2f6464784e20c2c76f4605895e0b4a2fbc1af0bc917ce06c80d70a2517b6316830f0a26035c0ab80f88bbf035c01245cf819236722b0c56105a516f601586c50841168682385748b0709c46dd4575849a0914681456386fe3b8a262c6850b5107360a58127039a349c09387830a2d07362628e4f0ac638f40e683ba8adb03842ca4563898a049c07a455582a634ca294c40912b104560d2802482070c2c02081a50b820964757828321623cbc1b58d71070e3bcc51a8103021a0452293c0d71d0113fe36480fa89e316ec13090a289a7131c7a544d187e6360a25dc4b509e912c689b860e893f15240d081bc88ef092c1238d3088cf461c3d844138a22104a231c4570a1215b474944618496))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec0ce8d2f0a3e05f46b08cb11aca05843558a1a8a3f11b4842803b02aa06dc89e87bb021e04a427984ef0a1e416c33585111d4e16342c2863f1f9a3e841888914833b1aec1fd84090076012420780a102d244ac3958741033a066c08b814b227a1eec0be851f1436286441785c90c3a1ee465b47bb8076035c0db810f0cce416c32c866a8bef003c03480a10bee1eec62347dd888e11e40158e471c62297c394854903fe1e7c45985a28f774654362d12b0e521e7c0b4847d005630fc2238e3105e63bd47ca45f7819e17da35bc0cf0fb517de4548c488223055c0db8465191e3efc0c19153066a04443a487bb1d31003e00785f7090a2c548c78f8310a230247c19203015316d4235848505a614041fd80a88bef003c5e88485229e028461585f708120fec35b817d10b63b5c0ae89c68d6f12142da846b229e0fec169866b0a02049c01a9059014215140a580a9188d0b3e2c98e0d10a902a6167853b02d202a477045458a22035c0db866720fa1ae42a285e48bef311c05085f710b60b3c29d8485024e00d423585b51836313428280a90e7a42940a588910d6220dc16945f7824e00d424285b520b211ac06b81570f060b4c816866701e206dc335907d0a8a17dc2c946598b0a41f2007c00f0cb21e2c35b825f181222145ee8bf70d8a14f460746b7a4062fba32cc78b18161e2c73f92030142025c2578bf707ee1aec2048c0f0c3a1aac569400f916e003c5e84103824e055c3a486b6801f3124007885b014205f4081815d1dae30ac61983f70812271a2efc5c120b2206a081c00f10b602840be8b3f167a306c61585c102063ff40508c2b090a406461f91e70e5a1d844548c4d1156125c1fe861d229a0b4c50c82790cb1003e6248c4710fa035c619800f184605a40938035203230fc7e887270e561e4c3a08fd5096a03cc0a587dd1899003e59e8b3f01ae049c01a80a1034a36242ef800f117342241bac4852286093c8cc907d06ea0ddc1758ef3114e125c344819890fb035c09380350142055c43e48b797a20aac02581248b673e5c60444c59f2e311a25ed12b1a7912c6262863e843316a42d985a282df05bc30440ab8efe437c247802b187e2cf422384b1043212f40558791022e093c20f84b509f122d608d877f08da033a25ec48f088e0e6425e8710916715ec17948b1888e30fa0f1c24303c522be6fd8e52915b353444f8d52896314fc2428ecf08ae116425848a9814230ac6238c4d02d218741fe892511522562258c05308f236543cd8fd11b42057c13c84b09157311c6158c4d0c3a0ff429e8ac3144622a63218b32914f088401b85a30b52163434488a2812b025450748a581ba18fa451cef322612286666922b1901227e0b490a4913b11b486f92329137346c30e8d6a913308ac6fd839681db03b43e686e90dc22ad2116c4850459225e31691ae897b425423291728157116401584bd187e108423c87910f261e6c0558f6105e522561308a06910f27f44434893890a11ac175489184c22152447c46b0b6a164c1e485e4881b061c4c7840d138d0e7e1cf82d2815311f46ca87750152148c13c86c1072d222e625888b196a01fc6a8488da092312a1f7c3ef24ae0cc4154487d8cce1ade06b81571ee606dc1b7887d224218cc0d58e8d07de1ada445cd67048a312a206c117032e16fa150c40d05411b363668459090a125c1c784529113057476b8910910f096c0d28e7705d6055413a425f82b600ec12f481b8b823abc17881028fb74694811443182aa035c1db83a501e210c47aa45bf9332285c0c889ca89ff0eac48d43db890a25c2171c0a104a5049609282e2843316fc27f4125843203342428d9f2286366c02c8057024a11641ed42e3819a08946d68fff05c6321a257c0c917dd110e13090330b76016c21f84431b8a12bc33841f38b7609841b784f103e6409a346cc952456345a2c0c6190b5a09f423f83f704860ef475990f10eba1d6c0b481670f1236543d385d52372089c6dc886b1036152c028868d0fb61602442c15f02c205a45ee8ff318111ade77986b6910746c468e48818aa21a8a12fc25f227921fe9258d6090fb035c0ab836f036e3d2c19a832f1ecd21ee3d3800a90f334fc8f78d2690ef012c58d4875890242f441fc21b0082094466d883e90e7009c0248e471f221c9c0a6871b12c63212129c25306de408c0ab8465036e08d400a825301ae408c530837302ae0dbc232850f05163d9c8908235066a3faa438d07d247121be2358be10712210a425cc031f262f7a415c26b105511de23b884a907f010412881a51d0a20fc2ef42d989060b62436c56b0b763d0a435c5ad2291200e1a58670843f087c401400b88fe002a411c82302f921a6130900a9073055c41c410f82aa043a28ec53d0a39097612e92268cd7119433542dd890a0b72124d1d70491219e0d48f748b0711ac2c14291863e0a4242ac46b2009037628780dc86f311ac1bc436788d60d9a0cccfd9033119c6338900c8ac311bc2b0451d8c36457a10ec49104391046208851d0a022152432c2db0d691ef62bd87bc8933115c24c479d9c4640322b9c5ad0496185c56643df97de302c5918b1f07bd13262b984c9216d02ae393879d0155218e354915c9097212c5f4486187ee08ec1604835951a20d4559485f819e428242eca8d145e0afc541485b82d2) (q (ReplayFast.packedGroup 6 0x366c487891308b21ed4200814280af003c0458111002e057471680a102fa004c20480571ac205a40a0c3fb138d015e088800f002e38b4009857501221c646ca84850142015c3da8fd11a6d015e35d8127006a022c0ae85f10596093c110913f062233ec1dd805900ae4504079833709823a6431f86cb1c91005e0888013090a003c04580a101ae005c0a080cf1a6e46946cd84591a7e15d415087191b2a36847e8827902be46d43084141801e004c08880171a7e0444009800f024e005c69b81d504ca050438c4265a006337a0eac12701ae0284110913f1b1233ec00d80571171005e242808b0142005c7a88d31204a1c6438f8d950e8207540678d9b04ca11641ff41d5824e09940a0c5c10339005e04580a10aea005c13b81d5019e050449d41d5824e00bc2ba808f0e3e1d0438c85c1030a067624290590f36365423c80531b4209e4307857b0b0a10ec0ea84cb098e198a00bc02f0aea023c38f87410e32121404580a1049e005c0678d9b033a116482c81d5030b34b46a987251a99005e06b8485024e088489f8d8919f6016402b8185210a005c22c838f06e90616127822119f6035c0938d8920fa490c242849705d504460098485001e02840888329064a060c3a2818504232d6c108418581421d145c4863b0c5e0bc41778485011617c40c286b5079608e47c587191b2a0db420980cf1b3611642004413824e0494165436d81422f2c5a84111801e004c1b68485014204440be87b5042334fc1bd808b014234dc20980cf042206b418589192272411c3fe859d124d104e7e887270e36400c2ef91f500fe32121b6c485011602841b680cf1b36044422c817d0802050c6b08169123910061bf87191b2a10046a6912b180110066ca83ff80a645cc2d9436d890a0db21bfc02f211a213a1b6c1270be202840888125059640c481287191b2a35840b48d051fa232aa165c2cb01160db486e871f05db1d04176436d8d4e1cc2176c54d11590b2e0178f9319621e341228460824b00d4045830b044220941dd854901e2041c1764013802644d45cd81251a7e003c80b90d117f6399c38c8d9509790a867338b710121049624280a10222004c00791350249084623c8fd10e4e1c6c801887317c9049669b80a10f6a022c23c8bfb0a2e3a6a009c2ab001e012c09280130142028c1088f511a62409438c871f1b2a1d0413284471fa205a460842659aaa1c946ae42118142028c80b81418282111c4248f8b0e3236548958d4c828311dc0a041d58f36365406b847900a63f446d0815f04f246646fd861108be3a642bd84c1103e0372009c00f0556012c09280a1014612140098111028740c481287191b2a050c5ba8c10828744ac2238d548027004c0a141118222416408f41438286092c0d1cce7088e2f9a0a1cf8b0e3236540a0912b0bdd0506604878d1801047e06b811106e6055c08f86d30c16415c2c28fa10e92050c31f8fd70f2e130406e411f86da0e3c0a040138556012c01784850116028410d80ab21d233ec2a48013096a109479887911f523654895897680270994185804103aa068c0098e8105da04847d08293080246ca083c14b096a3cc2054c82907fd025613c86110c1e1b2470e40179fb20cdc34484ab09f9003e00b8c5f020e005c00780a106fe3e0c58a87b502fa146c83680a91b3a342c6978ce10476025200bc0a1020e005c1088017020e0b2c0078107002e028445a8b371672047a00bc107001e0dfc69f80a1054205f43da825f08da121428d8887002e10241fd891b012b10241fd80948543028401d8155227a043c28880970192097c2368485110e0a8428f437f801e30d2083c00f240630d2055c783213620e42778498801f003c62f800f0156041c05082118c2622d20fed05904220cdc779837f01c2371c0fe41078156003c08382cb814222d4093803502361dfc366853f079a2cf418a822105960eec827815d22810c56093803502361dfc36684570a7e0f345ae848f0bee0c8426d904f09fa14c4342859b0b3a1b2418a42cb814222d424785de823f047c3bf811b0596116436685c88597047c093853f01ae2d743bf811b0d9a17dc1278d890c7e1aec1bb8652820f0284007850d0156123c29f88b50efe046c1e6816f08b21b3420985c904ee17dc17782f10c5e18ec59a82cb0d7a041a2fbc127006a085c82786890d0e20322e4c0350a1a035c247862302ae323c7b982f106fe087a209c77f02361b3405088b50a7e0f3486f8b5d227e016402380d7024e3624110824f006a2cf461f88a30c7e11e434484fd0b4e132c2bd8d93082502ae90180aa80c714fc250896d1f821b3422b806302f61c1a2c8c50d0a7e2d7424784d91ede434c29886870b2239a2055c00f116e14fc055419d898e426c35d831081f71974413400f801e06742e491eb01422c540be8f83113a10242da846b090a0b4c3358f83005601241fd85f71a9a111c8b980fb15662854388860702c201c454182b5192d17de7c18353015117260ce800f090a16d482c80690142367406782ab00963974258885b0b921f7462045c990b602840be80691b3a033c23e912b0e521e7c2e4815d1dae22c44e445c984d62154116857b05e630fa258cd9d08d612142da905905a6143c288866b0f3a388c2c282d7096106762fb800f00d2028412f920308da421420483fb0d76) (ReplayFast.packedGroup 6 0x14438c8d950fe5014683a8050814f15247d09105176d0146021804f004e04b47ce808c809f3024027821924562f746058c0f09522fdc5908292809f30240db80a70432171c017847f014205a491581bb17ba2c7c5918c010146094c5b88bf7204a3e4412687210e320024028804f0e8e365443a84491fca2f9c3d082810aa21dbc17c81bc814f086460480a7005e014c0db847f010e02847cb81690f1a1c9c7c8824b036a052c7d485011bc22dc44118be6814f302c05382190e4e1c6c14b9025029606dc2f880a11f5207cc13d4297814e08643938043055621dc38d827b204a3ea4149cb250c4109ee5b890248433010c5fd40a78086014c0538f9717f9029e0db8d731af62fc4594802f008621dc2358053085e11fc4258fd1014e057c10c42658ab621c20dbc043036e04046a08d6308fa0124050816924563be474d8cb50472052c2aa80d704a611341b783ef2241015e0b4805684ab21fc68c422599e2492c665420b941a29040c78a30825721640358a52824718846814083844a020c16f82e5024604ac27983e304160e02127c50d207908c62348ece843309e42788be11086075470642119d463b620fec89f1f3e3e5a0eac6290c6e0ddc31c41bf881e1eaa0ddc3df036f0404606419da39635ca0c2c2411eed058630c82c50d8e3bc20a1c57703b905062e082311cd609dc1b8836f1dc904862e08c29242e394a08fc4d701b9003e0b0800e8203010c00140638b6a41642b0400f9fa21c9c39d8f93029a43e2001c00321be003c0318101023e028404580cf17f6367468484bd0c8a34fa080c00300c62e6c0944063823e000c007808b0142018c0908141019e367460581012062409438c8d9522563582080c0a10116033c6ce80a10116033c6b087db0201018e24590bd02361fac155804b0b22018a090c003001e047c0a0814302420dfc38c8d95225632c40b08e9520c1050e08f80a1001e022c0a080cf028601240c28ef91a2e35943ed861d07fa14a20c2c245049615d420b8cca8287047c0a0800f00062fbc60482451df2011c3c7414180060aac0258129891642f43c7858b1e2e1c5c00c8011087a0a5c7098e5f1d3242141ed868509d2167c33280f6824330249158bdc823f406400141019a6212a46b440fb82a60e7203bc05308f200bc2078087048a423482e870902021c64327854b04f61e6c0df83cf20ca3cb42528e2704aa1f6472587710d1e1f1a02bc1531d35000e007808b0142000c2358c5f210a366c02b831b064a18ec369839707aa01dc06791c9206613b47908339178d01de155863c80af000c2358d9b18be003c04580a100ae033c01a812701f6102403b811f02fa38b40ae81210f6a349437883f7138d04860458e2d204a1c7c1768d0e823f16d4242905908d6035c16985110a1e19ac71185450bca0f1c225407788d610246cd80a1001e022c0678127006a317c03b811f02fa38b40ae87b50281047e23585b5090a416462f800f0142067416987190a2219ac16790cb0a8901de0298479024e00d423585b5090a4164045811f1c5a057481287191b2a1e6c6d08279072e183c2bd85850876132c03b83bb05a6199c07986a10375047e23585b5090a416462f80a1033a0b4c38c866b204a052c2a240fb8006015c0908d37001e11ac050848518be16d482c811f1f3a160c6cd808b019e03ec68487190e7a024411e8ce5113e3382090c003090a11ac62f85b50142003c045805720b2047c2c18d9b019e044407d8d0f02421c7c2a690248243022c176411181161c6439e90251f16008c11e897719ee463464440fb80a611e4050848518be11ac2da9059023e049c01a8d950f36368413c83970c1e15ec2c2843b099601dc1dd82d30d42144c772862d1ec639ec7e940778b36166427d85e509820e1202bc003090a317c2da800f014244d425880571c5a01dc3da8d3717f611e474d40779c5a409438c871f0e8206146ca802f00a645cc7cb884a80af11ac2da848520b2317c415826b0b2621543ce822d098216642cb82dd00ae181427d40178c56131c27c4013848a092c66440038006046c3bf86cd08ae14fc242800f0116028400982f505de0ca4317801702f614cc06d88b5006a049c8e482e901e2139403b815d101a049410840db85561a0a00bc2f101421d140db90910296057c00b8b89106619dc5d640178556487443b804b1d3611e45cc40138006046c3bf86cd0a7e0f345ae80a1002e004c45a8035024e0c541278221114e15bc827863f1c721b2448f40138142000c00b811b0efe1b3422c84570a7e0f345ae848500ae004c26d853109fa1b24342863f0b0a373202bc12102523e841498f088027046c3bf86cd08b214fc1e6848502f635d448f82190d92004c8be8198802f046c3bf86cd08b2115c29f83cd090a035c0b78017116a00d4093831501b6085c0fe830708120d8a00bc4850a7e1dfc22b816f01ae046c3668459079a48746ba821901f6004c2d3858d0b0a3e840338199247a1b243298041038a247c09b80f080271a242cb8b7880070444009800f0116005c17782f106360c94317863b1712100c35e88330da6015c716815d070634bc5ac80031725015e0508329064a060c17882f5090a06dc0a4814b08ca0244308871904f236546d08bac802f04440098485001e022c050801702fa38b40ae8057019e))) (q (q (ReplayFast.packedGroup 6 0xc3c3344005806e0004005841b00060284093816480030004004857512ae02840008009001e092c002800b005e32047c988a11f92004a007c1030ae9002668c800580020014093800b047a0914419866d00123234823903100ae067465540098f060862000c0050016002413e811d1f161c8438c87611b2a36e47e580471be207fc00082c10586186c6ae8df103fe00040508fc9001e05a43368cb8801f040c1fb8d3080130014005800f1f161c646ca80091a263f2412a4009801e002c7c587191b2a2e34098802f0836000c7c9878d1b423f4464c8d1f04f20022007c0050b5a11fc005840f010e02847c587210e321f9c3b88501001e3f2434684811f9204c409180a6801f00140058f8b0e421f9c053800500163e2c38c8d9508fe16b4207887d0e421f9c3cd8127005e343c0298f930f1a368464b8125090614fc8258c81099615447c7843a800b049c005841b000600140078d23049615d4668883b0249003e017841b000608f4122883319fa20ec8238cbf00ae3e4c6ad4005800a00d4005841b0006003c0288d63001e002c20d80031aa2003c0058f8b0e3236547e8815f005e3e4c20d8003011601644458c9a80b314fc241824e80a3106c001922b0f1a3be4404811519d9003e00580050836000c093882119e90016005841b000600142a88d668013057c0ea84830a7e14340ba84e0800b049c01a800b0836000c045800f1f1610a46c687210e3212d400481330e8e3be400282f701ee035c64d8cbb1f92222a007c1ff1c5e06b409380350016106c0018f8b08521c8438c84b50e8e36546f883bb0036011c07980f71df2052c3518133001e368413c8051060644041d6822e80a337c402c8e2f041d003e6ab8cad0a7e3bec62d400b808634240078df1008e047c00580691b721c9c396871b0f121d843f7805102a2317c69f415184fa11fc00082450c32400c826886b03ce43b4106881902c1014600581ba801f003c69f846b00163b3c69e400f83fe047c0008d088017014428a800b0202010c6a0924b0e4e1c6c0218101014243ac0a88d3f04821c6c8758043024e00d408080a1001e334c0b2cde705021dac1dd400f8086040405084430bfa040c66e8c850a0a003a0a8c08b0122052c0a68153039a338c66981f31909002e23e804f00d20144122816920561f9c3b087ef023e09f430c8001163a4134005886b21da192438c81e70a86400c10687c10aad047e02180b78202350202bce2f0b3242ea028c0431a11013e05b804302ce34240b380b700a2325408f8167016e2e2402781b702a216b402b80270092347430b816517163be411c81bc823f047c0b3c0510142059c0c182531961060e0b3804f02a2010c0288049030632848968ef883070b8c0b3c04f02a2014402480a102ce0da40c18d2f172e34b464f8ef9107e19e20c1c151009e06dc23f824d1cce1c8438c87e71b2a46e472381691ac9059e021804f037606d46a181530fa905962ba882f1c95054602b80b71a32015c0288cb30142013c02b81b708fe35840b48e9b04a63d42091c157191e3efc7eb818306621eba053c8831a05015e0218151014e015c05b8d1d023e012c2548b8b0245047e05b8d16814f054402b80a104a6029a069c4c1023d029e0a8805701ae11ac0278027036e11fc5f08269108609e470287270e3602340a58f571c19015e207846b00a2013c0138049036e11fc04380a700ae09ac6978b6102a6409474d8be104ae1104111871902ce05942a48c8b03423cc41238d8d0e0a080410380d284d7022c0b48ed71d35015e05380b700a2013c0db847f1a06015c64b40a7816e014464a80511962013c0db847f02d244ac74d87270f26052c13580b7009611ac028804f004e2d7c2dd8be11e2a210c43380a682a3014465080b7009e06dc23f81510a7209e42788d0904d3095c1344151809e009c0db847f02a2023438c8d951c0a09e4278827b1e4e478a13dc23904d311ac5a5415182a2052c0db85f10142094c0f9415182a2349c1238cde82a306dc2dd846b0be2028406b804104d20a0205bc051009e009c0db85f101420aac78687270e3602dc13d81510086035c733808d21d609040a581f30526334a0a8cf0d0e4e1c6c05080430556009c2f8808d21d605442fe8c8484f70124013901d04f6010c652427b9e1a1c9c38d8049004e4074045804317462e847338239037a30c205bc04f036e3c34393871b0092009c80e8e6721d6090413d80b71a6220ec10cc23916f62ddc0ded0fb0bd902de0db804f037a09ec78687270e36399c11c902502961cb43f782ab0be2028405b8219052e07cc34585ff0ea21ef41c6429781ae0aac149c0410503379c0d283a7004a07dc154427b809e06dc78687270e36399c120823921d606f4028827b10662d5c6418219062e32743528dc484f706dc02780510092009c80e8cb3036e013c7868d95055617c405085fd0221086678687270e3643ac733840f0e521e7c39687ef0f260124013901d04fa11fc04384471ef2133418c90990bf616c20dec04f036e3c34393871b0092009c80e80510be202840de8d2f043243ac155827b197217f4645427ba04a052c87582ab107607cc67c4219809e01440db8f0d0e4e1c6c0de8d2f0092009c80e80431a8a328c5cf8b9d0c4106f61208f8b0377010c69e41b58086349a028c04f036e) (ReplayFast.packedGroup 6 0xc30c816908fa2fec85a80c9218a08e40ff8fe88107000c0b4846d1022020c3f1850517ba322464f80c921b5033623685150006040405090e3013e03242808c0d10222fea053c1bf0005020e00183f70105028e0808001189630ac0838c4c8107090c001861923e621ec3ad407f800609f48f840038202000c03f8c0d01062fbc0518c09020e303a051cc5f014d01fe053912f00fd000e0808003021a44ac39587c501c6029c03f9203162a033464a4003821a44ac396876101c6029c03f800304fa041c05180d8821b038c053807f0006043413e8f0d0e5a1d840519231140904360538c5f00fe03ce9018d1681c701fc07180cb1a3601240538c5f1ac635ac1a981fc81c7000c01480a700fe020c68d8205241a317c8a88d411ac635442238f94814f01fc0018083020234646b3827d01c6302c786872d0ec2028c05340e3810634640808d6700fe184c6b081071ad103360b58d1c8107480c03fc00118920404000807f08d6033488780e317a2128412b808281c7000403f80cd249e311c235910f187e2cfc0808c4b167a095c78f8c4d102a30d4361844712d5033603f846b000203345e8804918be13140218c3501c625b406d8c3e81c7000403f80cd17a2012462f84c50e561f1462381690202312c23f853b092a313436185230a0221ba03fcc5f000230ac071807f01e634bc69a8107a49609f408640f38002311c1fb80030476038c13e847f000205a4878861b1899038e0808001189501fe080800118960004615800104fa01fc29f8c4d188e186c079924a80ff01fc23580a10936110c067407f84fa000461f8d73189a186c0798c5f188d000e071810700fe000a087c4812179000e08392091816041c2368ecf1ac2041c13391230006359c68c8f0d04fa35a4086c61b01e5036e394879f00a611e422384371ef215ec265802b0e4e1ca43c987151f1a01c408b80da820f00048928c4881e71cac3e2872d0fde11fc361853d02d242e477e40e381c6317c67940e38002308c9018cf3241a3d04678800319ea332c13e8cdf014203245f3822502d21cb439587610e82038c0d18f8319ae0fdc67b861b1069038e67a8cf108da12043678cf70d860ff430d918115e601ac16340db89ee07fc25a84230b45027e01d8155021e027a06ccf831a69029e12f8d3081470814430409b8a161a7c169406781963d0201ec349034a11b473b825b04ce473401e89fd0d760c440338e891f0e47ec73881d901c60aa40fb81c480cf3a7c2e282750982036471490c9021a135c033832b1d763a1a03fc2730e660d2203bc46308d2084200bc629002d0196032858f0ea101666e5856b1e6d015e30d909e809f113c28090c30c010016024827d21810006002800118be013a002c0050002013c04580a100a3033c08d40058002013c050800518162eec5de80431a7e0da46a7800b8016115c76740058002013c76784570a7e39941558005046218f4005845902362d742d6847f0be2145404380a100a2015c03b8059081e00bc05181a30496400c2a890010e421c643f38d950ee2175c253868f0c9612e43d687b30a0e1e8c7c987f308910166000804f0a7e3b3c22b8e6505560014118863d001617c466f8d37049601fc02c8ca080ef0fcc29f811b1d9e11645ae8e6500a2026c22b800b00ed026e14483ed0bf101de36883ed0c6e48f42ca85a305ae0b4411940578002013c29f8b5d02363b3c22c8e6500a2115c00284830be2028448f853109b2136c06d80770136015c05383eb1d1a08cc2ca82d70b45029e3cb86891241026e19581a9051205ec4908ff5046e13ac2729101026e03d203bc001009e00141188ecf08ae14fc241853109b2036c26d891f02be2d7408d84591cca01442d6847f0be202842a4807703520a244338ff5047240ac3f385d30bae185c2138c0f06d2354a03bc05700ee083c16b913b1ae901de32b86890af20cdc1f58e8c80af0a2c16888530f2d01460d282510082086c04d8f0523463a144338cdb0ade157c6f98307070e247a002c1010142022c0008005019e046c0274005800a0004027848304620aac02887f51d9e115c6a8800b8a7e120c26c870718b2002a028c04b17490016000804f04620144050800506d23502002c05100ae346c0028d4080af00040278c5f1acd01460008c0c801713647bd800a80273f040328483217a136429f896d08ae1c1c29883f30017466c7d09174800b111c03b82451039000689a800b0836000c000800500ae014462f8013014e1c646ca8d5124963532053d0eb19cd016e02b846b024e00d402d80a720a1016e2dd812704c2040c2f58bb70d620f1c1da907f0469015e62f85bb08d6049c01a805b00ae10fc6e290810ff240342f2869b0be6138c0d780f680a3343c009c05300020014005841b0006028462f801300a2040c0888d951fa235cc08340518026000462f805308f210bc2358127006a0014005802f0836000c04580f300a2007c1118239022238b408e8d951f22041e7cb923680a3057402840f38016106c0018001000a10bc0098c5f00a611e40938035005e035c028814b033a3e4420d800302d2358a009c00118be002c01781310026345a053c31322163fbc587405181e20c4c7b240139f26014c23c81691f22054c6818c9517161882007c0f1020e03da004c0091ed218fc35885e48013)) (q (ReplayFast.packedGroup 6 0x45ea80c7130d0016000800317de2f54002801b1e9d0016000800317de36c45ea4003800a00b430c8003007246240008039006e18642d69209182e08848918c69005e3e2c72587210fce089c2a48e51080900e630c8049009e39e413c829b00b600e4611802f011e1c843b082c507fa33da02dc055090e03140298e7904f2477430c85ad00b63f7c3f487230ec643741618b3d167e3e6a02dc2790c3230d487587210ec20b141fe8d4280a711a424e404f800218642d68c5d182e43ac39087e7044e3f7c2a4900918d1012600082ab01822efc6338049177e0324294404980020fe463c403996e6449c66f402d8002001401c80030be200b40248c7518d211ac89785bb182e3e2c390876100a609e402d8261009e06e42f583a914d5016e000846b225e305c7c587210ec2014c13c87850e8e00bc79f8c5d0b76319c7d883f70ab2016c1d0839b0d520d942f2849f03a1016e0008f3f18ba44bc60b81b31e6212d402d4053858a013e00083fd18f101260028039018a3a8473c9013231209e45dd8bbd0c1a33cc0198c491ba607fc04081051f8900fe06284a08073186c01c90131ad100e6000861b18f100b60008039005a3eac63a402d80721f2c7918bbd0c19001600280138002004a002cbd1000a186c607401388da1abc5ea4005800a302c2d6800300262f9c80187210fce089c7ef85490a322fea009c0051816000c00987210fce089c2a48c0f2372411c5fb4013a1ba02445fd857116e10016001801300022f5401f8be7000a2f4402487210ec20b1413c802c809316ec5908b251f161a545fd8b711f52132444a402d800200fc5f38bd5000a2f44016846b090e16ec1698501009209842788f1d03722f747d4801b06ca024c05f871902be1ce409a404980020aac5ea800517a211ac24385bb05a610245b889ef02ba474c09d80bf0036074201fc00116422c945ea80b51bce050c5e882790fa62fea002c0c304c6250a001c003000a004e1fe8c0e800b08e40028001047200fa001c0010472000c009803fa16a305c122823d1d5631d2009c239000b404c85a8ea11cf23ff41708005106609145de8282800b08e485a8ffd05c239e47508c49167e090c1418c32800700045ea84870006302c0028013058e07fc0248241047a2fdc89c8be6802700040018c0b17aa121c0098c09007e01269058bd0807f1d7c3a080031816090411e8bf717ce42ac5ee918d181d0016000800318162f54243823904f2379c78e8be7003608f400280ba8027000c62f8c0a800b030c5e8400380022f5411c8245047e2f4473e8be68003000c0098001009e11b401f8005048608fc5fb89fd17cd0016009803f009e00146048c0f07fa14fc0018101181a09f430c85ad08fe47cc03f8baf0eb6057c60087a7091100fe080803f000200149188d62807f004c000846d000a000c4b7804900a633c466f8b6f16e600fc16c855c80a701240098f0d0e5a1d8413e800108da000c2e39123019901260098003025e15ec4b7800108da001403b805321a60124678405380ee004c001812f0af625bc000846d19ce012602489fd00a501de001801300563c34394879f0e2a1c9c3c9800507323de422380ff083e10842a784ce80a7001469790d31a59013e0098001000a000c0808613096642d46b18d4d0472186413e8baf07fa3592000c0050002311c59e8b3f0906020c02780771869013e009800302020004625827d010600146238fc9187e35cc39687610e4e1e2402986190b5a4304360872f077a30cc241853f167e2cf40538da70a02308c2988221006e1354626914d0472013c51491911ca1020e0028001188e120c29f80030202312c0098bd1025e25bc2bd8c2321a630fc8918c35088e1042027c03704420c347424049802616040014013800a040400080131a36312c0248d62802700040418c2b009e30fc0008005188e2cf4009404f8002013c611809717a20014623853f0906000c567823108ae30d42238830809f000404b8bd1000a311c29f8483000616b423f808704a2448c5678c3508b2103c35f82791c0a1c9c39680db08a21fbc61f90d309b215ec02740978002001490e8c468107001491880f28093032c08d4005814611b404180970556000c080800522561cb43b0825f1a66090c1fb804902aa39dc67a820511360b22024c0970006001408080a30086350412f8d330486020c89587270e8600ac5e18069014232d401e80b719ea00347884005814611b404180970092145400180a10b5a186400286c301b2103c3fb87b90a02027c65b40d9812e020c786872d0ec2000c4b7827d0086028c23685c719be03364fe8878816f020c0a789788147025c15580a2812f025c05b8001008630d205bc097020200046258003081e020c02485ad0f72000c2d6804b081e025c041847d0a2a000404380a1183644ac393872d08a21ea428086c50902048c6198c4d0d86185c29e86ab0e01025e901804308da020c024847d0a2a000c08080870142346c68485ad081e44ac39387b908a23254280809e810702dc901846d0076020c28a8003020202842578d1b17de363c8de80971bb616b411c8d0f192a340c8b887e12372347205bc083000230ac89a8bd08107010c15580a30a2a0284066817d02d202dc04190b51dde0324862815b126e13fa041c1010106303205bc0b704fa) (ReplayFast.packedGroup 6 0x19ac05b857b0509003e06b800b00ce010c0438083007e01dc241853f0a1a05d40b78051006a049c10b8017209e1a2440680ef060e15240074051916a014203bc0970002002c04581030d6d000600580cd00ce038c0798089014e000430e80768113002c06680c107ee03cc03380e3048a1c7c3a087210f521e143b08043010e153c05380010a7a18740f180fb0cfa1c0c0cf855903ca0d32005c089010600fc90180cb0086021c89a801306d202dc005848100ce0594071808d200641d407980910156036a044c06701c6020c01f92030196010c043913500260da405b800b0252028c2d6809708f61204042840f0e421c643f380890ee2036c2808123018246c405340678086021c041803f00ce11ac62f80cb012e024c89a801306d202dc84080b50a76028c053847b0d8603fc2b381350e321dd48b380db01a63da4132413580ce032c0178083011a41d40a580f310d2036a07fcbe10127010c0438067019611ac06680ff0026024c05b8f4910da024207fc0cd18be025c03380cb08d6010c0438083007e01a401a8127000612142da80a70fca036c06b82d30cd6143c28885851c4641f42f284c71c1d03c6009878b0005032629f848308da3a943bf8050816b406424280670b6a428472e80938902217a01ec067014600f4071406d8566290a001c003014501460288c5f01c5014601f853f0146004c01e80cb00a23b3c07f8e6506d2002c05b4051814600f40284013802602d2031c5511fd9011606b80b9017a4484008805d05e20fa47ed85628027004c0228bd080b73e8407a404580862fec0a48c090192004c022813517b9011606480f1008605940ad8781008a024c38f874100da05246048bef00c60dbc407815f214a303a022c06d05461704031804502963ea41b780d71eba203c2fc80151fb605c402d415b80c644a4036406380da0524064806300260a8c3408e7482833ae41d98f5c808b01b402280b48243187476a40458546170430a803f090a066425a81490192018c009804517f604840a0801b03563afc3d8838f0da637ec3148e7504663d2c11c8fa902fe2f7482e832104de056c91481a282b70524064806317e630443f28c1482831a047ae41218292056a022c2a3007e121425f84c314ea050402285650241050653a846905461704242814100363afc3aa86108333004c5e84149802605245e8418d82ee18220a4c0c901e205241228bee829302d40648bef1d9e11a45fd845901e2120c86e87210ec201b40ef9059181e0ff48a6861d16420b2413c81ff0c22183c36485850b1a087429f86890b523e840cc4139829200642e1412f8c3a392a078c0631815033e18f8357041d032605a80c7049201b2050c5b90305018e05a896100c5023e204815d13d5018e0098bd102d2317c01f846b17de004c097808f2142033c604806d181e16d41bc80630cd616141fe8bfb026a2f7483e85110a1e159c3ce85e503b6032444c865f16e227a409c880e811f1214243849501e20284047861b07fa45b20c1c48705a505ee2dd834a82d709847a24169866a0c8c19783330c6a19cc67d8d870ad608a20b3c7b1054609847a6829d1d72006c75f40ff81fe2b3a0b2c02f004e2fea0b0c6550d69028604780a10d8603c20adc2a30b8222bc3d841519226055c20c413597a2303c3f28bee80c7018c2da848708de15a42f29097097e0e7a031c06300223eaa031c48702a204d4031415188de10ac1bc80150546410c75f414f8f621434296846682870984338412f88d6488c2508067019d03261b386b30cb208b203fc6d102f204ba025c487243e125c367403f826a3b3c01f91d700fd00fe09a82310236012c22b803f090618ec19286d116ce11b406784592385012e15580c70096032201fc1350a7e00fc03f413580fe475c192863b0dae010c5dc8bc70c7a0c9418d82ab07fa102c02b8bc0826711d423d8d1482630fc4052412f87e202f2002c005138504765298a4f0db22942088c0670186121c239849c80db000c606406780ce121423985b50746025c033806d0b9e02d2036c2630a2a2c549018f83090a11cc42a82db019a03041fb825d019a01a40488111040a0472033c0a300ce01b208fc9a9155a063450a406d962a01b208ac447021901b603680cd04c63e0c08a411d81b6025c0be816314162d14507411581820fdc20480a70c3629aa036c0cd04c63e0c0368111818208ec048406d834a11b41114029840a00a411f861900da089a01ec115012211b49178083022a024408885f10079045608a8471010d045690185ad0006033430c823f040a3f7c3f487631daa029a088c0690005043602685bc820f197c432410182ae03d207fc469010d0006000840481e700047d840f180022f62071c00118e9036e0008c5481b3000414340cd80023192065c001182d03260008b488183000463340b7800231ba05ac00117a9029e0008c788147000463b40a180022f5a04bc00118e502460008c5c811f00045ed4087800231a2041c001169d01fe0008b4c80ef091488b85d880b718548eb8ded0429013e00c801101e101262b581dc8073006c7ae402d908241ca002c9c10db226fa001c003000a00b40008c65171604c48c5402da26a0016000800317de2f5400280c70941001600085f117aa000c5f780c7090e14fc90f8c09181e1b0c0028c0b0c2e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee02a807a80fb015403e420d819a14ca04dc0cd0135081e09285f883fb048c75641bf81e63d320dec15b20b105de0878bb482df030c6c74139813e0e9410b413387ce04361ab80fe81e3005481640d5a04e02c4278402d801a06fc006802d036a05dc0fc803f00c203240d9810f0346137419b80d506de161c7d084d30079035607880d5001e03ec35d8219128d03c68a8800c81ab1284006803f02ee0184092816f034603240d987970116149c01640bd80320354106400d844e003203fc09b00fd008e292852b060202f2006c14901e2008c006402f8b7609842f4402382fa08b401780f1001b04d422381550ff60394011854903fa3e2c82e87210e3a12d43c287150376003417b830b051e06f2011c1350ff6039466c8709004620ec103402f826a08b401781ff01e2111c086854903de08e47a240938b764382017c22d026a317c09c81bd01e200bc449866b0af605340a98475204a4714179402f826a08b40dd8c5f0192372c078844700d200bc025809309e613b434481330b4615242b58fef1fe2336209cc0f100d200bc0648dcb045a04d42238139045e045c27983990b521c4c2a48298827304d42238069005e03246e58c5f037608b401f804b012613b427386850266168c2a4855b19b2008c1b988a482671a140648dcb09ce13b409a844700d200bc62f846b045a00fc2bd85971cb208e47c587190f36423c85f81330271024e064803f0b4e083c2d4808706620c7c19581f90b12159c1c4907d012508be0648dcb18be11ac09a803f112619ac2c2822f0b5215242b38cd920fa008a117c4ed0b2e223c7fc91630b2508b606181488453193c0268475211e10d43b885430a0618920d5ca63221202f209ac0430269060e23585bb030505f606490a082d305f400941678d862afa06fc1ab0a6902b605680de8243059c44940459c82373c0904001808a0002025c04b000101fe03f8000805f00bc0b44151805e0542047c02f011d060e0c18000831b0634000403980720002113cf33000108960178e54829f053c000416782ce00020a0c1410001088e6ee8000826700bc0994049809200020eec1dd000108860178e18843b00bc44d421b8ee6000210cc02f105d085e7ae8000842b111400041c9839200020efc1df000108462688000841b1c2c0004207805e15d2100ce7d000107f601785a083ef00bc1fd41f3a2520002011c02f0045079e166800080f300bc03c41cf839e00020f2cedd0001078e75f800083b700bc17d41d5805e190a0e8cb810001070e0e18000839b00bc6d441c5805e20b20dfd1f7000106f60178d02837700bc68e41b9854a00020dbd223000106d68b780008367477400041afa33a000209ec13d000106ae7d98000834741cc00041a19f8600020cfce45000106766f6800080eb01d40004199968e00020c9cdd90001061e2e1800082fb38940004179a07600020bbd00f000105d6857800082e7439c00041719cde00020b7c813000105b60178e7482cb1ec40004163901e000205dc0bb000102fe05f8000815f02bc000405f80be000202ec05d0001056e249800082ab00bc68c414d805e345a0a4c02f185504e60178d20826b00bc6844129854e0002092c29b0001048e1518000820700bc20440ff805e102a07dc02f04ed03ce14f800081e300bc68740ef805e08a2062c0c50001015602a800081cb00bc66540bd817a000205cc0b90001038e251800081b705cc00040d382f20002068c177000102b60568000816302c400040b381660002061c0c30001033624880008197123400040c9890e0002030c0610001031e0178d1a818300bc6158d190ae6332a05bc90712aa01ac49640b59d860002055c02f08120eac444400f805e003a054c00100be07b425140a7805e0c7c1eb40a380021d5409880bc81430cd4197817e813f3ae40004099805e30ba04bcd51088e3502016c02d000100be00080c7090e046c24e84590002031c243802f051a36bc05e801b00ba404411b409599c214f4672409381320002048c83d000102361908fae8117481c0004089800214340b983ed027237a2043c7bf010e2be43708af4810f1b6c3768af681071db43be80830dee1bbc56840838efa2b4c37e8b0680a7178c3cc403d860a0402017c001018e1fb400080c7090e01dc017803d049200040638053007e121c14880830646189c319867319f603946c34083866e35d442940538002121c0294077800201740b680b880cf00042358511014101461d4880a807b00040638487052a05c405e402f92c2000200bca1114d2062c4ce400f998a02a2006c1ef20d20e62005c245096d000e20681870b7e064c0ca89948003010c043806701c6002c06680010006032c236803b007a1e2c07880771b3622740aa80a7085a02dc30e83fd088e2acc21884088007437406640018e421d8400580cd00ce038c041803f001e036c03b80cb048a014403481270006121400080970a7e2d7400b8e99014e02548a64001801e036c03b8051024e00d4065814d0016033403380e3048a010c043802f0e421d1c0008fad024a0344006888101210146065800b019a010c0438051012e1f94053407781b6002c066806701c6010c043803d019203c444e809702fa029c05b81630c3a111c50f400f8e321e6c0218087001e032c236803d019203c404f889d012e) (ReplayFast.packedGroup 6 0x240c495893b00d60202011c0c900fe008c0bc4197813e006c0cf40398072067a0cac59b0b2e41ba0c7ce91017d0626191832f01fd042e08580530dee1bac585418189ae068a085c05315aa1b7456940a1886a16bc3124025808206944268025017e0284085413d8b0e06d2092c11f02c9035e2ca80d70af2168a08fc7551bf6058a08cc2790325044e1bd802d01d203f41ad83b7077e24044848905121608148e0410d935626e415f899a82131bb44dd40fd838603fa074c1c30219039e0ff811722c1036602f812501c502be18d832501fd02b630e8ed080fb02dc49a86df0dca24cc498803785b60582014c0c900aa031405d803700fa02e200eca9b0ffa2b42001c003092e031400e8ae11566063c0cb8195143e26d44fa80b100da2a3400683d1034613ac57782470dfa245c0738aa707a62a7a00ec003092e11ac22b80c3003a02b40748029022635a2014c06d0162082c15f82bb155a285453481890052279a056c46b092e00746b480ad02a90076001849708ae031406180af001a068c07e801d09d603640dd40fd8186031422b8497000602bc074845901620e440dd8617018d03a6062800d0346125c074852f07e603f408981ba81fb0314006869702ea1b5a074c0c5001a06d40d1810f007e125c22b8193003a07e41f88109066e0d841238e1b03a502be30e806d0162082c00e8209057e081415d8aad142a29a40c489e700522adc1158b9515460dec1e186911532193417e870d102e362c0748aaa805308ac1e48b94803b007408f8997031e26ca00ec117023e065c0c58a1c800711ac24b801d016200a400180af1ad20366124834f155902be23580af0d76031400e81ed06be05845148068815b0ff43e886e71571000e05780c508b211ac24b801d016200a4001859b077206d410c80ad0019000e0ff80c508d6125c00e80b1005202bc35d800306ba036400681bb036a06c419e40d9818a045c03987130f261c6c24b80c30086187472080d9187a2d0c5a08d710056107c08484ba8007000c08f83c90492005c15e81ba815f010c061846b092e00740588029022602bc1af835d048e000c08f814b057a03f46a48c4f1d9a1d3a057c0c5003a07b40348497022611ac05880af005203f40dc8bcd0279044e11f827e81fb048c06cc1bb015b186410e409986a2071c034402995c22acc0c78a1e803b125c2358459018a030c04c8ae115662a3400e8029015a0abc0dd40ad94e606540c789f5049a287a014c6fd0dd62bbc1dc8af2803b2acc54683d115c20074577835f0b3606d4575800d0cde07a41578a73005203ec0348207076206544fa402995e22acc0d681c703822a7c173833b0ef61d943b78119031e06544da8a1f015a27d200ecaf115c208fc5468ab30cf6190412382af14e635a407e81eb03e2078454682af14e60d1c33d83d10426167c33f80fb0a921ffc4008207003a0dec3a9876707622a7c17e80d9005227d207ecaf1156603f403c824281fb06b40e39159153d02660ff849708d6116406280c30086044c5568a8301fa2ad437c8181048e2adc1588d690b9618645578599045a06d404c8d4b03de357a0c0c49702262ab402180c3018a116423580fd156a1be454181811562166455781a914d20ac42e6861f233e1fc20d4c1130186031422c846b092e2ab407e8ab50df246a454c81a903960dec71941cb84da08920d4c1130cbe2aac08980430186031422c846b092e2ab407e8ab523522a641a086f9150606045588599155e491c40087670d760dec17f41818af617d40f481b5001a0ac453491a915323f1c3ff87d7223a15fc5578541039645fa07eca830b3608b455885f503d203f455b83b91572060488e859d155d06061ee87df0eb2036207ec59b036a00341588a69156217d40c081ad038e072c54c8aaf0ca2172c07e418186be03ec034820707620dbc44689e68227125c2358459018a030c1258a87030208b40da8a8b001a0af452d81a906be044c07d8069040e0ec40ca89d882270af452d81ff035a071c0e58a7f15120cec3288543049e044c17e86190eca1da43eb87cf0afa155c0f78c4a849f0dec1be839315022a4432a826c835306d400682bd14b62a1c37f897d14b606d411680fb06f6093c53f801d062606a4034424f9c662a3a0c0c49704962a1c37f846b018a030c0f8859b151e06ec15e8a5b030201a407d835106f638cc53f418183760af452d81ad038e29fc8ac818115220dec35d424d922e0f247298d768497125c06282b7001a06d42cd81bb04931bfc22e4247810606ea121cab3032e26d2036c85d048601b45594243856a0adc518423f88b61bfc3798ab6847726bc0358a3c83f728e437b8a50837b211c4dc41b98ce619d419c8bce828b00346278d491aba3d2467f40e1837a46640dc819d01c208b2077c0db028902ee0648055018a02ea03ec07d05aa004a03dc259034a07ea034c06901dd004e03d801280fb01f400940818102004a093c127002500ce0198012806b00d400940c5818a004a01bc0370025015602a8012811f3b5c047421f82b6087a06bd133041d032e0658394819f0d6c06740bd81ae02f203fc07f0d9d008e0668022846f03345b342358e6a224a119cc31026905b6091816c8113022470b418d819a0632118c15b20ad08be0648dca845b056c307421982b6182a10bc0c90939)) (q (ReplayFast.packedGroup 6 0x19d41af859b036e115c22c8021033a3c0a010c32b03da08b436a4005800a00d4041853f000a000424b80350672032404d400580760014010853f123d00ee010803d006a00041f381cd010e125c01d8091012a02640358736813300d452586ed1491025608489bc807700d404a803b0df21bcc52a806b138900ee01a809500761bbc527806b137d02460de8ae0810f0f9c0648103010e00a2002c00508d6024c08140058042040c0438004810b103c3cd8027010a111c1148f0e810f078c00d8138800b040c0028001026a030c89c80c700ff03940aa855101810016002861d0c36359a002c07f004200f401a916b023a00040648459010e01ac0028359039a0f541f0818e80ff00f48b580a7006a04740db8087041e02440358004807b03140004021800202c405d8035004201dc03f811d04420d641f280010162075408180af0312021c04c817f007a0e5c033809f8b52033c0c08e22807b027c01e800c813f010c30e803d00f9026600084971d9d01fe0108077006a01fc035808680ff01dc1108359000202c4002807f056a003429f822106b20f940ea810302fe00f6045803c80ff268c4d286d9134d01de00080b30a56125c3aa402184420d6401a802100ee01ac03f80958ef21bcc3778aee80ff08841ac807700d62b94110835900ee01ac57186ed04420d6403b806b15c101de03b89bd13761bb44dc407780ee271437c89c080ef1bcc37789be804300d403f83e5004208841ac81d5020601dc06d8dfb22f101de27e852f02fd013e1ad8220806b00d4000803f00ee013c1ad81c5004608841ea83e108a614d474682d90131013e051809503c6006c04f805d02c6048c2e0800100ee030c01f80c90ce608b40ef859703ca0d841aa819503b60ec402740a3806a01041f6809500ee00fc0db845708b20634106820709aa19cc3448685066e02d4758801b030d026627284eb09f1025603b81a1006a000405880d3012a010c064804100521b441f6845908d618dc7298097840e035a04ac07701a20004058803f0b821a2410f4077806a000406180c50086032404c8023014617040b2811f1bf611ac001816d02c63abc10380530d1205d46fc8105012a025c30e80771a7d02560358205021a339c22380948147026401180350daa010204ec1a504b205ca04dc11f0d9d0266079832b006a00040618043045e06dc22c80991bf60fcc746822502c63abc0c980d6813303cc18e832b02ca0104081822107c242c40c98e8d01ad0106020810a806b000404c85a3092e0324344853f09ce04940d18035014e040c01183d50b2a0dac74640998002125c02180c90b2e06d4344853f024a00d40538103004608841ea836b037e02fc746801b20aa035a04bc1fb148d02061088021017d01be6a78d3f18920134015905d1f163d240f78f6d0e321c74101864f0f361c542a9908f00de10e423a8ffa80fb353c2238d3e80ef000406284471a9d014e00080c502ea003201ac001018a032429f84f309ce1b3c01a40418e9a014a01cc001018a010c69e86c3012d00d60d1800d006a00e401d86df02562bca01dc9c115e201ac52840398dea0afc3748a58806b0004062802d00661cfc36d823a80672adc36d8ab8805b2acc4d6806b147100a6052809b0da1008e1ad80fe8027020453c8a710dea29f2000c035000200a411c80c9002605bc04e8111002200cc05c802d2462028c0118159026e10cc0fb895d0716335a011c035005208e4009809d019205bc00880b92462028c019802d036611b4011811101b2023481c8069016e0ae403e4013806a000411c8039002600d40148ffd005900e62359144805300ec01a8239000203240148041002a00e40a380fd01d2075a020c029007600d411c80010192069401c81d901d2051a014c0350472000401f80c90ce606a40d28039005200b40cf82bd082900ee01a8239008200ec0d28039000200fc3878673005204cc0164041807600d411c81a5007202a201dc0c9008203a406481c3006a08e40d291be8073065c01183ed2199000601f80350472036401d81a50072000404c4039865a0cbc18e80f302e63c7435d400187fa00d411c803b040202ac01c81030d760c5c0c180010276244201cc0c900ee036401a8239007600fc8558a2900720c2435a40ab806a08e40cb8de900760804055803b019244e482380e90153167438740018296032418b818300ce42ac09f8f211a52000201dc035047202a401d816e815300d404c817d1ff90266016801280ff1e943ab40238192008a01ac227022600d427984a0806b0324009802d022606a401a811b017a01fc10b84a108d613b404c80f501ee004402080b901f60f2408080d9026602340344099802600b403f8f19026602a404c40358236032401a41138192044c08d8034822701fc089870f02f30efc0814113802601fc01f80c90e96051c0e18103014e06240748fa10d5a01ac089890c826704cc0bc41a986b603f20cfc13312b905e620a8933057e2572099c4150dea1b6c4af412794761b8c3708a3e8073189c31886b4806b06ac6fd80388027049c01a80128147040c0ea815913fd02063608a790db61ba4537407f8102252403f89390dd2250a03fc0c901fa03a403f408181920204011c023014502064a1846b010224e437d86f5128a0ee44a34081819204cc07e807f86b2) (ReplayFast.packedGroup 6 0x52c00c801101f100560028013078a052c01f800f112e018c0a08165003e00540104013807e003c002801b112e018c0fe8165075e0e14009401b801e11ac09040138296469c0a0400f80020314007800519f6006c35886b3002600cc0064013801e00740098cfb00360014358803f07fa06fc51c80ff0046027a009c01d003611ac00286b30d62003c009800119f6030c021861b005200b40198c43005e152408a8c3a805b08f467a4029845e186c021800507fa00a46a080050d661ac400080c3088e00b45128a2d07821b844e68a2b111a013c096805100662022016c00502f217840938a3709da1074519402994620efc513401d800a006c35986b1001e33ec019800d040a007430d8cf4803b003c0098cfb0036001435886b300660034102803d045e0ff4014806b006a0ab400e83bf014e215c349401d86f60014535802d078a13cc00e4035801a0ff40008035150a2b5401680b1007213a450c844719d22b0201ac001014e033c10783d509e62682014c001000a2acc1df80cf14e60f541568a8c8037018c02180052152003c67d803f003611642d1919702c21a7401482070b2900a6002919702c21a7432a90a90b46225c2c781a309ca13743448029016a079c75883c50792469a014c0610d12032a00dc00f002600f400d8043000a42a401b8035009603244328655020e225c67d8805004e000402180052152032443286550b4a00dc44b80c3007e1aa4030858f005214dc1028045042a0e7c2d58ffd025e33ca022c1a309ba02d2014c001019200a200dc043000a42a401b8035009603244328655020e225c0008cfb007e011440284f509ba01941028061066e14dc1f2801a8097010c00290a90192219401b8686808b00040618c22806f03240028001092e00dc2d4403d80860014022800f19f600f485481a100c60c7c2ca86890b490116002816b0bc2003c67d86b1007e176c06683890a121e72019c03f006500f60078005008600fc01e83b3008a195462f81a1112e018c74f8096808b001401e81790026012a01ec03f0086004c0078005007a007c00a80552152011402e80630b4a005400f856d03ea086c19b4063908a001202ec00502c218dc0d0856d0b45015601e80050d621acc01f8dc108d605ea022c0d1000a0154022816080ab010c00290a9007e14fc06680d100ba02fc198800508a6037c43284df0b4a18ac6bf40458a1608da01ec045007a001402a8ef702c101560218005007a003c8cb4045807a003c002869902c20112025c53f067901160219197000900f62dd846b007e200a014c22100370f5405f4013800a1a5c1f691ff1d1a19d40028e171bd20c940c3801100321a5c00983c50792006c44b8021870a03e200dc6b308d617741a5863e802700146f4832b1c2e061c33a832d064a0c7400d8172801f00140078e171bd2061c195831d00d20152007c02106ba0d441af831b064607fc01e800f000a00a435886b30066004c00640418002030c02183fd18be015c61b401386460c6c00080050d621acc01980c3008600f40098cf5189635047a48d50806704f481b81a28027001435986b106360c8c1bd861b0f9a004c019823d07fa0072019c61b0002010c02087210ec23b52009c0010186010c00983fd027a068c7548032808347a47c5814b01aa3e72014c0010186010c0ff802904f200d47fe80410c360b0c3ae871b0f12011469f8f8b189101164318004808300040618ffd008600143548d6719ea312c6a0861d00c500d600080c3018e01fc09a4029800a003c000802106be03241ae8351063e00a419e8497020e219431585950346064c26c8101011900ce54d8abb15a226b48bb833e8053010c00290a90b3d008601e806903d607b4199832b064e010c1988005004209841d9889721523ac432a8d8680430014195832700860cc40e8917b215205846c3400f86ae029c034803c800b003c0c480a7020600141ab81d5015e00f404e8068801f003c01080c9000a0184019833902ea1b3c0c380288067166c0da400f8002031400683fd006a003c0618043156602b430d8d6700de08e40b88ffc801f008400080c50192003c002804106be16742f38ff904e201a4195802900662aca020cab3156e1bb455a403580860004062800d000a07fc0618013006a01f40108093001d00d61228044804300040628005092e020c2cd81b508d6000c021807d0002031400284970106166c0da800d03fe000c1fe859d0186010c30e8ad3159617440228013916230d2007c0010042030c007815d1dae125c009400f80420004061815d1dae003c009c1f713d627cc37989ee801f14fc000802101863b5c0ae80430192001401a800f0466026c19c859d09da07dc4f4400f801e032404d80010042030c0ae80050672004c27684f3038e03d201ac7c3001d00860008021092e008401a8077009500d601a8021001e0104025c3390d0a008401a833909da139c06e80050b361674339800f007e03244038465034e41f2020c03f019237ec02580a50262101c108831d08ca19ac00c80110b0a0c44070400f800203140648005001e029401dc32b063a01a2007c0010186001419c859d03b62c3c0078012806b14fc010c03508b200840e780050002030c077808307da166c091822c806b00840e78001018603ac077402180820014041803f1bf6))) (q (q (ReplayFast.packedGroup 5 0x186400b84a11276054448e81b30a7e02348b281c900d1005e00081bb07ee07dc06483f5000602c47678017139204c41d88a2107b2284a00ec06d125e02c4506401983ee05a400e830b0031007600081bb040a33da00dc001037605a400a804d1ea633dc0008169002a06ec720871d0e2a3bac0ff913903ed006600081bb057e07fc1fa806d000206ec1fb83f512ca2a7c05880031c66287c0db8aef031613cc4da401380da2a7c2cd801315dd00560fb800104be3132009c0011c6500460008d64801f00040dd40059a6a000600781f70032001400780c90d7611ac00080c5008600443548013002a349c69e81850e421ea428e81251a8100560098019000a003c06486bb08d60b6c35c86551c1a00040628011002a34bc0a98241030a1c8438f87610e8208bc2d4853b03fe066c0f782c102be04646a64015800a003c06486bb08d60b6c35c86551c1a1edc00d80150f0d006e00880130032001400780c90d7611ac16d86b90caa3c84706810302ea385c2d48abf00ae07fc6998559048229b43708abd01d9004e00c800f000a032435d846b05b63c8470680010206031409a800d029a018411a801302ce031a00cc00f000a317c35d4011802a001400786bb002214ec1174015800a003c06486bb08d6224c0a781248023003c00080c303ee00140088e17011214fc0474011801e07dc081801500222ab200ac00101860524007800501921aec23582db1e42383400080c303ee040c021801515962aec20e804118750056002800f01921aec23582db0d7219547908e0d0002030c0fb81030086186c61d8abf0dc22af2008c001001e040c06280c303ee2acc00280c90d7611ac16d86b90caa2ad43708ab9002238346198c230292081422a861b0b3e00ec6258603068a3f72008c00f000a032435d846b05b61ae43138e0d007e0772007c011208e003a009c0051c2e061c6f440118022003c002865d14521ad2008c0050d621acc008800f0ad609c480685b70b0601643c384ed09e6191a008c10f0065003e0088165001d00460078123001e014c002801b112e00fc03183850d2e1ad4330801907720044007815b002a004c00280010cb603d46cc807900be02fa00cc00507820f9c0e680f4802b1ddc009c3c9076a07f2008c03f001e001400a88930b6a1ac4359905b002212b431f80130b0a08b2009c00f000a004c00a8893002212b4359905b007e1ac431f80190bc2052c88386070332151c6b8801f01e100662da85850431004600780151126416c00980050bc21acc2da83c5007e004400c8397046204a40a5803f00b50066449814b02b6001404091070c0e0d0c8d385468023) (ReplayFast.packedGroup 4 0x4440054025807e0324012400380060e6a011c00321c90086001907a803f000c4aa40018002313200ec0011ad5006e0008bc48033000c162401780060b0200ac0011aa5004e0008cf6801700046b440099f161c743ca8715004e111c1cc81ef1e1e039c7b640038002000c6b48bc9001200fc02440098002000c0fb81bb02d2010c004800b1a86354c7a48cf680170004001816903ee097c0218009028a11ac0dd8c3d184e311410281150a9200ba004c00104be00fc08781a309ae002462785bb0285002600081a11aca068c26584d7021e06ec01f8d6919ee11ac87587190eea42040ba813d0a76022c2738d6b001240a47118067196d000e00081bb03ee05a402180151c821c843f380030016004c0da858b1a8633dc6d38d6a802700040018d52801700040dd816903e6411c03d8549036a002c6af40078002010c6a140038002010c0b48003088e350a001c001037605a400a8e410e3a1c54122802703ee0fdc06483f5003600640388073008e001c0c8801701c602fc0018ecf1aca1d547d68013056e0072009c00114e627d41e18157002606d4657401d80022a3452d89d9152618641d883d91501005e00083f502d206ec00d8019002a390438e871500e6062c00e8191022e009c038804702ee1c843b08245007e032413c81ed0586)) (q (ReplayFast.packedGroup 3 0x1f9c3b080230baa006400986a904f2068426b83110049001600180c308da443c00a4003800e002c00b8447085e0034018801b005600040098011048a002417b830b000a040c03a800306ca007c01081af02b9006e1118012802f002c00b8223000e111c217800d0062004a00bc007085e0034223800b08ea013400d80011c82091482e87190e3a1c24327879b0f2a152c05080848017001c0138001002e002c0078f4908d600b200bc00f001611ac00a81a102ea08bc0d18011003a14ec2658029002e00b64368012802f081411e90eb1b9e005a014c47b001e11ac13c819302be060c4368501002614843e490ea804f) (ReplayFast.packedGroup 0 0x5a400280030016003c00a800100c205d472082450346007439086190b5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26126 : (runProg 6 (evenMask 217) (s26126,get4 s26126 0) p26126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h46 h74 h80 h85 h104 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R Z5187 u120 120),Z992,Z992⟩,⟨Z1634,(R (R Z6850 u46 46) u110 110),Z1634,Z1634⟩,Z2832⟩,⟨⟨(R Z192 u100 100),(R Z4384 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1168,(R Z5522 u100 100),Z1168,Z1168⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7308,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u27 Z531 27),(R Z4735 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1331 u10 10),Z5850,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2276,Z7633,Z2276,Z2276⟩,Z3288⟩,⟨⟨(R Z774 u80 80),(R Z4893 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1503,Z6449,Z1503,Z1503⟩,(R Z2618 u52 52),Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3891,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1031 116),(R Z5276 u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1735 u38 38),Z6948,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2916 57)⟩,⟨⟨Z300,Z4472,Z300,Z300⟩,⟨(R u85 Z1189 85),(R Z5616 u100 100),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R Z7356 u46 46) u110 110),(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4777 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1381 91),(R (R Z6006 u46 46) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,Z7680,Z2404,Z2404⟩,Z3378⟩,⟨⟨Z830,(R Z4975 u120 120),Z830,Z830⟩,⟨Z1526,Z6558,Z1526,Z1526⟩,(R (R u116 Z2695 116) u120 120),Z3652⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4120,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1109,(R Z5375 u100 100),Z1109,Z1109⟩,⟨(R Z1814 u100 100),Z7004,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨Z380,(R Z4568 u100 100),Z380,Z380⟩,⟨(R Z1222 u8 8),(R Z5728 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z7396 u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,Z3211⟩,⟨⟨(R Z665 u69 69),(R Z4807 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1398 27),(R Z6098 u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2488,(R (R Z7757 u46 46) u110 110),Z2488,Z2488⟩,Z3472⟩,⟨⟨Z910,(R Z5052 u120 120),Z910,Z910⟩,⟨Z1542,(R (R Z6666 u46 46) u110 110),Z1542,Z1542⟩,(R u101 (R u85 Z2742 85) 101),Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4292,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1130 85),(R Z5433 u100 100),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1898 101),Z7093,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z488 74),Z4664,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1251 u120 120),(R (R Z5770 u100 100) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2222,Z7526,Z2222,Z2222⟩,Z3269⟩,⟨⟨(R u16 Z726 16),(R (R Z4861 u8 8) u100 100),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1430 91),Z6275,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2573,(R (R Z7834 u46 46) u110 110),Z2573,Z2573⟩,Z3550⟩,⟨⟨Z936,Z5125,Z936,Z936⟩,⟨(R u91 Z1580 91),Z6776,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2797,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3863,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1006,Z5192,Z1006,Z1006⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6869 u46 46) u110 110),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2852⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4412,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1175 85),(R Z5545 u100 100),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1995 101),(R (R Z7314 u46 46) u110 110),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u91 Z548 91),(R Z4748 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1348,(R Z5870 u120 120),Z1348,Z1348⟩,⟨(R u101 Z2313 101),(R (R Z7646 u46 46) u110 110),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3322⟩,⟨⟨(R u16 Z781 16),(R Z4901 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1508,(R (R Z6470 u46 46) u110 110),Z1508,Z1508⟩,(R u116 Z2624 116),Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4016 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1036,Z5321,Z1036,Z1036⟩,⟨(R Z1760 u100 100),Z6971,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z324 u8 8),(R Z4516 u100 100),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1199,(R Z5671 u100 100),Z1199,Z1199⟩,⟨(R u57 Z2074 57),(R (R Z7364 u46 46) u110 110),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3158⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4783 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1385 91),Z6012,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2416,Z7694,Z2416,Z2416⟩,Z3385⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5002 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1530,(R Z6568 u128 128),Z1530,Z1530⟩,(R (R u116 (R Z2699 u100 100) 116) u120 120),Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4180,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,Z5400,Z1113,Z1113⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R Z7024 u46 46) u110 110),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u104 Z392 104),(R Z4584 u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1227 u8 8),Z5737,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u74 Z2163 74),Z7503,(R u74 Z2163 74),(R u74 Z2163 74)⟩,Z3251⟩,⟨⟨(R Z670 u69 69),(R Z4812 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1402 27),Z6130,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2541,(R Z7767 u128 128),Z2541,Z2541⟩,Z3508⟩,⟨⟨Z921,(R Z5063 u100 100),Z921,Z921⟩,⟨Z1546,(R (R (R Z6672 u46 46) u110 110) u128 128),Z1546,Z1546⟩,Z2755,Z3757⟩⟩,⟨⟨⟨Z141,Z4312,Z141,Z141⟩,⟨Z1134,(R Z5454 u100 100),Z1134,Z1134⟩,⟨(R u104 (R u101 Z1932 101) 104),(R (R Z7131 u46 46) u110 110),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,Z2998⟩,⟨⟨(R u74 Z498 74),Z4684,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5778 u100 100),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2256 108),Z7534,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3273⟩,⟨⟨(R u16 Z733 16),(R (R Z4866 u8 8) u100 100),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1470,Z6362,Z1470,Z1470⟩,⟨(R u116 Z2579 116),(R (R (R Z7841 u46 46) u110 110) u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3568⟩,⟨⟨(R u27 Z954 27),Z5139,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),Z6803,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2802 u120 120),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R Z5212 u100 100),Z1018,Z1018⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6875,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2856 u120 120)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4432 u100 100),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1180,(R Z5549 u100 100),Z1180,Z1180⟩,⟨(R u101 Z1999 101),(R Z7319 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z557 91),(R Z4757 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1353 74),Z5954,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2322 101),Z7655,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3351⟩,⟨⟨(R u16 Z789 16),Z4910,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1512,Z6496,Z1512,Z1512⟩,Z2632,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4040 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5363 u100 100),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1773,Z6982,Z1773,Z1773⟩,(R u121 Z2935 121)⟩,⟨⟨Z334,Z4532,Z334,Z334⟩,⟨Z1205,(R Z5712 u100 100),Z1205,Z1205⟩,⟨(R u121 Z2109 121),(R (R Z7383 u46 46) u110 110),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3193⟩,⟨⟨Z639,(R Z4796 u8 8),Z639,Z639⟩,⟨(R u91 Z1390 91),(R Z6028 u128 128),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R (R Z7720 u46 46) u110 110),Z2429,Z2429⟩,Z3403⟩,⟨⟨Z896,Z5011,Z896,Z896⟩,⟨Z1534,Z6596,Z1534,Z1534⟩,(R u37 Z2712 37),Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4240 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1122 85),(R Z5413 u120 120),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7036 u128 128),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2955 57)⟩,⟨⟨Z406,Z4612,Z406,Z406⟩,⟨Z1233,(R Z5747 u120 120),Z1233,Z1233⟩,⟨(R Z2194 u44 44),Z7510,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R Z3259 u128 128)⟩,⟨⟨Z679,(R Z4840 u8 8),Z679,Z679⟩,⟨(R u91 Z1422 91),Z6158,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2560,(R (R Z7785 u46 46) u110 110),Z2560,Z2560⟩,Z3528⟩,⟨⟨Z927,Z5077,Z927,Z927⟩,⟨(R u27 Z1558 27),(R (R Z6725 u46 46) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2771,Z3780⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4332 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1139,Z5463,Z1139,Z1139⟩,⟨(R u101 Z1938 101),(R Z7144 u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 Z506 74),Z4704,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5784 u100 100) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2265 108),(R (R Z7552 u46 46) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3277⟩,⟨⟨Z764,(R Z4874 u8 8),Z764,Z764⟩,⟨(R u85 Z1482 85),(R (R Z6379 u46 46) u110 110),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u116 Z2583 116),Z3574⟩,⟨⟨(R u91 Z971 91),Z5145,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),Z6824,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2806,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R Z5264 u120 120),Z1027,Z1027⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6900 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2863⟩,⟨⟨(R Z295 u69 69),(R Z4456 u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1184,(R Z5598 u100 100),Z1184,Z1184⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),Z7340,(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u16 Z570 16),(R Z4771 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1377 27),Z5985,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,(R (R Z7675 u46 46) u110 110),Z2389,Z2389⟩,Z3372⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4930,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1518,Z6534,Z1518,Z1518⟩,(R u116 Z2677 116),Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4084 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z5369 u120 120),Z1095,Z1095⟩,⟨Z1789,Z6998,Z1789,Z1789⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z348 u69 69),Z4548,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1212,(R Z5716 u100 100),Z1212,Z1212⟩,⟨(R (R (R Z2140 u10 10) u44 44) u46 46),Z7389,(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R (R Z2140 u10 10) u44 44) u46 46)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z648,(R Z4802 u8 8),Z648,Z648⟩,⟨Z1394,Z6064,Z1394,Z1394⟩,⟨Z2433,Z7739,Z2433,Z2433⟩,Z3441⟩,⟨⟨Z905,(R Z5038 u120 120),Z905,Z905⟩,⟨Z1538,(R (R Z6654 u46 46) u110 110),Z1538,Z1538⟩,(R u101 Z2734 101),Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4272,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1126 85),Z5417,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1892 101),Z7084,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4644,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1241,Z5751,Z1241,Z1241⟩,⟨(R u108 Z2201 108),Z7519,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3265⟩,⟨⟨Z705,(R (R Z4855 u8 8) u120 120),Z705,Z705⟩,⟨(R u91 Z1426 91),Z6250,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2567 u52 52),(R Z7790 u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3543⟩,⟨⟨Z932,(R Z5105 u100 100),Z932,Z932⟩,⟨(R u27 Z1566 27),Z6746,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2779 u38 38),Z3786⟩⟩,⟨⟨⟨Z184,Z4360,Z184,Z184⟩,⟨Z1148,(R Z5504 u120 120),Z1148,Z1148⟩,⟨(R u37 Z1971 37),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z510 74),(R Z4720 u120 120),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1318,(R Z5788 u100 100),Z1318,Z1318⟩,⟨(R u108 Z2272 108),Z7558,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3281⟩,⟨⟨Z770,(R Z4883 u8 8),Z770,Z770⟩,⟨Z1496,Z6391,Z1496,Z1496⟩,Z2592,Z3589⟩,⟨⟨(R u91 Z980 91),(R Z5174 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1621,Z6839,Z1621,Z1621⟩,Z2827,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z995,(R Z5188 u120 120),Z995,Z995⟩,⟨(R Z1653 u80 80),Z6851,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2843⟩,⟨⟨(R Z193 u100 100),Z4388,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1169 u21 21),(R Z5532 u100 100),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7309,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u91 Z541 91),(R Z4736 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1344,Z5851,Z1344,Z1344⟩,⟨(R u37 Z2290 37),(R (R Z7637 u46 46) u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3290⟩,⟨⟨(R Z775 u80 80),(R (R Z4898 u8 8) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1504,Z6454,Z1504,Z1504⟩,(R Z2619 u52 52),Z3602⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3992 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1033 116),(R Z5294 u120 120),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1736,(R (R Z6953 u46 46) u110 110),Z1736,Z1736⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z321 u8 8),(R Z4500 u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1190 85),(R Z5653 u100 100),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u120 120),Z7357,(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z600 108),(R Z4778 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1382 91),(R (R Z6007 u46 46) u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,Z7685,Z2406,Z2406⟩,Z3380⟩,⟨⟨(R u65 Z859 65),Z4976,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1527,Z6560,Z1527,Z1527⟩,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3656⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4148,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1110,(R (R Z5378 u100 100) u120 120),Z1110,Z1110⟩,⟨(R Z1815 u100 100),Z7007,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u104 Z383 104),(R Z4572 u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1224 u8 8),(R Z5734 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2157 108),(R Z7397 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3219⟩,⟨⟨(R Z666 u69 69),(R (R Z4809 u8 8) u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1399 27),(R Z6100 u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2490 57),(R (R (R Z7758 u46 46) u110 110) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3489⟩,⟨⟨Z914,(R Z5053 u120 120),Z914,Z914⟩,⟨Z1543,(R (R Z6668 u46 46) u110 110),Z1543,Z1543⟩,(R u101 (R u85 Z2745 85) 101),Z3750⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4300 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1131 85),Z5441,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1899 101),(R Z7094 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z491 74),Z4668,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1252 u120 120),(R Z5771 u100 100),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2250 108),Z7528,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3270⟩,⟨⟨(R u16 Z728 16),(R (R Z4862 u8 8) u100 100),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1446,(R Z6292 u128 128),Z1446,Z1446⟩,⟨Z2574,(R (R Z7835 u46 46) u110 110),Z2574,Z2574⟩,Z3551⟩,⟨⟨(R u27 Z938 27),Z5127,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1584 91),Z6795,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2799,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1011 u52 52),Z5193,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6871 u46 46) u110 110),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R Z2853 u120 120)⟩,⟨⟨Z247,Z4416,Z247,Z247⟩,⟨(R u85 Z1176 85),(R Z5546 u100 100),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1996 101),Z7315,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3105⟩,⟨⟨(R u91 Z550 91),(R Z4749 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1350 74),(R Z5871 u120 120),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2316 101),Z7647,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3337⟩,⟨⟨(R u16 Z783 16),(R Z4902 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1509,(R (R Z6472 u46 46) u110 110),Z1509,Z1509⟩,(R u116 Z2626 116),Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4028 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1070 85),Z5324,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1761 u100 100),(R (R Z6976 u46 46) u110 110),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2932 121)⟩,⟨⟨Z326,Z4520,Z326,Z326⟩,⟨Z1201,(R Z5708 u100 100),Z1201,Z1201⟩,⟨(R u121 Z2093 121),Z7367,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3173⟩,⟨⟨(R u108 Z611 108),(R Z4784 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1387 91),(R Z6025 u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z7695,Z2418,Z2418⟩,Z3386⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5005,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1531,(R (R Z6577 u46 46) u110 110),Z1531,Z1531⟩,Z2700,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4184,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R Z7025 u46 46) u110 110),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u104 Z395 104),(R Z4588 u100 100),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1229,(R Z5739 u120 120),Z1229,Z1229⟩,⟨Z2170,(R (R Z7506 u46 46) u110 110),Z2170,Z2170⟩,Z3252⟩,⟨⟨Z671,(R Z4832 u8 8),Z671,Z671⟩,⟨(R u27 Z1403 27),(R (R Z6145 u46 46) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2547,(R Z7768 u128 128),Z2547,Z2547⟩,Z3509⟩,⟨⟨Z922,Z5066,Z922,Z922⟩,⟨Z1548,Z6702,Z1548,Z1548⟩,Z2764,Z3763⟩⟩,⟨⟨⟨Z161,Z4316,Z161,Z161⟩,⟨Z1136,(R Z5460 u120 120),Z1136,Z1136⟩,⟨(R u104 (R u101 Z1934 101) 104),Z7132,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z499 74),Z4688,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5779 u100 100) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2259 108),Z7536,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3274⟩,⟨⟨Z739,(R (R Z4867 u8 8) u100 100),Z739,Z739⟩,⟨(R u85 Z1475 85),Z6364,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u116 Z2580 116),(R (R (R Z7842 u46 46) u110 110) u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3569⟩,⟨⟨(R u91 Z964 91),Z5141,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1591 91),(R Z6805 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2803 u120 120),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1019 116),(R Z5248 u100 100),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6877 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2857 u120 120)⟩,⟨⟨(R Z272 u38 38),Z4436,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1181,(R Z5550 u100 100),Z1181,Z1181⟩,⟨(R u101 Z2000 101),Z7334,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z558 91),(R (R Z4758 u8 8) u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨(R Z2325 u110 110),Z7657,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3352⟩,⟨⟨(R u16 Z790 16),Z4914,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1513,Z6498,Z1513,Z1513⟩,Z2639,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4044 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5364,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1786,(R (R Z6986 u46 46) u110 110),Z1786,Z1786⟩,(R u121 Z2936 121)⟩,⟨⟨Z335,Z4536,Z335,Z335⟩,⟨Z1206,(R (R Z5713 u100 100) u120 120),Z1206,Z1206⟩,⟨Z2112,(R (R Z7385 u46 46) u110 110),Z2112,Z2112⟩,Z3202⟩,⟨⟨Z640,(R Z4797 u8 8),Z640,Z640⟩,⟨(R u91 Z1391 91),Z6046,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,(R (R Z7721 u46 46) u110 110),Z2430,Z2430⟩,Z3432⟩,⟨⟨Z898,(R Z5014 u100 100),Z898,Z898⟩,⟨Z1535,(R Z6598 u128 128),Z1535,Z1535⟩,(R u37 Z2714 37),Z3712⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4248,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1123 85),(R Z5414 u120 120),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1889 101),Z7058,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z429 u10 10),Z4616,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1235,(R Z5748 u120 120),Z1235,Z1235⟩,⟨(R Z2195 u44 44),Z7512,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u16 Z685 16),(R Z4843 u8 8),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1423 91),(R Z6166 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2563 u52 52),(R (R (R Z7786 u46 46) u110 110) u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3536⟩,⟨⟨Z929,(R Z5084 u120 120),Z929,Z929⟩,⟨(R u27 Z1560 27),(R Z6730 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2776 u38 38),Z3782⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4336,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1140,(R (R Z5469 u100 100) u120 120),Z1140,Z1140⟩,⟨(R u101 Z1941 101),(R (R Z7158 u46 46) u110 110),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 Z507 74),Z4708,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5785 u100 100) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2268 108),(R (R Z7554 u46 46) u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3278⟩,⟨⟨Z765,(R Z4875 u8 8),Z765,Z765⟩,⟨Z1483,(R (R Z6380 u46 46) u110 110),Z1483,Z1483⟩,Z2584,Z3577⟩,⟨⟨(R u91 Z973 91),Z5146,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),Z6826,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2811,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1028 116),Z5266,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1712,(R (R Z6926 u46 46) u110 110),Z1712,Z1712⟩,Z2868⟩,⟨⟨(R Z296 u69 69),Z4460,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1186 85),(R Z5604 u120 120),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R Z2059 u100 100) 104),Z7341,(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u16 Z582 16),(R Z4773 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1378 91),Z5990,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,(R (R Z7676 u46 46) u110 110),Z2392,Z2392⟩,Z3373⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4945,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1521,(R (R Z6546 u46 46) u110 110),Z1521,Z1521⟩,(R u116 Z2682 116),Z3642⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4108 u120 120),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1106,Z5370,Z1106,Z1106⟩,⟨Z1791,Z6999,Z1791,Z1791⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z349 u69 69),Z4552,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1214,(R Z5721 u120 120),Z1214,Z1214⟩,⟨(R (R Z2141 u10 10) u44 44),Z7390,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z654,(R (R Z4803 u8 8) u100 100),Z654,Z654⟩,⟨(R u27 Z1395 27),Z6066,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,(R Z7740 u128 128),Z2435,Z2435⟩,Z3443⟩,⟨⟨Z906,Z5039,Z906,Z906⟩,⟨Z1539,(R (R Z6662 u46 46) u110 110),Z1539,Z1539⟩,(R u101 (R u85 Z2736 85) 101),Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4276 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1127 85),(R Z5421 u100 100),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1894 101),Z7086,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z443 65),Z4648,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1244,Z5752,Z1244,Z1244⟩,⟨(R u108 Z2203 108),Z7520,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3266⟩,⟨⟨(R u74 Z714 74),(R Z4856 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1427 91),Z6254,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u116 Z2568 116),Z7794,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3545⟩,⟨⟨Z933,(R Z5111 u120 120),Z933,Z933⟩,⟨(R u27 Z1570 27),(R Z6747 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2784,Z3787⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4364,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1154,(R Z5505 u120 120),Z1154,Z1154⟩,⟨(R u37 Z1972 37),(R Z7166 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3052⟩,⟨⟨(R u74 Z511 74),Z4724,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1328 u10 10),(R Z5847 u120 120),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z7559,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3282⟩,⟨⟨(R Z771 u80 80),(R Z4888 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,Z6392,Z1500,Z1500⟩,Z2594,Z3591⟩,⟨⟨(R u91 Z982 91),Z5175,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u16 Z1622 16),(R (R Z6842 u46 46) u110 110),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2829,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1001,(R Z5189 u120 120),Z1001,Z1001⟩,⟨(R Z1654 u128 128),Z6854,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2847⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4400,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1170 u21 21),(R Z5538 u120 120),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7310,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u91 Z544 91),(R Z4738 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1345 74),Z5852,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2291 37),Z7640,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3317⟩,⟨⟨(R u16 Z778 16),(R (R Z4899 u8 8) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1505,Z6456,Z1505,Z1505⟩,(R u116 Z2621 116),Z3603⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4008 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1034 116),Z5316,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1737 u38 38),Z6956,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z322 u8 8),Z4508,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1193,Z5661,Z1193,Z1193⟩,⟨(R u57 Z2067 57),Z7359,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z605 74),(R (R Z4780 u8 8) u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1383 91),(R (R Z6008 u46 46) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2411,Z7688,Z2411,Z2411⟩,Z3382⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4977,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1528,Z6562,Z1528,Z1528⟩,(R u116 (R Z2697 u100 100) 116),Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4164,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R Z5381 u100 100),Z1111,Z1111⟩,⟨Z1817,(R Z7008 u128 128),Z1817,Z1817⟩,(R u57 Z2949 57)⟩,⟨⟨(R u104 Z386 104),(R (R Z4576 u100 100) u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1225 u8 8),Z5735,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7501,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,Z3233⟩,⟨⟨(R Z668 u69 69),(R Z4810 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1400 27),Z6114,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2516 121),Z7760,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3491⟩,⟨⟨Z918,Z5054,Z918,Z918⟩,⟨Z1544,(R (R (R Z6669 u46 46) u110 110) u128 128),Z1544,Z1544⟩,(R u101 (R u85 Z2746 85) 101),Z3754⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4304,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,Z5443,Z1132,Z1132⟩,⟨(R u101 Z1901 101),(R (R Z7112 u46 46) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z496 74),Z4672,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1253 u120 120),(R Z5772 u100 100),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2252 108),(R Z7530 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3271⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1447,Z6353,Z1447,Z1447⟩,⟨Z2577,(R (R (R Z7836 u46 46) u110 110) u128 128),Z2577,Z2577⟩,Z3563⟩,⟨⟨(R u27 Z941 27),Z5136,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1585 91),Z6796,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2800 u120 120),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1013 u52 52),(R Z5198 u100 100),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z6872 u46 46) u110 110),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R Z2854 u120 120)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4420,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1177 85),(R (R Z5547 u100 100) u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1997 101),Z7317,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z554 91),(R Z4750 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,Z5872,Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z7649,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3339⟩,⟨⟨(R u16 Z784 16),(R Z4903 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1510,Z6484,Z1510,Z1510⟩,(R u116 Z2627 116),Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4032 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1073 85),Z5326,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1762 u100 100),Z6979,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2933 121)⟩,⟨⟨Z331,Z4524,Z331,Z331⟩,⟨Z1202,(R Z5710 u100 100),Z1202,Z1202⟩,⟨(R u121 Z2096 121),Z7368,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3181 u46 46)⟩,⟨⟨Z618,(R Z4788 u8 8),Z618,Z618⟩,⟨(R u91 Z1388 91),(R Z6026 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,(R (R Z7699 u46 46) u110 110),Z2424,Z2424⟩,Z3388⟩,⟨⟨Z883,(R Z5008 u120 120),Z883,Z883⟩,⟨Z1532,(R (R Z6578 u46 46) u110 110),Z1532,Z1532⟩,(R u37 Z2703 37),Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4188,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1115,Z5402,Z1115,Z1115⟩,⟨(R u37 Z1879 37),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u104 Z398 104),Z4596,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1230,Z5740,Z1230,Z1230⟩,⟨Z2181,Z7507,Z2181,Z2181⟩,Z3257⟩,⟨⟨(R u16 Z673 16),(R Z4838 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1404 27),(R (R Z6146 u46 46) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2548,(R (R Z7782 u46 46) u110 110),Z2548,Z2548⟩,Z3510⟩,⟨⟨Z924,Z5073,Z924,Z924⟩,⟨Z1553,(R Z6706 u128 128),Z1553,Z1553⟩,Z2766,Z3775⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4320,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1137,Z5461,Z1137,Z1137⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z7136 u128 128),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z501 74),Z4692,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5782 u100 100),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2261 108),Z7537,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3275⟩,⟨⟨Z761,(R Z4869 u8 8),Z761,Z761⟩,⟨Z1476,(R (R Z6377 u46 46) u110 110),Z1476,Z1476⟩,⟨(R u116 Z2581 116),(R Z7848 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3570⟩,⟨⟨(R u91 Z967 91),Z5142,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z6819,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2804,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1022 116),(R Z5258 u100 100),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6882 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2858⟩,⟨⟨Z287,Z4444,Z287,Z287⟩,⟨Z1182,Z5587,Z1182,Z1182⟩,⟨(R u104 Z2046 104),(R (R Z7337 u46 46) u110 110),(R u104 Z2046 104),(R u104 Z2046 104)⟩,(R u57 Z3118 57)⟩,⟨⟨Z560,(R Z4759 u8 8),Z560,Z560⟩,⟨(R u27 Z1362 27),Z5966,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2382,Z7658,Z2382,Z2382⟩,Z3353⟩,⟨⟨(R u16 Z793 16),Z4926,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1515,(R (R Z6509 u46 46) u110 110),Z1515,Z1515⟩,Z2646,Z3635⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4048 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5366,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1787,(R (R Z6995 u46 46) u110 110),Z1787,Z1787⟩,(R u121 Z2938 121)⟩,⟨⟨Z336,(R Z4540 u120 120),Z336,Z336⟩,⟨Z1208,(R Z5714 u100 100),Z1208,Z1208⟩,⟨Z2117,(R (R Z7386 u46 46) u110 110),Z2117,Z2117⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z642,(R Z4798 u8 8),Z642,Z642⟩,⟨(R u91 Z1392 91),Z6058,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2431,(R (R (R Z7722 u46 46) u110 110) u128 128),Z2431,Z2431⟩,Z3433⟩,⟨⟨Z901,(R (R Z5017 u100 100) u120 120),Z901,Z901⟩,⟨Z1536,(R Z6600 u128 128),Z1536,Z1536⟩,(R u101 Z2729 101),Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4256,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1124 85),Z5415,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1890 101),(R (R Z7062 u46 46) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4620,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1238,(R Z5749 u120 120),Z1238,Z1238⟩,⟨(R u108 Z2197 108),Z7513,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u74 Z702 74),(R (R Z4849 u8 8) u100 100),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1424 91),(R Z6168 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2564 u52 52),Z7788,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3538⟩,⟨⟨Z930,(R Z5092 u100 100),Z930,Z930⟩,⟨(R u27 Z1564 27),(R (R Z6742 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2777 u38 38),Z3783⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4348,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1141,(R Z5471 u100 100),Z1141,Z1141⟩,⟨(R u37 Z1969 37),(R (R Z7160 u46 46) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z508 74),(R Z4712 u120 120),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5786 u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z7555 u46 46) u110 110),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3279⟩,⟨⟨Z766,(R Z4876 u8 8),Z766,Z766⟩,⟨(R u85 Z1487 85),Z6389,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2585,Z3578⟩,⟨⟨(R u91 Z977 91),(R (R Z5153 u100 100) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1606,Z6829,Z1606,Z1606⟩,Z2813,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R Z5270 u100 100),Z1029,Z1029⟩,⟨Z1726,Z6927,Z1726,Z1726⟩,Z2874⟩,⟨⟨(R Z297 u69 69),Z4464,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1187 85),Z5606,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u104 (R Z2060 u100 100) 104) u120 120),Z7344,(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R u104 (R Z2060 u100 100) 104) u120 120)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4774 u8 8) u100 100),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),Z5994,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,(R (R (R Z7677 u46 46) u110 110) u128 128),Z2398,Z2398⟩,Z3375⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4956 u100 100),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1524,Z6550,Z1524,Z1524⟩,(R u116 Z2688 116),Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z5371,Z1107,Z1107⟩,⟨(R Z1812 u100 100),(R Z7000 u128 128),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z350 u69 69),(R Z4560 u100 100),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1216,Z5722,Z1216,Z1216⟩,⟨(R (R (R Z2143 u10 10) u44 44) u46 46),(R Z7391 u128 128),(R (R (R Z2143 u10 10) u44 44) u46 46),(R (R (R Z2143 u10 10) u44 44) u46 46)⟩,(R Z3209 u110 110)⟩,⟨⟨Z656,(R Z4804 u8 8),Z656,Z656⟩,⟨(R u27 Z1396 27),(R (R Z6078 u46 46) u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u16 Z2445 16),(R (R Z7754 u46 46) u110 110),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3469⟩,⟨⟨Z908,Z5040,Z908,Z908⟩,⟨Z1540,(R (R Z6664 u46 46) u110 110),Z1540,Z1540⟩,(R u101 Z2738 101),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4280,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1128 85),Z5431,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1895 101),(R (R Z7089 u46 46) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z450 65),Z4652,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1249 u120 120),(R Z5760 u100 100),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2205 108),Z7522,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3267⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4857 u8 8),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1428 91),(R (R Z6269 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u116 Z2570 116),(R Z7795 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3546⟩,⟨⟨Z934,Z5115,Z934,Z934⟩,⟨(R u27 Z1571 27),(R (R Z6773 u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2788,Z3789⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4368,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1158,Z5508,Z1158,Z1158⟩,⟨(R u37 Z1973 37),(R Z7171 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u27 Z518 27),Z4728,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1329,(R Z5848 u120 120),Z1329,Z1329⟩,⟨(R u108 (R Z2274 u100 100) 108),Z7564,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3283⟩,⟨⟨(R Z772 u80 80),(R (R Z4890 u8 8) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1501,(R Z6398 u128 128),Z1501,Z1501⟩,(R Z2615 u52 52),Z3593⟩,⟨⟨Z985,Z5176,Z985,Z985⟩,⟨(R u16 Z1626 16),Z6843,(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2830,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,Z5190,Z1003,Z1003⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6855 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2850⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4408 u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1174 u21 21),(R Z5544 u100 100),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7311,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u91 Z546 91),(R Z4740 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u74 Z1347 74),(R Z5869 u120 120),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2299 u46 46),Z7643,(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3321⟩,⟨⟨(R u16 Z780 16),(R (R Z4900 u8 8) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1507,(R (R Z6469 u46 46) u110 110),Z1507,Z1507⟩,(R u116 Z2623 116),Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4012 u8 8) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1035 116),(R Z5317 u100 100),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1759 u100 100),(R Z6958 u128 128),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z323 u8 8),Z4512,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1194,(R (R Z5668 u100 100) u120 120),Z1194,Z1194⟩,⟨(R u57 Z2070 57),(R Z7361 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3155⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4781 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1384 91),Z6010,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,(R (R Z7691 u46 46) u110 110),Z2414,Z2414⟩,Z3384⟩,⟨⟨(R u65 Z866 65),Z4978,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1529,(R Z6566 u128 128),Z1529,Z1529⟩,(R (R u116 (R Z2698 u100 100) 116) u120 120),Z3661⟩⟩,⟨⟨⟨Z88,(R Z4176 u120 120),Z88,Z88⟩,⟨Z1112,(R Z5399 u120 120),Z1112,Z1112⟩,⟨Z1822,(R (R Z7022 u46 46) u110 110),Z1822,Z1822⟩,(R u57 Z2950 57)⟩,⟨⟨(R u104 Z389 104),(R Z4580 u100 100),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1226 u8 8),Z5736,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7502,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,Z3234⟩,⟨⟨(R Z669 u69 69),(R Z4811 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1401 27),Z6125,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2537,(R Z7762 u128 128),Z2537,Z2537⟩,Z3495⟩,⟨⟨Z920,Z5062,Z920,Z920⟩,⟨Z1545,(R (R (R Z6670 u46 46) u110 110) u128 128),Z1545,Z1545⟩,Z2753,Z3756⟩⟩,⟨⟨⟨Z139,Z4308,Z139,Z139⟩,⟨Z1133,Z5452,Z1133,Z1133⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7122 u46 46) u110 110),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z497 74),(R Z4680 u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5773 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2255 108),(R (R Z7533 u46 46) u110 110),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3272⟩,⟨⟨(R u16 Z732 16),(R (R Z4865 u8 8) u100 100),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1469 u21 21),Z6357,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u116 Z2578 116),(R (R Z7840 u46 46) u110 110),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3564⟩,⟨⟨(R u27 Z945 27),(R Z5138 u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1586 91),(R (R Z6800 u46 46) u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2801 u120 120),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1014 u52 52),Z5211,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2855 u120 120)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4428,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),(R Z5548 u100 100),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1998 101),Z7318,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z555 91),(R Z4751 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1352 74),(R (R Z5930 u46 46) u110 110),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2320 101),(R (R Z7654 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3341⟩,⟨⟨(R u16 Z787 16),Z4904,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1511,Z6494,Z1511,Z1511⟩,(R u116 Z2630 116),Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4036 u8 8) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5330 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1765,(R Z6981 u128 128),Z1765,Z1765⟩,(R u121 Z2934 121)⟩,⟨⟨Z332,Z4528,Z332,Z332⟩,⟨Z1203,(R Z5711 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2102 121),(R Z7369 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3183 u46 46)⟩,⟨⟨Z621,(R (R Z4789 u8 8) u100 100),Z621,Z621⟩,⟨(R u91 Z1389 91),(R Z6027 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R (R Z7718 u46 46) u110 110),Z2427,Z2427⟩,Z3390⟩,⟨⟨Z894,Z5010,Z894,Z894⟩,⟨Z1533,Z6590,Z1533,Z1533⟩,(R u37 Z2708 37),Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4212,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1117 u21 21),(R Z5412 u120 120),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1885 37),(R Z7035 u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z400 u80 80),(R Z4608 u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1232,Z5742,Z1232,Z1232⟩,⟨(R Z2193 u44 44),Z7509,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u16 Z674 16),(R (R Z4839 u8 8) u100 100),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1421 91),(R (R Z6148 u46 46) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2558,(R (R Z7784 u46 46) u110 110),Z2558,Z2558⟩,Z3512⟩,⟨⟨Z926,Z5074,Z926,Z926⟩,⟨(R u27 Z1554 27),(R Z6708 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2768,Z3776⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4328,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1138,Z5462,Z1138,Z1138⟩,⟨(R u101 Z1937 101),(R (R Z7139 u46 46) u110 110),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z504 74),(R Z4696 u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5783 u100 100) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2262 108),(R Z7538 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3276⟩,⟨⟨Z763,(R Z4873 u8 8),Z763,Z763⟩,⟨(R u85 Z1481 85),(R (R Z6378 u46 46) u110 110),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u116 Z2582 116),(R Z7852 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3572⟩,⟨⟨(R u91 Z970 91),(R Z5144 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1596 91),(R (R Z6823 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2805 u120 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1025 116),Z5261,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6895 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2861⟩,⟨⟨(R Z294 u69 69),Z4448,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1183,Z5596,Z1183,Z1183⟩,⟨(R u104 Z2052 104),Z7338,(R u104 Z2052 104),(R u104 Z2052 104)⟩,(R u121 Z3132 121)⟩,⟨⟨Z565,(R Z4762 u8 8),Z565,Z565⟩,⟨(R u27 Z1368 27),Z5974,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2388,(R (R Z7673 u46 46) u110 110),Z2388,Z2388⟩,Z3359⟩,⟨⟨(R u16 Z796 16),(R Z4927 u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1516,(R (R Z6512 u46 46) u110 110),Z1516,Z1516⟩,(R u116 Z2675 116),Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5367,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1788,Z6996,Z1788,Z1788⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z347 u69 69),Z4544,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1210,(R Z5715 u100 100),Z1210,Z1210⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R (R Z7387 u46 46) u110 110) u128 128),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R Z3206 u128 128)⟩,⟨⟨Z647,(R Z4801 u8 8),Z647,Z647⟩,⟨(R u91 Z1393 91),Z6062,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2432,(R (R Z7735 u46 46) u110 110),Z2432,Z2432⟩,Z3437⟩,⟨⟨Z904,(R Z5020 u100 100),Z904,Z904⟩,⟨Z1537,(R (R Z6653 u46 46) u110 110),Z1537,Z1537⟩,(R u101 Z2732 101),Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4264,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1125 85),Z5416,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1891 101),(R Z7067 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4636 u120 120),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1239,Z5750,Z1239,Z1239⟩,⟨(R u108 Z2198 108),(R (R Z7516 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3263⟩,⟨⟨(R u74 Z703 74),(R Z4853 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1425 91),Z6249,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2565 u52 52),Z7789,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3540⟩,⟨⟨Z931,Z5104,Z931,Z931⟩,⟨(R u27 Z1565 27),Z6743,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2778 u38 38),Z3784⟩⟩,⟨⟨⟨Z173,(R Z4356 u120 120),Z173,Z173⟩,⟨Z1147,(R Z5472 u100 100),Z1147,Z1147⟩,⟨(R u37 Z1970 37),(R (R Z7161 u46 46) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z509 74),(R Z4716 u120 120),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1307,(R Z5787 u100 100),Z1307,Z1307⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3280⟩,⟨⟨Z768,(R Z4882 u8 8),Z768,Z768⟩,⟨(R u85 Z1493 85),Z6390,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2586,Z3579⟩,⟨⟨(R u91 Z979 91),(R Z5156 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u16 Z1620 16),(R (R Z6833 u46 46) u110 110),(R u16 Z1620 16),(R u16 Z1620 16)⟩,Z2824,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1030 116),(R (R Z5273 u100 100) u120 120),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1734 u38 38),Z6947,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2885 u40 40) u52 52)⟩,⟨⟨(R Z298 u69 69),Z4468,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1188 85),(R (R Z5613 u100 100) u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R u104 Z2061 104) u120 120),(R (R Z7347 u46 46) u110 110),(R (R u104 Z2061 104) u120 120),(R (R u104 Z2061 104) u120 120)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z593 74),(R Z4776 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1380 91),(R (R Z6005 u46 46) u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z7679,Z2401,Z2401⟩,Z3376⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4962 u120 120),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1525,Z6552,Z1525,Z1525⟩,(R (R u116 (R Z2694 u100 100) 116) u120 120),Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z5372,Z1108,Z1108⟩,⟨(R Z1813 u100 100),(R (R Z7003 u46 46) u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z352 u69 69),(R Z4564 u100 100),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1219,Z5724,Z1219,Z1219⟩,⟨(R u108 Z2145 108),Z7395,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z660,(R Z4805 u8 8),Z660,Z660⟩,⟨(R u27 Z1397 27),(R (R Z6080 u46 46) u110 110),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z7756 u46 46) u110 110),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3470⟩,⟨⟨Z909,(R Z5051 u120 120),Z909,Z909⟩,⟨Z1541,(R (R Z6665 u46 46) u110 110),Z1541,Z1541⟩,(R u101 Z2740 101),Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4288,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1129 85),Z5432,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1896 101),Z7092,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z486 74),(R Z4660 u120 120),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1250 u120 120),(R Z5767 u100 100),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2214,(R (R Z7525 u46 46) u110 110),Z2214,Z2214⟩,Z3268⟩,⟨⟨Z724,(R Z4858 u8 8),Z724,Z724⟩,⟨(R u91 Z1429 91),(R (R Z6272 u46 46) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u116 Z2571 116),(R Z7796 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3548⟩,⟨⟨Z935,Z5116,Z935,Z935⟩,⟨(R u27 Z1572 27),Z6774,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2796,Z3792⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4380,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1167,(R Z5511 u100 100),Z1167,Z1167⟩,⟨(R u37 Z1974 37),(R Z7172 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u27 Z522 27),Z4732,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1330 u10 10),(R Z5849 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7565 u128 128),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3284⟩,⟨⟨(R Z773 u80 80),(R Z4892 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1502,(R Z6400 u128 128),Z1502,Z1502⟩,(R Z2616 u52 52),Z3594⟩,⟨⟨Z989,Z5177,Z989,Z989⟩,⟨Z1628,(R Z6847 u128 128),Z1628,Z1628⟩,Z2831,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26126 ok26126)
