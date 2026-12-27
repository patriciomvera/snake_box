import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 1035937876733116456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241712) (lf 8560280126788628873242) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13355992209000642732130)) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 59927477723149) (lf 11006271524) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 8707709976285125509168) (lf 6375989319) (lf 6375989319)) (lf 8389599349)) (node (node (lf 85232590957988797898440714) (lf 1144050657881211000) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33538930286629) (lf 8707655911099364409352) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718556701) (lf 1153030364848586822) (lf 68725718556701) (lf 68725718556701)) (lf 139105067049149)) (node (node (lf 87421577519247) (lf 136354475212896) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 999876089399083020) (lf 68723570860085) (lf 68723570860085)) (lf 1153045214564941984) (lf 3162371))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 9150539918246993887276) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545760) (lf 120957017227296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127590573)) (node (node (lf 95668115988614) (lf 15436636262) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304007577741) (lf 14764703795) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241820755) (lf 8707854091473201627184) (lf 6241820755) (lf 6241820755)) (lf 16443416757)) (node (node (lf 1946378253) (lf 116558702215196) (lf 1946378253) (lf 1946378253)) (node (lf 1515671) (lf 74774173319176) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 1062970465721352284) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872510601273245884)) (node (node (lf 53330676293657) (lf 8264979098121896673304) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899516968988) (lf 8707583856803861233678) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 130307766132963) (lf 3326221))) (node (node (node (lf 1006706695) (lf 3277151) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 954873085050912832) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 9445795903220870905888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449976881)) (node (node (lf 10182981059645553180690) (lf 1135014319756378152) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318524477583) (lf 135804584968272) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272597) (lf 120959567364166) (lf 6510272597) (lf 6510272597)) (lf 1153058410315284664)) (node (node (lf 88521223397517) (lf 13423181868) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543145) (lf 8117261023746805940236) (lf 4362543145) (lf 4362543145)) (lf 140202699579599) (lf 70927023841377)) (node (node (lf 8265006124671624773784) (lf 8264916049926136627228) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971869) (lf 9445777878926756741134) (lf 139100905971869) (lf 139100905971869)) (lf 128108608413863) (lf 3326235))) (node (node (node (lf 1188963496369373188) (lf 3252619) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15772016813) (lf 9127223304) (lf 15772016813) (lf 15772016813)) (node (lf 1794253) (lf 129753378816036) (lf 1794253) (lf 1794253)) (lf 111830139851395718072385586)) (node (node (lf 270361) (lf 1026927930309902400) (lf 270361) (lf 270361)) (node (lf 106114751783081) (lf 6493947543058389352456) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255168603) (lf 140752253354076) (lf 8255168603) (lf 8255168603)) (lf 16846119099)) (node (node (lf 18144022454287) (lf 123158187999296) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 8560081960708442816524) (lf 1531963) (lf 1531963)) (lf 53332689952801) (lf 141304359002361)) (node (node (lf 88255274378863047984037892) (lf 9150620974244193681436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 8707709964190497603610) (lf 12953575611) (lf 12953575611)) (lf 136904835915977) (lf 3359023)))) (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 9150539916047970631720) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 90170691190816) (lf 106115691323553) (lf 106115691323553)) (lf 1925347)) (node (node (lf 1206988891270258698) (lf 13087604776) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15906250925) (lf 11811577904) (lf 15906250925) (lf 15906250925)) (node (lf 6375989263) (lf 122057602613296) (lf 6375989263) (lf 6375989263)) (lf 8389566565)) (node (node (lf 102815008776339) (lf 105563317338136) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702591025317) (lf 9127460872) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492372788973043740) (lf 1062970465587003472) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224653533)) (node (node (lf 122608365592719) (lf 138555109113976) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977645) (lf 1152998479011381260) (lf 35738221977645) (lf 35738221977645)) (lf 7181492323) (lf 3383707))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 9371954890327439704108) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 10738319392) (lf 581699) (lf 581699)) (lf 1135037413930401964)) (node (node (lf 927837191354310790) (lf 878294296514854936) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 130304812884109) (lf 16577708126) (lf 130304812884109) (lf 130304812884109)) (node (lf 14765695186) (lf 1062946276465541168) (lf 14765695186) (lf 14765695186)) (lf 974935)) (node (node (lf 51129237069837) (lf 117658348077086) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466519) (lf 8707863076682223829000) (lf 1466519) (lf 1466519)) (lf 69825498701911) (lf 115457138711704186634616894)) (node (node (lf 10625756967207516209176) (lf 8265096191712208519192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472891) (lf 792711605111881742) (lf 139101174472891) (lf 139101174472891)) (lf 130307766132901) (lf 3260687))) (node (node (node (lf 4764852231) (lf 3391845) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 9298276011418640646208) (lf 128104447385737) (lf 128104447385737)) (node (lf 15570903238) (lf 792723699739787300) (lf 15570903238) (lf 15570903238)) (lf 8657952849)) (node (node (lf 5838675991) (lf 1026927928967725100) (lf 5838675991) (lf 5838675991)) (node (lf 855780697969049742) (lf 1062970466325332060) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510272537) (lf 13288456262) (lf 6510272537) (lf 6510272537)) (lf 8523849851)) (node (node (lf 121506572230797) (lf 136350985551916) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120639529) (lf 6936696424625011425292) (lf 8120639529) (lf 8120639529)) (lf 9371954918371161129118) (lf 70927023808577)) (node (node (lf 1335331) (lf 6862999529118679597084) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697948) (lf 7305631313796454940698) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1108012517094375590) (lf 3244321))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 128655344107682) (lf 1112518859460280328) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925327) (lf 990882084149657636) (lf 1925327) (lf 1925327)) (lf 2007251)) (node (node (lf 101715631349897) (lf 123158724870211) (lf 101715631349897) (lf 101715631349897)) (node (lf 105564995961004) (lf 693629116787933192) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853203) (lf 140752387571806) (lf 14832853203) (lf 14832853203)) (lf 70926889492573)) (node (node (lf 52228882915343) (lf 14362935382) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 8117414146134136815628) (lf 12685107355) (lf 12685107355)) (lf 6510321697) (lf 141304358969537)) (node (node (lf 125905424130211) (lf 7822176178857304195102) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325103) (lf 122056126218266) (lf 12819325103) (lf 12819325103)) (lf 128108474212521) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 6862999537914772619308) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 7305703374689027883040) (lf 141300197728433) (lf 141300197728433)) (lf 7315742765)) (node (node (lf 112161729912964) (lf 13087752250) (lf 112161729912964) (lf 112161729912964)) (node (lf 12684992653) (lf 135801498091568) (lf 12684992653) (lf 12684992653)) (node (lf 14966972559) (lf 140749300564016) (lf 14966972559) (lf 14966972559)) (lf 16712114405)) (node (node (lf 981886983952629915) (lf 136349643374616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1098979476296319140) (lf 129751499767816) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218709) (lf 122053173428304) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527037)) (node (node (lf 8191210140077751713934) (lf 6641530511643681980440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33538661785629) (lf 999876090472939532) (lf 33538661785629) (lf 33538661785629)) (lf 15369789603) (lf 3260681))) (node (node (node (lf 106501) (lf 3227993) (lf 106501) (lf 106501)) (node (lf 89464347826477860678582280) (lf 8265006135112823734324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728707) (lf 999887084515360800) (lf 1728707) (lf 1728707)) (lf 8523735147)) (node (node (lf 10403111059) (lf 1116999920173121560) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 16577822828) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 122058407919676) (lf 1761367) (lf 1761367)) (lf 2023639)) (node (node (lf 6241394717) (lf 138549069316126) (lf 6241394717) (lf 6241394717)) (node (lf 1368215) (lf 78074720927756) (lf 1368215) (lf 1368215)) (lf 105785658228184424664186958) (lf 1153061709118619870)) (node (node (lf 106113677910169) (lf 7822176177757792567324) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021021) (lf 120955809267726) (lf 139100906021021) (lf 139100906021021)) (lf 1062977070778040484) (lf 3195157))) (node (node (node (lf 13355786375) (lf 3539303) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 1117009269243183188) (lf 128105521160329) (lf 128105521160329)) (node (lf 15570903176) (lf 103365099356196) (lf 15570903176) (lf 15570903176)) (lf 8657936465)) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622121) (lf 140754065293422) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120868889) (lf 15570108496) (lf 8120868889) (lf 8120868889)) (lf 8255266875)) (node (node (lf 121508719763613) (lf 13423247412) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622745) (lf 8707583855704349605900) (lf 12416622745) (lf 12416622745)) (lf 6510338141) (lf 8658067577)) (node (node (lf 1351843) (lf 7084387479601361141788) (lf 1351843) (lf 1351843)) (node (lf 4362592315) (lf 738675006653104154) (lf 4362592315) (lf 4362592315)) (lf 8121032807) (lf 3195173))) (node (node (node (lf 756688309476966532) (lf 3375485) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 16577052686) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398220994) (lf 1153011673150914596) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2023603)) (node (node (lf 101165338640520) (lf 1008922877850550356) (lf 101165338640520) (lf 101165338640520)) (node (lf 483379) (lf 90169080578056) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 15838593132) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672658419804)) (node (node (lf 88521357615247) (lf 16913072252) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 120955675049996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6510223393) (lf 141304224555201)) (node (node (lf 125906229469349) (lf 9150539910550412492830) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 140747824168986) (lf 17114325167) (lf 17114325167)) (lf 1049465172316979368) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 7084387488397454164012) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695649) (lf 8117414157129253093408) (lf 141300197695649) (lf 141300197695649)) (lf 68726792429613)) (node (node (lf 9961593097067773902854) (lf 14228676692) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318390243469) (lf 655411) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1044931877553176624) (lf 14295916691) (lf 14295916691)) (lf 16980549845)) (node (node (lf 2214830107) (lf 98966515908636) (lf 2214830107) (lf 2214830107)) (node (lf 93696104730989123072213014) (lf 990866690986868744) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 129749754937424) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513900345131196)) (node (node (lf 53328528793629) (lf 900812294651707416) (lf 53328528793629) (lf 53328528793629)) (node (lf 95507501207548606221221916) (lf 693632413309550606) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1876069) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 9298167918430513791028) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664488512300269574) (lf 1153009474127659040) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8523735087)) (node (node (lf 5704687641) (lf 878300894658461736) (lf 5704687641) (lf 5704687641)) (node (lf 11142328850567662002214) (lf 2023534) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1108007568553951382) (lf 140750105870396) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303956283577)) (node (node (lf 4093878285) (lf 13423149096) (lf 4093878285) (lf 4093878285)) (node (lf 1515577) (lf 5903651734897633214476) (lf 1515577) (lf 1515577)) (lf 140202833862871) (lf 1148555360443547838)) (node (node (lf 123708011454621) (lf 6641602571436743295004) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557073053) (lf 9530359822) (lf 106115557073053) (lf 106115557073053)) (lf 1892455) (lf 3162395))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 9150593983432754987092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876635) (lf 11006509092) (lf 876635) (lf 876635)) (lf 7047094321)) (node (node (lf 7895918115861830975622) (lf 109964250579008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477613) (lf 630578722004631560) (lf 4362477613) (lf 4362477613)) (node (lf 1794139) (lf 122060555403356) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 990895282853224602) (lf 125356808634426) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16711688377) (lf 8707601870102859120652) (lf 16711688377) (lf 16711688377)) (lf 6510338129) (lf 8658067521)) (node (node (lf 1351717) (lf 8265105201110486532124) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 8707655920994969059354) (lf 4228341791) (lf 4228341791)) (lf 66527500738601) (lf 3375401))) (node (node (node (lf 900812294652502150) (lf 3539325) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416781) (lf 10738393120) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 999889284612472868) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 50031738740763) (lf 1117018065000661092) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532083) (lf 96766150443016) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 999907975236288582) (lf 1810525) (lf 1810525)) (lf 141304224768221)) (node (node (lf 122606352326807) (lf 136353669906516) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026781) (lf 9396142092) (lf 35738222026781) (lf 35738222026781)) (lf 141302345490593) (lf 9482770506747171569856)) (node (node (lf 6641602578041397330052) (lf 900825489865179176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738221944865) (lf 1044919782925271066) (lf 35738221944865) (lf 35738221944865)) (lf 7449976939) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3195197) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 1117002670025932840) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268019740704) (lf 8707854079378573721626) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15906726115)) (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (node (lf 11879686309) (lf 11006828580) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 108863462883376) (lf 7449731143) (lf 7449731143)) (lf 8121131109)) (node (node (lf 102815008792731) (lf 85772107743256) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074917) (lf 792708308590264328) (lf 4094074917) (lf 4094074917)) (node (lf 12839492374438441861204) (lf 999907976310145094) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719085)) (node (node (lf 105014032031887) (lf 138553498501216) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 1044912086343876620) (lf 33539064438813) (lf 33539064438813)) (lf 140752589668512) (lf 3195139))) (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 9298113870836938735660) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595480224) (lf 122056528871456) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1135037413930598604)) (node (node (lf 113260302033030) (lf 16644595832) (lf 113260302033030) (lf 113260302033030)) (node (lf 103915460010125) (lf 14765416540) (lf 103915460010125) (lf 103915460010125)) (node (lf 761941) (lf 990888682427482160) (lf 761941) (lf 761941)) (lf 991351)) (node (node (lf 4093878299) (lf 123155772080156) (lf 4093878299) (lf 4093878299)) (node (lf 2023609) (lf 1152996279988125704) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 9445777922907221852254) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2089087)) (node (node (lf 10625612834976808796184) (lf 900825488791437336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187765) (lf 90169483231246) (lf 106115557187765) (lf 106115557187765)) (lf 128108474425509) (lf 3162383))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289445) (lf 9150593972437638709312) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486466154191170060422) (lf 1153009474127904800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8657952873)) (node (node (lf 10182981059645553131524) (lf 1144021519011135528) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 105015240155279) (lf 129754385449040) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120885333) (lf 122059079008326) (lf 8120885333) (lf 8120885333)) (lf 1121531563521933496)) (node (node (lf 103914654638235) (lf 116559775957036) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543129) (lf 8559982881516640485388) (lf 4362543129) (lf 4362543129)) (lf 9371954918371161194702) (lf 70927023841345)) (node (node (lf 1008911880453079196) (lf 8486276978811053899804) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100905906333) (lf 1062927584767868942) (lf 139100905906333) (lf 139100905906333)) (lf 1108013067185963206) (lf 3490079))) (node (node (node (lf 1188972292462395396) (lf 3375481) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 102266259734690) (lf 9127780360) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925325) (lf 11006754852) (lf 1925325) (lf 1925325)) (lf 2023669)) (node (node (lf 204809) (lf 1116999922857476160) (lf 204809) (lf 204809)) (node (lf 864788446912544936) (lf 84671522357256) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 127558247841886) (lf 6376087579) (lf 6376087579)) (lf 9372081034554964132026)) (node (node (lf 52229017165851) (lf 136352327729216) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751533025091634) (lf 8707655913298387664908) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 70925010329633) (lf 141304359002337)) (node (node (lf 88255274414891845003001860) (lf 9298275991627431346204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 108861986488346) (lf 12953575599) (lf 12953575599)) (lf 136904835915945) (lf 3440943)))) (node (node (node (node (lf 548871) (lf 3375425) (lf 548871) (lf 548871)) (node (lf 6912532515) (lf 8265105207707556298792) (lf 6912532515) (lf 6912532515)) (node (lf 141300197744817) (lf 738678305187987488) (lf 141300197744817) (lf 141300197744817)) (lf 2056427)) (node (node (lf 9887652997285959254020) (lf 13087637548) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12684992677) (lf 12013928496) (lf 12684992677) (lf 12684992677)) (node (lf 7449731087) (lf 127555160834096) (lf 7449731087) (lf 7449731087)) (lf 8389566549)) (node (node (lf 120409073901723) (lf 13423018008) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 120955406614536) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12839492374438441811996) (lf 1153042459476590672) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224653501)) (node (node (lf 8191075032088930599054) (lf 139654620758136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977629) (lf 8560280119092047478796) (lf 35738221977629) (lf 35738221977629)) (lf 6913024035) (lf 3178761))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 9372062976718496792620) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 140748226822176) (lf 680003) (lf 680003)) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 954870333587488792) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 15570722920) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16376307922) (lf 108864268189756) (lf 16376307922) (lf 16376307922)) (lf 2040055)) (node (node (lf 51131384569883) (lf 123155906297886) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564839) (lf 999873891449683976) (lf 1564839) (lf 1564839)) (lf 53332690001951) (lf 141304358985951)) (node (node (lf 88521357631641) (lf 9298167903037351002136) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399665325) (lf 103363622961166) (lf 103916399665325) (lf 103916399665325)) (lf 134705812644005) (lf 3293455))) (node (node (node (lf 9597689991) (lf 3457381) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 9372062987713613070400) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490503816) (lf 8117360116132747804708) (lf 13490503816) (lf 13490503816)) (lf 8657952817)) (node (node (lf 5838725143) (lf 1116999921515298860) (lf 5838725143) (lf 5838725143)) (node (lf 1450033) (lf 135804585099358) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 140750776959046) (lf 8120885273) (lf 8120885273)) (lf 8389615723)) (node (node (lf 121508719730843) (lf 138550008840236) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639513) (lf 87970325725196) (lf 8120639513) (lf 8120639513)) (lf 9371954918370892693662) (lf 8658083937)) (node (node (lf 6644080675) (lf 7084360458003596869660) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808194401632412) (lf 8117288053041151606810) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1908841) (lf 3277089))) (node (node (node (lf 110511187370117) (lf 3473785) (lf 110511187370117) (lf 110511187370117)) (node (lf 128655344124066) (lf 135798813736968) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794243) (lf 999889283538616356) (lf 1794243) (lf 1794243)) (lf 2007219)) (node (node (lf 828750302635278472) (lf 123158725681248) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105564995961000) (lf 87970057289736) (lf 105564995961000) (lf 105564995961000)) (node (lf 16846135515) (lf 129757942218856) (lf 16846135515) (lf 16846135515)) (lf 70926889361469)) (node (node (lf 52228882882575) (lf 15034024032) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845873339) (lf 8560136003903971360780) (lf 16845873339) (lf 16845873339)) (lf 53332555735073) (lf 141304358772929)) (node (node (lf 125906229436579) (lf 8264898036627138740254) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 127553684439066) (lf 12819325087) (lf 12819325087)) (lf 136904835670185) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 7084360466799689891884) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728417) (lf 792721500716531744) (lf 141300197728417) (lf 141300197728417)) (lf 8389501029)) (node (node (lf 112161730035853) (lf 13087801408) (lf 112161730035853) (lf 112161730035853)) (node (lf 15906349229) (lf 12617932860) (lf 15906349229) (lf 15906349229)) (node (lf 122059683840142) (lf 891809488611885104) (lf 122059683840142) (lf 122059683840142)) (lf 16712114389)) (node (node (lf 981886983818403986) (lf 139648178307096) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1098981675319574692) (lf 9127706632) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709890928797) (lf 1153043558988234832) (lf 123709890928797) (lf 123709890928797)) (lf 139104664395965)) (node (node (lf 1318945) (lf 900805697581842456) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 1044912086746726412) (lf 68723570810925) (lf 68723570810925)) (lf 15772475619) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3178845) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678565896) (lf 954873084245606452) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1859779) (lf 1044923081460154400) (lf 1859779) (lf 1859779)) (lf 7449960495)) (node (node (lf 14161207443) (lf 954848888547205148) (lf 14161207443) (lf 14161207443)) (node (lf 61026049777679) (lf 901171) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376054855) (lf 127555966140476) (lf 6376054855) (lf 6376054855)) (lf 8658034793)) (node (node (lf 33537319477261) (lf 139648580960286) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023591) (lf 639588118269378572) (lf 2023591) (lf 2023591)) (lf 105784551419033653416149022) (lf 1153061709118619838)) (node (node (lf 123705863954585) (lf 8486258964412544385052) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557138605) (lf 122055320911886) (lf 106115557138605) (lf 106115557138605)) (lf 1099005867797004452) (lf 3227925))) (node (node (node (lf 10134610055) (lf 3441003) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 1035953272043389028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745551) (lf 8707709969688055742500) (lf 745551) (lf 745551)) (lf 7315529777)) (node (node (lf 14429642899) (lf 954870335466537012) (lf 14429642899) (lf 14429642899)) (node (lf 3288719401) (lf 6051162634893771505672) (lf 3288719401) (lf 3288719401)) (node (lf 8120967193) (lf 15838576720) (lf 8120967193) (lf 8120967193)) (lf 17114833147)) (node (node (lf 121508719730829) (lf 138550545711156) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711622837) (lf 720652913575460876) (lf 16711622837) (lf 16711622837)) (lf 53332690051153) (lf 70926889590881)) (node (node (lf 15235063971) (lf 7822284264148849655836) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 96767358402586) (lf 4362592303) (lf 4362592303)) (lf 7047274537) (lf 3227941))) (node (node (node (lf 900803497552822404) (lf 3391869) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 16577151002) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 8707854084876131860516) (lf 15906611405) (lf 15906611405)) (lf 2056419)) (node (node (lf 101165808427144) (lf 1117009268907638868) (lf 101165808427144) (lf 101165808427144)) (node (lf 417827) (lf 738665111048454152) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 140753327095916) (lf 14967070875) (lf 14967070875)) (lf 114852675792889672658419772)) (node (node (lf 105014166282395) (lf 17047289982) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 122055186694156) (lf 1548349) (lf 1548349)) (lf 8657838113) (lf 141303956119745)) (node (node (lf 125905424130181) (lf 8412724190796216795166) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325151) (lf 891797393983979546) (lf 17114325151) (lf 17114325151)) (lf 9150634525732254580904) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 954873083708735532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 8707709967489032486944) (lf 141300197630113) (lf 141300197630113)) (lf 13429788191944845590572)) (node (node (lf 9961593105863866925062) (lf 14362894422) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577765) (lf 1466448) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 1062946276331094064) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 18143888236557) (lf 102265050841116) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 999873890375827464) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 9445732885811436437596) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872513900345000124)) (node (node (lf 53328528793625) (lf 900814493674995736) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714830349899919687708) (lf 693632415322816526) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 59930162520101) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3342685) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 8265006138411358617658) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736546106338197510) (lf 8707854082677108604960) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7449976937)) (node (node (lf 5704687645) (lf 878307491728326696) (lf 5704687645) (lf 5704687645)) (node (lf 11879702695) (lf 17180917811) (lf 11879702695) (lf 11879702695)) (node (lf 1108003719927611542) (lf 8560280145480326545468) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956185273)) (node (node (lf 6241361933) (lf 95669054717996) (lf 6241361933) (lf 6241361933)) (node (lf 4362543157) (lf 6936669403027247153164) (lf 4362543157) (lf 4362543157)) (lf 123710025162911) (lf 2105473)) (node (node (lf 123708011454617) (lf 6862963500321660567580) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472877) (lf 140747018862606) (lf 139101174472877) (lf 139101174472877)) (lf 61029942616135) (lf 3195163))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 9298167936022699835476) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12175328519692063621130) (lf 120957285662756) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8657707057)) (node (node (lf 1253401) (lf 954870336271843392) (lf 1253401) (lf 1253401)) (node (lf 4362477609) (lf 78074452492296) (lf 4362477609) (lf 4362477609)) (node (lf 6376104027) (lf 127558113624156) (lf 6376104027) (lf 6376104027)) (lf 17114816747)) (node (node (lf 990895282651873420) (lf 136351925076026) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416524441) (lf 96766418878476) (lf 12416524441) (lf 12416524441)) (lf 8657838175) (lf 8658034785)) (node (node (lf 55528357437477) (lf 9150593952646429409308) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 103364428267546) (lf 8523341883) (lf 8523341883)) (lf 8121032745) (lf 3408169))) (node (node (node (lf 900812294652502148) (lf 3359103) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538124849165) (lf 16577200160) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376005711) (lf 1062939679395774500) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 85231410240267290920763402) (lf 1135032463510175844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 792708306576998408) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 1044943972181082182) (lf 68725987057749) (lf 68725987057749)) (lf 141304224768189)) (node (node (lf 105014166282383) (lf 138552693194836) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 140746884644876) (lf 68723839311931) (lf 68723839311931)) (lf 141302345474209) (lf 1157564759124213952)) (node (node (lf 8412526040113757855906) (lf 954873083440300072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567473) (lf 1062934181703188506) (lf 70922862567473) (lf 70922862567473)) (lf 7315742819) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3277117) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 7896161319033439420456) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 9445723842328297963546) (lf 106115691421873) (lf 106115691421873)) (lf 16846266603)) (node (node (lf 1206980094170578948) (lf 13087506460) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12685025453) (lf 16577232932) (lf 12685025453) (lf 12685025453)) (node (lf 5302181903) (lf 11811815472) (lf 5302181903) (lf 5302181903)) (lf 8121131093)) (node (node (lf 102814874558611) (lf 92369177608216) (lf 102814874558611) (lf 102814874558611)) (node (lf 93091568025198314593337380) (lf 103363220307976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839366271999406669852) (lf 9445777909713082318918) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719069)) (node (node (lf 122606218076303) (lf 139653010145376) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 1062926485121794060) (lf 68723570860077) (lf 68723570860077)) (lf 140752589652128) (lf 3416479))) (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 9150593961442522431532) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933327044768) (lf 127554087092256) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1135037413930598572)) (node (node (lf 113261375774854) (lf 16913031292) (lf 113261375774854) (lf 113261375774854)) (node (lf 130304812884133) (lf 14764925020) (lf 130304812884133) (lf 130304812884133)) (node (lf 958549) (lf 999895881682239536) (lf 958549) (lf 958549)) (lf 1040503)) (node (node (lf 6241361947) (lf 136349911810076) (lf 6241361947) (lf 6241361947)) (node (lf 1564851) (lf 8707854069482969071624) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1062971565232980062) (lf 1826911) (lf 1826911)) (lf 70927023726687)) (node (node (lf 10625756950164884652056) (lf 8265006119719660945432) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187757) (lf 738668411596603406) (lf 106115557187757) (lf 106115557187757)) (lf 130307497681061) (lf 3211535))) (node (node (node (lf 1543626759) (lf 3342687) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 9298167925027583557696) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489704943750) (lf 6936768495413189017636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449944145)) (node (node (lf 10182981059645553180676) (lf 878300894926897196) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11745419407) (lf 16576790608) (lf 11745419407) (lf 11745419407)) (node (lf 5839167513) (lf 127556637229126) (lf 5839167513) (lf 5839167513)) (lf 1153058410315186360)) (node (node (lf 121506840682651) (lf 123156845821996) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120705081) (lf 8707556834106585333772) (lf 8120705081) (lf 8120705081)) (lf 8265145767599913156766) (lf 8658083961)) (node (node (lf 1008911880453079192) (lf 9297933718055750565916) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7084401006900703232156) (lf 6936696432321592819738) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1108013067185963174) (lf 3178785))) (node (node (node (lf 9740061028098481635332) (lf 3408249) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128654538801314) (lf 16577003528) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695939) (lf 140748495257636) (lf 1695939) (lf 1695939)) (lf 2056437)) (node (node (lf 2214797321) (lf 1135014321366990912) (lf 2214797321) (lf 2214797321)) (node (lf 864788446912544936) (lf 693629114774667272) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255135771) (lf 129757271130206) (lf 8255135771) (lf 8255135771)) (lf 2072701)) (node (node (lf 18144022421519) (lf 138551351017536) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 792710507613519884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510321745) (lf 141304359002305)) (node (node (lf 88255274414894044026257412) (lf 9372062967922403770396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 10335420442) (lf 12953575583) (lf 12953575583)) (lf 136904835899593) (lf 3457327)))) (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 9150548923247225389096) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 8560027928508030550048) (lf 141300197744801) (lf 141300197744801)) (lf 1941613)) (node (node (lf 94568470126724) (lf 13087653934) (lf 94568470126724) (lf 94568470126724)) (node (lf 11611185293) (lf 11812134960) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 129754184122416) (lf 14966972615) (lf 14966972615)) (lf 8389566517)) (node (node (lf 837756402579759250) (lf 116558433779736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857885867424759972) (lf 122054918258696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890977949) (lf 1044957166320730192) (lf 123709890977949) (lf 123709890977949)) (lf 141304224522429)) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 8707854071681992327180) (lf 68723839311925) (lf 68723839311925)) (lf 15504023779) (lf 3211529))) (node (node (node (lf 73733) (lf 3260753) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 7084387492795500675124) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 811075) (lf 891800692518862880) (lf 811075) (lf 811075)) (lf 1135037413527748780)) (node (node (lf 221203) (lf 1008889885857701912) (lf 221203) (lf 221203)) (node (lf 1433647) (lf 16577790056) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 12617121852) (lf 134155184283858) (lf 134155184283858)) (lf 2089207)) (node (node (lf 2214830093) (lf 125354929586206) (lf 2214830093) (lf 2214830093)) (node (lf 1564823) (lf 1062924286232985608) (lf 1564823) (lf 1564823)) (lf 69825498701855) (lf 141304358985919)) (node (node (lf 106113677910173) (lf 6346436651858344083484) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399665309) (lf 108861181181966) (lf 103916399665309) (lf 103916399665309)) (lf 134706081079461) (lf 3326223))) (node (node (node (lf 10134560903) (lf 3359079) (lf 10134560903) (lf 10134560903)) (node (lf 128105521225897) (lf 1008922878186094676) (lf 128105521225897) (lf 128105521225897)) (node (lf 127556839325832) (lf 8707655926492527198244) (lf 127556839325832) (lf 127556839325832)) (lf 7449747505)) (node (node (lf 10671562903) (lf 1135014320024813612) (lf 10671562903) (lf 10671562903)) (node (lf 26941189365801) (lf 1153057309192093790) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967253) (lf 14764703824) (lf 8120967253) (lf 8120967253)) (lf 8389615675)) (node (node (lf 103914654638221) (lf 139649520484396) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526453) (lf 720652911562194956) (lf 12953526453) (lf 12953526453)) (lf 9371950412022486253726) (lf 8658083905)) (node (node (lf 10699552943005363372067) (lf 900818891990007836) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298010295745849426076) (lf 8707583863400931000346) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7047274597) (lf 3326241))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 16577036300) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 1062939679261327396) (lf 1925315) (lf 1925315)) (lf 2023651)) (node (node (lf 87971199107208) (lf 138551888470140) (lf 87971199107208) (lf 87971199107208)) (node (lf 105564995944616) (lf 720650712538939400) (lf 105564995944616) (lf 105564995944616)) (node (lf 14832853147) (lf 15570157672) (lf 14832853147) (lf 14832853147)) (lf 68727329366109)) (node (node (lf 86441664369572614550765582) (lf 15436677222) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325083) (lf 108861046964236) (lf 12819325083) (lf 12819325083)) (lf 70925010313249) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 7822230222052832739358) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 129752707727386) (lf 17114325179) (lf 17114325179)) (lf 1117020816129425608) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 900818893063749676) (lf 15503515811) (lf 15503515811)) (node (lf 106115288670369) (lf 8191147090228696973344) (lf 106115288670369) (lf 106115288670369)) (lf 7315693613)) (node (node (lf 918828892453707908) (lf 1638467) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218125) (lf 16577429564) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 990888681219424304) (lf 184724396580942) (lf 184724396580942)) (lf 16712114357)) (node (node (lf 981886983952621714) (lf 92369446043676) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466983) (lf 140746616209416) (lf 466983) (lf 466983)) (node (lf 139103322218653) (lf 127550731649104) (lf 139103322218653) (lf 139103322218653)) (lf 139104127525053)) (node (node (lf 18144022470681) (lf 7822122132363240767512) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810909) (lf 9445777877827245113356) (lf 68723570810909) (lf 68723570810909)) (lf 15504007331) (lf 3326217))) (node (node (node (lf 303109) (lf 3195229) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 1008916279774150708) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 1062937480238071840) (lf 1630279) (lf 1630279)) (lf 8523735143)) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 14161240211) (lf 14161240211)) (node (lf 61027123585039) (lf 1466478) (lf 61027123585039) (lf 61027123585039)) (node (lf 122609976631495) (lf 129754989428796) (lf 122609976631495) (lf 122609976631495)) (lf 113643749955258445950943288)) (node (node (lf 51129505521677) (lf 94569274638376) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023575) (lf 8707502790911056789516) (lf 2023575) (lf 2023575)) (lf 105785658228184424664121374) (lf 9445881521099733975230)) (node (node (lf 106113677893785) (lf 9150341751067296202780) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138589) (lf 127552879132686) (lf 106115557138589) (lf 106115557138589)) (lf 1099008066820260004) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 1117018065336205412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876623) (lf 846766897281597476) (lf 876623) (lf 876623)) (lf 8657903697)) (node (node (lf 14429708439) (lf 1026927929504596020) (lf 14429708439) (lf 14429708439)) (node (lf 4362477615) (lf 76974940848136) (lf 4362477615) (lf 4362477615)) (node (lf 1549304248956272664) (lf 901200) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16980599019)) (node (node (lf 846764701413228684) (lf 116560715481146) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526441) (lf 90169349013516) (lf 12953526441) (lf 12953526441)) (lf 70925010329693) (lf 70926889590849)) (node (node (lf 1368227) (lf 1117002669220626460) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 792718202181648410) (lf 4362592287) (lf 4362592287)) (lf 8121032805) (lf 3260709))) (node (node (node (lf 900812293645844612) (lf 3416479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350157) (lf 1112511164086730778) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738445) (lf 990882085357715492) (lf 14832738445) (lf 14832738445)) (lf 2056403)) (node (node (lf 1269787) (lf 1117015865977405536) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 8707601867903835865096) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 17180917870) (lf 14698569883) (lf 14698569883)) (lf 114852675792889672658288700)) (node (node (lf 122606352326811) (lf 123159530176596) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 127552744914956) (lf 35738222026805) (lf 35738222026805)) (lf 141302345490653) (lf 1157564759124410592)) (node (node (lf 125906229502117) (lf 6641602578033813061672) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 990876586591518746) (lf 1581121) (lf 1581121)) (lf 1117020816129196200) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1035937877001551916) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 108862389141536) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139104127639781)) (node (node (lf 9961593105864873598986) (lf 15033983072) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103915728511117) (lf 974928) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043744303020015894674) (lf 96764405874736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547861)) (node (node (lf 33537319477275) (lf 105563585773596) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 1044909887320621064) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 8707908158857985982556) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513899808129212)) (node (node (lf 53330676293663) (lf 8264916047727113371672) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899919622172) (lf 87970459942926) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 59930430971941) (lf 3260685))) (node (node (node (lf 90169349832837) (lf 3162463) (lf 90169349832837) (lf 90169349832837)) (node (lf 128104447402121) (lf 9150539925943575281722) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466157489772093634) (lf 999887085589217312) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8657952877)) (node (node (lf 10182836931263069306884) (lf 954870334661230632) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12819243183) (lf 17180917879) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553853078) (lf 8707854098070271393852) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153058410315284712)) (node (node (lf 6241624093) (lf 98967589650476) (lf 6241624093) (lf 6241624093)) (node (lf 3825639465) (lf 84671790792716) (lf 3825639465) (lf 3825639465)) (lf 140202833862863) (lf 70927023841401)) (node (node (lf 864779649745649816) (lf 7084324429206577840156) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472861) (lf 990869989521752078) (lf 139101174472861) (lf 139101174472861)) (lf 108203214782563847118798886) (lf 3244315))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 9372063005305799114848) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695949) (lf 122056797306916) (lf 1695949) (lf 1695949)) (lf 1007733)) (node (node (lf 204823) (lf 963877535526600768) (lf 204823) (lf 204823)) (node (lf 11215908654132681343016) (lf 639585919246123016) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8255152219) (lf 129757136912476) (lf 8255152219) (lf 8255152219)) (lf 17114816731)) (node (node (lf 990895282853224588) (lf 138550948364346) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622825) (lf 792710505600253964) (lf 16711622825) (lf 16711622825)) (lf 6510338081) (lf 8658034753)) (node (node (lf 55528894308389) (lf 9298167905236374257692) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228243487) (lf 8117414153830718210074) (lf 4228243487) (lf 4228243487)) (lf 128108608659657) (lf 3424553))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 59927477723173) (lf 98417028759584) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449747535) (lf 1153011673151160356) (lf 7449747535) (lf 7449747535)) (lf 9224480056518695862450)) (node (node (lf 85232590831888008332066826) (lf 1117019164512288870) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 8117360100739585015816) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 1062958370958999622) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180253)) (node (node (lf 122606352326799) (lf 123159664394326) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 891789697402585100) (lf 33539064504365) (lf 33539064504365)) (lf 140752589668572) (lf 1157564758855778496)) (node (node (lf 8412490009117514285188) (lf 1008916278968844328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567457) (lf 84669777969178) (lf 70922862567457) (lf 70922862567457)) (lf 8255283307) (lf 3391803))))) (node (node (node (node (node (lf 155655) (lf 3309885) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 8265096200508301541416) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 1062934181837635610) (lf 106115691421857) (lf 106115691421857)) (lf 1941739)) (node (node (lf 1206988890263601156) (lf 13087522846) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879686285) (lf 135800692785188) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 120958090969136) (lf 7449862223) (lf 7449862223)) (lf 8121131061)) (node (node (lf 120409073885339) (lf 94568200896536) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447589) (lf 108860778528776) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441861148) (lf 999920069864292432) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719037)) (node (node (lf 122606218043535) (lf 136354743648356) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860061) (lf 76973196574732) (lf 68723570860061) (lf 68723570860061)) (lf 6913040483) (lf 3547567))) (node (node (node (lf 873787397950718084) (lf 3178833) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833158153) (lf 9298167914032467279916) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602263833815416992) (lf 129753110380576) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1067481769849749676)) (node (node (lf 113261375897743) (lf 17047249022) (lf 113261375897743) (lf 113261375897743)) (node (lf 130303739076749) (lf 16577691740) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283858) (lf 1044931877956026416) (lf 134155184283858) (lf 134155184283858)) (lf 974951)) (node (node (lf 33537051025421) (lf 138548935098396) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466535) (lf 990866692194926600) (lf 1466535) (lf 1466535)) (node (lf 53332690034775) (lf 1153051255569760364) (lf 53332690034775) (lf 53332690034775)) (lf 115457138711704186634747966)) (node (node (lf 10625756967207516225564) (lf 1008916277895102488) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557187741) (lf 96766553096206) (lf 106115557187741) (lf 106115557187741)) (lf 134706081112293) (lf 3244303))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 9371954901322555981888) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 96768029491236) (lf 128106595147913) (lf 128106595147913)) (lf 7449944113)) (node (node (lf 2080579607) (lf 878304193461829676) (lf 2080579607) (lf 2080579607)) (node (lf 12819226767) (lf 140754065293392) (lf 12819226767) (lf 12819226767)) (node (lf 8120967255) (lf 129755660517446) (lf 8120967255) (lf 8120967255)) (lf 2056315)) (node (node (lf 103914386186381) (lf 125355869110316) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825541145) (lf 9445426597056309575692) (lf 3825541145) (lf 3825541145)) (lf 9371954918371161194654) (lf 70927023808609)) (node (node (lf 1008911880453062808) (lf 9371720694350722990108) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401697964) (lf 87971265249306) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9076843046387410583718) (lf 3211553))) (node (node (node (lf 1188972293469052932) (lf 3424633) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128655344124076) (lf 135798813491208) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794255) (lf 891802891542118436) (lf 1794255) (lf 1794255)) (lf 2007267)) (node (node (lf 88520954929289) (lf 1144021520621748288) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318457409704) (lf 8707556831907562078216) (lf 97318457409704) (lf 97318457409704)) (node (lf 14967087323) (lf 14899069022) (lf 14967087323) (lf 14967087323)) (lf 68727732019293)) (node (node (lf 52229017165839) (lf 139650862661696) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819341499) (lf 103363488743436) (lf 12819341499) (lf 12819341499)) (lf 8657838173) (lf 141304358969569)) (node (node (lf 99517145063587) (lf 9372080982320913285148) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114341567) (lf 120956614574106) (lf 17114341567) (lf 17114341567)) (lf 136904835899561) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 9150593959243499175976) (lf 11745435815) (lf 11745435815)) (node (lf 106115557105825) (lf 96767761055776) (lf 106115557105825) (lf 106115557105825)) (lf 8389501035)) (node (node (lf 112160656171140) (lf 13087703092) (lf 112160656171140) (lf 112160656171140)) (node (lf 15906218149) (lf 16577331248) (lf 15906218149) (lf 15906218149)) (node (lf 13893165199) (lf 11812061232) (lf 13893165199) (lf 13893165199)) (lf 16980582645)) (node (node (lf 981871590655615122) (lf 117657945423896) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098981675520925874) (lf 127552476479496) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 121510733455517) (lf 1062971565098647632) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527069)) (node (node (lf 8191210140627843104910) (lf 6346382606463792283672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221912093) (lf 9445723834631716569100) (lf 35738221912093) (lf 35738221912093)) (lf 15772459235) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 89464347790445215167578120) (lf 8264979113515059462196) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1630403) (lf 8560181050895361425440) (lf 1630403) (lf 1630403)) (lf 7449960551)) (node (node (lf 679955) (lf 1008913529116033048) (lf 679955) (lf 679955)) (node (lf 26941189316623) (lf 15839158380) (lf 26941189316623) (lf 26941189316623)) (node (lf 16376365269) (lf 120958896275516) (lf 16376365269) (lf 16376365269)) (lf 2023655)) (node (node (lf 4093911069) (lf 136350046027806) (lf 4093911069) (lf 4093911069)) (node (lf 2023615) (lf 9445795890026731372552) (lf 2023615) (lf 2023615)) (lf 69825364418591) (lf 141304358756543)) (node (node (lf 123705863954589) (lf 900812294920142876) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100906021045) (lf 9530114062) (lf 139100906021045) (lf 139100906021045)) (lf 1099008067021611234) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3424615) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 1035944475950366804) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839325832) (lf 792723701753053220) (lf 127556839325832) (lf 127556839325832)) (lf 7315726417)) (node (node (lf 14429659287) (lf 1144021519279570988) (lf 14429659287) (lf 14429659287)) (node (lf 3288719405) (lf 135805256188008) (lf 3288719405) (lf 3288719405)) (node (lf 6510256153) (lf 14898937936) (lf 6510256153) (lf 6510256153)) (lf 8523833403)) (node (node (lf 121506840682637) (lf 116559910174766) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622761) (lf 8117288045344570212364) (lf 12416622761) (lf 12416622761)) (lf 1843297) (lf 70927023611969)) (node (node (lf 11208532131) (lf 7822230220953321111580) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 90170288537626) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66527500755045) (lf 3522851))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350181) (lf 9530433550) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925339) (lf 90167336108068) (lf 1925339) (lf 1925339)) (lf 2023635)) (node (node (lf 101165808427158) (lf 963886881576763476) (lf 101165808427158) (lf 101165808427158)) (node (lf 434227) (lf 6493992579054663139336) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 140753058660456) (lf 14967070931) (lf 14967070931)) (lf 68726792364093)) (node (node (lf 88521357615255) (lf 16644636792) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 9395896332) (lf 16845856923) (lf 16845856923)) (lf 8657838161) (lf 141304224751809)) (node (node (lf 125905692598437) (lf 8265006123018195828766) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 10335666202) (lf 12819226783) (lf 12819226783)) (lf 1117020816129425576) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 7822230229749414133804) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 103364830920736) (lf 141300197695665) (lf 141300197695665)) (lf 8389500973)) (node (node (lf 1171471) (lf 1638595) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 16577511494) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 999895880608383024) (lf 14430150867) (lf 14430150867)) (lf 16980549861)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 516135) (lf 891787498379329544) (lf 516135) (lf 516135)) (node (lf 139103053717661) (lf 1153049056546455632) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345131228)) (node (node (lf 35736342749213) (lf 8264843990133075312664) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570745373) (lf 84671925010446) (lf 68723570745373) (lf 68723570745373)) (lf 8634112179769926238370) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3244381) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 8265096207105371308084) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504854511682) (lf 87968312852512) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7449927727)) (node (node (lf 945853788618670227) (lf 878296495940796446) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11142112670088899641358) (lf 974958) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609976533143) (lf 12617367612) (lf 122609976533143) (lf 122609976533143)) (lf 141303956283625)) (node (node (lf 51131384602653) (lf 95668786282536) (lf 51131384602653) (lf 51131384602653)) (node (lf 9076653869361316282518) (lf 639588120282644492) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 140202833862875) (lf 1153061708849987774)) (node (node (lf 123705863938201) (lf 6420241642551826022428) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472885) (lf 129751902421006) (lf 139101174472885) (lf 139101174472885)) (lf 1099008067021611172) (lf 3326229))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 1117019164847833190) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 647179) (lf 108862657576996) (lf 647179) (lf 647179)) (lf 8657903665)) (node (node (lf 14429642887) (lf 1116999922052169780) (lf 14429642887) (lf 14429642887)) (node (lf 3288703017) (lf 630578719991365640) (lf 3288703017) (lf 3288703017)) (node (lf 1549304248956256280) (lf 17180917840) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980599003)) (node (node (lf 990879889489084556) (lf 123157785346106) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526425) (lf 8117306059743079727116) (lf 12953526425) (lf 12953526425)) (lf 53332690051105) (lf 8658067553)) (node (node (lf 1859747) (lf 8265096193911231774748) (lf 1859747) (lf 1859747)) (node (lf 8523358271) (lf 8117360110635189665818) (lf 8523358271) (lf 8523358271)) (lf 7047258153) (lf 3309861))) (node (node (node (lf 7379454317793297612932) (lf 3441021) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 10737836064) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480269) (lf 8707863092075386617892) (lf 15906480269) (lf 15906480269)) (lf 1859795)) (node (node (lf 32437673631771) (lf 1035953271707844708) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482931) (lf 738665113061720072) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 990900775847329862) (lf 16846119067) (lf 16846119067)) (lf 141304224768237)) (node (node (lf 88521357582479) (lf 125358553464916) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 129751768203276) (lf 35738222026797) (lf 35738222026797)) (lf 123710025212065) (lf 1157564759124410560)) (node (node (lf 125906229436549) (lf 7822257249148155150376) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738222010401) (lf 999883785980477466) (lf 35738222010401) (lf 35738222010401)) (lf 1117020815994978472) (lf 3473719)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 8265096202707324796972) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545776) (lf 10738073632) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104127590605)) (node (node (lf 81605370723245044522893318) (lf 15302418532) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304812916909) (lf 2023504) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 8191345257408394657840) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 51129505521691) (lf 13423050780) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515687) (lf 1062924286098538504) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 9445777921807710224476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9335178535360133824700)) (node (node (lf 53328528777241) (lf 900818891721572376) (lf 53328528777241) (lf 53328528777241)) (node (lf 95509714816837451367415836) (lf 720654011073822734) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 107598678076773038304280612) (lf 3293453))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 9298167921729048674362) (lf 101716705222821) (lf 101716705222821)) (node (lf 7896134315035445444742) (lf 1062937480372518944) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449976913)) (node (node (lf 10182981046451145162756) (lf 1116999921246863400) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11879702671) (lf 17181892736) (lf 11879702671) (lf 11879702671)) (node (lf 9076798001593970114710) (lf 13288210502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445854497302812360888)) (node (node (lf 51131384569869) (lf 102266124582956) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639541) (lf 693631313797922828) (lf 8120639541) (lf 8120639541)) (lf 140202833862815) (lf 8658083965)) (node (node (lf 1008894837821505688) (lf 7822194192156302082076) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905971885) (lf 8707854072781503954958) (lf 139100905971885) (lf 139100905971885)) (lf 128108608643271) (lf 3277083))) (node (node (node (lf 9740061028098481635332) (lf 3539315) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550791341) (lf 9372081019704308629600) (lf 12550791341) (lf 12550791341)) (node (lf 1679555) (lf 127554355527716) (lf 1679555) (lf 1679555)) (lf 1007715)) (node (node (lf 2214797321) (lf 1008913531800387648) (lf 2214797321) (lf 2214797321)) (node (lf 97318524526761) (lf 8707502788712033533960) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241869851) (lf 14764851292) (lf 6241869851) (lf 6241869851)) (lf 17114816699)) (node (node (lf 1302559) (lf 13423345728) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 8117360102938608271372) (lf 16711622809) (lf 16711622809)) (lf 70925010329681) (lf 8657838145)) (node (node (lf 88253503491431971867082756) (lf 9371954881531346681884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 8560136011600552755226) (lf 8523341871) (lf 8523341871)) (lf 128108608659625) (lf 3457321))) (node (node (node (lf 122891) (lf 3441023) (lf 122891) (lf 122891)) (node (lf 59926403915789) (lf 1112511164489383968) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465167) (lf 103365904662576) (lf 5436465167) (lf 5436465167)) (lf 2007157)) (node (node (lf 85232590957989897477251082) (lf 1135043458626453624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 8560081958509419560968) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 108859033780294) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180221)) (node (node (lf 122608365609119) (lf 139652339056726) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504349) (lf 990868890010124300) (lf 33539064504349) (lf 33539064504349)) (lf 123709958095008) (lf 1157563659344150720)) (node (node (lf 8412526037914533249156) (lf 1026930677478359080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862469153) (lf 1153006175592775706) (lf 70922862469153) (lf 70922862469153)) (lf 8255299691) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p25425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1c6a64e6386321fd443487e30571396e0168e5a9cc311d40a78e5f806e023a3cac8090f2939760a2871c9cb7038c030407b849e01e603c801300f5396637785069caf010c6ef4203808638e20fdc203002e07ea72ac6970e3d38be0c083369bfb13a433e4c199c5e37f2128c251066d1fe618c88110ff11eee43787ba978b0d5420e46b78d6e1dfa5a4cbc516922cec08f8b68978b2f1408d813517b92f1660c81291789394e3c68e5190de1e62727c43108e139360168d589c97010c724c02d1c7134d617c8d349c8f006c0514e458dba1cd2130c26108e1390e16383369c831e34030437185f20fac1b84b39967204cc08e813716812ce6720813f02562ce2720cb4f024e2f2a71fc96712c21d1c4b14e3d85f20dc225dc6b1097538ee3e581a28f731ee405f886d0f5d38e607280609c6f0a3471ac1d104d1213e434884e9c6704e409e8b7e9c63125c33e485d90ba1982423c01d03f91f0e42387c29c5f12042418d109c5b128c2824dc9819a3722715c55d1a9138a641a88289c4f0d5c712c41d065a03c2711c78d0f6321bc3d8478f90c21e3c0334e2181b6071270fc32d083938763ce87cb0351386e07080be8f6721843d94e1981c6019e01680669c2f07440ff4e15886618242384e138c1219f2708c1a31c1f1ee443687c49b7b139c6de47cd90121f326d1c6b11b4538361fc81a69bfb37f4681c47d08f6340a705c4f3022137de01d8df69c1310cc33e4e07851a282a702c1d103f137fe0a08dff011d200e43788029c070d5c20e4e018aaa141a6ffc461021d37f667c848719fd37ee00a81129be711bc1354da9807607446f9480590b220123d0c8090f41115e00e80a488a7115c2298da89bf3012c0524df7851a02523e5c8590f9520d643788349beb37a400980a29be70a340fc4df189ce15226f7c1370a0d37b602580a29bd713cc0874de988ea053c0474de78056021a6f2c6b10d5a15326f1c6b10d5a150a33cc1d1004d0c9e19386790b8937860a881c69bbf00ac0314ddd86d204423dfc11b1b9602b46d3470790b21efa37dc6fb0e0e19f26edc6930e4137660be80a29baf0a2c6eac1d103f9106614b82e2881b103420c83369ba70bf417d80269ba311ec23e8ce69a3715945d847e790861f9a685c17d0a89341e417883b092a114c28245678ace341c2ac85651a35341e2b38d0b0aa2344a2b3c55b0ade159c6834dcf802a373623b80949acf11cc6b34dcb80fa00c409680849b9301d4039835b01dd215e0bb817b066d152e42188568a8f152c23385469b8f11a423785449b8b034c25c47f18d5a0fb43f847358d5a1cd26e1c6c90d4a1cfc31c87269b830bdc1a8830e9b7f01843d1c7a310da1e2a6dec5770a3d2096412845a9b77021c6dcc4951b6f1e84404882e9b6b0f9c20f4db380c621ee430878e8d8b1aac36247fd8ffa21ea42ac86f10a9355e3558d5686bf0d7c6ab436585e203dc1b24db185e20d926d7c87d10f536b6355835d0d7d36ae271816901f936a605680fc9b4f03f46d2cd3d0f2d368e24b84ba9b43205c43087a6901f203c40888788fd721a43f547fb90fa1fea2e3c2110b8d367e2d0867c9b071aac1ae8d829b3b1aac6c14d4d845a0c646a687d88fdf04f45a047878f0e1fba6cdc6ad0da61cc26ccc125178d365e17b83b7069a1a6c18747fd90fa218a3c2c7850ffa0d8a3efc85b0fbd3656406886790d2219a6c9c6970e350c4e17b83129b231f7c42d886a8fd30bdc1a6830e831f1fa4432418b83160cb40c74d8f824a2ce26c6c1a51b171e6443787c69b131a6c38d4d878f0e203a6c2c6ab0d2a0d4c35f47e990ea1fa23f8c6df0e691e263c487f106311f7643487dc909b21f44264d838d1e1afa6c0c69f062135fe35683f10e6d35f617c86ad0dbe19f2186c2f706190c4617b83109af71b341b1c2f106c535e636987329aef181c505c1d104c9281e0e7821a8f6b21643da4721892e12aa38ec4ed021d0c2e17b830a8b6f1c84332871c8b631aac3488a0a8b2b0f4c20183191a9a202a213c6ab140d085635782150b2a1712079c5b10cce16da076c0f3064203b2211c427063a108a6bac7090efe14641ae86930d85096618e832b04b1105e20b840b066d35ce15384770076024212dc35504b6283e195841e8cd30d643624441885e1102257c6ab06ba1b12254c4a90cd212ba506c6650cea129a3f2c2990121097642d87e484af095c18f825c94170d743614a0986be1b12503c35f0d8528165028a0d141e13045044a05940a282c2618a06940b131c2668a049ae308642c685c49adf1a4435e4d6d8146029403a807301aa0fbc1ad8d369ad71e7441cc859107135a6017822900c5359e30384709acb075c33e4d63852a189a3ebc8430fad3586277867c9abf01246aec2b11aa934e60198d39010f01f40434d5b8446356602180629aaf1a3c3604d5580fe026a6a9c2891281354615f80a49a9f007400b824f00e9204e43688129a9b21f43f84d4b848201d26a4c0df0349351e024809a9a8b092403a4a1d8b7628726a1c7971a8321b43d14d3f81ce0cda69ec86d0f7134ee3dd886f0f4934e60f087d38f3621843e94d378d5e084419b4d3587da1b7c1b8419d87aa06742014d338d5a34c610c85c88b3f08442e245878b9a161c2cf4d2f819e12e2696c24d04760cda695c33b06ea1002694c5870b79) (q (ReplayFast.packedGroup 6 0x3b1e2ab8ec69edf001c05f4ea18406010c2408ea09ea300ac7a882029edb07ac0134f6b82c6138c3df4661900219827b4c1631ecf138c07e4f65825a3bde77b8e389cff120c73f4e2f830638ba7b1c4df02c203f47b0ce0f03493abe26f81611d5e03f23c4c7890fb208c212ec25d0571386e2518e1a9ebf3d5c0d28f5d8f961ea27adc05b066d3d5e2448f5688a7058422980989eb302b405f4f5782ce02627aac049090a058408d8d438132350c0424e7b83a239ea7a9c2291ab13d463c68f4f9ca2372a7a6c3e905913d2623b8f489e9711dc153803b01293d2614a80949e8f11dc15080929e8b1ed43ce4f4384e2021a2cbc1d70b2d3c4e34a8f12909305a44244eb780723ada7a0c695061d3cfe15d82649e7b12240b4809c9e771b641b84f3982fa12446f64f378af6147a79ace51010d3cce3028f318c0619f2797c4730c4d3cb63038f2b9aee074413483e905920c7c1078f229e531a7c1894f27815a04843944f2583ae16ca791c1f903fa16b41874f218e1218a278fc817106d3c766fe867d0c0a11c278dc4f706de044a78cc2890c4d3c5e74c87a300bd3c562d484730536090c31685f703f61c3c3848f1386a61b02788c02103f93c3e7608d549deb09c41118ef51cad3c361a9830e9e1735047608d469e1336846a34f07851e07f2782c4eb09da38f2781cde71ca6377a780c6070512099269cc0091a713bfe3cd887b1c311e6602087989dfb13d433e4efb88e6188c727c70f0dfa37f4727867c9df304847514799805604ec071879901093bde72980849deb394c6f34ef388ee00dc778c29501213bbe41f85329ddb0a2412782e69dd739440454ee990d201c2773c7030cf93b9623987090c453b8e3d28e5101113b861a786a1061d3b7e39c877a9dbb1e5c0454edb87da1b7c39c4d9f8b4e367a76cc58d0b893b5e22e84690c4d3b560518053066d3b4e24b84b89da338f436c86289d33122c74c4db39b661e9a767c70708b53b3615f8d769d970d3c1874ec989be0402763c4db0a0934fe0748d3e9d53136c7544ec58f420212761c5a90c4d3b061568d769d7f0fa471e4e978a66210440c4d65820e13d427b8d6504d105e620d857905d20bb415e886901ce05e474b4ebd9ca2021275dc8130f153ae601d829901193ade12480709d6b02b409280fc9d671b841b84eb19a820262757c7070f520262756c223005e3aae02080e300bd3aa62a885049d4f34ec04f4ea58f4a1eec751c0ad01f93a86259878b102610e274fc45d011d3a6e01d8e9a9d3b39940384e9b851a023274cc0411ab93a5e20d81c49d2b19d425d4e93849e0baa748c4df01fd3a3e22c85069d1b005c1324e859a7a137c74280fc9d1704ec0444e898f9e21fa743cd3d09be0404742c00f0fe53a0e26f8e81815a040273fc5bb0609371601c824100e1032620480c89b5700ac0424da789c621226bac2bb066d35b602080989a9b09e46f34d2b80820182694c0411aa9340e23482648153123c02b80a8983300c4043487d809221d6259843890e70ac46a3486f82d21ca4436c007013121a611c824b066d2186024843890bf123c02b80a290bb01043cb8d411aa919e6028842f0cf1216e0158d4c90a711cc6ba484b809635b23dfc0810f7d21260188da690870a0c73f4729810236aa393c6a109551ad63538d288b7b1a9c2de46a38d461ad2352c6a50e5110ee352872681f7020407d41018102040207fc08101fd10de2148436860b10a421d40fd810203f204ec07f01390bbe1778304813f01fc04f409980fe026221cc429087120461e88d2a810b01f4042408980fa0222045c07d0115202660c84791a05073640881cc9003204440047cf90d21f3a3e0c8090f811ede40487b68f5b20243d647f590de1fd2008c86f00211f4643787d0907b216c425483190ea2172411c87510e5208643a88488fc321f43f048079086201a40fc8611061205e43088168fe721b43f9478190da1e0240ec86d1079198642f86608c03214c300445b9046116a3fbc82108b51fd640f845a8fe7207422d43198fee0c623e7c7f506311e0e3f98318839b1f3c0e640118f0600423c0c7810021351e242807f1a8d0d7e355835e9b870f7c6e145c78d5e171a6bcc49b1b8935c63568d7894131aac5044d6f8d5635ba334c6ab0cd134c63578d70888b10bc222443d885e10f2398c6ad0e611ce635687388e671ab4399449d88621272361c6ab0d851afe35586be8d7b1aac35e47378d5a1cda05bc2fd016d1b0635586c0861f0bdc1874d2f8d5e34c22e4c6af0b91170e35785c28b3f1abc2cf45c58d5e1712221c42f088510fe217843e8b2f10cc2cb46718d6234ba25fc6b1097d12e635884b8897b1ac425e43278ce20c9a6bbc28f1aed16c62f385b09cff0afc0b880a708d2282a42cc057091e3542420c8591081369e03e8121015a369c0454e7d8506282a73dc28303f939e60fc869f0fd1390604387998f3221bc7204dfd89d637f233cc0390cf139de22e84670a3539d60b8871d0386006c0588409082a0284739c2c1066d39c614182bf03a2098c50584690c160dc40534d0b8922139c2bb8d0a9cdf11d473340c9882a399204dc04900fe10a43c687a5102a01840318099013610e406483dd040e3532736c6d904d139960268e649cd711d4734c14f1ccf0a1c0494e65809e0cda6a6cddf00c2) (ReplayFast.packedGroup 6 0x428e00e821508813d4e0178f52a14300e473d509f80a2110284ec58d0b853aee75d8064a137098c0108112a13320ac43d8e48a12f11740485095822a00841314d598086356475d8e7ea127012c125823910ae0282848cff70f4937862078de0a11f053414e808ca11b11d40a48e5ea11715e467940fd800e03f2844c0b102de043a843c34f061542160a6808c9c1b04dc7065083846e073c0fc5081825203f283fcd6b011141f612082eca0f70a943039064a0f316b42d2867ca0ef1244051482188c220823fcc2f107b21fe283ac35101e141ce1b48266a0e315c4072904c9f3f0a3c71a4e8d857e3a340488013002e340c0524e8d857e11742318e8d1f3d41be14384770c0e024400b8ed184ca09a415e8ed09f3711dc15480929d2f21f40248f9b103510e602184b31d2e10e2836c4df023e03f2835c1370aae136c72c50699b9237b2833c56f092941960e8836904d10c160218304a0c709e40435061822e02120e2c0a3038a014c02a840ca0bf16a4312505d81ca2662762c5071d8a20ea82dc4f3096a02d424e505982fa217a82bcda501093d6e385862480b301647ad5055860609bc4dc486f824e21ba70bce17055520b64168494a0a736e404250518082396a4c8c3031321413e02b848f087d10861ab84208977033c25d504d808211fc825cfd300c139060208e40a09324942668922a08f11e4822c571092921862428860a08711fc24a478f8f1e1e6a820c1691ad940fe09c903d84f6022a818c475029e024a7d4c3f30e6d16765d18bb70b3a2ed252bc47502a6025225cc4bb1f5212e2516c1cf08d600e40278026871f0e3c1c88383145926ee4dd837913720dd44de437993760de41bf8a129433295c50185d114012846020850300c5148e23d8522820302b40189031020126ee4dd8a11071628625b1cc5316c51ade38286b6a07705441e54e418056390281cc0cd032140de23f8dbf808236fc6aa4f3d82a21c3428e486f9a7a3504244886e8e0f1c1c4164dfd8b4237f2394cf3d0e521e940018eeaa06b034c01350338086396a818c7070f3a022a640c6a106213116140827f1889314e6298c8104f63132629c27504e2314a5acc26f16b140be0688026a05b1a4c361459585a2081c2ca502b88fe0272814c049090a027a813cccf02d22eba7cac6871f291e1e3c38878a04b1fec4384a578bb6174c52b502388de118404a801704d1408609380888e533cf469d872894ab40842eb85db14a9408650185d513fd407e251901a9d6301047588796a03b050c800501b82763fd46b58504a03336e46e5501789b611ec3fa47e18a9e14723ecc7e10fb1405602483048a47156424a451d8a3a118429150138aca1252229c11908a540461b6836f0e65403e01b862ca01b1c9429a500b89e605d42a24ee99a7e3ba275ac4df1d69402614a90078c0e09a2802c4a31d51400e01580411a5202646ef806107ba031c166820710b51eae3cf87ab010e000404c500188c611841b48fff82263ff601082689ff712547fcc8291fef39447fac0311fe704ec0424ff1808610e274fc0371d3e37e27c3c369022518b623b8f868c4b1894231862c8daf08642e24213804e374c10983368dab1b5436b84709fdf0f7c21d4e3d87c238f27f6c057091e02927f5c3c11b813fa608183708e6b1b4c39a4e0189b638027f3c03304fe021a738cfbb1a8d210e4218e7094170a0c0e8846f09da13ac5058269057a38f27d9c1351f663eda7f2c3f30e713f8e37286289fc3052404947e580761f922a1c4691b8e150c1f987329ceb051473a4fb189ce3ec2410c46f0c4d1f6e2c388210fb53f7e3518d9508013f767ec8db71f6d3f6e3d08d069fb300ac7ebc13501093f5643d82029fa73ebc24a4fd1829e3d1a281ceb10f15116e22d88390a053f3e35585ee9e6318b431386d51e613f360188121015a02143cb879b10261ecc7e54fc3828a3f0a7e5c4391efe132405f4dd9892237627e4c17d03853f1e384857b0a3e11bc3114fc588363f0e0ba81c29f8339447e0882909293f0602187970f36204c43d8439099201827dfc0e3017d3ef620d82ec9f771eb44174fb982c202627dbc56b09293ebe3ca882e9f5b11e47d74f6580563d9279ac47900563cd47d64fb5902e20aa7d9cdb701093eb6021878d102a3eb2714ce290a153ec624885449f5f010c04287970f36204c43d8fad860a174c72b4fab89be1fd27d4c48d08813e9e6a08f9c9f331a7c7cc4fa58db238f2778c4771de13e8e10e82e69f3f0a1c7cf4e739ce63e860c380a29f3f0afc04880a508c600741324f9d8092121404c47f7902e1fda7cdc7ad1ead3e660fa830c9f2f0ac404e484b891e0144220884b087d35762458d5c8dd31ba42b6850a9f2b0cfc3514f93806e3dea7c7cf8f017d3e4628f851b0d321b5433e4f8f800e018236fc0ad1ed10fb636f83ed0e653e361fa82ea9f1712440c28dec9f13208c3794f87854202427afc1670aae3d7a7c2c043005a39fc75d8e389f0720e422d4f819d8e3d5c3d6883a88a700b40208e390f1a1e2c3dd8d4108a53bbe3dd8eee9b9337240394f7f898210e27bec28701293dee14380908f7b205c3de42518096354211ec23d04a13de615f8eec9eef139c6b34e73814639cc0524f758f6e20ea783c1d11e0d390e1628e429ee713140d24e7387de39ca7b8c49b0975))) (q (q (ReplayFast.packedGroup 6 0x4528d9c12f0351408e1b4828b04c51ee606f86df023202b43dc4dfb85220da40a39001204637ec04a51b189da04428cdc081233506361b483ca82130fac084818ca35f04cc0d351ad87fa069a8d5c04b0072374a5e5c121025a04ec5e54f6d83ee3db27d0c1fb1b2e0bb2788c0151e21014e0298fa0a35310bc2268896a05f103c1e74fcf88c211bc314467b8d5e1ac402b84448ce30a6c2d482431f9e07ec17b902e85870b0c0bd80a080db3fb416182c120b2123c02b806d088e110421f80790d5e19c433d8d3ea34f19143248d1ea05f3b5c81782c105863b548bec415049a0bb2817c0a5014e0b9c029817b1a593c6614f87150c4934de3038f18864f1abc222406d9fda0b0c42f848f0096093c125902f00da110421f832701aa34da817c24b049e3fb416182c110be123c217804b1ba6212c8be84450d5e085481751a5889201d28d1c29f21e53c762398f1c9d8f04d476351a188e6188c2378518a2f711748bd519f89063fc28cec47b2337138c3f9519981be392400380bca32f137c26d8bf6a32b181c15f8266a327181c15f9072a3230bf417c8112a31f181c311518d892206140514805811620141cc518b848a01c277ec4f71df93afe1348ebf04c946260908084a2c3181c8b05187804204328c2c49102fa029a8c1c019004a07e2183c30703f5460634f830ca2ff199433985b29dab215c76a517d8d62035419b4fcf8d5e3f3a792c60704d23e7c792515188e61c540a88dbc81f7048407d502f809621a4036902ea1031a5c2d9459586821652757c11f1d5d35962378d649ec7047c7b14e8781023a1a742c0811d091fc66cd87f09fbf0b6c7ef4e978252420221cc48108710e3e2428e9686f30e3c1bc4fc788f23eda424c4e31091040609081009f5b11cc7e3433f80563eb20e9c29b03a5063e19f818ea1cf15e4873510d8ea2443243ec48510f940861409020988b09e46224ec385363b0a0e6c2f303994536147914ca22b0a4c8a850e588ee4392210c3e50841442e2e69114a1ff0cfc88550838072420a80ac485202943061ed90fea0cb0a2c8324f3d8af63cf2741c1251d053fae23a90c08fd30ed43f44f9f8c0e3e7a2cbc6090b2d32061a88c809b471a6c7f540cf819e368a6bcc6b11af145ee2348628a2f31c944c6c98b12ce1d544c650f388e643ca8bbc40f05d945d61918f2283a7093c01c85a903f607f40e781d30c4a1c248bb801d22e945de22385c91e2617ba8bac07706be17da8b9c48d085e3dda8b8c4ed028a147a0d9c1b31cb945be1f182c8a2db20a48b5c571208545a638a9156a2cf11cc38a91658c0e18a2299c4db0a65458e0af8114a2c30da47fe810ca2bf1e5c40e8534a2bb18e429a515b8d3e16ba178c2f505e23b22882c0392209177e0b98409038516362c685df0b3d456623c8304a2af13b40a58520a2a705d48a95155850a0d9c15e8262a2a713cc0a1810ea2a3181c1b38266a1cb0aa40484d5f809212148728d5e9a9700e46a5514f8c0e35dc1f48f9ea29b00e412481d10b5207f28a5c47f20251c1e89f87070dbd452601b82870119451e08784670145451614a9030a28711ec2a98494a283181c797513f88f6448a89ec0411ead44ee14d86071d8538262188e088dbf046436f51399a0e1e543db8f8ea26f037c7acc1191eb144d634986bca26711e40158fc1010d3e8e1568fa2a26339fc897c81b0f2a396a896c87b1056404a895c04310e944a63cb881310e9449e282847b105b20e44164fdb8aca3fd409d84a31fb5449630382649d6701047b2410b82163aca891c5610929448623f8fb6a23f122404c50c78082431c6ae511d84e2022a210c1b10841446e24685c2831f442c0c78f9490eb120443a47f18e6e1fc41f383ca8deb1b3437a51198d121b3430986f2969304840928b8c96732ce45a451178d42370288ac20d0c6e1ad2889c6830bb244461a486a2a21f1fec6bd4fdf8682176c343875d1fbd443634085db0d45442e34382eea2131a6c18651078ede0d646ab5105848207f2758c47f1d6236aa881cdaf08751f4e3e981e4a103137c8408da501114406386851ea1ff1b3c35250fd869e1a7c0f88310a1f70ab417250f98d2a0d4c36150f786a61a541864805900a1e723f4c6a10fd143d63858628a1e71c5431450f1885e10c425d50ef913a009a6dac3590ed236d2712c357036a38926ffc171028237fc047801b08ba028a876c6b3130143ae1ab80eea1d31a4c21350e78e5e05fc2a450e59b4239fa257ca09095e01e2871c7ad108943860b0811b013a1e9472887bb010a000c07d50df80720c1c12281f8a1bb00dc84250db996a09d45bb50d98522295a860c1532181435e0a48094a1ab09d409f80889e8700cc7a14a078b82281a7c3c4ed1f0d434e389867c9b6736cc74c50d1823602126eec4ed02963772867c3371c860d9c13150cd80ae009a865c1390115432609c8cb4a18f1e9c862c87b1cb541062449040a1870a4404950c180760a8c04a50bf8262352285ec35b01e20cc412950bb86a20c2a85cc0e1034942de0288074a16b0db413150b3809239fa74fc04b1d3e06ac05050b188ea3e4a857c46304d142b61438916949b15942518a4c9d1b0a1c74650ab808a059404c50a98d2a3702281c50300c107060af80db0381429e0208e489e9f3d3c41450a58e4a25ca423c013108d) (ReplayFast.packedGroup 6 0x69c4348f8c938721645b78c1f00da20c46698cbf057e012c0528491199e0284096815f19a216ec6d38be5051246548ab8103042a270a74fc46908ba3c8243ac85918ad20c6036859b8c7e138631d8cd0894b34fc1608e9e80db3a3403640af806a04bc18180bc80db02bc03692730c7e1292057c06d015e135631f8b6e815f01b484b927b18b2307c0578cad24d21044252c63d19ad02be070827f025a022c3cd881f0f661e5c409879f0fae012c54c8a9d00fa18f418180bd018a0034003800f015a02bc25287d303be2f942cd918d199e121c2ae84e110622194889887509aa47e465f527b8c7e01b293cc28104fe3142036c04b212e093c93c8f3900da20247bc8cd318c22ddc6728cc724ce01c400a927b196a103c905527b885212cc03e827b0272022c3cb879d102620e421b900519ba18bc8f0919d17d9499e02582c31a7e0b0493352799ef2334c6138b7724ef11f480c52758606079284bc031006a2d5280cc57120311f4e09c83030fa6022a19ac239049600dc02582c306520cd48498ed505be425a029c49100a549ce15f923284a3124412851f9891e111c25891f8a2af0afc78050818866117c23686292102189a301d1570d3a180a938c7250ac649be3dd883f0a6949b60ae810e9b93012c15f8f791e02028422480171b9149ae85d80788c0718a431286030b652f760908bdca4d3093c905c2bf241532f609d8cbca40b01ac9025267809602840d882eaa4cb106c2bd81c6a47746048848624a3ef36041e350d3853e48ea3a4c29f0e9103ee05680fa9a0709b40258075002e094415f8d029837005c78047018e2a47da336c70121a517ce35586af0cc619b42f94bc9825a04845e44be1850a0992051d17b01452f3660d8be102662f3273cc2410072074473c90a0a4c702ac8a952619b8207e285ac48b0a0508d611f8235066d41b615e90b490db0584436906ca49740749258626a4bf0544207829f0e2a0f3c78c90fd22ed4836198831f01dd29663a88a589f430a6c7d04217816a044a109c213042e0cda7d0c2430b523e8482f509b83f63c44410920ca0770da484d4e1386d2045265ec13919791c4e276815106d240ec08987010e26008405a8e1304d1492e303924aa433057c90c525d9cda3afa92dc6250c4e0bb41738603220e34bc2f752598d1e1c6a92bc2890c514956127829f22ed38063758e009f8311e47e0525388360a241765251853e3d6a927c46f0a4149362e485eea4970da431487111e4945b6223843ea08b39444149044a22b39448b6419f857a44520ccc199033e140a924c82109ea367a923c6f70cf949162398d369f471c54239862a9d573aac7d18d28a4870ab4173466f8cde129a920c6072345403624584e302d2403291fc6f90ef548f635786ab0be948ee20882eca47310449144405857a101417152378a2612a28a3c21d05d93e1e0a58f86a087351c31b90149ca70bdc8a3419b810e394441487971a8211fc7298d6d0336410a91ac8130f2d362e08d81a51b1602128ccc2bf015138fe09691988e9f1044172419588fe20a4413882b1ca2350443d8dab1ada0654695474988220ba2391c7231c7e1d243a78980a467106c749523190263fc2917d1ed104d48b617c82fb04d548ae09f812717e948a612182eca44f106c1745225881e10628c2c2bf2309488e421840f057e0b8a909c285242517ce2da85f29b831a7c6e04ecf80fa138c7678f26a443090c01c90b6a43f0144221521d8b46165a90dc3af04d1165e2df8596a14309048505219855a40a290bc059096e111290ac23524270aec1715211827232b2281c0410a05483e413882b1a8221ec801520d875e044a905c28505c5482633a84aa9ca7379c7298d2aa3f7103c8fd52078d561ab43be52059ba634fa901c17502860da470542b3891601043cb879b1a8221ec04c8d5505660182066c1c7019a070a900cefd022947fe22e8544a16f111c85b51fd9a7e3a728fdc29705d9216e2d5869b03f50ace06383dd0566216a8fcc057087d47de276814b0a3d47d61fa81a8a3e713247f84edd824247b476e4f7389823dca8f8c5771be1306e093811b183546c60a291b0a33712048cd5057845635627b4c11b20ae3da22ffc3ff035113862ff84e10fe53da608d8f68a3df18c429847fd8ffa10ea8f4c17123d1451e1a683369a8b00e46a242a380760a8a6ffd1471bfd47b6243919aa3d7038c09280bea3d341941b4814308de04428f3c15f10bd451e009801502e205048a351e59f6a21d2842cd3f047a01c2151c2a3210905ee35886ad0a8d05de247844110be17040bd8177047a34fc03c51e38dde04ac28351e182e239728efc69f061d477688b830f0d3614728edc70d0efd462e01c80e9231547661f1841e8f0b0fec61c47838f0a1e0a708c1631c221b7a2eec43f0bba11128ebc5f909061fca8eac0e12365474e1f38736a3a33f4c10151cf88a211028e0c47b238147362318e069bab00ec1468dd4a3970f941dc841ca39302c401351c7863a03ba8e2c7b30179470e1228237066d47062fc919a8213033419b40d1814a11942348491004e09ac05080d1021146fe01081f8a37b06146ee467b891e19ea8ddc3030731391e24881851c8e0452751c1191d45141626f8504a373003406151b7829237da282c11f0a09435e23a90d6a047074481151b58162)) (q (ReplayFast.packedGroup 6 0x49459d453d8ca232e21b1c6cf06c514de29e853708e117fe01c81fd069e470c73291c88adb04a4042419b824e09d4045419580560654136819a893715b42ff40b78936034c05b511f8082447a93ed23915350bee17d82f90506098a93dc0c3099e02f293ac057091e110255ac14d1e952abe5578fe9156a2a2a939c29b048616a40fd527189561462937c14d1f35433617d82fd085e43324e3c145138d49a601680e3206d499e4b6863512e5496e15283c6a47f1ce43ba52399d562ad63268ab4a3f30a4c803c2fb05f2401a8c8c3f91125426604884631c6d402617d82f920113aae84c9190832b11fc01581951d5612540cc8daaa32700ac0cd5191955e18fc55a518d806a49d2862d053104e4482307c83508fe01fc2b5811f09be1fd43078506a1333fa454550539a8234f44364fa79f4e1e5a7f4c2fb05f20a248034eab805611fc3cb879b1a8221ec7554f3188f247e26dcc5711b713bde0158f690236001c77b4f1d8062414a6dccdb91b553bbe23c804321323eda723c02d20e138fe2798e469c5f43144154e2b8d1a1bd26e9c2a91b99281e0568eae938f13b48c843c1853e090c2d4905f078207ea4dbc4731e621c3c31247d98b4e3c7226ac4b7096a16fc2e084d48b271f2c715450b826e142a270c77f0ef61aec397833689ab105c2ba86b70cfa1cac91f43718b26171219cc79d0f9606940af9198807b18fc27080d1197e01b4584803d16dd0ade15f80a9850a3bba01ec06d015200f402b82b7025a316466680df04fe03b425484a3181a2654667918d02ad0ade21780571ba619ec03682b701be04b46e587971a7a03b419c8be50dbe333c31e8cd70aea464c35d84d48673052c48142b7805632b490880850f3621ec3d98c59060638fa054c06d16122dbc15b80d1197e0a5c12180df025a372c15f879d0e9e02a43e58cd702be15cc0d242b7995a0adc1408b6e86130c242d581fa856f090c656812f01a20b2c15f81d11cfa0a0c131860b197e02a41b882f903b2172c04b867b00ae02a45038fe9030a38bc76d8339135a26dc4e3820707be0adc3ec822ca44700cc7d94dfd8b4e37f28eec11b17cd46562338520908b090c2d4925a81a33a34068884516dd39ce1a891dc908b03440368b091ea2034460f44d5892239ca068c06d108a46540688ad51f0a2dd2068c84501a2120e0368ad481a3465442280d1090613545bb44838086120c14d905f1c9221ec4158fb70c922dc43848b7a908b21148ca51f9805647428edc297247146568ca8ecd01a1467e38491a0a32710448ed49b986060a244dc470188e61c02891cfc1010d425e38486249eef058c36f84e324dd3a862488f768587158416148458906406222bc36920e6098c23484568c5f0d8408a40d180da03445788c091ea22d52068d097090601b48c991f9008603443178b4b01be018443d882b1f6e2dc43248b7b1696037c21a80ed089615c475089a70aea2dca317d097090610a403e9223224630847fa87971ca2204c4148305233e12548a1862f0962153c61187f30922136426f88450a89448e23991232483490460b5223890647462b891d0a3f3120c0368b0915d6406456a519d8c922c528c9d193183e465631f8c26a32701b48c984d51ea22dda26acf5109a9464e588863f161144fe24184b322561c9440c88410a61448e13d91571a6e07242cc87d281a33a340368b6f01a2307a6acc02f1ab1424e14f91929ab308a46ac50458852136c3fbc7f722553aee14290729cff010c1148ebb1cfd40ee1a4822c9ef304f4285c6ef0a153bbe276814b20753a2625484a312192aa634d8312908b06145e340d19ea22c22036c06d04820344418c28324450fde7998fa284a30fdc74440d180da00e402582bf03a20342036c06d157201b4418825100da2a7c5428eef1e722aa433d8a970852012c15f8f7901422ac40b8884514e509460368a7b04a220c67468a6c84a301b44188251155120c60368a9f0cf62a5c2418a8510623bbe3228aac906300cc89188291ca2021c13f8f79156101b60368ab51061372672888290a4520c6418806d1b4f21646644d0389c63bbc77c4c2f9b9639444149046981b04ec74588759ad64012418c06d10623a345bc483180da318c21a8cd510ea30a4606827f19e23de44184c0d90ea30a479c8ce700960afc050815f02e2369c5f748759b963944414913f04a2339a036c06d15360be431f84a5155d211601a85f904fe3b72252c28923290cd609381808587138c0b1811b00fa121c7b48085001e1e5c40e919d0c6214d20c0c033207901b60258181058601b401b8335094a01c219ac04b05860cd4434406d83023ce4036804b108a216415f8449198602848498b6d1a06057c0b88da717c521160c0806d086a20c615f90930892499c03c47c18c5e10da0c0ce8d030201b40c18b6e8e931f044224181830221d40c0806d09061d243228c0c8e9331640c0cc2f0302191442c8cbe830330bc3228483030209ec1368831009632b415f80a5014211a4248815f19a6333c60f90730e922f9466b86df09c649c2617c06d1b92334423e8859203230ba6e4c83100da10d46e48cea9f1b3a144194c0da03230324e1d045010d06064e1806d0302060e3228b748303270c03682bf0c8a012c050815f014a12446128ce3025a372c2b08da70f3a2fac3e581830302) (ReplayFast.packedGroup 6 0x98c490466394022e2c88b8663084606ec0da89211e264122131c4cd124907b63a9874113c9079e0f381ed04c5198e17b8663065e10345a24c01804209aa500c351167628025eec45d2329294e5298cb49403045c33183e517ba17fc500810d022200846f94a01822e39cc85d87ef12ff00ec84c4933822e280486d4929827231fa297c4cd131114ae297852b126614a4494452b8a5614b44bf466386a2198a5eec35107c6198e3318e52979b0d4459d49e78e8e279a4eec9db13ba1cf44ef4b8b86a203c41a8830f0d3e428485d4b6b80da2ed25a1cb4316d604ac5c54b3b837603ba0fec1cf03f9198e331830e94a72f3452947ef8fde2cec09d8bdc96771fbc59d49e1824e04fc600497d88c6493a49fc91712360e144934383927e25741c1894a927f0e5c1c3893e8a5f26144be852f125514f665a853d195926d635586ad0ee926ce4da85db0ba226ca4dac9b50ba62782977c6ad07ce394a5a2c35101dd294e5a2811d16a11fbe09c81230fdd17fe2ff90ba9403140427f897493ff28044ff85d314a527fe4ff8a018b9a175c50045ff86a20f842ff841d03a20a0c97749d185021bbc4e842c1805636ea02ac05505820282978d0db124613ec49050db924e25ec27e8982900b04ec09c8cae8bff17fc0dd81b505060a3c1368e9b1ce60d841fa82ff1c7a2ddc01888049c7b32f4647863f190932f632989c58c823352402ccb5197a20122ffc3e106a20c3c33286631c7a1a7c0e882f7138a008c2ff80f0945b436c13b827916cd27160d881b506a20c3c1f086631ca6199471e810f145a03c24e0c9c1138a13ec4df52ef86a20c3c075869f220947ae01684a323d54bb609d833e9b4b138c6d252eb88fe40626c5c02b1b154ba63d487cb217d45760b384db08fe15ac3d2883f22ba02728f2cfcd23c913d6303828f1f3e074431386290b5a169492e86d91c1219f427a84709d5f1af46b7868f0c45183e23f81611d5e0264007860f0f494b9e01b8090a5cb059c76952cb83da4b2a971c6830baa1a8a84cc28d21314b8636d8730a5bf083c1644f898af61c2428e4e298ad638a47db43bd8a2a0ef42db46878d0e3e547c48864a48f181c13345a18b423ccc38185a70c49168631386290b4e16849234a45805e017a370c6e11d7d28e651c83751489272e1ac86c290ab20d442a89caa08b120482245e38bc6171a96ec32b063a094a862c47f21893af675e92828b27164c3ce52db87ca107a96cc1691a0534ee7938d3b20814b5e8958f1f20094b1605684df005a4b12709c15f1c254b5601691d0a27304c489c52d382ce3ea2336c6090cd94b460708f58a59f008408a51198f3621ec7c7c7b31f1d203e3ac837b0802203c88c52cda04a36c2965c34f22114b261ec8d7aa5531d846cd5215880236547ca51cb88ee4aa26adc02f1ab5466e111822b18bd3d860b18f609e6f11cc79b4e2b870238aa8c4c031231145860c980d0880b0a14202510d85064852866c429233506b60d691ca8f7300b43dc484b852645821edd0cd10950d8e1ed83628613091c1844f718536417a561c349221914ee06a853a81a7034c7b84a7da47229f2242caaf1585026e242809a90a7481c4294f8f805a3e3a7c8c46f1f213dbe3cd887b0f663dbc02f4ee183fa3b8410052c7895205744904e7f805e39fa962c4a31c5a3dd48f54e2d8aca38b2961c17110bd4b060168565209b038c82652bf8f16396a95ec02b1f8236aa8e8c47923a14aee0a091489f6b11fc7da52318902138c8c48da50f2e14ac9184ef98902010c2ac8ef8a573122403f8d410fe6002c7ab4f618dbe158408c80df1ec1475e21491d6a56f04a424581611d0a1e5c7eb800100063aba6dbcdb722954ad61448607256711cc79052b19aba00040038e1b8262386a6a2c0511a891f662d087d8a55f0a5431552ad8e123f3c79b504b8ad600b406f904a9c0f0ab470352ab80563f02954c2950c0e02442388017021609a2825c479209544e6016856501c644e2953c3ff19714a9623486229f2f0d847cf4ed389163e5a71dce3b0f510d5e0df8357038514ee29d8ed29c6b0a2c71a49479296184c4a352a3827e0602950c4a3190d4a7e5e98c8902d22e9a629c015003601d2622cc4518a54a761f79038a537007400b8074a53309c413c8c72949326343a2874d0e7e292294bc2e106aa4762947cb6d00922cc285cc477251d3ea62ae90b890eb3fd409d88749f03158c392892b1f5226121b8c043225e44aa10cc21906e13b1e76381351f0220ec00087a11fad4a5626d8559203d47960908f1c9df3479424a4da580623be46d29188a52720ac828c87b20a14a460968d8d9b1a372a7dac559092a3ed443e4f378e123cda947c1411cbd3f4e7e7851e9c7315c47e98e38a51b3944941528b8552295a944c4f302ea05040879287802a3d2289cc4a322714a1602884410b1a01d2941c7a5102a410a159c7971a823a6415950c382a6430a940c1751cb949fe0c285489d1f024400b8ebe98a315a480f435786ae03c25b4c1291b552976015808a949705847ce49d181121e7c3ce854b1072272e747861a93930d6434887730d8126ee4dd827504e231424ddcc7f04f6311a1bec4a3195d0de64dd837906fa27241bb89ca86fb0e241be89d094872da45258a430e9a2972525c74b0ebe292a5b4c75d0eb61d145234b3b96d2)))) (q (q (ReplayFast.packedGroup 6 0x2f4a5a2c607052643ca21ec6b10d5e10f24b4c969098e25ba033c067168304845f247d98526181c6b387d91f45019e0338acc8383070404c406782422fbc0338139024204b45e38b3b022e2f4c5ed826d168218fc5f64b41881e1c548178b4516822d2687d9268968b43f478c4b41881e482c5cb40678272048459d80e30062021c3cd887b00ce08745e98bef17b618fc3248bed21a62fc259dc64d17dd2b36090813b17cd1f6627484670fb1256e14681d112b6375253ac34d06aa07fa52bc46d004a0f841f1826a947b11b422f82a9144f1bfc3144a238dee1c0c70446ff8dfe1c4470442c583aa0b148924a1fa5ba2f124bbc29508ee181c315803b1e963e7c0e88dd5076225da502c223005e255204ac47501291ffe10382d320751f0e3e187fe940347840b8801b014127de0a1884a88b7136c243845a93e711fc04c8fbb224127c601791d093d7010c03185d322b127a62a984db224d13fe12084ff2536498403c49e589e649b203bc051088e01da4edc2891d3e359a4ecd25d0c51275e303847708e127061aa820f04a5261e820816909c63a924bdc60b06d638d24bbc201069e257634d830e92b73b2c1004959a2563c7c7544957852a44924aac0411b65251e2b28dba926709fc6f3493189f22f2a422c29b108924be1ac86be82130fbc084492d8d1a0e34177483d876642ea34ac6951e190c4634a83530621035e06b90348fdb2824213868f0ef512e641e87ec892f125c25c492b87623e92491d2e11b3618a2420c24f216d1f0638a8fd288b3054c7cd44558966116422a85590f8221048f747c18966115440c87c0923f156c89f48779d562a6a42ec511094d20960568f628a0317e4245882489fb136c2a98ec4895700ac24cc56d076f1e6c1dac7b305f702b48f541e7857e0bea0d8c057091e473a088c4910aee05f46f840f790ba379a077c02b20ad02de83a8bcd01de079c1da83a3076e0d445a281b1080e104c6c090fd03ee02dc086806901ed043628e869f095610c424c8f6c816f12a417b835103ce0e8c1da8b450362101c0778d8103d607dc27e8bcd081e104c1d990dd016e0edc491810d192221dc5af8111123e24aa088c12117ae382c0888e450a0124ae4eb89d90986276a491c2f706a2079c1d183b5168a06c420380ef1b0207ac0fb84fd179a02dc87e8a04816f1ac48788e65004e35e470580b6821b079c1d98bcd09fa248a07bc2f700ea314c0278e65021a4bbc07b492385ae24aa490cb77025a309a3a9c43308da1d4a48fc75b0eae278a371c6e31c111d4e22f86290b691bd64908b7086cb2f2c1b28b4102322d3a337c6dd1ac103c659e812516e103be83a81e7076603c464086a112460d4417b823701de101c3378d3e846f00e411b466382623662078c35101e203ba1b2c1311b1d03c60f383b5076e06ec43b81e701e2248c1d983b507462dc404683650125186601b808c8bff04ec0968c208a5709c462f42638062098a078cbcd09fa079c1d9892b03ce0ed41db887701e113fe120866286cb005c85740f189fa03c449185ff03ce0ed41db896b123e25c41b281b10a56186427f89868a57248c2ff812d18750d961d983b507460dcc1b286190a560444086846f1ff914ae041852a86cb261c4ac892d0ea61a043668365204a1bd2295cb49180514062958c9e89fb1a540f3835109f903c60f3835101e21a5427ec9310d8107f6246844c81e307f40f383b3076a0edc1a880f1167613f2078c1fd01e2248c2ff81e707660edc2808947194107f683a80f1179a07f449185ff03ce0ecc1da806f00d602342808ca116be09fc6eb8c4a8a030d440f3840f01dd13fe266897683fb079c1da83b710ed03c61a881fd01e113f64e084ff09fa289a27fc50109fe287a0fec1e7168a101c0d881bb12660ecc1da83a3076e01bc035892f1e2207f408692ef01ee394a497c1e707662d1486e81bb124617fc1da83b7125621dc94c892e9267079c1a88931882603ba497cb8d04e62d5a27ec4fd144524ae4a28949099a250a492c03714ad248e5e681e7076a0edc28e8c81076a0edc1d189230a3e118c71a492388de38d211bc23703f903de0bd80f6908f122476746638072211c03a40f78d561ac42958a75159a03dc3314921a3ba308243bc93325e120060928121171d03de400887701ee248c3a9892690ef25743a98956900324ac3a989308cc724944ad80f7125d17fe0f383b707661892131c13b1fea3d1406241e78bfe198c131820f03ce42ea131cd9704c51d0644682d3111114be26688a284c70d447a0874104c617fc4ad83511716198c195841d037617fc266895684c71d041a88b8b0cc60cac20e81bb04c6107c39d81b10a5e140434583870d9a1bd443b887110ce1fec187869f06ca200426689eb222627ca400cb8b06a2198c195841d036224ba1b2c3d906c914be1a88b8b0cc60cac20e81bb130614bc3a0d11712f60d445c58663065610740dd911712ea098c1a88b8b0cc60cac20f873b083a06c42ff911709fe1d044f88a3d07b203dc1c386cd1b62200443c830f0cfe1bd23a0c26309fe0d445c586630656107c39d841d036217fc88b86810e82176c39d84ff0d024444432882312aa1bd61c386f48e8327a44fb83d901ee0e1c36692cd0de9098e8548b8b0cc60d44195841d036a06ec88b8263124518e631c8fee84c7) (q (ReplayFast.packedGroup 6 0x9bc5aa49fb885e323c2dd8c82919f1a442d944f5859621dc22f80e9119e0a2484089fb1436119427a4a1b919e03a450d89fb955a190c55c48cf81d2233c4fd8a1ba3f2286a4fdc46d08be0a7c31486ab0d5a239c1d489fa96bf03a46c490f70da6239a568c15f1a8523fe0158de71ca2026a475c8eb0eae23b2467c0e9119e3fa447f48cf803218b4236845f1d861aac3568a6d150a2a5413d8289119e1d1446549fb88da0094144826891cf239c480c74d0eba240247fc28913f5239e473874511c5239647f88e50ea2238a47fc75d0eb223fa513c0e911461d4445249fb88da117c0128431144d03a62178ccb13f603a46158c2f19ad134e2e388a0898f009400c801f004643ba25dc431085e228c26984c7110612ec44d4abd9b42292a55dcd411026410a528c02b1b7d17262e885d3117d084610885c8949b228431a88a693f727ec5bd4a41876209a24fdc9fb19ad28ae7e3882b10f6429a462c37706ea23124fdca2b13f528f622f801901220ee40474a2b8ca61934693864d15a20b2c0749239147a32e42119191188528a644783751121289e31386291cda367a512ce071a8d27f600681de91df193467a40e9803e11944778c9101d235445dd40e988da03a458a89fd16f646a422f88ef192228946328ec319e6090c2e5802b085e332c55e8abb01363944043828123f632e2512c9fd16f62afc4778877192228946798a1b197209ec144888a944b335c31f8cf481d303a45128b7a81d3006400f88ef1922289c677824f00e203a466b4a2799ae191467a4a2591de324422f8f92943711b422f829f144d280e2e58449112d27f647789fb9922117c00c8f7a91df23bc00c8b7b1bd2338425489d589462262477c8ef11e310bc225889691df335c47788970032007c2178ccb08f203a403888831d6e17ac63288a3006609c42698dba81d310bc665846b0862119401184bb11363f6c2598ce119d24a042bb854501d206ac44248ef912e10bc22448ab91e223cc43ec431085e134c26388ab097623ba297c52f21dd1ef679387bd10f9268e028916c92d3137c0928e2c8fdb181c1b48293259e09a236ac14302e2212a30fc36905263ffa30ec3fd23a917163e591d485fb0bf405a90788a6f0c7c187908282df05bc8da41f78b5214dc0fb43798caa32420fbc1f306f207dc2e2876d13f917161bc81f30b52187430f89691d5e28621bcc3790b5233420fbc5a903ee33440fb837986f200ec2d48b750a833f6c66d41fd9fee20520fbc37903ee16a430e861f0c4212a42a08eaf220e1c2c0fe8cad0b8a128c66645c5943628cc1c48a4083fb188430f861d007207dc0fe83790a82441c2d48eaf0fda1c2c2e284a9149917165858caf01c6266c4cf8389134515061bc84a903ee07cc01d860d14321714557854109462dc436a8cd90ab211ec51a80bb1e391b5635780190b4a16a430e861f223611c436a84ef20f115062a089fa8b8b12a466685c5094615062ed8a5086f307cc2a0837913aa27f64b48a1893ab1c242d48cd1136733bc3248cec92d316942d486d71aed24ee1598daa893b12745148745144919be65c8275192115062d485378072114224ec74b0eb628aa1bcc7090b52187430f8eae865724d4169893a83fb1884803849d03ee00e40f980190b4a16a430e861f0c421a5c0fe86d30d5a00ec00a89fd1b363f9439c8edb0e161c243b292010656056c3f78379136632ca0fec6ad0cde07f4238449d8c42401c24e81f703e616942d486210d2e275224ec61d0c3e006429b86ad0b4a16a434b89fd093a35c4192866f08e215044b4896a93fb1d846ce831d1ae11276384870b0c3e1ab400a85a50d2e27f417c8d7d0cde13d42a084a9093927f62d486210d2e3c924eac6d30d5a00ec00a81d92552366c7f287391db61cec38587090eca4804195815b0fde28644ea8379031e27322e2ca0313f613344fe432b865617125abcc010225280615f8a008e331b4c34787610e310c5e16d822d062e100a5a0c13916950a2e0e8828b21bd2cee36c871e93830c7418f831b06460c847744351848a00e403c929b06a207e2026c04d2391161e279849124fd12e617089c085df0bbc25c85869257443c43143eb8c423952081c10307d624aa539c3bf259526360da8e028ff30d341d9841c8f130d142018d9525c51de602c84448d830d643604727818e1fe2391c033207d18c626d847f00fe15ac8ae90170c6618c404e90e30a690fde1e9820706821e22090c2930c51043615283f680cf019c090810d15c50f262bd9100846f2d7c79b410d968203a659d812d02422f1c566813916ae03a40868bed0ca22fc2086c70d17b503a608b8139024204b45e38acd16760b2c43b806d17361c8c2bd9265038603a45ed8a730e4e117423083c921ce399469f898d0a3a320414b810d046d0f260e1806d253a40e491983eb07e60f2487c87788e4f14746de851f207213a41f5872707911c8e0908bf1027204840968bc7159a2cec5cd8b8d0e452e6e2078bda971b045c09c8121025a2f1c59d80310ade2e34789826d205e2f6a5c6c06d173636ea4c6c285205d1c8e391856f0eaa15dc6bf8e9313191d564c189810eaa25824c6c65517d51c8e4c687230aee2e325cdc47f08fa2e6a5c6cbef22f22fa25abd25f17b52cee5ab812116752e2e3298bec96bf37f47d64b578242) (ReplayFast.packedGroup 6 0x19f41e487670a7e14e445188871136065c44292370986226206cc22f111a224c16a8a8b114a02e411e80d9112d0f2644982d5017208bc235845f004a006400f80230efe43bc2f186931142146444c863709f6328a11ec88d11260b541e980b908ca007c052822f08d6117c0128019004608f4266877f21de178c4508edb0c6e224464e8ca506f6154c63f83c91945133605c873b085e1d9c4518681068a100c406886714061a8a11ecb9d045e3054609842f1f6a304206cc6ad003e008c21784490896133411e806f0a7e14e406c44cd885e1dfc2f58448897f22ac25f84d1099e23d225fc8af099a22c206ac431085e035425f467f8d1a1a0446b45db87d23e7a2e3c45f0032023c51e898c8b6b083c8b741a1804a006400f802303410f460128019003e008c1d541a1912643bc0d08882877f228c44883450d460f441bd892a875712ec87742df88da117c219887d0d2207bc31485ae846308c41df88cc8463185c30a88fa845f08bc118824f11e108c68d4842f086608bc2e388a1048208c42e885cd114621f444f4231845e10bc21985c7114a11b422f823105be222c314861719d508c6450888d0c6e33b2117c2cb1112229411782099146176c104823100ba23c2104c433085e081c104888d1a5e2282117c2cb0466076e47885cb1112006400f805d00ea17942f0889f11421a24309822f03b60774445888f0756076487b43ab87660eac449889106820f44407422f8fb608ba1a4c4330cfe1a2434085b511f108c61a482311b222b0a43ec433119d1f4e01a87d28a8711bc2a1432986522302371c3e70dc517b634885ec899b133443e461f8c0e187a1e4c15107911ffe2ed87fe91bb0a7c87a48db824a4b1246cc47521850ef63b883bc91a7005c778409b8056026a159c02b0565138690384e091a301a490248c380623b723e9c27b0fa51c4e4e3871291830c8490b48bf88c63e4245ec473255900f60c9803c91770a0c73c48b98232384245ac9c71ce9178e219842f0bc50bbe0ee82ee915305a45e3485d841a2232263c4c7037222123f7c3e1069a0e8c20f46e388da11ac19783e10dc51cd60338b6702462cf237fc699094f10c425346c18786009452046218d3e16d22f6c4330b5e16d42f391828b4f009400c8ab1191a2ddc704827118c216ac10044f588da00945e640b981d202e41fdc3fb0ca218f466a43fb99a6192467843bf8c2623221ddc7ef11090df656680f08467006400f842f234a46a205cc0b9179502ee1648264817302ec236845f0172188c2d386c1144e02e61be823301720b5c445437d817613d4236802507760df41ac89fa86fb13d405d83bb11fa02e410e8621086610bc92640bb8176224a18ac05d089508ce236837d08be0efc311422f84660c5411743bf86fa13d45478a8b017602e410e80e908da117c21980250032119472786ff077e23841fd8c4703fe36243698f1311cd0fee0ec81dd16be23421dfc4f515162a3c37f8c7f08ca117c219846d1c9e0df45cd802500320d3453a8735188d0df627a8a8f151623dc645846d004a10c46cf837d0c4239b21bec0e9017623dc27a8c8b06fa0efc47589c9144d0efe27a88f719161794513437d91b2179447240bb91ee13d407483f501760df464583bf017611b422f8622877f23942f2875911d90df616d80b8817723dc27a80e901762ab45558c8b0dfe0fec65940bb89ea03a42f680bb05ee1a6c1be83bf1c121b4c48043bf951e0fec54a437d88da00941afc3bf243502ee05d835f0e2a1c4421884a713a90d7e38a8aa3154e1bfa05dc4f501d211b422f843308ca02ec1af8a951c9e12a41be889886bf02e410e835f09ea03a4236845f086611941fd8a8f188e393c39acc8709521cd22f6c0b9043a13d4074846d08be10cc21884650d561a3c6ab8f1306360d7c37f8e4f094e17b41fd8c87188e1cd6251830311a517b616d8c7e86bf009400c85a903fd02ee54583fb152502e646080b90d1e1aac236845f086610c42328d571e260d7c18d835d1152393c45c84a7117902e639a88c1117e2f2c074846d08be10cc21788bb118634cc31385ef0bda29cc3ae843111ae1d7c47a80b910ba23ca05cc0b9017622c445a806f036e03b2461c0e914ae239a45dca5701d2239c46086211796169c2368433004a10c46be82688e6b295c45d88c101d21cd446d88e68e6b295c46088bb117e03a41f887351186238c46dc35d1aad230e218875b11be14e446e84c311b6217634c885c9183295c5e580e911822f5c47248c194ae230407448bf94ae300c45d80e908da0094916826b141e230c61d875d117d230e0748c01118530ee355846d08be10cc23286d91c9e4962601cbcb08da10cc0128465245a09ac5078c030d56179c5eb8efb0db24962601ca5701d2239c507846d004a09ac600d0111a692f5e236845f0bce188a52bc4f508da0094444835513f6295c149846d08be18a252bc88906aa13d4236802514ae107c5e6c3a9077609a254dcaaf1535230645d8759118122f605c88bc979703a447b84f519162f163258cec973711b401289fba3b227ec20f4b8da52e35da507c46d004a0a4c13249fb87c209aa47ec31f141d23de4fd85c38b962284219842f0b85230e46087431185175647e85d511ed27ee07484f50cae27ea5aac6ad0da63822496c33b1259286e4dd8b6716b6))) (q (q (ReplayFast.packedGroup 6 0x8c4039811304020f0c15581d906ea08440c980250032007c01190ef114e035444790c11b4629cc0d6887f1102220c444889f0fba361c1a185d7062d080606c823101d2481c0398433086208bc54586fb1446080434d8b3b04410806117843101b208c4074920700e610cc54586fb18fe288c10881930226009400c88c504661a3c2f68b3b04020bbc4634233845e10c406c80e9240e01cc2198a8b0df631fc4628a23004a00643be8b550d2e080411982ef119209541ea878885df0e24267861511a909564638103116d08ce46b8389119508c60ff889c845f0b64445422198fe222c1bb88908423044c039815d08da1b02090c0730d36223a089c0730242044c34c868f097d044e05c80d9024206840e38a7d00e611ac2328b55113a2214453811301aa378c53f4113886610c437d81130cf9083e06c889284131a0c2e786a283ff03643af889283b700940118019003e43bc039846b086610c42328b550cfa229c6f180d51961048603980250032007c01190ef21e21bfc44d84c1113103660ff807303b6226434c81210032009400f8023094e144487780d904120c745cd40d9804a008c00c801f01b201ca104c1ff00e6076c44c8699024203a420f831b06b22d544518747114d07fe27a80728243117c00c81ff011e076c039846b08660094218801f08ca008c05c87650ee2106c208927d113243bc45388850d320354089867d0d5e378c090411388d6008c36c86f902262ce20ffc07303b610c444c86990a2e12b20edc1db017107be26188a283b701cc0128019003e008c3b8876f0a5d04865268aca81ab03540f740d98ee21dbc1d540d58a4a14a406a889a80e707fc06c90f9024201cc0ed88a483ff04840ff41ad83ea0d8a090c0731112229405c873b01b201cc079834d045e11b4235845f0032007c3a082d707c6222c3fc83b31f32188c192889f04be32d43448891070e1b3444284c70fd206b44c681b91132221c03888830a3213ec1a38b250de22b24110872710f1036610488a501721cec06c867f00e603cc09085cb08d6008c44488a3111e444416b88651116208c1078a3d08260ee41d28885022622441b284f91c55083e039888901b2228c10488a5111e04842e580b90e76083c16b888b0e82097c44886cd0d0e194c656420f841201cc44482d711161d0444788a50702097c448420981b207fe039888904122292090c0730465036603980d902421a4400c801f00ea01c42f28426824303648d485e5112d036606c8073004a00640ff846d08be188c117812104223132090c07303b903660398025003207fc236845f0c4603641b9822f01e60d646da80b90ee6048470b808f035a083c0eec889111e077444f420f88da117c311820f04230c94452420f88d611942a4801f004a00640118c77114e43bc0f7c52d110d04860398025003207fc236845f0c4608bc0488231074503ce44482db112503660398019003e10bc47880750892179445285e11112223c44f832511420cf434682ee80e72294090807301b204841e488a481b307bc19240738242183445280b901b2083c117845f0866006421780730972094c1ae83490eee34cc07983bf012103ce452822f04aa048430680f280e70954090860d114a08bc03980f385560f22039c1210c1a229406c822f08be006400f809104be0f4c10880f30bd20d242e5807306d60f8c2e342558776036425c80b90826083c117835504aa006400f846507a617a4834916e87a7229419281208777048445283bb04220c921ddc3d3085e229405c80d90eee10cc69981210c1a0d241dd43d381b22294090825f0793185c445436388661882090c46d08be0f24311862902420d8c1a78f9886c7036422f846d079218a412f88a508da117c1e48623042219fc1b180d901721ddc21784331a660eea090c46d08be04841e443bf84be0eee45188a10ba20dae05c873b06d50e8e267888a86d70efc449436381b2083c11783d306aa09542e584b9114a02e439d846d08be006400f83630c4618a45eb85e9114601cc41e888f06d60dcc1d286870d9a22421b5c3e30032007c03985c708d6008c20e898d04be044c79b83ba86c7083c1aa825509720f8c22f8019003e0d8c0478a3d0b8e045c20e8073098e17ac25d43638b9602e439d836b05560dcc1d983a5111e224434686cd0de61a1c43888a30ff61da41b188a686d712142368025111609a4267836b0746169a267ccb5188a2d645b143d3914a02e439d8433085e07641e9821103de07c4451888b111e0e4c0c785cb0ba2134a266c64d04790f4e236845f0c460f261178c8d069733c43268cd2864b184c44f42df8baa17342e888f8847b38f464641bb8ffa3e5206cc0d9032e08bc45288a7111a228405c873f1b8621fc42788672216227c10887770eea228c34085d10d463e541a5888f11060bdc0f8869f03761d4c37187f88423179c16f40d981b20f9c05c872f04221d9c452823d1125084635680d9064a10cc21883e701721cb433e88a50792223206cc0b901b21dac3b483d0832f10cc217821081b3229405c822f004a006400f80231126223416a80d9032e08f42f18767114243bc31b8c9d0ac2329211ec88d05aa0f4c45183450d0202e439d8edb11220dec4078401113e20342c68867114217443514197845e224c16a8a8b01721ab421984310e56) (ReplayFast.packedGroup 6 0x2c4a1d5c82b10f6392c57843a5990e193466f43a381023eaa031c06318390e5627381dc809b15646dd4019803201321c5c0190fb1084e00c821281af006406b43898032275a1c3c01923950dfe00c8ea086ef0064468436780323db21a9c01923550b7e00c8d66858f006423840278032009a133c367058e099a031c2d5184e018c575822d06a60b7c614806d173a0a7c3228c25049e0ddc3d28d47055a1d3c3248c2a86ef39441bb8c0903a63fd461043779ca200cc0428607234617fa1aec2a520bd0b7e16f8b4a86a7018c1a98aeb184e0d7461443759e161e5a1b5c0891ca220a41b1c47920250d76322914d18490d4e16f8063045a2d2c5758c09182e2d040368181173a39449418c28869f421c935434da51a021a1a4c29d0c3209044bf83ad1b510d163038ed085df20a48a542df85be08b401b862d05dd0d0e32486290e1232421a0cf0b104d0cf629b82c8864b001c6ae43239a820c86413914a862f13bc6cf430d8dc209a2130c01908ea4b9c24884e704c237e216fc06315d50aae41b82338f660302108c60713b1018e16f80630422307431f802f04662d4a031c2df042208b460e82ab187e2d44017804301a22e849418e511bce1c8c1368cb50c922aec620878b0822451c03142ab85560b7c108802f045a30745a59123169609ec92042df983a010c16f8b9d18520bde55d92be85eb2aec41342f3904e20ac409887b13d50b7e746822c8423084416f82ef85aa309a16fc2df181208b460e82ef1696302453b8a790b96308461480d10c922e7461582b323b636ac09f8c1685df00642d4822d0536208476b8d6685bf0aac23a822d0fca3022155c22d0556307216ac63f18510aae6108c2901a209569608b9c84673f047f342318c9a30a2117d12d1ab508b661482218c9a303a108cc29041f191461242099f5e450a102c13f1cb1080637b8ee683ff16a44bb41f581a230720f7c2f305ea1e020eec01913b5076e3d991b8837705a424481291a8506b634e8e308343137c3df419d8a4a059c7c040c5894627a2060c0c5000603020cbc3950722252a090c38106fe249a089c34f03e24602084c01907e2084a081ca191a622952079c11b1dc6292a074c5d32029036631d8645193503561b48143230e09aa011c38d004502e63228cea8123104c3bf408f82ce18c2039c72b1b3d00961908e1e80471a3449687870de5007e0a38dd2803302e400c80d900e610cc218873b0eda1d8c107801f0b7200941a2808f05ee1a6c01180d5114e29341eb809108020dcc0748a230cfa1b1c36c843b112221fc1bb8867111608240ce40e986462a445679109048648a40fa85ee81ab16e421985cb0b920b7c0f885b28123202c6d7880d10ce083c1eb8025068a007c39d86a30cba18d421d4023811e083c03980d90045023e00c80730ec6229c012801f0b72083c00c80730ec61cec1eb808f045e08cc367888f149a17440dd408f804a007c39d808f111e024443f88670ba23e52048c20f07ae00941a2801f0b72006403987630e76293444885d108763e5490a865f10c60e24426888b0b7a097c42e408f841e0f5c012801f0b720064039876d0e76223c1a2843306ea204490a880d0b960b7c3f586970b66076487f4025803201cc3b688a2803f0064039876d1146170c45086af003e065c107801900e61d8c39d84330862229c447888907ae3e547ef886b071228a43ef888b05f21b6412f867d111a1a5c0ee87fe804703cc539822e803f006403987630d5e1a6c219843105ee19f4363873b085e007c4318daf114e18e4697888c803f01cc357869b086610c417b867d0df2083c1a2873b0d461a1450688988033036444980250032007c01190ef03fe023c03981030a2e2264219843101d21c1437c8091111e03541ba889105f219f435886ab03de226a06ac073011e1be4382870d01a9040e047807308d6117c442851b0d3208c4074870d0df20244447838b01ab2a4c0ed409180e6023c37c87050e1a10cc21882f70cfa0c8c4ae408f81aa040c01280230032007c87780d91126117c048808f00e61d7c07492070212223c6d18a7300e223c2084c0d911261d7c07480730032117c048808f0786044c25d868f0211044e039801908be024404783c304660dd4090410981b2224c039843308622a2c63f867d06ea1b64448410381b2224c039801908be0354048808f07860b2c3f2862d07a243dc2db87190d1e223c39d88a716761c7c1eb88910d8e044a06ac0d900e610cc21881030596224c1e886ab0d1e08c40748761114e49f41eb867d14461bec36386d91122044c4478353061a042417680d5033b06b444f4109848609048d440d5886201cc1e8868f046203a43558433059649f437d8a230ec2229c06c88930cfa1b1c1eb86d91122044c4478353061a076401280230032007c87780d50d4a22046c3887f0fba222417583410bae0674201822d110e0684102810882270dd44088cad196a202c31f91028207036444980d9046203a4903811300e608041e1810318fe04866568653196a2abc511410380e6044c10080d9046203a49038211032604841108a23046601cc1e188910db2040c59d83eb110e1a3c44f83d50f12228a119c89104be0b54446422185f22242090c0d9046203a4903807306ea04841108a2305ee223a110c073022608041e1871f0da6)) (q (ReplayFast.packedGroup 6 0x45fc31540c5818a0abc2e78d73171507360e688510b79031606282ae85df173472f40c58cb20314157c4790b122f4a062c5cf1716173c1578083086a063c23b82ef1cbe045c5cb8f39018a2fa22e7c4790b13159441689688643194c5db42ef886a16845878257089a466c49c42af855e2e2c77982af0c9a4b0457442af85de194c326847908521eec1d18e830da20c846a088131a8e405415785890b7a213c30045cda1ca05622e4c4770fc9171e0e882108b8b1c244da82368b43020c21a818f045e37fc93785a70b8a183455784770c9a2a3c14a86070b4117166318c8f1ab621ec415914319ce37640098ef08b433a3c32486750b4232422e1c2950c0e234c4ec422f8b6e11e456d8ba7045e2e8a2dbd2c10b4f0ecc57c45498cb2311c7a98af88a7f19645d34539990e357c66f452f8c8a33c2296c6451a4113c627882c68a5347346fb43f587ea32d228dc64d0cb633d226bce4916090fd62b883d2831f05941fa8063031e10ea266c04920962c4a256c653174d0fd60b284ad07ea2ddc5ba8165095a0fd45bc864d1f422d6a1fac4cd09ae0fd46758ced161e403c28bc64d19150fd6031856b08f235cc6788b1104922edc024864d191a0a6417382ed140e0ab41fa8bed1a8e0a743d485c51969135e0318d731a422efc3268ca1208e1f9441384631a822892266c0630086412c6b98cdc895b059426684d716f2034425645118072074414590230032390a26bc165099a2ddc26b80630086412c0b284cd16e113d61528f5a899b018c28884cd031f0764251818e87570eac57144cd89ea145c06881ff0999145e6b98cf08a23144466f80d11c7914462888d731a3914460ff8cdc89af2dd41f5d14d15a9063e2b88479092a20a441a850b1056207c09880e10dd20fac0c784d689eb35cc675438f88ee33720b2c261097e09840b2806309ea2ddc5bc864d071e2d6c5b984e70c9207745bd44fb9bfa0b7a27ac26116f219345ad80d11661134e27684d289df13b416f44dd8c0e0a4c7d144d38296187a218c47115e10e462358b1084c30594130863f0721100e01b838f22d6339c414882709ce1ec46a08a4b1f3a2fbc0af8149021e02ac07080af21b232da1c8c06318c627c4589847508f215c48468e5f092a2fbc0a9882901c202b42188cb684c3059423a806304c20e446788c6107323e4c2018b1088631ec405743998c9a32321c8c16504c2018c1c883990862403c076844b0ae20e3c0708b0d134e15d48ce443188ea19341a1c607052a0d0a1ccc06300ba03b41cc8403805e100a1ccc05d0862112c2b8838f01ca269c2ba8c5c8723018c1c88399201e2c4a1cccc63191e2c4c2b8838f006e339c94584e7196e09bc1fc80e1060604bc8ea87c70f8a1ec44018d41015e0e645258f9d01560d848b18bee89a3005c86b439180ba018c07680e50896242a130c063072213442698bb7162242341308bed0e0e3392269c9f100c51346630839188ea181c14a8f2100c60e442b88ef301da2b6c225837f01c2160c4d34391852a181c23a806300ba03b42b880e50c5243cc38783130896266c4d3899f0b0614541bf899307222eaa1fec43118c50f0e1e18c9107fa31fa267c0d11625131e23a84e709220b1a218c64918c9072663180d1174505962188165039212fa260c27d0dde04dc42a44bf8c7e2de225dc28506d24252256c65316b510c60b28b77039310c40e483bd8c7e33b20e4c43100c6117c0e484b9095a37ec25d827d0dde15ac71e824f077912ee31f8cb6895b12b403180490c1e18fc5f744b98c7e318a256c65309350ef68a48287129625141de82ec8937126c253c63f1771126e03684858c7e323a238cba300da311a236cdfb175510c622f843108d90a7614e81470c3110c60318c61009211e45038bed1bf610c2236c1c908ca11ae5db806d191911963268cf088bf337421dc63f19bd0e6e006918c8393018c1cd81c9145610ce588863f162510c665a813706060fae2b584a301c2341c3db80c08393018c1cd8eef07d60722217c6ef1bdd107635386a9086d0fae56d8b1301a20f8e3298af8875737ec58241c980c60e6c7778af515be0eac0e48b008757018c2b58479092a20a4415882f106a1ec440f87cd07c50e6e031839b18e618fc63a439b93e22c2a0f1cadf039303445964165875610740b2806d201e2cc49478063071e452c86289f316e6209c59e815f09e635046a382ad0fda3c0401089e482cb0eac20e816507d6018a0b2c0631d1a4b545788adb00922984531847705420b2c23c8fb7218a27cc414882715c605943e888031a82351c1568131006a181c6fd8d371e02491c3148b050b3207241b086e50606078c1fb839a883b0eac20e900f16e110761d5806308222ec45858c5b005e337c201c403040510460688cde88072aec3c543ab874a0eac5bc84018c9a2d6a1f5c3eb13e22b521f5d2d515a50eae77983aa87af0c0c25183d687c704c425180e11c5a030471484d709361374181868687ab0c0c06043ab80c60f541d589f115f10f5e07080c087ab018c23c8fb7105621ec1d5903315dd0eae031847907563eda1e9c3f923a90f4601a92d0879311dc3038d6287870fe495343bf82be1fb21ddc66125910ee65dc90c51a8e2fbc1568dfb052a3d2465b9247022e0fe4137836123750eae415887b00c60eac6ad83b38c9a) (ReplayFast.packedGroup 6 0x52426741c9829213b414a83891b9e4a042494105818a00440a484751bee03140828e61086a020c0b280630c8a100c631414f88ea46dc0084105818a11d400881491bee38f4646842f077503160a78d73020a031466e4105810610d40a781c9020a07340f1c1411d7104160628083086a04140c78659190d04160e481411d36053a062c14f08f210d40f1810505323ae48078241018a082c0a080631f6e209c6a082cb08d601249218d54809f07440274105818a082c0f1814f010610d4130818f086a098403184791f6e209c6a082ef007607441178bb71e96013e6bb8f9f07d20414013804f05910bbe23c80491e1e14ba130d0b9073233c2105c083086a082c0e6422f83a200ec0258e9b12fe0414013420b829e03140a08e9a83c7053c21a81e3041608bc0318eef0b922c42117c14f1d7205040e4420b83c6053c0418435039a183475c8141061d078e0a78083086a078c105818f1ae614ba105c20b03c6053c0628dff02823d2c5db420b829e03140f181411e96012423c85291bee0ab422e8d550f4e350440b882710c212548a184b10a9e402c67241e3886a078c0318eef07c5078e0a780c5028237fc6fb8dfb0a52118c71b83e925be0b246d48dd5063e477a0a7c1e3029e082c32783448417078c105814f1616356466f414f829e00440418435031e37fc0f18bb08417316c0f1c14f002211e421a81e3041609842e5822f00c615ac7db8829105621ec7a98e8d15b6403c14e859d176e13045d5422f8416078c0a7822e84c3082c0f1814f010610d40c7822f802205047a38dff176e00446ff814108da09f409e90ac8417078c0a78011086a08bc0318ba300da082a117cdff1745078e0a781e3045e193c32c8ef3191908be0088479086a14fc6ff80631f6e20ac43d854884173bbc57841e3829e00440418435031e37fc0f190b9176e00440418435031e37fc25641e38022020c21a818f1bfe053c2568bb70b422ed20a7c083086a053c031818f03c6082c2968539201e337c7c28b0a8417191410584cd201e33c2105c4791f6e209c6a088291006191404b84cd19e200dc63183b9191d078e0418435029e0736327818e829f00440a0814f1e8e073466e801102823d1c23c8cf105ea192424a914319e6153c7e28ce4839b00440a0814f03c607348a48b0a839b053c008802d0399078e0a792c10c7e00440a091491625073623c8141050e024c0468461002a043c0af8a11043a18fc3288fbd19e9053e0e68485029d0736329814f829e19643228ca9002205040a781e30cb200b40e68175250e37aa0f1c14f0022078c10586451605078e0088d5f19e242e4589414f829e078c643805d0b6d078e232864d029e01740088141012e3d2400b8957055a351c3d3887b1d5a08bc63a414f8022078c0a7820ba17232320f1c465012e004485c864d045e2c9a0e6cc8719120bcc8a1414f95fe2bf42d08b00802300440e484750fca0732008c0110c9e053c0e64011839211d40e687e50021053e0e48475010610d47348164802310d40f18063029e004404185cd04c1078e0e68e6b0391073600883f517a5053e0a781cd216207220e6c01115c5053e1fa801117b23bcc570401185de053c0f181ff03b2010c0408429015a3924016864f0c7e1e343c5801110264564105858b03990bbe177814f03c6072423a87e503fd0bbe1fa81c908ea0bbc14692e715f10bbe0a781e303ff064c04184350c9e09820a7c1c908ea10d4031814f1cce38f40f1c1c908ea12847c98589094207fc17781930b5e078c7c28e8d178516be52584530f4e205c8598b2c8b1312840ff82ef1d1a403c2c485af1f0a2ee22d7d00f15b6162652584530f4e205c8598b1289430fd46468ef305de07fc1fa8af91f0a323a0ffc1c905de07fc23a8193086a020c3f2816483ff0fd464682ef032610d4041816507ea07fc64542ef839210d4031814f08ea399c1fa82ef19190fd632985890b5e35cc0e48feb0086128421a80631c921e443e583f48b5f162421a84a100c6072404182610b5e17367c28bee8b5f017416584350106098411585cb04ae113403185af02a604644d745af84560b2c02e85cb04ae16bc7c28cb68b5f017416583f9023a27e44d78e2520b916260e484a10b1211d41468d7325ce2c422c4c4350106196413044a18ca61282267c475052a024a250c2ef08c910be6308a0519e10eee3268b2c85df45140e442118c0e43cc10841c9810610d40e4818f0c9e031421a81c900c6020c0c783bb161600dc66e838f05dd0eee7c28cde868b00dc7788cdc8393031421d80c519ba0e3c0e4926f05e318b400b82a1042107261d280c5839203140418435068a018c0c7866305e2193c5f642f188f23edc41487bb106a15ac21484df218a0e8c28282f10a0e1b2c3458e8d176e29bc75a8e83094210bc2fd83ba868b072406285cf17da0a1c1878bcf099e2b8c86e834517b5133e74692c1172d0c3e3f2846305460a6401d81d11d7e1994339895b0b5e090c6d4917d061d0d1613e86ef060624f4554894a839303140e482a1201e11dc21a8ae31dde0d1403142af86c2491a0e4c0c508ee1f94062900f08f210d42c482af00c63edc862882b10f607247a984cf15b50abe2e582a108ee18b493780170c0e49741578ebe8b1303141508477010610d40c783458c5a49bc00b8344855f))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc3228c4e81d310d4074803f08f208a47a9878b10f620ac24a805d0b96113c4098ff1060a16e412b864f0c8a3cd47a986550f1a394419f811704f609b41ca42578b96095c50c89ff0d22109c264899881d33f6c01f84350776191432a80e9022e04b4033813900c60c3c66f84ed1e6e497c65c40e9807e195432283bb08f2196401980851e3a1e5c72888131052323c2a785cb086a11245898cdf19ea15c4291806d00c6339c5dc841b09ce03a44298938877700fc327852e872b33c465b8cf50c0e23748d1900119be2da45f743458cb2323a190cc8d09a62f4a17bc0ad0246030a0a7c0ab250100fe01f814f02cb00445bc414f82ca053c02182f684c318fc5bb416584c20c3c21a803f02ca0c848c28344864309840a7805d086a00fc0b280110642112c5b8856512d619242bc8b7a8643098421a803f02ca0c3c008832106fe2cc2190d1850c7e2cd2180c4eb058d09860a7803f00223be45b940a5851202920a7c30f007e0044241803f00222dd401f801115aa0c3c01f8261060200445988b7716e2053c7764301861e00fc13080110602139c5bb81dd16f219245bd4301859621dc008843516ee29b414484930099098601f8011097d00fe617803e843f18fc03381751bba31520ffc71300cd00fe01f81ff1fb6316a0ffc30f007e07fc21a8063043e31841308c5d09ce07741fe42b98c92318a130c03f061e3ed40ff421f843e09b4024803f150a0c3c93c840f0e262f3c23c91e4843f00fc5418a8118be0c3c16588ff006208320ffc2cb086a018c5d18431226609b40ff80a518c107fe136821f24f100fe01f81ff0a81089e88a8fd683ff0c3c01f81ff1fb600cc21a8fb519b2089c0ca91331f82018c13d8085195e480c5664227806611e421a8b0b041a09fc13d8cdd195e4954117420d886a0c841068062843f103c15f82e883ff00fc019830f0596004423c81ff03263cc42b88321092a09fc13d8829072239440428fd70dea2ec48498cae83ff10d403181ff043e098421a8063044e10d402e842e84c33f6c5d8421f806611e410f806d04c2089e13680a4843f00cc5d88adb0aca49546dd827b175507fe0ff83e3077507fe01982cb08f20e44219827f00da346c6dd40a5894a455c15f801d05d20294050840f22f605c479d41e58aa6339a01fc03f019710d40ff404d89f6450201fc04d007e00cc18780cb04f632cc8a884d319da338c1fa8bea8197021c3cb80cb157633b2065c43516d611346a9404d807e0ef4675403f809a0c3c01f82cb03ca032c136827b22ce09b423986071e4232e43248cb683cb00cc23c820d04da09ec0f2824f24aa11b41738cb9055a39c4833420d88f2021c6dd8797157635046a382ad041a48cc2b78cf4841b021c3cb8abb162507968b38b0483970c0c09c80c0809b0c3c01f8049059611e40268433019609b413f827b156232d4207871323ca2fb2065c049006601f421480871c823c0c3cb8abb044e087c6a0881303de351c7ce901507ba031c3538e62809b0c3c127804d04da09fc13d9177196901361878049006601f41658429010e1e7c3cb8abb0fae350440981ef1a8e3e7480a8861055a0f74353820d019648cc749840f0a7a0ae43f1884f0f9e1ad42de83010396079201fc30f007e01340368479086a0e54021844b08d609b4236837f080612544b588271056204c43d83051bbe16e410e85f10bea2724176440388063be4674446d88361c242bd90971f7a16c43bf446b886a01b4217c44b1aa50ee62018abf116a0ee2201c6490abe339a1dccce924622fc21cac2cb10ee01b45898a650896192458a841b046e1c242bd86b712be05444b88313160a0e344a8404d809a2b6c8998ef904f62ecc8a88baa809b00cc23c9255175609ec6dd804d0ade2ecc1ca8bba807f0c3c1dc803f07c744cc77c827f230a339201fc06d08f20f8c5348b2d0c922cbc2bd88b515ce0fd4594817d20ee00fc8f243f588f210a42ac8455245e12521f1c06d006611e413f863f1b7629ac2a78559116a2cac574817d20ee00fc7e643bb976e09fc89943b997720e6631f8bb6869b22d4033434580222cda190c47913850c3e1798011086a2d6c6238c8f006618fc646830f15f23cc477c91331f82018c6448a1b010a480c8a88bd30252321a187c2f3191e00445ad8479061e321c2b28ffa861f00445ad8c470c7e32340198479086a0c3c644832100c615c46dd8495143620a42698e5121a22f4a190c01116b6311c31f8c8d00663ce48a88ba714360d32187c01116b6311c31f8c8d006611e42ac8455009a125450d882709a643345e942f38c9a0bcc1878f431ca220a41388ef5006611e421a8b13068a013483386531b76339c67a8cf10ae2139c0318f371e7205145dc832117dd0d16179830f04e200cc23c894719bd0c8e37b8776864301248f2430f8c9a318a17ad20300cd0bce00882ef8c9a2de2130c479128e2c2a026c479009908be80c806283ff30bc03141c9827e38020a7c2ad0646351a082cff9229500460088104818b00547be4011818a05240084105820a39bc0624105818a00440e681c9191a03140a781c9020a004421a81ff00c637fc5d3420b800e02ba0e4c0c50022052423a8df70022020c21a820b045e031421a8dff0391082e0088083086a082c6ff822f8cb20592105c321020b03140088105039b) (q (ReplayFast.packedGroup 6 0x26e02a8011029e379c1408dab007e026c065819510862eaa0cac0cb007e01540a780111b56379c0218ddf043a026c13680c9081e20c453881fe8197032c02a409b8502194c0218435174e31fc7b283e2802301540a7802b007e11e421a8011013636ac6f380c7032a09b424a819900c606f464681ef19d64324121840f169107be0a780110136065429741bd85ae0b3c72b87a31a8d026e02a802b008601f401f81d908f210a43cb879b1ca2350440981ef10f6351c20e83051bbe0b4c2e9809a832b03240088055029e00ac23c84351b56379c08b826d018e12540cc8063117a081c0de825d032a26ca12ec6450caa33d2103c26d0cb609d48b38cb8837b32440b2c649191d031e02a8de70056010c03e803f03b211e421488271056350440981ef10f6351c7ce841d1bbe01841668207018e0f7480183470632191412e401180aa053c0158fc1029e015401f84351b56379c1b5816500222edc1b18cb4802309b423c834d092a153c0648473022e053c02a801108f210d439a81bd09da1e2c28f88130e123fc42588f5100c60eec2a7802b1a160ee21a6c26d105621ec0dec14f00860154015806101b6377c10e8117019200fc00884350e6a0d3403181bd077704e45d541bda3c205c400a8021037a1054791434d829e010c00d80550266135a0b2c36b029e01546d580c9002211e40b28bb7077621ec41584950a9e2ac41a689208777053c0218055007e00446ef821d23f624821b5c14f00aa36ac1b58929029e01546f3826d019200fc0088659145a09d465983758b5245021b5c14f00aa379c1368dab022e032423c836b10f620ac24a854f06ea323423987c086eb09b4326916719e10dae819814e82cb053c02a81651b550d8e099884300c5053e00d8433029e032400d803f08e62c4c322913b161d083620781d1057e4554418910d17c208fc2348ed4829f006c2d340c9829e117c0a78363041a032466f8645032a336a1b1c03f0192053c5d8836319be19141dd8cda86c7053c5d884110191053e02a820d0276053a106c01b161601547fc836281930e9402a813b029e032400d805515f22c2c582827506d5032671e80c900aa00fc566820d20f63372106c13b00a9059601f816500a90326064814fa57a0152064c01b007e2be458882a50cb2196c58785a91eb62c5200dc42707ea0154064803f002210d40a780630036045c39a813b027232bc7da84031961006e02a803101920dd421a814f00c6109c1fa801b00ba02143cb8d411a8e0ab4919842f19720a04106442f8ca2006a0a7c14f084f032400d806d094d0fd601f80c9052e090421a83f5084e00fc064829700aa006c12080311b963d543cb8d411a8e1944156874f20462fc2213c03f01920a5c1ba927d003601b4120803914e219445dd874f03a242848aa897b0516381415d85a30b56399419b867d01660d9a201c1750aee22ec0e143f5a2ee018a1dec24124490dd600d83418c9e0ef20a7d16b1e9e0152064ce3d0037015400d80e9007e0b2c064805d00220e441a080311d7903a600d83f51919006e064837501d210d401f914d00da090401c8055029e04b4033806309da469400d83fda502124c16f414f8c8a053a1fac64d01910dd61ba80550276019c09c803f20f632ba1bac0c90c8a03a40a7c03f229a01545b5803106ea0212074c0c9007e453432285168193053c02a80e9155e032401f801106830904490813923f632d20a7c0e900da2abc0648bc30092015423c8435006202143cb879b1ca2204c3d98829068234847da916b23ca3c747e58d2500c6053c6034341955e03a4064806d22962f0a117c13b19bd032601f829b00aa11e421a834103a62ae4064822e868300fc8a6803f05360ff466f834107e90ff60368bb887eb2ae421a80c92242018a1f5c13900ce377465a43e380ce47a403143958ade3c72074ccf1007e45340744165a0f6019a074c34519d901560b2863f00220e5402a803f086a03a45bb847310890e561ca816484af11cc8b4418f854a3e8a02ac43500aa064c12b818e867f137c8f1405580222de402a863f067d0eee1218830867f00445bb405580aa0592064c03f086a00e412091a5019241f202ac33f07760e5402a8195807e090c7b892730b5211e46bb8f9f055a0ebc34a8d470bde1e9c2dc88170609015602a8194877700441f5803e867f00440c14055886a018c008847900aa010c19f83bb1df22e4468584b1225e3fc21ddc03f086a018c0748671072b0044200433f80aa010c008847916e238bc809430f8c0a13c2074c01104ae2dd202ac03f01d201548a6830e835715ec77285c508d206ac6f6430f80aa01b40088b930c9a2d82074c011061e01b4074430f8022191456c42f38c0e0a4c839405580222b5201fc055007e095e008864516f1087e2b790ec832b004459840e98c8a19645b24055807e095c9768257007e03a4322865900aa3be41ca8c4e80ab015421a803f04ae196419f8f350c8a03a463a8c4f18f6065477c828100c6087c63c4055807e095c9768257007e196419f8877022e1914074843518ea313c5d28a871e623be40318c790aee05f42488fc900aa102420a8ed484af3f6c1798257061e0e56074803f0c8a31d463c84e703ba195463e430f81d200fc322864f18f50bce7da825701d200fc3228af700da2e9212bc0e9007e) (ReplayFast.packedGroup 6 0x44e1c9829b0046366c7cf8d770db2044c20782e11b12364c0fd41139f3e1b64089871b0d1e10d2089c29b086a0744303835f0e22360c21781f71c09043e668864319a9035e2be8a42804713c4011847301ad03a6239846f09d613a483c862281af181c147862880b30acc6f3402381d2008c02c88fd22de35da02cc02323a6016414d86250b5a24bc06b8cd70022332a06bc57d05ad02de3218657193901c632d83630c92329a011c28f004501be2ed92de80470164074802306a218942d68f9f1aee0fa419e40238c4a0764306907d089a0bb417481131afe008a02cc05908ee0a9c8b24059851e016401c805101d207a4334917b0c4a3f3c1939285231615f403882410b1a01bc20f844507c235e408a815a80e318942d685a50072474c07484cf00e200840f581b5084202dc08783e101ae048202cc28f01d207a48bd8059064e004c00e8b8d22e9035e0f681ff0caa10ca02cc6250b4a45ec0f480e900b2096c20480d680b303a40f4866923a6016447e916f059e324463f81b907061fbc0cb40598c4a16948bd81e9082a102402c845108821b5c17341e9851e07a20f8c45d254907a631285ad07261af424940e9854a45ec7e780e905be0ccc197823f03e503a60f482a50c4a16b4074847321e605444be89231e6644d422481f1080e103c1a8824500e907c61528625089242741e78a4903e228646828d231a2e3ed45e040e981d20e341708d76837306e41cb438d81d20a940f4823f0a2e0d42074d14f054a07a411f83510c1a1cdc1c68a49199603a466b438d854a08fc1a886250b5a0a2c35f43518c4a42742d6844d0a4225c41c6895f125e474c27b835124ce004468a438d8eb2130211fc2a50c4a2ad42d6840f033e1cdc8fd8dad14920e4a0f4cab5054a45ec0f4843d064e014422841f3859235da0f4c2a51f9e45ec16f82a50c4a16b40f481f3125e159c2be84b083e707a415286250b5a1af42b3857d0eaa12b20f4c2a50c4a16b42d2917b081e41f40cf873701ae106435e84510dae292450c838c81af07a411f859f046a07cc06b877885af0b5c4c287451301081e30382068a030a3c2e3421188e60842081c5cb02050e063ac838085e349bc17841ad8d6206b2186c46f06190fde0258eb686531234194438f88ea0e3a170c2e10b690b4616883f689ff00e427f438ba3f20e2a1aac07f0a0106fe09f8ec480df108c1aa806f037d148622689408a3f091483c435192de17444b6434780c630b2122c039048a07a41a391c280eb00e403a83511cc9145e7cf80390fde381227dc94912961cf44a6402392e225444b9895f0d921d0c01144f792e225bc3a88d011a0a196464844f1851e417a26bc5591911133e8c580391e45133624492d8837b06f45d98c2302c22fa20dec1bd173a058c5cb44c185b2324205bc0e7016e420c69f44b1882612c4256c4ad192112c625484b12542195c5e244b194b2296a256ccd70cb20e32250c87519c5124e24987590eba2622249c9630ea22592241c75f0eb6258a23ccccd0aaa333a217cd851b5a07ea195c80100ce2d1a167c2cf06550fd68328156872f0e5c16bc75b0e96262a167c2d7059e24da1cbc3f513050e0e1c1893e872710bc66b41978726065c4a9839712790e4e48c89170726249a0b9c015237d05be48b82d71229045608a816f02e6470a21ac4350eba1d344c5446d9c6632b2235c02521d510c61478624871b2e5468f8fdb1a2d0e0639f8757148d06fe0df92db038d07b64ee81ed13ce278a090ccb908620482193c6b1064d0c8e1918ee70eed0dee1bd8a39147d0dee1bd838d070228ea1bdca2f06f628c221ac9630e8a259a219cb4313c22f7c0948cba83ff07fc65641219232048448d4431886610c45c74433827e049c60241ffa45607fc5bf410f9dfa043a218c12b168d10be5bd8ce9252a3382213cd81079d10760b3813305a510460718e40880734e478143f58ea22602104c2091d59098e18184a301c2098a0edc0330946076a1e1c3c30846160c4f743e3800e350a1eed0d30b621dda1ddc033077309ec6dd4379806e007a1b5cbd3253e3692157c2ad055d0d8e32c837886330c0c09c8318869b0c0c51943479cca02cc01341db86061c8c3e981db0f350c664fe80c2860b13dc92442f188ee0a54178814101250bc623b85c285a7158c8d642cd9a7e01ea12ec08b00663162112c5ad0cf9081e0e8828f24ba18920ffc12b167d07be23983130d421c3c29041bd82ce22a20ccc0312195065613a8cac829f005c7a440c98ada3f5c5e340c79e8e0504178409b829a3d1a030cd851c0901560308cac807f00fc02a8b1c80c30f0c3c28c1280ab00fc57d822515e500fe8cd8c990452312200dc2811831004602a814f002206546f382810c7e32dc21a801b0192053c02a80110ca606546f382810136031c32784790ca2185c0158dab092a066403181bd0c7e00fc20780610f1635046a38ced055a090c20c4061886a006c064814f00aa004432981951bce0a0404d80c708f2194430b802b092a06f413680431bbe018410e82e5055a351c3d3881723e506f663f8c910e1a112c4b8419580aa4aac0a7409b80aa053c00880c900fa11e421484351b56379c140809b0f1a1e2c43d881310563fc431f8495096218443fa85271c7a06540318bb91a16339a0cac11b1772032e65b82b717dd))) (q (q (ReplayFast.packedGroup 6 0x8de11e825d08e608dc648857b0e1245c41b58c88846f09740ca823d0c1a2abc199864d08e633d455c857b0e1208dc8b88151066209d465b433383f60652167c02318c9097612e82cf191109760ca825d0c9a339a12ec1950c9a21d466f41fb8c9a06ae32c8cec832b065464240a384da057c0514195847a065419981fb0c1a2a6c66b8a9f046e15ec384811702a205145f281ab015a32b413a8031153e183454d847318b2463c1818dfd0a32127c06187b50f3a09720d5c5a903560fda19ec70b06b9065611e8cd7190a0ccc0fd8baf19aa333c158857b08e61c248b889b50c1a2a6c5f28237022e05440ca8728866733543238cd083f707ec66743319772339c4248bee86570a4c7928624863f082c91f4305990a21cc5d742e9975205a45ea42e79f4e0222128ce0f217d08f610b823c834f12242ab84db20d6069c41985f92571069e0b384db20d604dc419883b1a82207495c87cd1eae42ac04e85350bfa069c0238fef07be0942170caf908f62e9c949849485af37fc46d8bd285a74b045d342cf90ea321a15cc21719090aa6357844282df0fe40b7425b97c647046644245827232aa0c8c1510af61c3420981c3019a1dec1f98190847f19ec54b423590de1e5c810422f89021fda10bccbd0695056e664815b1771084e6a092e484171dfc1f3877483ff00445b641fb90ea33320fbcdc91bcd07ce06f88b8838f44ac40d87951c9902462bd81510826024479e90e9038d07b61e980311dd61f1a0f5c22b1dfe29720f4c13f20fe0812048c57b0e1a02420e9c3f502b9072617d8f75200906fe09789908377111c6a241b9873602ba0adc037088e0f6a0a3c20b1489044e19f8f7f0a11043e0618f750a1101de28682de805300a46678029022501860a48473012500a60308029037101860a3847302b6158c0148cd50e4a121c03082a11eee3f845f240618e7601842c1802902b61cec0308563028e335439281bb195a11cc08781bf01a232fc2478077130906fe5b78133175e10740df87c7161239440e9818118b106ee66a84871eee2f942c18700828f056c0148147195a33340dc81370376403c58481bf1d1a2eba0dfc167227a3d7416941bb999a04dc5b78e0110761e843e68181083a31647668bae828f00a40a381b9990a065e3258cd4828f0a7c030873b0b02056c2b1802919aa33343928487032e11dc49181311eee277c0a38be4832f33542438725021e333439d85810ac62dbc09a819f0e6e277c1e08c590066065c25283a707620e0452f419796de136c5d7816722be3f5a0adc02900c2307a03bd2e10e621b7416340298cb601dc01480610c92056a0b7c0df2365056e2398b791852323c80782a116263d847f08bee80ef018401480770c922de47468c8e80ef192423d855f17722de466f8c29191e059c8078b1325d235b2014c64900ee00a40308c29191e01b40088b1319923bdc247810389de2fba03bc6490caa00a40308c291772323c6768167168a32dc20e81330f8e3ac47288b130302074c63140298c920184014847b1852323c66f806d1fba2c4a014c0610caa30a45dc8c8f19be33b40088167026a33247588b13049e089c00080291ebe036c03b40618206192c0ad8061014a32120adc649020504860088c828207335432d8061014a323a030c1210c96040c0308c8482433354081c0610c92040a05dc2930c0e02ec92541038cb6323a030c2f100c22dbc0308120816f3d140e5404d85120132030c73b059621dc011806108e6040c05b8cad18b209ec6678cd50e4a0a24491894c8207044c6e88061016e1cec16588770046157c15c864900660ee465b40b78e761c548d18151053e103c81792e11e262922030c10316de040c66781030e760b2c43b8023199a316403080b71959040e08181218c922de2081c73b059621dc01180610206044e3248ce68207192466f8c63196e02de3918d6b0391018605b82cb10ee1cec92a80608177050c05d40d7a082438c80640bb860a187a05bc0d7199a2dbc5848479199e2ebc05b84db0206010465681bb053e02ec3038be5203a3f8c76240d78e760b2c43b802301ae19246738cb719be2c4c5bc8c630dd604fc01784fc81af374439d82cb10ee008c3248ce719be2ee45898b7918c600bc02081bb17de050c425822f15a102de6668b6f08f2333c37584db020606fa030c0611b36103c05b80d68177333409d8b6e816f018438886bc80c301841548071a2f63f3c1c440618046018405d849323a60a4c27d8071016e2e0c2958c8a8177008c03082930c4a1a442d986bf0b22163c18f831d0175018614f840f0c4a45fc3988d6f1491008e01184771e962ad40a08500804701840118d9b03a23e7c1478d770db20fa496f82c906620ccc18f8121022610d4648815b228208440fb82fd0425056e7cf86d9051e056c6c9895d03f5056e1478f9f20f60ec4195816e82270a3c7cf868f1b3a16a48a0811303f504861d488fc822b050c10b406180c2045414d8374822b018412180230536216c9398f9f02271b641d7871a820700ac58440618536044c8a080230226045438a8473053607dc6bb82bb057a282c2808061028a42240818415157e0cda081c1451416422415e907d19de040c55f82348207114408141158046044c38a829b1b3607446bb914103ee018421a841505c23c8a030cd8300c1) (ReplayFast.packedGroup 6 0xec4122804108fa00ac0e082cf1c72305a167c04108fa00ac32482cf1c7230ac1e08c08859f11cc13d9193072630aa122c399048711f401580410c7e38e461341c19c72308204cc0710762090c0e08099065e2ee4015824522a20b3a122cbb900560914167c237209909165dc832f08fe091204cc1c100e2090c1d8809901af19145da4099a4fa02e404c82cf053e454438a8151081e22f40118c5d18ca0bfc2ac80d7179d0b3e05c8099059e0d2c50581dd00450b3e05c847d04890266020847d002200ac3228cc522e6338c2918559104e36ec6a0827b01324104659815f13ee2faa12ace7b22b6381205cc63f0171070693e807104860ec412a8ab31772070467884730022332416782ab872633d20e0c47f156e172c01583a30382339c11b82ab0a45070623f802b0aee10441408cb702a2103c90181c105a5095612183b104aa0e9a1c1c39317750b3e8b9802884ab11cc12a838300520e4c167438388fa0e0a12ac47d070600a495a825487074544122c4e7002245cc0ee8245072a332a12acb4504aa0e0c6744397881e0e5a1d3c39904860ec4020802b0c7e0e9a121ccdf0486191466d42438762337c22f85cb15422a945d883c518b60acc6d5837d048620121e2c0410056038c72d8e41216a1e3413d815f1ca232bc4fb918917cd0ec61d88b70875700445b6863f07562dda1e0c7091ee10ec61308011075f2db41d5d1730512181c01492b316f509861308b78816f379c06f80b6875315d420b84e0874f038c72d90b50f1a057c72883eb1b550e8e49990510f350e6e0ba91b0872f0a1438942a98d620aa21c9c70907190dee20d857b0ef61dfc76d90f706f50e0e6e4872283831e6c43d87971a8201040e08d2a85af3b6c3f8870b07950b4e0338daa80e301c457c807105a60e0c16b9139181d0e0e0388fdb16b50b4e03882d286bb104c37d83ca84330864698862682e305c41ae41b39a82059c1c18362831b050c207828506d206341e2869b0e2e182c0d9438d8c0e495a1c1c63320550e063818624831b050c0c6435f857e0a1422b435d857e455c00e80a0866311ec2a985328557483c6dd4255805232e20f4c28103d1069e28280f59eea3d62046c1310556142a038c33106ba023403881a701ea0954588809b20dd095631f835c834f2b8c0a08f47012501c67468aeb0ad611f456d828700e2137c08f863f162211dc30386290dca141c829883280e30a1c2b58a6114c62b8c1d5813704aa2c3426d915d0c9220d40d3850716221b94038425580222c1c279848d0712024e31f8b10811b0d74198927d04aa3a341af81411e8e18fc55880b9050e024c046917d08c2118c00b908904ca41b46ba43759af61bb41ba425584aa0cc21afd2c106bd0dd6373866084ab3a3489c825486d70a8460d8dcc86bb0d74589436389b64ae21aec3311d1a0d721afc8db172d0cfe19f8c2886bb4b045dc4351824a261a06ac4bb08de03521a5c64518bd0bce15682f2867f41c45dc433180223f6c56a8b6d10b24b0459842438782090a197ccf10c9e33b2121c2971ee216a4121909a86570a4c30390f483af47e4149860705e60da4134802103aa075c164916f065e0c741f787ed2402118438891f70c550bf60e88f9f00720dbc00c82fd23863c1a027cf4b0072013c0ac42ff8526063217cc12302d202b480687491ecd0ae6028909f243e125c73b425d860604e405e42378ab2339a0d9cffd1e35065e03c8c53036505960088cc0800308dc000819702c908de64281978002196c0cb800083330044663417389da37740af8369013a0ab45ab40a38ca61192000c001014623bc64840a3846e00040cc860d155e028c090817304b90a963228c8a846f028c0cc80010c1a2abc11b81fb02e7014424683270af205ca11bc33f000108060088cc8833306646468199090a00020ccc00108ca194c000400382523a5c00183e2832b36dc86a4001990a00041788330800300046424173888e268c0b9909e80032dbc15c80a3000206548a89210832b000405182f508d9000615c80a30002335c79c915108e61c242bb917122e632b45f28031046e066a000ccd70146000415c8199199a3ce42bc870b136a104c3bf877b24061234395860d15362f947fa819505261e5c0af86251f9e34f434885451d0612d41b08d9f0655066679c870b0af2104c3bd872f0e561dfc4da870b04020d740cc4201a1f2066492d8039054a0be4312851f1c09066611b8f4318b1000605182b9195a3ce40cc8001175d05ce25b84b50b7e0802000ccd504ea02243cb879b1a821ecc6ae8001000e33340518f390946030c17f830318b20a3c6bb867900de05ca100c5c1081a08042704199995a09d411b819882271bbc21484df07461fcc40a883302250cc64e28cd2860b15e40ba9281028a0c1406981c30eca151a182c4e702ea4a048b880d323fd08de3cb8d4119aa0c1465f41959fea1e5c6a08d3d1d6a2ff47698b98814708f417880a282ef00cc88e40a381462d6c05182ef16de028e11e860d00fa0654557823700960cc40bb88090696324426b8c89191e320c22a842909660d4464384730af61c248b88bd31a06028c46143518852136c80b8815107e10dc31a8530869708f43068195155e08dc1988177067f0044199c64d199105de02584470cf605da198c19503f609766458645191d)) (q (ReplayFast.packedGroup 6 0x1e6c3d98dbb00b615bc0fb8cf317da106c10a419980b61194009805b00ba0e44646847f0332309c0088cc700a215c40d781b51f6e3ae414c82411b8a20bc08b82ed01b61f348fa41b580b631840098c8d00ba0e440cc8c2708fe06bc7db90c510522fb43d8829d196a04dc1eb41af80b6004c646838f1f25066602d8013006e32340d78841033106be009805b191a08dc02881af1d720a646e281b520f906be02d80131cc2337411b8565191a00dc02889c119d6423c65a805d0722318425484a3061604f41818655139e28dc6798141035e15e45f689ed02d2339211bc05b191a016c0098037211e32d47308cdd08920b04630834f0952128c1a6405b8ca6016a118c01305960004118405b80b6126c009405b8ca6004c15c805b00024bac607405b802608dc02d9221068109a6009805104d20a846e242379c7a0ae416a82d7097200cc23f8dbb0c7e08da16bc2b904fe12e216ac2d525d60ae216ac05b24fa0d0416a801300a2123422384410b820c9c1668409057a3a4a02dc01100b50ae615c823c85a7004c0008c0e857312fc1a0863f0022004c01b88411991086e2e082bb0435083e207824f041d065e223807b01ce093c0a281970572177c2e082cc859f0514121926485830a6427f41b981c206e215bc4a31ef10a86120840f221a10141bb42698026096e028825a84c31b941d4425b848637120e7c1cf220a37048414245850622ec83e4243848200e485082831b82381210cc40f1bc2054407381c302fe34fc4349212842b15dc7e1420f880a484c16640f58946038407a8968841b04d41fc8e1d21a908263ce87cb0f2e207409a81671d8e3dcc198408d89460c0c070808c81a70c14940817507360fb40698546840f13b41fe41f7815a048c93d4173829605ca0f2c64d190506c614591fc830f1ec46a092b082af085479f8ed8817315942b88b4e80b718fc66440138026194c00980110666016c1d9801281470d940ab890280b706c40518aaf0172061c6b9801300b60a5430392b30a35016e009805b059619341d28bb918c60824673405b80260b2c02d848d064e01c205cc0b9014506fe2a9856b184502e60098477052a181c32d864d0c5233d438580b8832b08ac01689548147028c0c3c1fb0025028e0098187014606545a2864d2582337a0cac19505de193465b8ce704ea07da0cac2ef22e60b2c32683a5032a32da0c3c1870362004c17780130526196c3268cf51eb616642d48c63044609c42014187802611940c38aaf002606fc3268bb8837f181c33d848f05be37f42cb8efa830f061c00982ef005606fc13a8caf252a32c20dfcdd1059636ec32681e50749061e5578187036311940094187830e11f45bc8fdb19bd061e0098187059619341d28b791fba30a20c3c48d036213cc0ba84a91bca416c0c3828f1f3e16a490e8d7706de19f4184838107da153425b8e4317623f6c59841b1830e16a4103418780260b2c3268a1b16f20b042b283a482cb3b640d8405b852a181c00e805b04d23d3489241218c0e4aba065d1431f6e30f2062c29f05ae1c2c1ee92508173123c1c3885e81271234038c477061e0f2418b83888027004c57c8093002601c46438485191a323c23a83428127004c64782a500262a3c0388c870242024c24780b9191a03140e8828f1f3e0b7c1c5830d06da3c12062c01300e2321c05c8c8d08e60484049848f191e11f45ad802b22e6031426b84511b7649d4851826d04324492062cb5b151e45cc1c584d7143636ea05cc0130909024e0098c8f002604840388c870c7e32348b98c8909ae0b82009c013012600445834093802601c45858b13012645cc144860700524acc58a4099841a210a009c0991d1a02640388013017200445d640b982ca004405c8cc71fa2018c06f802d002240dc22982ad17c605241b54013813201c405c838f019603145dc8bb705423f4407180ed173a004c01d90d7030d004e7e88b9d054219145da820f09da052486b8dcf00261c7492281bf0e2a1c0412b917b0a7617720dfcba3175607bc0df420f9fa22e740c3cb971ec245cc5d940c59cd600b423f818701ca140c0b0815f041e0524062871c841f2fb48b981bc830f309c61482a124d2038c85a82ad22e6255c26881bc81972ec466e9269055a234c4ab40b98876129c7358e4705a90266038927d0132032c05c80111992191466240b9817200446d340b9891e114485191570171032e12282610022083c0658cc924ee018a065c24504c2083c0c38c29002208fc24780cb009a33c2065c02b0ae246641218dd119ce36ec77b82810195090e072857102be06146c58bee830f09840c38011047e123c0264187848a09841078187005646640af863f184e33941618bed056e32d409985931b55061e008823f057e46640c48187030a34b412182850e9e18fc3248cf2848711f431f8c2714a636e2107c011230a2164661825b198e19c41218559005232ac1078cca84b700448c28cc30896148c44a88271402096a130c01110b23302122cb7116f209145a5803d16ee03441d74245814a0982121c40f053e054478c871522fa109a107c70906f507060a8840f0aee3f2204cc0710762026412181c101ae00ac838820f048700ac19f41c18762070493b8b9c838307041d8802b048641c45a28c2083830ec412281c1176211cc32483828383) (ReplayFast.packedGroup 6 0x2eb43248bbb0c9a01cc5d3404580b611cc0028649177619341c98ba68043004c02d8ef30042004c0368400804319340104017802e33b4009804500da005c1a24045802e008e0028bb88043001402d8013174e403c59840178c9a0a94009805b201e01b400b847d000a40645984017802e0b4a00fc25b0891005e009806d01ae001602d8013000a45340108013002e0b2c000801f1851005e00b8021a5d6008200bc013008a014400f8021000a30a46478ced2316005c3628cf51fb6087c66f85770045011600f82008043016c0098005229a008400f81aa8043007c02d80130042403c647402196f2007e009800500b6453400f92eb000a016c022864516ea0a9c02d80051e96008400f8193002600e404b8f9f1aee013c0e883ad00de07e2022c0210026001402d864516ea0a9c4928013000a00e404b8f2d00b50086009800500b64534010801f0c8a2ab40088cc5000a11fc02d860d155e004c7cf8d77057a19e41b082ad05fa43845f5402180b60014009914d0026016c80781b4803f007c1108013000a016c8a6801f184a004c002806300a2016c6e28017141230ac10f80210b09007e0228105003e008e0098001000a016c14d82411f7a025c3068aaf0045007e02d80130002001414d82411f7a45348d3805b00260004002829b04823ef48a6821500260004028848d1b8a0c9c073801e808b016c0098005229a35cc0c14021a2e6160a00fc0131b8a016c14d824100721834557918b22a23c8c0e780211a7e10240bf82e3021247c200bc013000a016c14d824121a622ec176400582f200145bc800500b6018466f8017008a323c0fd808719ce059c2b08013006e064c23f80cb218a007a030c017000a025c0228c8f03f60184043c05b0022332455c860d155e024a022c045010e005c002847f2446318a043c00500b6337c239808700520aaa043c05b000a0312022c01300b6403c5bc80058172011400b80870c9a0e94644808f0366001400787af1c3502e605c8017027e04d4022847f0c9a021c0c98083188e00cc7eb87971a8234f44368bd309e6066495092c6827f01143268087190d02e632680870c8a004402d860d155e2a3c0f28c8b01262d6a043c0b9010e011409f80170066064c2ff80850f3a1f2c11392d319b104fe05c8087008a005c62d8c5d011e08240028fd68173021c05c8033002e011423f8649027e33847eb87971a8234f44368bf109e606641318cb8827f005c3228045010e02e409f801303160144246832700e5062e0198017002211fc7d98cc0827f00cc23f8fb319b502e632486450022317c62b8c65150a01ca043c01300b6403c00b8193008a02e43248b7116f606d40ff8447010e15fc5b988e9011d021e009805b201e29b4039404580b6193432481af19221c240c5813f08e6191400b847f0c1a004c02e8c4719122a3454485710066059c1618321137631fc8c780870f5604cc2cc87970f3a1f5c6a18d410f960024022902b235e0b440f041af802e15c40c5805b08e6192423f8393168a31941dd8cb88317062c09f864d002e025c0308b5a8317004c02d900f075504fe0c58011027e016a0c5c05b22e6139c324801100b60774665413fa2e6079200fc82f17de1f3400f8e0d196d03168b9820080c315c402d8013006e4a2c0c98607052a018495981bd03160f0a039c013049e014409f805b05120314039419980b608dc3f64179a5d6005e00b822d0332005c009806300a2016c6148a7b0c8a19246128c2b049e181c144813f2566031461080731846136c0df901e80e7004c127844700a2016c3068aaf091a268c22084b7096a16fc20b83370d7617dc0398322827f075410d40c588160af41724017802600040cc80c500b649540088179002e06bc6648cdf196e111c391813f00f61e6c06d84a3060608ca0d7c0130002004402d860d155e192410c8ccb157e06bc776421980260004127925300b5005e01980130002016c92a801101061834557801719922ae465b8197088e1c8c39a8bef00f61e6c05680db0606471200bc0130002004402d860d155e192410c8ccb157e0a244208197002e08420bcc01300020314127805b18c619249298c64818b09a401982990026000423f805b057233b455c8cdf0caa452c2b28cf5105236ec20d8e5104f602140bc8cb7022e031215cc2990c8a19245568cdb19de05e4250429980b611cc0098001053233b432a82aa8533016c23986450c920e4c67742698696318a11bc15f05e640aa10cc05b08e6004c1c98000842b004c0088449095e25bc66286b3199506660cc8c290026016c10a900f0332088210ac199169506d60c18b78835f0af415d8447059905e602d801300020a243068aaf02f10666009805b0002403c5bc86450c922dd45bd824f24a5024601b908e80b7016c232801300b60244613805d072245ac02d8091184e06647a78b768323123422084d5087d024602d8c8d002600446638051156202441348d4a8123016c0cc8b77012233740c8887519c9064602d809119ba159425484a312ea0fec845409180b63184646801300ba0e440088cc7012e2ac455781af19ca06d465a83fb19e606440cb8090836b156402d819916ee00cc009805d072211fc1dc41af80b632340098ab1155e15dc10c805b002632340cc8b7718c200cc02e839108fe32d413d87230606)))) (q (q (q (ReplayFast.packedGroup 6 0x5c0c18399058201843cc80610952019c16b8069055601ac321801280d7067c303829f081e3ef4928870b049608e40ab90fd0b621ddc1e383291db501a62518011089216ec5278643213a49440094067894604ec2548031069600fc0ed827b06061e7c3cd87d70f660c6414485d9142e0c44510403f86f606041a5402386f60f541a540218056140a002c021000a060c16b80e307220112010c0050046060c010847305122d1469b834b1e5209ec181893c80430b5c1d182cc800b001400dc00100b500160c182cb10ee0014011801b00b6093c010923d1a9e314c01f8197040d00fe14482108043111c01084ed028a3cdc00980290aee034a010c447002249541a5827b08e608cc3de8eed07260a2469b838d05860af400985e51ae215dc24e401b83060b2c43b80050046016c010801b0021008602884470552065c1078067049e111c03c803306960d3c18189cd036e00fa00dc01b0042153c2bb82ab072e0e92010c01b074e103c0a880cd0386378412780210be6083a010c40f049e01ac03482ab04661ef404782c2803701241a580210aee006a010c34b00920084069801b859a0b0c894801a807f28d411982cd03ee3d1400d402186960c0c09c80490066093c245807f04660b34056863d0036004c3cb879b083648cc7de86b71a82204c8eb87b3055a097c18990291f9603e4517400583de008404381ef0042008c018848b007e0354037895500e63864508817903661e348b98e5104d21c8c00281d70695035601f806f12aa0362010c39903de060c0118021091607ec10080e301aa0d2c8a884d303fe34ec12d40d58e461e5c3cd8d410f6635b412e815f05d100861cc847303de060c01180d5032a03b4010822901c624141a3825922e60e4c39b82e3046e1c9448940d58066122c16b8041045235a40718a110f1a29440af8e51055a1c8c1a5915106d60354119425d80660972174c0ab015a397412d41ef83de00046128647181d07be17481ef09a60e6c1d3c2ab072d07be174818300460e6402d84ed028a07bc1a5827b027226e2174c2e9168a0e621d2c2c30466004425984cc85d3060c17480228737309431d8c2685d30e64239834b04f608cc1cd839322e6004c17482c287370d2c1818449069e0a2450a439985820e5631d82cc871f0fe413782dc82930e0400b838f02910e46017804104463c5a0a4c3910292064c07680e1120604bc46c834a871f42c401b838f023b43641a582cd008a3d240a4823301c204721c7d0b11c7904761fc8161023a0e3a1c8c23308a60b5a1c7ce3b1da5021e62f808719150e1e55e90b28707059c9728f5d1f510ca6194833686db43e42d88e048153377490c80a881630a1405842fd8cf23e7c1b682fc81630da40a58ddd01523e1c1e683cb07ca0aec0588e5287030184011c02300b50be611181088047005c01182b8809f431c02240238046431c02742e98ab60be2002c00505d10dee002846c807f001401f4055800a01521bbc005232d0dbe002921086d700148134365800a34621abc0051a290d360028a66869700146564345800a2e1a1a1c00517090d060028c36867f001456b4333800a2d32198c005167d0cbe0028b88864f00145634323800a2b12190c00515810c5e0028b1e861f0014636430b800a33f2184c0051a1d0c160028c3485ff001464d42f3800a3252177c0051a110bb60028b8085cb001468942e3800a30c2170c00516350b5e0028b0885ab001454c42d3800a2a72166c00519a50b0e0028cce8583001466842b9800a2eba155c005153d0a9e0028cd4854b00146884299800a2c82134c005192d098e0028c1284b700145fc4237800a30e2119c00517c908c60028b98845b00145fd4227800a2ff2110c00517a1087e0028bf6843700145fa4219800a2ffa10ac00515c908360028bf2841300145ea4201800a2c720ffc0051a1907ee0028c3283f3001468b41e5800a33fa0f0c00519f107560028b16839f001463341bf800a33ea0dec00516f906d60028cf68367001464941af800a34020d5c005163106660028b22832b0014576418b800a2bea0c1c00518b105fe0028c6a82f30014624415b800a31c209fc00515e504260028c0a820b00146344103800a31ba07ac0051705039e0028b9e81af00145de40cb800a2b72062c005166502e60028ba8812715dc2738145211205d41ab408f82fe484c8424087940a2c3a039c043226101be002864715f5018e0028b5d0002065456b4061800a333202dc005183d013e7358045800a3212011c0051cc22c22010c00515da35646054017800a2dba009c00519ad004665f800580b6008400280170026008c0088cdf00da323c2b88031203e038407a84d9041a4a445f783bf196d0046011805b00420044664804519ce005c24787070205011602d837f0045005e1188044800b00440108017000a004c0ad8b78804700840114045804200140098bb900da323a010c64d0042013c0308013008a01b4643801708fa001402d914d244611c2030c04f00c201140108011047e005c02d860d155e004c303914d00c600cc161806f091e192416f84ed1bfa3b945f8406f8026011403681e480c70014009864d08e10186022805b06fe004c022806d0c9a3222027c013008a01b4000822c808b013c0228021000a21d45d8404f8022005c0028a711766) (ReplayFast.packedGroup 6 0x1d60058041070e42cc03a821a810f002c8598815103639443d680871a8e0ab43038eba811b002c0e7810503fa42ca043c34b06de40f203fc00b0082001403f820d179203840b092b5035e15cc6c6407f80820e1c95a8643043101e6020848b039e018c85984ed1032206c0ee87cb0f5a181c0b9815b069615cc30e4075a46a3f5a031c041039e0e1c11040599e1242ca00fcd590419002e00f804101ca017400280ed001613e47444041800a016a017cd3d01fa018a010c34b02ba0c0c4ca90bb139d007e00f82d7002e0d24122401f80160b5c002848b002e016c0c1900f094604c42b482cd0bf202341a5829d046605841e88e850f5d002e04b814900c1001600f8193012e00840418005005e13e4005848b1d8201040158d290f4a39440428083012e201406d837c8083019c00fc00b0326025c0108083000a00bc2458d77055a007c8488d28803f35dc15e82bb003e0b2c43b82d7055600e412081b0803f35dc15e82cb10ee0a6c16b82ab0482453400f8074804301640058021002e00ec55a800b012e0102039c2fb043d0086039805900420112039c05900cf000416b4059801601646b9801680b3002c0c98097000a11dc04d80c6805f00bc0c980970702020c16b800b000a3b0424580668083181c1478f2a805f064c04b8381010601e2005c00b059a005632080448017010400582d7059a00540c1805905460d2a00ac0970326020c1c08015058600bc1a8834b00d737ec1194041812e064c005808307020054245800105860b342fc804103063ae40f18117046640141b58f8c80830004048834b012e064c04183810dde17e400a82c300fe154426d84a3027a00d4181845b001e043a005c08710ee064c04b8005002a0b0c02280170556002c16b80410696103c14b8d3b0466050c389806a8083064c04b80170056010416682d505a60054161800509160a0411a8de701ee08cc3cb879b1a8221ec31e911f0506004c0b5841b10ea038c09c806100be05142ca89bc8017064c04b82cd0bf2005c15580150586001424580390482024c030809f06960ef414b82ad001608cc047807320c9024e0c98097000a090400b8015058647ec049400b82d2211c793800b1d4d024e166834b0502212431e8233059e004a010ca050305005607a8021002a0b5c02080970326020c1c08093251208ca049c2d705f61ed43c88e5b05ad005600a80878c820b3200ac0f505ae021c0228021029a025c0c98083070213e4245807f211e0b3400a85f90952454c251823309be0bec09287af11661fca043c0f505ae01141a5802100b20b340c1802f84fa00bc2fc80970326020c1c084f9091601fc25484a3027a038c03484df0466050414389be80b3025c0c980830702122c03f81e304660b3426f85f9094600b40434021802e03d401082d71d3200ac3d286411ca20b3402c8ff300c1016616b802b22a20d2c0cd80930465008643b8193012e005c00280f500420aac16b804500b203e4030802b0b960b5416981d9027624ea07cc29b0b523dc423985771e2a1bf438489b70c4e150c25a844a80b3064c04b801701ea001416682d70056172c16a82d303b2016415982f50109016616b85cb05aa0b4c0ec834b0502016207ac097032601e40418381006e122c03f8001211e403c1a582cd0bf203d442092bb002208cc024812b022503d60c9809700f20004807839881b741ec0eb40d9885208ba06ac73b0339034e0168fbe809b3fa402640cd86a6144204cc1e70131030e2928028817711dc090402180421e6416b40738c120952010c04505ae0b04030857709ce00ac02082ab0916038c03980671cb6008400882ad0f1a057c2468e510a8a39f425a860920c222fa03cc0790596000203cc00510ee01e400082ab011f092401c81d1048a0a2c107915505423a7203cc00510ee0004155807900a202ea03cc00104820aac224808f00f102ee6e2808f8072023c121409f89b615440f4408f877a0a5c12082bb057a47f420a907c810f038c034406ba0ca0da40c6846f0c1204541ae40698dde04f42848833106e1fcc3d9800f017d019e0718a5080c7350469e809f055e03fa002c05b000a005c03180010062019c09d84a31fea21d43cb879b1a821ecc034806b017621d47fa87971a821e6c3d98087094600040c58271052612a44a140878002021c04780bb9d320bec13492030411023e320818a80d70d2c011830301c6030c192818a80d305e474c813e80cf04141798a050355018e1658877002e00c40318005030601a40358067011e0b5c7fa82ab0f3602ec3d982fb0465023e251813b0696076c13d83030b320a242548a1715521892033c4a3027601bc1b98285010e09fc25482d705a60b544df8067028608ca043c3171fea21d43cd83090f66480c17d822c80f70b84901821480df128c09d834b007e09ec181879f0f36303440387b300460bdc06180e3042a02ac18b82e109e61bbc0ba862f073d01ae251806b24aa0d2c254827b06060a248be923b142d01ae127806b050a45da035c4a3069600fc3cb879b0f3a204c3d988390046036c03d844700220b3443084c9056d01a6002806080cf17e4251848b05f6137c3d787b30f6e0d547438e85106e10b421583d906ea1422031c00500ce0004031808700d21e6403740698c8e0bca031c06301e9019e00282cb10ee)) (q (ReplayFast.packedGroup 6 0xd0200ec02b126212948cc836102be03243cb879d1a7a1f2c7488bc70ad23522002c0a5000a0d7c8c2806d003a0cfc19880f103920bb200ec06d003a0c5c1a682e10132303413f813e803b04ec03e837710b2007418481e100e61ebc8eb82a4803b128c8028959106e0ed41064005814a0014961918506f601b400e833f05da4b5c0de401d869601b400e8317013e0b8200ec06d108600ac1a5802f05023034037817e800b0dec0529185069601b41bb800506860d1419f833105da128c071802d0bf202042438068800b0ddc1a5806d057e210c42c8021003a0c5c1708005027d00861b282a5020600162a88004803b202403e801d0612087c0f085f90065007603e83770aa2008482284390bf2057c00e822c80430c2c00281ce803b00ac03e80a7014211a400e826b04ca0d84136808b0f2e34f4010800f1d91002e03080450016085c01f805b0046011c7798016808f128c254856901da03844d48585065611dc00b403f807e016c62884df008e3e2c119404789b60b0a01fc05b0ad204d416b802b01ca3f643cd879d10f61f2c10181a5006f479c0084023808a085c022805b00463bcc1a583f9026e057425180e10952265423589d28047016c1a5813701c2008c07683f90ad200fc070834b07f204dc2b481a90f9221ec6b9803705ad00fe14a90090696123c33d8389007e13cc2bf8997134a26746b2810708461c0c4d08385135500fe14a8159029e0c3201bc1830022088c0218a4480170184005803700ce011400b80011bfe053415184a9030608cc07184a3044604944ca90bd136100de01b800b000200fc18b818b0c820a6201fc03f008e05e417f827f094604ec6068e8b04d21e6c3d982fb01a6498c10440478056011c1b281031a9a088c07184a302763dba023c0470c8221d49018308808f12ac320822c8043204c40487f30bf200841844037801600dc9378016808344647fa4037801600dc033803fa3d200ac24c8232806f011400583730002064c0188037027e09c4251813b1d1630343cb879b0f3a34f43d9883900f6137c05681011d6a142405f83d9259203743e1816c806f00c424c86d50465002e005823c8067010c089402f8062020c037830e801700bc6b9801700c20d2c2548045051e09d4005402f805e0bc400b402f8306020c1a5803f0f361ecc030806701c6128c0e54023869605741fc891d1c4e240a010d12b061500661b88010802b12ac1064005a54635ac1024003854e0014001805a8017128c4a140038032000c16b8015001600dc010811d00c100860058015059a0384001804500320b5c2b4882504660de41a583d30f8e061c3e2400b802a0b340708003008a0ac400c82d7000a025c00b812d0042018401182c11abe00441c1800a804704b40188045004600444398f550f4a08cc72884d3229a26ec04540238376060c138917301160b0c1098796804313e425184a9129e0084486401580060052010d20d05920cb48e340198006013a005d1730585000e00182d700163acc020400380ba000c0118019229a0b3200cc00b008200842b481350bf24adc93e80390506074485085990466006483689d106960a2c81182bb05560cda011c59b0582002c93e804109160b341558ec11f3e01641b0801121c20bf41194021804245341668061244200442fc8041001600bc1a581330c7a008c009402f855642842d1803904820a0c702869f03a249f44bd828b22aa19f473280311eaa0d9c05a823280470aac850803904820a0c702869f0b320744011870d016200c47aa823280470aac93e803906960a0404482e701e61e7c0b382330a960b0c00c861b0a6e0982010c06105824284141803906da09040e8927d00160104245863b059a181c95a8f0102ae0ab402c8021143200a48b9844880433e7c1b081af064e0bf487082188007000c0058041000a122c0c1802f006604b404287971a8234f4030886d04660084011402f8006060c00580411fce1e7441c87cb0f361ecc3cb85f9006604b403092b706c608cc01782c2804700cc1778fd70f3a1f2c3cd87b30ad204d404180e10946386c80f81a5004602ac26c8e12805f13cc2b480e1056e386c0d28007869602ac70940038006002c02081830066001c16684730c0e0a243138b450b320d2c099827b01161e7c3cd87d70f6606e2003c2d705820104005848b005e00440288447001601047f387971a820b4c15582d524fa122c07080470466001c1a58f87016205cc05a866c800f3f9c3cd87b30f2e3504155927d0c7a0974009800703223d5c1614047825a122c3cb8d4121561e743e5879b0f6634f40198161015a3ee4751809d034603ec05780bd008e139415a833b0f0500be7f387971a8242ac3ce87cb0f361ecc409879f0fae09fc01982d305aa01247aa8d47046602a41a5836f0606038405e80c1001a3dfc0ef82d123a9000e001800b072a0104002848b030601840198fd70f2e350469e886d046600860c1803300c23f5c3ce87cb0ad204d404184a901c2128c80d81a5004213641df4003872a000c8b992b5000a160c02082c301aa004a001c395005e000c0058031011a021c008402f872a11cc2e5807900fe491484e802f053e1c54301402f8b961124005834b04f60a2450e80108007002c020848b00c600cc03a820d036a047c0b084df0ada000c3cb826d005d) (ReplayFast.packedGroup 6 0x1f2477081a3035a057c6e34007801a09b402d800705ae037c04182a70006060c002849f00b2002413a827906960b34017907b0b52012426e804100a603ac051400d800e0b5c02d812d14ba1e6c43d80df000a127c7c7400980b2011401e8ecd0599001e02c806d008a000c03d818280070164001806d00b63a340038005093e0a9c01e82cd004e424c0244003800e001424f805b00b2000c00b82911bf6002400682cd0c0e01242638046801b01140038003002e0a4400482d7044637ec1198005093e016c02c8273008e054c024811901be26b400a898e801324940234003847a001c0418b450005001e02c8007008a01b416b834b000a127c02d8009002e09ec05b400980b200c4003c05b000a127c070834b000e0b5c181812f006a03043da879d04de022c00b8ef3042d001e181812f006a09bc11180df00d203040ef87b500121e4402f400580b6001400382d7002e00b406f800f069600e4022804b00c2060c111830300d2077c004800d00be388c057406981be1f543eb87b50f26051a030c007002e01146b982168097011413b826f059a35cc0c1400f800e005c007804b0089003e02d800f0586001c00b806b000a0b5c06f8007002e1b7c0b1811903e601a469e83ff00c21f1400981530e1a1f840d240698aae1b7c0b1825080973a3402c403980b2001c01bce8d002d003e02c8007002e003c0184033800e005a018ce8d008900561ad805301d5003e00380170596016424882ab24fa0a9c71e8647059a01c41604007854e003c0228641000e0b0c02c80150599001e007823d006208cc023800700b6051401b403189c6011c153800f008a01d4007800700b600c4022800505ae00ac15580330696066c3cb879b1a7a1ecc0568e8106c23e7c0c180e304b900de0078045000e016c1538f890c96004a019c1510e2a2f741c540318252049c0308b450695001e0078045000e046c0198232801f0164153800f01a22164008402780b20056027837f00c1003e0138233054e016401c82cd0bf200dc1a58127002a1e5c0188d3d00b247b4866800f0022479c7b34037854e00e41668059004e08cc00282d70056012c161803700c23cf41fd8012806f138c24385f900fa0164094856d0f2e475c01b8e84809707040234039814a0162013c2a7000a0b5c02c8027059a00e40b8805a8073001416b82a7004e0b3402c91610022123c252804f2126466408582df00c100ce09a813300c2095c1a540278106016401e805b004e00c68c282c2804f01649618018800f020c0c98059000a0b2c003826d04e209e413a8183059a0d2c3038267005e16a40138041031e3d6c0e98425123900be02c82c5054e0b5c16080ef0022217c0af81650c0e41941198f2f03420182003c00505ae00ac02c8a5d0f3e1e6c3f3887b197a0b340188033030600e4149834b000e00ba01cc2cb058a24d4129835b01be241a019c2a7059a00cc16e8647004e0b02019cec1059900c665e82cd000a0b5c111818304560b0401385a9054e29743cf88070c96004c19e843106961b947cb839c804f16a41ff83f9002613d41a54007855a3fb410180108007000c003401b80062ee2002c003000a01a400b805900da08f4037811700e6006c013834b04ea01641bf81ed0aba0b0a00dc05900da006a013c06f00e601a40198047022e0164036800124fa0aac01880390f2e418c0bb82cd004e060a01cc14b04660164036800100b634f436f82c306fe08f2019c069002d009e14982c50c0e012c01c81d103a60a2c4bd8027219e00cc0c780b3044901be034801700e60a9c0378079030501ee1538079842e453403ac647058101be001806f06960c0c002806f069601cc02c806d0002016c1fc827506de00c4045879f100e0e84372879d0f9614742a783d280df01cc02c806d000201bc02d82ab04660334096818302ee1e743e580471bba46f40af8fa9058501be02c806d047a000c02c807500de0b0a03ac0ad0062016403680011ed2016a039c05900da0112037c37f000901a602c806d1de608f2031c06312f2132c4864063898a130c488405980060ae2028c22701a20832027c4f9008d012616b82c30f7208ca023c003000901061238306803b00744fa403f9e522aa405d40338cee199c2d2810c805f088c1c740239e9611dc14a860720aa00765548f290c55005681082cc800b001415c4007800a035c06280b9094604ec018801501ce15a40708ff5203e069c3cd879d09b208c43d987cb1c3606941e98006802b035c062813b0946000406580e30081001600280608017138c06c400580163a340058005002a00bc00e8021004600ac7ec879b10f6080c0f2803d061500be1998343007a0d1200ec00b002a00bc2b481350066038400e402f801601b400280ed00fa00541a08195060a04ec07185f9005e46640c2857f05c6154426d9005090e22b47c1402f80da06545e383b7005d00ce0368317007a0a62017c06d032a00ac0644015802e00540028033026a03842519093005d00ce00a800500da065425180e3212604ec017c06d01da05742548994803b0ce47ec4015800a00740108023002a0d1406881bc804701b4011401580563f643cd8fd500290076002806d003a0ccc19f80e1066215a4251802d034d0076036801d032a085425180e1006215a40d34023853203440ea402183ea))) (q (q (ReplayFast.packedGroup 5 0x192c197400d805a007c1a5802106de09d452e891d0f3a05543e5801712c20034241801d19d1005e010854f0a2a124c0b78236801f001c010801b0af615d4017803701c600e41b7800f120624242898027004a018c00b84bd121d009e03b801b8e1211cc105877500360054013401b8e1211cc00d846703e20c7c28c869d241100a600a80138052004a01cc005066500de02e80ec806b07ac010402f805e000a008c011002e1112018c0090585003600680588017002c71e402f8016019a016c00b00a9009600580248057002c3374023a09e0162010c00b0089007e00584228037124402c4017891e0162008c05700b1002e02c800b008e0dfc02c800b014a002c00b804700360044233804c8023016400582c3008e11cc00f82c7091e004200fc6070015005e02c885900b20b0c00b84e30042002c023806d05ae007c08181cf123e4ad40ad401f80b20b0c00b84e30016011c03682d7003e0d5c0df891f256a07e200fc059058601b416b8229003e071c0f2401f80b201b422782c30016011c16b80e31cfe129495a8edb214a06ba00bc0590042008c03682d7044e096c1108017003d008602c8ecd00150046017801100b1002e02c80210016000c00482a5008e0c84011821f24fa00c4166806d05ae0afc42c809903c205fc021802d050a0d2c19a879b10f618f4172841b0af600ac175402d80b2002c0018009057e0a94166863d244e0b92010c00b0006002415282cd0c7607fa008c0350041002e02c82cd0062005c016807d00da0b5c008800b0bf20a9a016c023046500ae02c806d05ae00c4015802c806b3dac018c03700b100be02c802300a100b610e824d0476019442b8e20804f1ce436d83008047011c02c8a01000500762ae82368037016411f80d10645005e42c8058802b0dfc02c400f85b20b6c3c78a5c8013016482c8047002a342c007849100a63a5400440158222011a007c017002a1c84007401782fa15e40bd8491002a003c82c80cf0cd6071200ac17d0922011c6fa8032801f05f42bc8fb1008d00060cc8005000208da006ce3f07da161a004c73303120032000c0090001001e6b98005052a001c8188046800f003c1b9803f000e3a3414a86071de6005423b8263178e06540848123002e008c181826f02b2007450f92b300aa284a00bc2f904c500560e68046801f011c22c834a801b0fc40534007800e006a004c06d00b1001e027800501060e02002c1930007011c0018183000e005c146805b000e005c00181831fd60d2c02c84750fca01141fc803b000a127c93e809521ae4b9c08b85130a1e08cc02482d701be00b489b8491098e1ecc70a860b03a2) (ReplayFast.packedGroup 2 0x16b418f919f0d7240b200bc473002e006c4e5831e803719d42759270802f26d4239877f0ef61b0c18d831d01d21ce49048518802b463c8bf831f0d221b0c18e83591dbd0006000834a801f1c24014400d802a0b8a000c001065e00ac0fc832f027200d2004c007001e00340048012801b00bc010800d068a)) (q (ReplayFast.packedGroup 1 0xc2bd80128003003c0008009000e17942f091a11bb6004418a802e800f001c019802f1bb6008c00c400181861494003800f08e6000400a80170cca) (ReplayFast.packedGroup 0 0x8e000400582cc80032d14002800100620032000c0010a4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25425 : (runProg 6 (evenMask 217) (s25425,get4 s25425 0) p25425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h98 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,(R Z5377 u36 36),Z934,Z934⟩,⟨Z1628,Z7384,Z1628,Z1628⟩,(R Z2722 u21 21)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3886,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1115,(R (R Z6361 u34 34) u98 98),Z1115,Z1115⟩,⟨(R u37 Z1969 37),Z7640,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z643,Z4728,Z643,Z643⟩,⟨Z1318,Z6826,Z1318,Z1318⟩,⟨Z2348,(R Z7775 u104 104),Z2348,Z2348⟩,Z3194⟩,⟨⟨Z761,(R (R Z4886 u8 8) u72 72),Z761,Z761⟩,⟨Z1507,(R Z7011 u104 104),Z1507,Z1507⟩,(R Z2485 u104 104),Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z5478,Z995,Z995⟩,⟨Z1655,(R (R Z7447 u34 34) u98 98),Z1655,Z1655⟩,Z2797⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4032 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1137,(R (R Z6545 u34 34) u98 98),Z1137,Z1137⟩,⟨(R u10 Z2124 10),Z7675,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z676 10),(R (R Z4759 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1381 91),(R (R Z6861 u104 104) u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,(R Z7840 u119 119),Z2380,Z2380⟩,Z3210⟩,⟨⟨Z796,Z4995,Z796,Z796⟩,⟨Z1526,Z7079,Z1526,Z1526⟩,Z2568,Z3380⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3754,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,(R Z5708 u36 36),Z1027,Z1027⟩,⟨Z1814,Z7487,Z1814,Z1814⟩,(R u56 Z2863 56)⟩,⟨⟨(R u10 Z482 10),Z4308,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1180,(R Z6612 u104 104),Z1180,Z1180⟩,⟨(R u44 Z2224 44),(R (R Z7735 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z699,(R (R (R Z4803 u8 8) u36 36) u72 72),Z699,Z699⟩,⟨(R u27 Z1399 27),Z6926,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2425,Z3267⟩,⟨⟨Z826,Z5095,Z826,Z826⟩,⟨Z1545,Z7169,Z1545,Z1545⟩,Z2630,Z3449⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3854,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1072 85),(R (R Z5989 u34 34) u98 98),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1891 101),(R (R Z7528 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4532,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1232,Z6767,Z1232,Z1232⟩,⟨(R u37 Z2290 37),(R (R Z7758 u34 34) u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z726,(R (R Z4852 u8 8) u72 72),Z726,Z726⟩,⟨Z1447,Z6978,Z1447,Z1447⟩,Z2444,Z3291⟩,⟨⟨Z906,Z5184,Z906,Z906⟩,⟨(R u91 Z1580 91),Z7350,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2681,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),Z5387,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,(R (R Z7401 u34 34) u98 98),Z1640,Z1640⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z3988 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1125 85),(R (R Z6453 u34 34) u98 98),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1973 37),(R (R Z7647 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z656,(R (R Z4740 u8 8) u72 72),Z656,Z656⟩,⟨Z1348,(R (R (R Z6840 u34 34) u98 98) u104 104),Z1348,Z1348⟩,⟨(R Z2354 u38 38),(R Z7805 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3198⟩,⟨⟨Z770,(R (R Z4901 u8 8) u72 72),Z770,Z770⟩,⟨Z1511,(R Z7015 u104 104),Z1511,Z1511⟩,(R u57 Z2499 57),Z3341⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z1005,Z5493,Z1005,Z1005⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7451 u34 34) u98 98) u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2803 u120 120)⟩,⟨⟨(R Z352 u69 69),Z4060,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1141,(R (R Z6552 u34 34) u98 98),Z1141,Z1141⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z7685 u119 119),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z680,(R (R Z4776 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1385 91),Z6875,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2388,Z3234⟩,⟨⟨(R Z803 u8 8),Z5022,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1530,(R Z7110 u104 104),Z1530,Z1530⟩,Z2580,Z3386⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3776,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,Z5750,Z1031,Z1031⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z7504 u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u56 Z2867 56)⟩,⟨⟨(R u27 Z522 27),Z4348,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1199 u119 119),Z6663,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u44 Z2230 44),(R (R (R Z7739 u34 34) u98 98) u119 119),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z706,(R (R Z4810 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1403 27),Z6935,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2432,Z3271⟩,⟨⟨Z830,Z5115,Z830,Z830⟩,⟨Z1549,Z7298,Z1549,Z1549⟩,(R Z2646 u119 119),Z3471⟩⟩,⟨⟨⟨Z176,Z3861,Z176,Z176⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6020,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1896 101),(R Z7540 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z608,(R Z4563 u36 36),Z608,Z608⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6777 u119 119),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z2307 101),(R (R Z7762 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3172⟩,⟨⟨Z739,(R (R (R Z4860 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨(R u85 Z1481 85),Z6986,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u44 Z2448 44),Z3297⟩,⟨⟨Z913,Z5199,Z913,Z913⟩,⟨(R u91 Z1590 91),(R (R Z7357 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2689,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),Z5431,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,Z7425,Z1647,Z1647⟩,(R u56 Z2757 56)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4004 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1129 85),(R Z6488 u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1999 101),(R (R Z7651 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z668 u69 69),(R (R Z4748 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1357 u74 74),(R (R Z6845 u34 34) u98 98),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2367,(R (R Z7810 u104 104) u119 119),Z2367,Z2367⟩,Z3202⟩,⟨⟨Z776,Z4908,Z776,Z776⟩,⟨Z1517,(R Z7029 u119 119),Z1517,Z1517⟩,(R u121 Z2523 121),Z3355⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3727,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1014,Z5601,Z1014,Z1014⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7463 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 Z2808 56)⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,(R (R Z6560 u34 34) u98 98),Z1158,Z1158⟩,⟨Z2170,(R (R Z7692 u34 34) u98 98),Z2170,Z2170⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z684 10),(R (R Z4782 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1390 91),(R (R Z6891 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2403,(R Z3258 u119 119)⟩,⟨⟨Z809,Z5079,Z809,Z809⟩,⟨Z1536,(R (R Z7131 u34 34) u98 98),Z1536,Z1536⟩,(R Z2590 u98 98),Z3413⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3792,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1035,(R Z5758 u36 36),Z1035,Z1035⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z7512 u34 34) u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R u56 Z2873 56)⟩,⟨⟨(R u91 Z550 91),Z4428,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1206,(R Z6712 u119 119),Z1206,Z1206⟩,⟨(R u44 Z2239 44),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3123 57)⟩,⟨⟨Z713,(R (R (R Z4828 u8 8) u36 36) u72 72),Z713,Z713⟩,⟨(R u91 Z1423 91),Z6943,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u44 Z2436 44),(R u56 Z3275 56)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5127,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1554 27),(R Z7312 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u56 Z2652 56),Z3489⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3873,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1107,(R (R Z6132 u34 34) u98 98),Z1107,Z1107⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7545 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4596,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6796 u34 34) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R (R (R Z7766 u34 34) u98 98) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3179⟩,⟨⟨Z752,(R (R (R Z4866 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨Z1496,(R (R Z6995 u34 34) u98 98),Z1496,Z1496⟩,(R u44 Z2453 44),Z3306⟩,⟨⟨Z924,Z5282,Z924,Z924⟩,⟨(R u91 Z1597 91),(R (R Z7361 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2696 u120 120),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z5443,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1651,Z7438,Z1651,Z1651⟩,Z2771⟩,⟨⟨(R Z322 u8 8),(R (R Z4016 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1133,(R (R (R Z6537 u34 34) u98 98) u104 104),Z1133,Z1133⟩,⟨(R u121 Z2100 121),(R Z7663 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z672 10),(R (R Z4755 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1377 27),(R Z6857 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R (R Z7815 u104 104) u119 119),Z2376,Z2376⟩,Z3206⟩,⟨⟨Z781,(R Z4942 u36 36),Z781,Z781⟩,⟨Z1521,(R Z7060 u104 104),Z1521,Z1521⟩,Z2541,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1021,Z5636,Z1021,Z1021⟩,⟨(R Z1787 u36 36),(R Z7467 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u56 Z2815 56)⟩,⟨⟨(R u10 Z475 10),Z4264,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1170 u21 21),(R (R (R Z6564 u34 34) u98 98) u119 119),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2219 u108 108),(R (R Z7696 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3091⟩,⟨⟨(R u10 Z688 10),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1394,Z6917,Z1394,Z1394⟩,Z2414,(R Z3263 u119 119)⟩,⟨⟨Z819,Z5089,Z819,Z819⟩,⟨Z1540,(R (R (R Z7135 u34 34) u98 98) u119 119),Z1540,Z1540⟩,Z2594,Z3441⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1039,Z5799,Z1039,Z1039⟩,⟨(R u37 Z1885 37),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2878 56)⟩,⟨⟨Z560,(R Z4516 u36 36),Z560,Z560⟩,⟨(R u56 Z1216 56),(R Z6729 u119 119),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2276,(R (R Z7754 u34 34) u98 98),Z2276,Z2276⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z720 u74 74),(R (R Z4843 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1427 91),Z6956,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u44 Z2440 44),(R u56 Z3279 56)⟩,⟨⟨Z883,Z5165,Z883,Z883⟩,⟨(R u27 Z1565 27),Z7340,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2662,Z3508⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3879,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1111,(R (R Z6311 u34 34) u98 98),Z1111,Z1111⟩,⟨(R u37 Z1959 37),(R Z7559 u119 119),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z634,Z4684,Z634,Z634⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6819 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,(R Z7771 u104 104),Z2329,Z2329⟩,Z3187⟩,⟨⟨Z757,(R (R Z4873 u8 8) u72 72),Z757,Z757⟩,⟨Z1503,(R (R (R Z6999 u34 34) u98 98) u119 119),Z1503,Z1503⟩,Z2471,Z3313⟩,⟨⟨Z930,(R Z5363 u36 36),Z930,Z930⟩,⟨Z1620,(R Z7373 u104 104),Z1620,Z1620⟩,(R u37 Z2703 37),Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R Z5379 u36 36),Z935,Z935⟩,⟨Z1631,Z7385,Z1631,Z1631⟩,(R u101 Z2732 101)⟩,⟨⟨Z247,(R (R Z3976 u8 8) u72 72),Z247,Z247⟩,⟨(R u85 Z1122 85),(R (R Z6363 u34 34) u98 98),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1970 37),(R (R Z7643 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z647,(R (R Z4733 u8 8) u72 72),Z647,Z647⟩,⟨(R u10 Z1324 10),(R Z6827 u119 119),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2350 u38 38),(R Z7789 u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3195⟩,⟨⟨Z764,(R (R Z4887 u8 8) u72 72),Z764,Z764⟩,⟨Z1508,(R Z7012 u104 104),Z1508,Z1508⟩,(R (R Z2486 u104 104) u108 108),Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z5479,Z1001,Z1001⟩,⟨Z1656,(R (R Z7448 u34 34) u98 98),Z1656,Z1656⟩,(R Z2800 u120 120)⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4040 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1138,(R (R Z6546 u34 34) u98 98),Z1138,Z1138⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z7676 u119 119),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z677 10),(R (R Z4761 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1382 91),(R Z6862 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,Z7845,Z2381,Z2381⟩,Z3211⟩,⟨⟨(R Z798 u8 8),(R Z5002 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1527,(R (R Z7085 u34 34) u98 98),Z1527,Z1527⟩,Z2571,Z3382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1028,Z5735,Z1028,Z1028⟩,⟨Z1815,(R Z7488 u119 119),Z1815,Z1815⟩,(R u56 Z2864 56)⟩,⟨⟨(R u10 Z484 10),Z4312,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1182,(R Z6618 u104 104),Z1182,Z1182⟩,⟨(R u44 Z2226 44),(R (R Z7736 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3102 u108 108)⟩,⟨⟨Z700,(R (R Z4804 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1400 27),Z6928,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2429,Z3268⟩,⟨⟨(R Z827 u72 72),Z5097,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1546,(R Z7170 u119 119),Z1546,Z1546⟩,(R Z2641 u119 119),Z3465⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3858,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z5991 u34 34) u98 98),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R (R (R Z7529 u34 34) u98 98) u119 119),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4544,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1248 u72 72),(R (R Z6769 u34 34) u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2291 37),(R (R Z7759 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3155⟩,⟨⟨Z728,(R (R Z4856 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1469 u21 21),Z6979,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2445,Z3293⟩,⟨⟨Z907,Z5190,Z907,Z907⟩,⟨(R u91 Z1584 91),(R (R Z7353 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2682,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z951 27),Z5390,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1641,(R Z7403 u104 104),Z1641,Z1641⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z272 u38 38),(R (R Z3992 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1126 85),(R (R Z6454 u34 34) u98 98),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1974 37),(R (R Z7648 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z660,(R (R (R Z4741 u8 8) u36 36) u72 72),Z660,Z660⟩,⟨(R Z1354 u74 74),(R (R Z6842 u34 34) u98 98),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2355 u38 38),(R Z7807 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3199⟩,⟨⟨Z772,(R (R Z4902 u8 8) u72 72),Z772,Z772⟩,⟨Z1512,Z7023,Z1512,Z1512⟩,(R u57 Z2503 57),Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,Z5507,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7452 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2804⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,⟨Z1147,(R (R Z6554 u34 34) u98 98),Z1147,Z1147⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7688 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z681,(R (R Z4777 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1387 91),(R Z6876 u119 119),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2389,Z3240⟩,⟨⟨Z804,Z5040,Z804,Z804⟩,⟨Z1531,(R (R Z7118 u34 34) u98 98),Z1531,Z1531⟩,Z2582,Z3388⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3780,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,Z5751,Z1032,Z1032⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z7506,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u56 Z2868 56)⟩,⟨⟨(R u27 Z531 27),Z4360,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1201,(R Z6684 u119 119),Z1201,Z1201⟩,⟨(R u44 Z2233 44),(R (R Z7740 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3110 57)⟩,⟨⟨Z707,(R (R Z4811 u8 8) u72 72),Z707,Z707⟩,⟨(R u27 Z1404 27),(R (R Z6936 u34 34) u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2433,(R u56 Z3272 56)⟩,⟨⟨(R u1 Z840 1),Z5116,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1550,Z7301,Z1550,Z1550⟩,Z2647,Z3472⟩⟩,⟨⟨⟨Z182,Z3862,Z182,Z182⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6024 u119 119),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z7541 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z612 u74 74),(R Z4564 u36 36),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6783 u34 34) u98 98),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z2310 101),(R (R Z7763 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3174⟩,⟨⟨Z742,(R (R (R Z4861 u8 8) u36 36) u72 72),Z742,Z742⟩,⟨(R u85 Z1482 85),Z6988,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2450,Z3300⟩,⟨⟨Z918,Z5201,Z918,Z918⟩,⟨(R u91 Z1591 91),(R (R Z7358 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2693,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),Z5432,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1648,(R Z7426 u104 104),Z1648,Z1648⟩,(R u56 Z2764 56)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4008 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),(R (R Z6494 u34 34) u98 98),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2009 u104 104) u119 119),(R Z7652 u104 104),(R (R Z2009 u104 104) u119 119),(R (R Z2009 u104 104) u119 119)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z669 u69 69),(R (R Z4750 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1358 u74 74),(R (R (R Z6846 u34 34) u98 98) u119 119),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2368,(R Z7811 u104 104),Z2368,Z2368⟩,Z3203⟩,⟨⟨Z777,(R Z4911 u36 36),Z777,Z777⟩,⟨Z1518,(R Z7032 u119 119),Z1518,Z1518⟩,(R u121 Z2525 121),Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3742,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1015,(R Z5608 u36 36),Z1015,Z1015⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7464 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 Z2810 56)⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1167,(R (R (R Z6561 u34 34) u98 98) u119 119),Z1167,Z1167⟩,⟨(R u44 Z2175 44),(R (R Z7693 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z685,(R (R Z4783 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1391 91),(R Z6893 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2404,(R Z3259 u119 119)⟩,⟨⟨Z810,Z5083,Z810,Z810⟩,⟨Z1537,(R (R Z7132 u34 34) u98 98),Z1537,Z1537⟩,(R Z2591 u98 98),Z3415⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3805,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,(R Z5774 u36 36),Z1036,Z1036⟩,⟨(R u37 Z1879 37),Z7519,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2875 56)⟩,⟨⟨(R u91 Z554 91),Z4436,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1208 56),Z6717,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2242 44),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z717,(R (R Z4836 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1424 91),(R Z6944 u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2437,Z3276⟩,⟨⟨(R u65 Z866 65),Z5139,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),(R (R Z7333 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u56 Z2654 56),Z3491⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3874,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1108,(R (R Z6256 u34 34) u98 98),Z1108,Z1108⟩,⟨(R u101 Z1939 101),Z7554,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4612,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6798 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z7767 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3180⟩,⟨⟨Z753,(R (R (R Z4867 u8 8) u36 36) u72 72),Z753,Z753⟩,⟨Z1500,(R (R Z6996 u34 34) u98 98),Z1500,Z1500⟩,(R u44 Z2454 44),Z3309⟩,⟨⟨Z925,Z5292,Z925,Z925⟩,⟨(R u91 Z1598 91),(R Z7362 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2697,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R Z5464 u36 36),Z985,Z985⟩,⟨Z1652,Z7441,Z1652,Z1652⟩,(R Z2778 u38 38)⟩,⟨⟨(R Z323 u8 8),(R (R Z4020 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1134,(R (R (R Z6538 u34 34) u98 98) u104 104),Z1134,Z1134⟩,⟨(R u121 Z2106 121),(R Z7664 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z673,(R (R Z4756 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1378 91),(R Z6858 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,Z7836,Z2377,Z2377⟩,Z3207⟩,⟨⟨Z784,(R Z4956 u36 36),Z784,Z784⟩,⟨Z1523,(R Z7066 u119 119),Z1523,Z1523⟩,Z2548,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3749,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,Z5656,Z1022,Z1022⟩,⟨(R Z1788 u36 36),Z7476,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u56 Z2860 56)⟩,⟨⟨(R u10 Z478 10),Z4272,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1175 85),(R (R Z6565 u34 34) u98 98),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2220 u108 108),Z7719,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3096⟩,⟨⟨(R u10 Z689 10),(R (R Z4799 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1395 27),Z6921,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2415,Z3264⟩,⟨⟨Z822,Z5090,Z822,Z822⟩,⟨Z1541,(R (R Z7136 u34 34) u98 98),Z1541,Z1541⟩,Z2600,Z3443⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1040,Z5800,Z1040,Z1040⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7525 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u56 Z2879 56)⟩,⟨⟨Z565,Z4520,Z565,Z565⟩,⟨(R u56 Z1219 56),(R (R Z6738 u34 34) u98 98),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z2278 37),(R (R Z7755 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z722 u74 74),(R (R Z4846 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1428 91),(R (R Z6972 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u44 Z2441 44),(R u56 Z3281 56)⟩,⟨⟨Z896,Z5175,Z896,Z896⟩,⟨(R u27 Z1566 27),(R (R Z7343 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 Z2665 56),Z3509⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3880,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1112,(R (R Z6312 u34 34) u98 98),Z1112,Z1112⟩,⟨(R u37 Z1960 37),(R Z7564 u119 119),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2944 121)⟩,⟨⟨Z639,Z4688,Z639,Z639⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6821 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,(R Z7772 u104 104),Z2341,Z2341⟩,Z3188⟩,⟨⟨Z758,(R (R Z4874 u8 8) u72 72),Z758,Z758⟩,⟨Z1504,(R (R Z7000 u34 34) u98 98),Z1504,Z1504⟩,Z2477,(R Z3314 u120 120)⟩,⟨⟨Z931,(R Z5373 u36 36),Z931,Z931⟩,⟨Z1621,(R Z7374 u104 104),Z1621,Z1621⟩,(R u37 Z2706 37),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3602,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,Z5382,Z936,Z936⟩,⟨Z1634,Z7387,Z1634,Z1634⟩,(R u101 Z2734 101)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z3980 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1123 85),(R (R Z6364 u34 34) u98 98),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1971 37),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z650,(R (R Z4735 u8 8) u72 72),Z650,Z650⟩,⟨Z1329,(R (R Z6829 u34 34) u98 98),Z1329,Z1329⟩,⟨(R Z2351 u38 38),Z7793,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3196⟩,⟨⟨Z765,(R (R Z4888 u8 8) u72 72),Z765,Z765⟩,⟨Z1509,(R Z7013 u104 104),Z1509,Z1509⟩,(R (R Z2487 u104 104) u108 108),Z3331⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z5491,Z1002,Z1002⟩,⟨Z1657,(R (R Z7449 u34 34) u98 98),Z1657,Z1657⟩,(R Z2801 u120 120)⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4044 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1139,(R (R Z6547 u34 34) u98 98),Z1139,Z1139⟩,⟨(R u44 (R u10 Z2133 10) 44),(R Z7680 u119 119),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z678 10),(R (R Z4765 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1383 91),Z6871,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,(R Z7846 u119 119),Z2382,Z2382⟩,Z3219⟩,⟨⟨(R Z799 u8 8),Z5005,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1528,(R Z7093 u119 119),Z1528,Z1528⟩,Z2574,Z3384⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3757,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,Z5736,Z1029,Z1029⟩,⟨Z1817,Z7501,Z1817,Z1817⟩,(R u56 Z2865 56)⟩,⟨⟨(R u10 Z485 10),Z4320,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1186 85),(R (R Z6624 u104 104) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2227 44),(R (R Z7737 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3103 u108 108)⟩,⟨⟨Z701,(R (R Z4806 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1401 27),Z6929,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2430,(R u56 Z3269 56)⟩,⟨⟨(R Z828 u72 72),Z5100,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1547,Z7296,Z1547,Z1547⟩,(R Z2642 u119 119),Z3469⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3859,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5992 u34 34) u98 98),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R (R Z7530 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u44 Z583 44),Z4548,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1249 u120 120),(R Z6771 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2296 37),(R (R Z7760 u34 34) u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3158⟩,⟨⟨Z729,(R (R Z4857 u8 8) u72 72),Z729,Z729⟩,⟨Z1470,(R Z6980 u119 119),Z1470,Z1470⟩,(R u44 Z2446 44),Z3294⟩,⟨⟨Z908,Z5191,Z908,Z908⟩,⟨(R u91 Z1585 91),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2687,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z5394,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,Z7407,Z1642,Z1642⟩,Z2753⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z3996 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1127 85),(R (R Z6455 u34 34) u98 98),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1995 101),(R (R Z7649 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z665 u69 69),(R (R Z4742 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1355,(R (R Z6843 u34 34) u98 98),Z1355,Z1355⟩,⟨Z2359,(R Z7808 u104 104),Z2359,Z2359⟩,Z3200⟩,⟨⟨Z773,(R (R Z4903 u8 8) u72 72),Z773,Z773⟩,⟨Z1513,Z7024,Z1513,Z1513⟩,(R u121 Z2516 121),Z3352⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3692,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1011,Z5587,Z1011,Z1011⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7453 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2805 u120 120)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4095,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1148,(R (R Z6556 u34 34) u98 98),Z1148,Z1148⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R (R Z7689 u34 34) u98 98) u104 104),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z682 10),(R (R Z4778 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1388 91),(R Z6881 u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2392,Z3241⟩,⟨⟨Z806,Z5073,Z806,Z806⟩,⟨Z1532,(R (R Z7128 u34 34) u98 98),Z1532,Z1532⟩,Z2585,Z3390⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3784,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1033,(R Z5754 u36 36),Z1033,Z1033⟩,⟨(R (R Z1867 u98 98) u104 104),Z7509,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u91 Z544 91),Z4364,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1202,Z6688,Z1202,Z1202⟩,⟨(R u44 Z2235 44),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z711,(R (R Z4812 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1421 91),(R Z6938 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2434,(R u56 Z3273 56)⟩,⟨⟨(R Z852 u21 21),(R Z5117 u36 36),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1551,Z7304,Z1551,Z1551⟩,(R u56 Z2648 56),Z3475⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,⟨Z1095,(R (R Z6064 u34 34) u98 98),Z1095,Z1095⟩,⟨(R u101 Z1899 101),(R Z7543 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4584 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6785 u104 104),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z2311 101),(R (R (R Z7764 u34 34) u98 98) u119 119),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3175⟩,⟨⟨Z749,(R (R (R Z4863 u8 8) u36 36) u72 72),Z749,Z749⟩,⟨(R u85 Z1487 85),(R (R Z6992 u34 34) u98 98),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2451,Z3302⟩,⟨⟨Z920,Z5238,Z920,Z920⟩,⟨(R u91 Z1592 91),(R (R Z7359 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2694 u120 120),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),(R Z5433 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1649,Z7429,Z1649,Z1649⟩,(R u56 Z2766 56)⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4011 u8 8) u36 36) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1131 85),(R (R Z6496 u34 34) u98 98),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7661 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z670 u69 69),(R (R Z4752 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1364 27),(R (R Z6847 u34 34) u98 98),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2371,(R (R Z7813 u104 104) u119 119),Z2371,Z2371⟩,Z3204⟩,⟨⟨Z778,Z4912,Z778,Z778⟩,⟨Z1519,Z7033,Z1519,Z1519⟩,(R u121 Z2529 121),Z3359⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3743,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1016,(R Z5610 u36 36),Z1016,Z1016⟩,⟨Z1765,(R Z7465 u104 104),Z1765,Z1765⟩,(R u56 Z2811 56)⟩,⟨⟨(R u65 Z450 65),Z4180,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1168,(R (R (R Z6562 u34 34) u98 98) u119 119),Z1168,Z1168⟩,⟨Z2207,(R (R Z7694 u34 34) u98 98),Z2207,Z2207⟩,Z3074⟩,⟨⟨Z686,(R (R Z4784 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1392 91),Z6898,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2406,Z3260⟩,⟨⟨Z815,Z5085,Z815,Z815⟩,⟨Z1538,(R (R Z7133 u34 34) u98 98),Z1538,Z1538⟩,(R Z2592 u98 98),Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,(R Z5776 u36 36),Z1037,Z1037⟩,⟨(R u37 Z1880 37),(R Z7520 u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2876 56)⟩,⟨⟨(R u91 Z557 91),Z4448,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1210 56),(R (R Z6721 u34 34) u98 98),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R (R (R Z7746 u34 34) u98 98) u104 104) u119 119),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z718 u74 74),(R (R Z4840 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1425 91),(R (R Z6949 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2438,Z3277⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5154 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1559 27),(R Z7335 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u56 Z2658 56),Z3493⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3875,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1109,Z6276,Z1109,Z1109⟩,⟨(R u101 Z1940 101),(R Z7555 u119 119),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z618,Z4664,Z618,Z618⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6803,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R (R (R Z7768 u34 34) u98 98) u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3181⟩,⟨⟨Z754,(R (R Z4869 u8 8) u72 72),Z754,Z754⟩,⟨Z1501,(R (R Z6997 u34 34) u98 98),Z1501,Z1501⟩,Z2464,(R Z3311 u120 120)⟩,⟨⟨Z927,Z5314,Z927,Z927⟩,⟨Z1606,(R Z7371 u104 104),Z1606,Z1606⟩,(R Z2698 u120 120),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R Z5468 u36 36),Z989,Z989⟩,⟨Z1653,(R (R Z7444 u34 34) u98 98),Z1653,Z1653⟩,Z2784⟩,⟨⟨(R Z324 u8 8),(R (R Z4024 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1135,(R (R (R Z6539 u34 34) u98 98) u104 104),Z1135,Z1135⟩,⟨Z2112,(R (R Z7665 u104 104) u119 119),Z2112,Z2112⟩,(R u121 Z2980 121)⟩,⟨⟨Z674,(R (R Z4757 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1379 91),(R Z6859 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,Z7837,Z2378,Z2378⟩,Z3208⟩,⟨⟨Z787,Z4959,Z787,Z787⟩,⟨Z1524,(R (R Z7072 u34 34) u98 98),Z1524,Z1524⟩,Z2554,Z3376⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3750,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1025,Z5677,Z1025,Z1025⟩,⟨Z1812,(R Z7481 u119 119),Z1812,Z1812⟩,(R u56 Z2861 56)⟩,⟨⟨(R u10 Z480 10),Z4280,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1176 85),(R (R Z6567 u34 34) u98 98),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2221 u108 108),Z7720,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u10 Z690 10),(R (R Z4800 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1396 27),(R (R Z6922 u34 34) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2416,Z3265⟩,⟨⟨(R Z824 u72 72),Z5091,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1542,(R Z7146 u104 104),Z1542,Z1542⟩,Z2616,Z3445⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1041,Z5851,Z1041,Z1041⟩,⟨(R u101 Z1889 101),(R (R Z7526 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4524,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1222 u8 8),(R Z6740 u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2284 37),(R (R Z7756 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z723 u74 74),(R (R Z4847 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1429 91),(R Z6974 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u44 Z2442 44),(R u56 Z3282 56)⟩,⟨⟨Z898,Z5176,Z898,Z898⟩,⟨(R u27 Z1570 27),Z7347,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2676,Z3510⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3881,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1113,(R Z6318 u104 104),Z1113,Z1113⟩,⟨(R u37 Z1961 37),(R Z7566 u119 119),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2945 121)⟩,⟨⟨Z640,Z4700,Z640,Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6823,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R Z7773 u104 104),Z2342,Z2342⟩,Z3192⟩,⟨⟨Z759,(R (R Z4876 u8 8) u72 72),Z759,Z759⟩,⟨Z1505,(R Z7001 u104 104),Z1505,Z1505⟩,(R (R Z2482 u104 104) u108 108),(R Z3315 u120 120)⟩,⟨⟨Z932,(R Z5375 u36 36),Z932,Z932⟩,⟨Z1622,(R (R Z7375 u104 104) u119 119),Z1622,Z1622⟩,(R u37 Z2708 37),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),Z5383,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,(R Z7395 u119 119),Z1635,Z1635⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z3984 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1124 85),(R Z6396 u119 119),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1972 37),(R (R Z7646 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z654,(R (R Z4736 u8 8) u72 72),Z654,Z654⟩,⟨Z1344,(R (R Z6839 u34 34) u98 98),Z1344,Z1344⟩,⟨(R Z2353 u38 38),(R Z7803 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3197⟩,⟨⟨Z768,(R (R Z4891 u8 8) u72 72),Z768,Z768⟩,⟨Z1510,(R (R Z7014 u104 104) u119 119),Z1510,Z1510⟩,(R u57 Z2490 57),Z3339⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1003,Z5492,Z1003,Z1003⟩,⟨Z1658,(R (R Z7450 u34 34) u98 98),Z1658,Z1658⟩,(R Z2802 u120 120)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4048 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1140,(R (R Z6548 u34 34) u98 98),Z1140,Z1140⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7683 u119 119),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z679,(R (R Z4766 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1384 91),(R Z6872 u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2383,(R Z7852 u119 119),Z2383,Z2383⟩,Z3233⟩,⟨⟨(R Z801 u8 8),(R Z5014 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1529,(R (R Z7108 u34 34) u98 98),Z1529,Z1529⟩,Z2578,Z3385⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z5737,Z1030,Z1030⟩,⟨Z1854,(R (R Z7502 u34 34) u98 98),Z1854,Z1854⟩,(R u56 Z2866 56)⟩,⟨⟨(R u27 Z518 27),Z4324,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1188 85),(R Z6628 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2229 44),(R (R Z7738 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3105⟩,⟨⟨Z705,(R (R Z4807 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1402 27),Z6931,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2431,Z3270⟩,⟨⟨(R Z829 u72 72),Z5101,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1548,(R (R Z7297 u34 34) u98 98),Z1548,Z1548⟩,Z2644,Z3470⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3860,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6000 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R Z7531 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z596,Z4552,Z596,Z596⟩,⟨(R (R Z1250 u72 72) u120 120),Z6776,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2304 101),(R (R (R Z7761 u34 34) u98 98) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3166⟩,⟨⟨Z733,(R (R Z4858 u8 8) u72 72),Z733,Z733⟩,⟨(R u85 Z1475 85),(R (R Z6982 u34 34) u98 98),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u44 Z2447 44),Z3296⟩,⟨⟨Z911,Z5192,Z911,Z911⟩,⟨(R u91 Z1586 91),(R (R Z7356 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2688,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),Z5400,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1646,(R (R Z7424 u34 34) u98 98),Z1646,Z1646⟩,(R u56 Z2755 56)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4000 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1128 85),(R (R Z6456 u34 34) u98 98),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1997 101),(R (R (R Z7650 u34 34) u98 98) u119 119),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z666 u69 69),(R (R Z4743 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1356 u74 74),(R (R Z6844 u34 34) u98 98),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2362,(R Z7809 u104 104),Z2362,Z2362⟩,Z3201⟩,⟨⟨Z774,Z4906,Z774,Z774⟩,⟨Z1514,Z7026,Z1514,Z1514⟩,(R u121 Z2519 121),Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1012,Z5591,Z1012,Z1012⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7457,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u56 Z2807 56)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4096,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1154,(R (R Z6558 u34 34) u98 98),Z1154,Z1154⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7691 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z683 10),(R (R Z4781 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1389 91),Z6882,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2401,Z3247⟩,⟨⟨Z807,(R Z5078 u36 36),Z807,Z807⟩,⟨Z1533,(R (R (R Z7129 u34 34) u98 98) u104 104),Z1533,Z1533⟩,(R Z2588 u98 98),Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,(R Z5756 u36 36),Z1034,Z1034⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7510 u119 119),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u56 Z2871 56)⟩,⟨⟨(R u91 Z548 91),Z4368,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1205 56),(R Z6696 u119 119),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u44 Z2236 44),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z712,(R (R Z4817 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1422 91),Z6940,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2435,Z3274⟩,⟨⟨(R u65 Z859 65),Z5118,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,(R (R Z7310 u34 34) u98 98),Z1552,Z1552⟩,Z2649,Z3486⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z1106,(R (R Z6131 u34 34) u98 98),Z1106,Z1106⟩,⟨(R u101 Z1901 101),(R (R Z7544 u104 104) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4592,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6794,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z7765 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3178⟩,⟨⟨Z751,(R (R (R Z4865 u8 8) u36 36) u72 72),Z751,Z751⟩,⟨(R u85 Z1493 85),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u44 Z2452 44),Z3303⟩,⟨⟨Z922,Z5261,Z922,Z922⟩,⟨(R u91 Z1596 91),(R (R (R Z7360 u34 34) u98 98) u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2695 u120 120),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z5434,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1650,(R (R Z7434 u34 34) u98 98),Z1650,Z1650⟩,(R u56 Z2768 56)⟩,⟨⟨Z300,(R (R (R Z4012 u8 8) u36 36) u72 72),Z300,Z300⟩,⟨Z1132,(R (R Z6536 u34 34) u98 98),Z1132,Z1132⟩,⟨(R u121 Z2093 121),(R Z7662 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z671,(R (R Z4753 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1371 27),(R Z6848 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2374,(R Z7814 u104 104),Z2374,Z2374⟩,Z3205⟩,⟨⟨Z780,Z4914,Z780,Z780⟩,⟨Z1520,(R (R Z7058 u34 34) u98 98),Z1520,Z1520⟩,Z2537,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z5618,Z1018,Z1018⟩,⟨(R Z1786 u36 36),(R (R Z7466 u104 104) u119 119),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u56 Z2813 56)⟩,⟨⟨(R Z455 u74 74),Z4196,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1169 u21 21),(R (R (R Z6563 u34 34) u98 98) u119 119),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2214,(R (R (R Z7695 u34 34) u98 98) u119 119),Z2214,Z2214⟩,Z3089⟩,⟨⟨Z687,(R (R Z4785 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1393 91),(R Z6899 u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2411,(R Z3262 u119 119)⟩,⟨⟨Z816,Z5088,Z816,Z816⟩,⟨Z1539,(R (R Z7134 u34 34) u98 98),Z1539,Z1539⟩,(R Z2593 u98 98),Z3420⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R Z5780 u36 36),Z1038,Z1038⟩,⟨(R u37 Z1881 37),(R (R Z7522 u34 34) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u56 Z2877 56)⟩,⟨⟨(R u91 Z558 91),Z4460,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1214 56),(R Z6723 u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z7747 u34 34) u98 98) u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z719 u74 74),(R (R Z4842 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1426 91),Z6953,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2439,(R u56 Z3278 56)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5158,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1560 27),Z7337,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u56 Z2660 56),Z3495⟩⟩,⟨⟨⟨Z191,Z3876,Z191,Z191⟩,⟨Z1110,(R (R Z6309 u34 34) u98 98),Z1110,Z1110⟩,⟨(R u101 Z1941 101),Z7558,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6804 u119 119),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R Z7770 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3186⟩,⟨⟨Z755,(R (R Z4870 u8 8) u72 72),Z755,Z755⟩,⟨Z1502,(R (R Z6998 u34 34) u98 98),Z1502,Z1502⟩,Z2465,(R Z3312 u120 120)⟩,⟨⟨Z929,Z5354,Z929,Z929⟩,⟨Z1618,(R Z7372 u104 104),Z1618,Z1618⟩,(R Z2699 u120 120),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z5474,Z992,Z992⟩,⟨Z1654,(R (R (R Z7445 u34 34) u98 98) u104 104),Z1654,Z1654⟩,Z2796⟩,⟨⟨Z326,(R (R Z4028 u8 8) u72 72),Z326,Z326⟩,⟨Z1136,(R (R (R Z6540 u34 34) u98 98) u104 104),Z1136,Z1136⟩,⟨Z2117,Z7673,Z2117,Z2117⟩,(R u121 Z2981 121)⟩,⟨⟨Z675,(R (R (R Z4758 u8 8) u36 36) u72 72),Z675,Z675⟩,⟨(R u91 Z1380 91),(R Z6860 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,Z7839,Z2379,Z2379⟩,Z3209⟩,⟨⟨Z790,(R Z4981 u36 36),Z790,Z790⟩,⟨Z1525,(R Z7074 u104 104),Z1525,Z1525⟩,Z2563,Z3378⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨Z1026,Z5691,Z1026,Z1026⟩,⟨Z1813,(R Z7486 u119 119),Z1813,Z1813⟩,(R u56 Z2862 56)⟩,⟨⟨(R u10 Z481 10),Z4304,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1177 85),(R (R Z6568 u34 34) u98 98),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2222,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2222,Z2222⟩,Z3100⟩,⟨⟨Z691,(R (R Z4801 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1398 27),(R Z6924 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2418,(R u56 Z3266 56)⟩,⟨⟨(R Z825 u72 72),Z5093,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1544,Z7160,Z1544,Z1544⟩,Z2623,Z3446⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3841,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1070 85),Z5852,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1890 101),(R (R Z7527 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u10 Z576 10),Z4528,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1228,Z6745,Z1228,Z1228⟩,⟨(R u37 Z2285 37),(R (R (R Z7757 u34 34) u98 98) u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z724,(R (R (R Z4849 u8 8) u36 36) u72 72),Z724,Z724⟩,⟨(R u91 Z1430 91),Z6976,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2443,(R u56 Z3284 56)⟩,⟨⟨Z904,Z5177,Z904,Z904⟩,⟨(R u27 Z1571 27),Z7349,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2677,Z3512⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3883,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1114,Z6332,Z1114,Z1114⟩,⟨(R u37 Z1962 37),(R (R Z7633 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2946⟩,⟨⟨Z642,Z4724,Z642,Z642⟩,⟨Z1307,Z6825,Z1307,Z1307⟩,⟨Z2345,(R (R Z7774 u104 104) u119 119),Z2345,Z2345⟩,Z3193⟩,⟨⟨Z760,(R (R Z4882 u8 8) u72 72),Z760,Z760⟩,⟨Z1506,(R Z7010 u104 104),Z1506,Z1506⟩,(R (R Z2483 u104 104) u108 108),(R Z3316 u120 120)⟩,⟨⟨Z933,(R Z5376 u36 36),Z933,Z933⟩,⟨Z1626,(R Z7376 u104 104),Z1626,Z1626⟩,(R u37 Z2714 37),Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25425 ok25425)
