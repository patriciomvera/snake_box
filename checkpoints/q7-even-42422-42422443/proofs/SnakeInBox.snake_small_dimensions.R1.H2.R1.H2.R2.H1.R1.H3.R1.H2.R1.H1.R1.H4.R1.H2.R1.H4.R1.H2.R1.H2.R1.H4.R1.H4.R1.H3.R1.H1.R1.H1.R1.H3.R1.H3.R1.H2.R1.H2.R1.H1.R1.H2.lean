import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s30429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (node (lf 8412526040113757855876) (lf 8855446067257749012544) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128107132035271) (lf 84671790792716) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590572) (lf 140753327095916) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 837753103238774808) (lf 1155085) (lf 1155085)) (node (lf 1417357) (lf 98415686041612) (lf 1417357) (lf 1417357)) (node (lf 16443482325) (lf 792723697592205326) (lf 16443482325) (lf 16443482325)) (lf 16980549813)) (node (node (lf 2214797321) (lf 1144039659342381156) (lf 2214797321) (lf 2214797321)) (node (lf 12416622757) (lf 10738393120) (lf 12416622757) (lf 12416622757)) (node (lf 140202699612375) (lf 8707863086577828479002) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099733975230)) (node (node (lf 999903581619609750) (lf 6420223629252828135454) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1135012671697354924) (lf 7674476113383164837896) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 134706081079461) (lf 8117459201921619902512) (lf 134706081079461) (lf 134706081079461)) (lf 3244303))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 1035953272043389028) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925327) (lf 8191147079233580695564) (lf 1925327) (lf 1925327)) (lf 70926084186161)) (node (node (lf 97316510998665) (lf 109961632940060) (lf 97316510998665) (lf 97316510998665)) (node (lf 1360121175547961382) (lf 135800423710734) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8120967255) (lf 999907975236206606) (lf 8120967255) (lf 8120967255)) (lf 113643749955258445950943288)) (node (node (lf 85232590831888008332066826) (lf 900806797093486616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023615) (lf 936857586157355078) (lf 2023615) (lf 2023615)) (node (lf 70925010329681) (lf 8191147090228696973344) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590849)) (node (node (lf 106113677910169) (lf 8855211866882985787432) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 8707556831907562078216) (lf 12819325087) (lf 12819325087)) (node (lf 62129454243941) (lf 8707908134668730171440) (lf 62129454243941) (lf 62129454243941)) (lf 3211553))) (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 9150666047623862812768) (lf 97318121808009) (lf 97318121808009)) (node (lf 184724396580942) (lf 9445669791436188024844) (lf 184724396580942) (lf 184724396580942)) (lf 141303419117745)) (node (node (lf 188435) (lf 1080956279210246184) (lf 188435) (lf 188435)) (node (lf 11216124835161333678124) (lf 140749501890574) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376087579) (lf 15570108430) (lf 6376087579) (lf 6376087579)) (lf 16980598971)) (node (node (lf 6241394717) (lf 8855446045267516456984) (lf 6241394717) (lf 6241394717)) (node (lf 16711622837) (lf 999920075568562268) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490641) (lf 122056528871456) (lf 141302345490641) (lf 141302345490641)) (lf 141304224751841)) (node (node (lf 8265006124671624773776) (lf 9371954888128416448552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744817) (lf 7674737322161552801800) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789404873) (lf 8707908146763358076998) (lf 132506789404873) (lf 132506789404873)) (lf 3375413))) (node (node (node (lf 92919001325703) (lf 3408255) (lf 92919001325703) (lf 92919001325703)) (node (lf 128654538801314) (lf 135798812950536) (lf 128654538801314) (lf 128654538801314)) (node (lf 1080987069898670224) (lf 792718200033984526) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023603)) (node (node (lf 10182981059645553131524) (lf 117661167124566) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8855301943827497320592) (lf 10335182874) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709890978005) (lf 8560081968405024210970) (lf 123709890978005) (lf 123709890978005)) (lf 17249050875)) (node (node (lf 52229017165851) (lf 8855301932278463594524) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845856923) (lf 15570108467) (lf 16845856923) (lf 16845856923)) (node (lf 15369789603) (lf 108862657576996) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 8855446056262632734764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14228717700) (lf 140746616209416) (lf 14228717700) (lf 14228717700)) (node (lf 1630370142566047842) (lf 8707863122861712195676) (lf 1630370142566047842) (lf 1630370142566047842)) (lf 3522881)))) (node (node (node (node (lf 548869) (lf 3227993) (lf 548869) (lf 548869)) (node (lf 11342766243) (lf 9150666030031676768320) (lf 11342766243) (lf 11342766243)) (node (lf 14027399305) (lf 8560009903114404757516) (lf 14027399305) (lf 14027399305)) (lf 130307900350637)) (node (node (lf 9887652997285959254020) (lf 963853892805378072) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 936847138179645452) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376054855) (lf 1062939679260966926) (lf 6376054855) (lf 6376054855)) (lf 991351)) (node (node (lf 88520954929289) (lf 1144046256412147824) (lf 88520954929289) (lf 88520954929289)) (node (lf 466983) (lf 936847139790258212) (lf 466983) (lf 466983)) (node (lf 9371954918371161194654) (lf 127553684439066) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023841401)) (node (node (lf 53328528793629) (lf 8855211861385427648542) (lf 53328528793629) (lf 53328528793629)) (node (lf 1135012671294636188) (lf 8707493781512778776584) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1892455) (lf 108863462883376) (lf 1892455) (lf 1892455)) (lf 3195157))) (node (node (node (lf 73733) (lf 3539303) (lf 73733) (lf 73733)) (node (lf 57727649128457) (lf 1117024662405972080) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465223) (lf 7674737324360576057356) (lf 5436465223) (lf 5436465223)) (lf 62129454063665)) (node (node (lf 114910844559501) (lf 810734804009386014) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450033) (lf 135803645329422) (lf 1450033) (lf 1450033)) (node (lf 8120868889) (lf 1153030364848504846) (lf 8120868889) (lf 8120868889)) (lf 9445854497302812360888)) (node (node (lf 981871590655615122) (lf 8855193843688383250456) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361316282518) (lf 1112516664597741638) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838173) (lf 108862389141536) (lf 8657838173) (lf 8657838173)) (lf 70926621089889)) (node (node (lf 123708011454623) (lf 8855301938875533361192) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 8707583853505326350344) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243881) (lf 140749300564016) (lf 62129454243881) (lf 62129454243881)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 9372063005305799114848) (lf 128104447385737) (lf 128104447385737)) (node (lf 184725470445649) (lf 120955675049996) (lf 184725470445649) (lf 184725470445649)) (lf 1153054011597390000)) (node (node (lf 14161207443) (lf 1080958478233501740) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 1112479278249050138) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832853147) (lf 17180917774) (lf 14832853147) (lf 14832853147)) (lf 16846250171)) (node (node (lf 10805813403) (lf 8264852999531353325596) (lf 10805813403) (lf 10805813403)) (node (lf 12416524441) (lf 14765416540) (lf 12416524441) (lf 12416524441)) (node (lf 123709890896033) (lf 129753110380576) (lf 123709890896033) (lf 123709890896033)) (lf 141303419248833)) (node (node (lf 6644080675) (lf 8855473075661373751336) (lf 6644080675) (lf 6644080675)) (node (lf 17248559265) (lf 114358336749576) (lf 17248559265) (lf 17248559265)) (node (lf 136904835899593) (lf 8191345275000580702288) (lf 136904835899593) (lf 136904835899593)) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 1080956277062172683) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 936847137911209992) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1062934181702746126) (lf 14430150867) (lf 14430150867)) (lf 1859763)) (node (node (lf 5838725143) (lf 136352864796792) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 1153057304628690970) (lf 434227) (lf 434227)) (node (lf 139103322218653) (lf 8117459189826991996954) (lf 139103322218653) (lf 139103322218653)) (lf 17249050861)) (node (node (lf 52228882915343) (lf 1080973872201596956) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980123835) (lf 15839158380) (lf 16980123835) (lf 16980123835)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 88255274414894044026257412) (lf 9298239971626505338924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 936825693675831308) (lf 1630279) (lf 1630279)) (node (lf 1925347) (lf 127558113624156) (lf 1925347) (lf 1925347)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3195229) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 9372062987713613070400) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 6493992581253686394892) (lf 745551) (lf 745551)) (lf 1135039063399415980)) (node (node (lf 94568470151309) (lf 1116976280136253464) (lf 94568470151309) (lf 94568470151309)) (node (lf 130304007577741) (lf 1044933529236733964) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553951430) (lf 936845484885409806) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2040055)) (node (node (lf 101165338640520) (lf 5829873772398985314328) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515687) (lf 11006271524) (lf 1515687) (lf 1515687)) (node (lf 1843297) (lf 140747824168986) (lf 1843297) (lf 1843297)) (lf 70927023808625)) (node (node (lf 53330676293661) (lf 963880282023968798) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 738665108095483912) (lf 4362592287) (lf 4362592287)) (node (lf 128108608643271) (lf 114361021104176) (lf 128108608643271) (lf 128108608643271)) (lf 3162395))) (node (node (node (lf 303109) (lf 3441003) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582280) (lf 8855401042256591503444) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302181903) (lf 8707754992490189996044) (lf 5302181903) (lf 5302181903)) (lf 132507057856721)) (node (node (lf 114910844690577) (lf 1008893187614048286) (lf 114910844690577) (lf 114910844690577)) (node (lf 35737416622121) (lf 135805256138766) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691900407449786155032) (lf 1044956066809085966) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 8523849851)) (node (node (lf 1286173) (lf 8264952076524132401176) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 16577511494) (lf 4362543145) (lf 4362543145)) (node (lf 70925010313249) (lf 114359947362336) (lf 70925010313249) (lf 70925010313249)) (lf 116061638510494949099438144)) (node (node (lf 123705863938193) (lf 1026930677478359080) (lf 123705863938193) (lf 123705863938193)) (node (lf 11806492703664705568816) (lf 8191093033839028895752) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500738601) (lf 9445669823322025230406) (lf 66527500738601) (lf 66527500738601)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 9150666050922397696102) (lf 128105521160329) (lf 128105521160329)) (node (lf 132505178595473) (lf 122055186694156) (lf 132505178595473) (lf 132505178595473)) (lf 111830139851395718072385586)) (node (node (lf 3557007385) (lf 109963646206010) (lf 3557007385) (lf 3557007385)) (node (lf 132503030833321) (lf 936847139119169562) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569883) (lf 7305649328194964455450) (lf 14698569883) (lf 14698569883)) (lf 68727732019293)) (node (node (lf 14832345243) (lf 900812294920142876) (lf 14832345243) (lf 14832345243)) (node (lf 1531963) (lf 1112516666208354398) (lf 1531963) (lf 1531963)) (node (lf 1013431976714698912) (lf 7674638258362913259556) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9482770506746634698944)) (node (node (lf 1368227) (lf 900822191598682156) (lf 1368227) (lf 1368227)) (node (lf 9445602264933327044768) (lf 120955406614536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835670185) (lf 8560289163674697580624) (lf 136904835670185) (lf 136904835670185)) (lf 3309881))) (node (node (node (lf 7379382255801213173892) (lf 1008923970718318603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 1112516660436992008) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 792721498568917006) (lf 14430134419) (lf 14430134419)) (lf 8121131061)) (node (node (lf 14429659287) (lf 1117009265485086804) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 936847139521822752) (lf 1482931) (lf 1482931)) (node (lf 1135030266232520860) (lf 108861986488346) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16980484317)) (node (node (lf 105014166282395) (lf 9150593952646429409308) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980074653) (lf 17181335680) (lf 16980074653) (lf 16980074653)) (node (lf 15906676963) (lf 120957285662756) (lf 15906676963) (lf 15906676963)) (lf 3178765)) (node (node (lf 125905692598437) (lf 1080973873812209716) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865450695) (lf 1062926485121253388) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68727060930667) (lf 8707908159957497610334) (lf 68727060930667) (lf 68727060930667)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1080981571735781462) (lf 1384489) (lf 1384489)) (node (lf 876611) (lf 8191093036038052151308) (lf 876611) (lf 876611)) (lf 70926084186217)) (node (node (lf 9961593105863866925062) (lf 756690508969213980) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906218125) (lf 16577036300) (lf 15906218125) (lf 15906218125)) (node (lf 9076798001593970114710) (lf 1062946276330831886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 17044376608787) (lf 8264843990133075312664) (lf 17044376608787) (lf 17044376608787)) (node (lf 1466535) (lf 1112518862144634928) (lf 1466535) (lf 1466535)) (node (lf 53332690051105) (lf 90170691190816) (lf 53332690051105) (lf 53332690051105)) (lf 70927023743041)) (node (node (lf 10625756967207516225560) (lf 8855446048566051340318) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575599) (lf 6051225685288554807304) (lf 12953575599) (lf 12953575599)) (node (lf 9076843046387410583718) (lf 120958090969136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 8855446079352376918102) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972615) (lf 8191291194421656813580) (lf 14966972615) (lf 14966972615)) (lf 132507057660081)) (node (node (lf 936845490254913676) (lf 1144001176435408926) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 62125695672361) (lf 135805524606990) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376104027) (lf 1044957166320730126) (lf 6376104027) (lf 6376104027)) (lf 8255266875)) (node (node (lf 1946378253) (lf 1117002668952191000) (lf 1946378253) (lf 1946378253)) (node (lf 8120639513) (lf 1112516665268830288) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 120957017227296) (lf 70925010214945) (lf 70925010214945)) (lf 141304358969585)) (node (node (lf 123708011454609) (lf 8855392010868080934952) (lf 123708011454609) (lf 123708011454609)) (node (lf 11806492703664302850080) (lf 8117360100739585015816) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 13282196226605860028456) (lf 120959567364166) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3506479))) (node (node (node (lf 1188963496369373188) (lf 3391869) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118005452542083208) (lf 9372081032898448162936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 132506252353681) (lf 9445777877827245113356) (lf 132506252353681) (lf 132506252353681)) (lf 2007251)) (node (node (lf 10182836931263069306884) (lf 1116998270368809024) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132504104607889) (lf 1112511164086730778) (lf 132504104607889) (lf 132504104607889)) (node (lf 12839366271999406669852) (lf 90170288537626) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 14020102025499227619420)) (node (node (lf 14832345229) (lf 8855211860285916020764) (lf 14832345229) (lf 14832345229)) (node (lf 12819325083) (lf 14899634270) (lf 12819325083) (lf 12819325083)) (node (lf 1153045214430625952) (lf 7674737337554715590692) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195139)) (node (node (lf 55528357404707) (lf 1117002670294368300) (lf 55528357404707) (lf 55528357404707)) (node (lf 14295834757) (lf 8707908112678497615880) (lf 14295834757) (lf 14295834757)) (node (lf 9150666052579047833768) (lf 9445777915210640457808) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3350935))) (node (node (node (lf 7379454317793767399556) (lf 711652313672171544) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906250925) (lf 1112518859460280328) (lf 15906250925) (lf 15906250925)) (node (lf 6241820755) (lf 1044923081459761166) (lf 6241820755) (lf 6241820755)) (lf 16712114389)) (node (node (lf 14429708439) (lf 1117015862554853472) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 1044923081459916832) (lf 1482805) (lf 1482805)) (node (lf 53332690001951) (lf 114359544709146) (lf 53332690001951) (lf 53332690001951)) (lf 141304358985951)) (node (node (lf 122608365592731) (lf 9298239962830412316700) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980025517) (lf 5903588682303826657288) (lf 16980025517) (lf 16980025517)) (node (lf 130307766132901) (lf 129753378816036) (lf 130307766132901) (lf 130307766132901)) (lf 3293453)) (node (node (lf 8412526040113757855906) (lf 963880284305670208) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575865442438) (lf 7674539165976971395084) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727060930605) (lf 140752387571806) (lf 68727060930605) (lf 68727060930605)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 3154452519) (lf 9150593972437638709312) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614601) (lf 7674566187574735667212) (lf 114912455614601) (lf 114912455614601)) (lf 13429788193594314358828)) (node (node (lf 1206980094170578948) (lf 864774701003046936) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1941677) (lf 806229005090111500) (lf 1941677) (lf 1941677)) (node (lf 134155184283858) (lf 936838887815544846) (lf 134155184283858) (lf 134155184283858)) (lf 16443547861)) (node (node (lf 270361) (lf 1144040758854008934) (lf 270361) (lf 270361)) (node (lf 16443154597) (lf 16577200160) (lf 16443154597) (lf 16443154597)) (node (lf 122610245099679) (lf 122056126218266) (lf 122610245099679) (lf 122610245099679)) (lf 1153061708849987774)) (node (node (lf 999903581552459926) (lf 7084306415907579953182) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1135012671697354908) (lf 8117197971152999383048) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15906676901) (lf 8191246178216592326704) (lf 15906676901) (lf 15906676901)) (lf 3260687))) (node (node (node (lf 89070240841860) (lf 3342687) (lf 89070240841860) (lf 89070240841860)) (node (lf 31338833158153) (lf 1117018065336205412) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925339) (lf 8560081960708442816524) (lf 1925339) (lf 1925339)) (lf 62129722499121)) (node (node (lf 114908697043081) (lf 954848892573876252) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702695) (lf 98417296834574) (lf 11879702695) (lf 11879702695)) (node (lf 6510272537) (lf 1044943972181000206) (lf 6510272537) (lf 6510272537)) (lf 141303956283625)) (node (node (lf 85232590957988797898440714) (lf 8264852997332330070040) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 1112503470458011718) (lf 1368215) (lf 1368215)) (node (lf 53332689952801) (lf 8707655924293503942688) (lf 53332689952801) (lf 53332689952801)) (lf 70926889525345)) (node (node (lf 123705863954585) (lf 9150359772062875484200) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 84671522357256) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 127555160834096) (lf 66527500755045) (lf 66527500755045)) (lf 3244321))) (node (node (node (lf 4764803079) (lf 3391859) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289445) (lf 9298240000213807661152) (lf 128104984289445) (lf 128104984289445)) (node (lf 184725470322766) (lf 8191345237617185357836) (lf 184725470322766) (lf 184725470322766)) (lf 1153054011597586640)) (node (node (lf 221203) (lf 1116985076229275688) (lf 221203) (lf 221203)) (node (lf 11216124835161333661736) (lf 140754065293326) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967087323) (lf 1153049056546455566) (lf 14967087323) (lf 14967087323)) (lf 17114816747)) (node (node (lf 51129505521677) (lf 8855464059666025971736) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 1044956071842349148) (lf 12953526441) (lf 12953526441)) (node (lf 123710025113761) (lf 9445732852826087604256) (lf 123710025113761) (lf 123710025113761)) (lf 141304224751809)) (node (node (lf 8265006124671624741008) (lf 8486529186987256873000) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953526433) (lf 108860778528776) (lf 12953526433) (lf 12953526433)) (node (lf 132506789404841) (lf 127556637229126) (lf 132506789404841) (lf 132506789404841)) (lf 3391797))) (node (node (node (lf 110512261111943) (lf 3539327) (lf 110512261111943) (lf 110512261111943)) (node (lf 128655344124076) (lf 806229004821676040) (lf 128655344124076) (lf 128655344124076)) (node (lf 1080987069898621072) (lf 891797393312530446) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2056403)) (node (node (lf 10182981059645553180676) (lf 123158725263456) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 8855301943827497287824) (lf 12013748250) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 121510733455517) (lf 8707655920994969059354) (lf 121510733455517) (lf 121510733455517)) (lf 139105067180253)) (node (node (lf 18144022421519) (lf 963880281889751068) (lf 18144022421519) (lf 18144022421519)) (node (lf 16845856923) (lf 15570722920) (lf 16845856923) (lf 16845856923)) (node (lf 15772475619) (lf 9445624768634053771300) (lf 15772475619) (lf 15772475619)) (lf 3383707)) (node (node (lf 88255274414894044227608610) (lf 8486529189186280128556) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15302459524) (lf 720652908340822028) (lf 15302459524) (lf 15302459524)) (node (lf 15906726115) (lf 122060555403356) (lf 15906726115) (lf 15906726115)) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 9298239982621621616704) (lf 11745435815) (lf 11745435815)) (node (lf 15638012041) (lf 8707583855704349605900) (lf 15638012041) (lf 15638012041)) (lf 139104396091621)) (node (node (lf 95118293082253) (lf 1008889889079164952) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 1112503466565697548) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839052823) (lf 11006148622) (lf 5839052823) (lf 5839052823)) (lf 1040503)) (node (node (lf 101715631349897) (lf 1135043455203901560) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730989123072213014) (lf 999897534573559844) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161129118) (lf 9445777885523826507802) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841393)) (node (node (lf 53328528793625) (lf 7084333437505344225310) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 76974940848136) (lf 1564735) (lf 1564735)) (node (lf 57731273482311) (lf 8117504237917893689392) (lf 57731273482311) (lf 57731273482311)) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 1135039060915486832) (lf 57728185999369) (lf 57728185999369)) (node (lf 6376005711) (lf 8117459182130410602508) (lf 6376005711) (lf 6376005711)) (lf 70926083956785)) (node (node (lf 97317584773257) (lf 837756401773658142) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941189365801) (lf 120958292295694) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967193) (lf 990906273405468686) (lf 8120967193) (lf 8120967193)) (lf 1153058410315284664)) (node (node (lf 981886983952629915) (lf 900814493674995736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 1062958375723958342) (lf 4362543157) (lf 4362543157)) (node (lf 6510321697) (lf 8117504229121800667168) (lf 6510321697) (lf 6510321697)) (lf 70926621089857)) (node (node (lf 88521223381137) (lf 9150449844055423057960) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581121) (lf 87970057289736) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 8117504250012521594950) (lf 66527500754985) (lf 66527500754985)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 8855473108646722584676) (lf 101716705222793) (lf 101716705222793)) (node (lf 123709085573321) (lf 9445723834631716569100) (lf 123709085573321) (lf 123709085573321)) (lf 1153054011328954544)) (node (node (lf 14161240211) (lf 109962840899630) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 1112485875318915098) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070931) (lf 8117288053041151606810) (lf 14967070931) (lf 14967070931)) (lf 9372081034554964132026)) (node (node (lf 121506840682651) (lf 8855148809891132719132) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 14764925020) (lf 16711622825) (lf 16711622825)) (node (lf 141302345474209) (lf 9445795903220870905888) (lf 141302345474209) (lf 141302345474209)) (lf 9482770506747171700960)) (node (node (lf 11208532131) (lf 9150620980841263448104) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 9445669789237164769288) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835899561) (lf 8560280156475442823248) (lf 136904835899561) (lf 136904835899561)) (lf 3408183))) (node (node (node (lf 110512261177481) (lf 1080956277062393896) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 990890333439754248) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 10334978062) (lf 14698586323) (lf 14698586323)) (lf 1728691)) (node (node (lf 10268893331) (lf 138551888052348) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 806234503990509600) (lf 483379) (lf 483379)) (node (lf 139103053717661) (lf 8191246166121964421146) (lf 139103053717661) (lf 139103053717661)) (lf 17249050845)) (node (node (lf 86441664369572614550798358) (lf 1117002669220626460) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12550840477) (lf 16577822828) (lf 12550840477) (lf 12550840477)) (node (lf 57731139264549) (lf 9445669804630327558180) (lf 57731139264549) (lf 57731139264549)) (lf 3260681)) (node (node (lf 88255274414894044227608580) (lf 900825490267832366) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736550504854511682) (lf 990868890009583628) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2056427) (lf 9445777921807710224476) (lf 2056427) (lf 2056427)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3244381) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 9372081002112122585152) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 7305649320498383061004) (lf 876623) (lf 876623)) (lf 1135037413930598572)) (node (node (lf 94568470126724) (lf 1134990678645768216) (lf 94568470126724) (lf 94568470126724)) (node (lf 11611185293) (lf 9395658764) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553951382) (lf 990888681219162126) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089207)) (node (node (lf 828750302635278472) (lf 6420169582758764707864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515671) (lf 12013830180) (lf 1515671) (lf 1515671)) (node (lf 6510338141) (lf 6493992592248802672672) (lf 6510338141) (lf 6510338141)) (lf 70927023808609)) (node (node (lf 10625612834976808796184) (lf 1008916278297755678) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341791) (lf 999873890375286792) (lf 4228341791) (lf 4228341791)) (node (lf 128108608413863) (lf 8191345257408394657840) (lf 128108608413863) (lf 128108608413863)) (lf 3195163))) (node (node (node (lf 9463472261) (lf 3539307) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 8855446078252865290324) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6375989263) (lf 108861046964236) (lf 6375989263) (lf 6375989263)) (lf 132507057856689)) (node (node (lf 792721505079361672) (lf 1080950781652107294) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62125695688745) (lf 129749620252686) (lf 62125695688745) (lf 62125695688745)) (node (lf 1549304248956272664) (lf 1062970465587003406) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8389615723)) (node (node (lf 2214830107) (lf 963880281621315608) (lf 2214830107) (lf 2214830107)) (node (lf 4362543129) (lf 990906279244038224) (lf 4362543129) (lf 4362543129)) (node (lf 8657838161) (lf 9445669802431304302624) (lf 8657838161) (lf 8657838161)) (lf 141304359002361)) (node (node (lf 106113677861009) (lf 1035937876733116456) (lf 106113677861009) (lf 106113677861009)) (node (lf 11806492703664705568800) (lf 8707601867903835865096) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 8191345269503022563398) (lf 66528037642281) (lf 66528037642281)) (lf 3522857))) (node (node (node (lf 891803995751907463) (lf 3187075) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 6789194545579406164104) (lf 9298276037806919712880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 132506252353737) (lf 9445732841830971326476) (lf 132506252353737) (lf 132506252353737)) (lf 2023669)) (node (node (lf 5704491033) (lf 109964048859200) (lf 5704491033) (lf 5704491033)) (node (lf 106114751766673) (lf 1112503467505221658) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846119067) (lf 8117306067439661121562) (lf 16846119067) (lf 16846119067)) (lf 70926889558109)) (node (node (lf 10805813389) (lf 8855193845887406506012) (lf 10805813389) (lf 10805813389)) (node (lf 1414197357364863026) (lf 1062971569863491678) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1153045214564941984) (lf 8117360116132747804708) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482770504547611443392)) (node (node (lf 1859747) (lf 963880282963492908) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 8560289124092278980616) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 122059750096976) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359035))) (node (node (node (lf 7379454313395251101828) (lf 1080987063388209163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686309) (lf 1062924286098300936) (lf 11879686309) (lf 11879686309)) (node (lf 981902380739747986) (lf 891800691847462926) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389566517)) (node (node (lf 10671546515) (lf 1008923973939626070) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 1112503467907874848) (lf 1532083) (lf 1532083)) (node (lf 1135028616763703452) (lf 9445624763136495632410) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872513900345131228)) (node (node (lf 122606352326811) (lf 9298167905236374257692) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953428125) (lf 17181892736) (lf 12953428125) (lf 12953428125)) (node (lf 130307497681061) (lf 8707863092075386617892) (lf 130307497681061) (lf 130307497681061)) (lf 3195149)) (node (node (lf 125906229469349) (lf 8855401024664405458996) (lf 125906229469349) (lf 125906229469349)) (node (lf 963883583378350214) (lf 9395355660) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 68726792478765) (lf 127558247841886) (lf 68726792478765) (lf 68726792478765)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1117010368754810966) (lf 22542605918217) (lf 22542605918217)) (node (lf 876635) (lf 90169349013516) (lf 876635) (lf 876635)) (lf 62129722695761)) (node (node (lf 9961593105864873598986) (lf 783712106733486108) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1433647) (lf 98416625664014) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 11811553294) (lf 6510272597) (lf 6510272597)) (lf 8121131113)) (node (node (lf 32437673631771) (lf 6198817661073102192664) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 11811577904) (lf 1466519) (lf 1466519)) (node (lf 6510338129) (lf 9445471644047699640352) (lf 6510338129) (lf 6510338129)) (lf 70927023611969)) (node (node (lf 10625756967207516209176) (lf 9150666011339979096094) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575583) (lf 6493947543058389352456) (lf 12953575583) (lf 12953575583)) (node (lf 1108013067185733798) (lf 8560289146082511536176) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3440927))) (node (node (node (lf 1155205) (lf 3342701) (lf 1155205) (lf 1155205)) (node (lf 97318121824393) (lf 8855464093750886432854) (lf 97318121824393) (lf 97318121824393)) (node (lf 122059751022790) (lf 8560226075896518934540) (lf 122059751022790) (lf 122059751022790)) (lf 141303419314385)) (node (node (lf 936845490254913672) (lf 109962438246440) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 62126769446957) (lf 417806) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241869907) (lf 1062971565098647566) (lf 6241869907) (lf 6241869907)) (lf 17114833147)) (node (node (lf 6241361947) (lf 8265105198911463276568) (lf 6241361947) (lf 6241361947)) (node (lf 94300641436780481642561560) (lf 13959299123) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 123710025212113) (lf 9445723845626832846880) (lf 123710025212113) (lf 123710025212113)) (lf 141304358904033)) (node (node (lf 7084274890716363292816) (lf 8855401018067335692328) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575601) (lf 8191147077034557440008) (lf 12953575601) (lf 12953575601)) (node (lf 132506789404901) (lf 8560289158177139441734) (lf 132506789404901) (lf 132506789404901)) (lf 3178801))) (node (node (node (lf 1188972292462395396) (lf 3416479) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8560118009301034123400) (lf 2023475) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1080987069898670280) (lf 129751768203276) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2007219)) (node (node (lf 10182981046451145162756) (lf 1135012668878323776) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 7084346957107568115856) (lf 1044933530176258074) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12839492374438441861148) (lf 7305703371390492999706) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 14020102025499227553884)) (node (node (lf 990879889489084556) (lf 7084333436405832597532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845889723) (lf 16577708126) (lf 16845889723) (lf 16845889723)) (node (lf 7181492323) (lf 8117459195324550135844) (lf 7181492323) (lf 7181492323)) (lf 3227907)) (node (node (lf 29140078370853) (lf 1135017068803883052) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369576581) (lf 127552476479496) (lf 15369576581) (lf 15369576581)) (node (lf 9150666052578913616040) (lf 129756331606096) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375425))) (node (node (node (lf 106507) (lf 756688309945958424) (lf 106507) (lf 106507)) (node (lf 1417381) (lf 9127223304) (lf 1417381) (lf 1417381)) (node (lf 761941) (lf 1062937480237678606) (lf 761941) (lf 761941)) (lf 16712114357)) (node (node (lf 14429642887) (lf 1135030261064368224) (lf 14429642887) (lf 14429642887)) (node (lf 3825639461) (lf 1044933530578911264) (lf 3825639461) (lf 3825639461)) (node (lf 69825364418591) (lf 8560280126788628873242) (lf 69825364418591) (lf 69825364418591)) (lf 141304358756543)) (node (node (lf 855771900802187414) (lf 9298275991627431346204) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16980025501) (lf 6051162634893771505672) (lf 16980025501) (lf 16980025501)) (node (lf 16443580645) (lf 9445795905419894161444) (lf 16443580645) (lf 16443580645)) (lf 3326221)) (node (node (lf 8412490009117514285188) (lf 1008916280579457088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 8117261023746805940236) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314408036) (lf 129757942218856) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 9298167925027583557696) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147913) (lf 8117288045344570212364) (lf 128106595147913) (lf 128106595147913)) (lf 132507057873125)) (node (node (lf 1206988890263601156) (lf 109961364504600) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906218125) (lf 806234502648332300) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 990882084149297166) (lf 1761367) (lf 1761367)) (lf 16443547829)) (node (node (lf 204809) (lf 1117024658647875696) (lf 204809) (lf 204809)) (node (lf 1098979476296319140) (lf 1112485875990003748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9371954918371161194702) (lf 9445732849527552720922) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1148555360443547838)) (node (node (lf 1318945) (lf 8855193846986918133790) (lf 1318945) (lf 1318945)) (node (lf 1135012671697289372) (lf 8190984947447971807240) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16443547813) (lf 8560181059691454447664) (lf 16443547813) (lf 16443547813)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 1080990367828803686) (lf 57728185999397) (lf 57728185999397)) (node (lf 15705260238) (lf 8707655913298387664908) (lf 15705260238) (lf 15705260238)) (lf 70926084153425)) (node (node (lf 97317584773261) (lf 774706006990356510) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819243183) (lf 135800692178958) (lf 12819243183) (lf 12819243183)) (node (lf 8120885273) (lf 1062958370958917646) (lf 8120885273) (lf 8120885273)) (lf 141303956185273)) (node (node (lf 102815008792731) (lf 8855148807692109463576) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 999907980940656710) (lf 2023591) (lf 2023591)) (node (lf 70925010329633) (lf 96767761055776) (lf 70925010329633) (lf 70925010329633)) (lf 70926889525313)) (node (node (lf 106113677910161) (lf 9371720700947792756776) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819226783) (lf 7674566185375712411656) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498665) (lf 9445777897618454413360) (lf 57731273498665) (lf 57731273498665)) (lf 3277089))) (node (node (node (lf 1543626759) (lf 3424627) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 9372026976508780085344) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756686) (lf 8560280119092047478796) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1153054011597586608)) (node (node (lf 679955) (lf 1144006673993547816) (lf 679955) (lf 679955)) (node (lf 97318524493969) (lf 806232304564568090) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832853203) (lf 15838576654) (lf 14832853203) (lf 14832853203)) (lf 17114816731)) (node (node (lf 6241361933) (lf 9150666008041444212760) (lf 6241361933) (lf 6241361933)) (node (lf 12953526425) (lf 1062970470351863900) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 8707908125872637149216) (lf 141302345490593) (lf 141302345490593)) (lf 141304224686305)) (node (node (lf 8265006124671490523280) (lf 8855464068462118993960) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953460897) (lf 8117504215927661133832) (lf 12953460897) (lf 12953460897)) (node (lf 136905372803301) (lf 129755660517446) (lf 136905372803301) (lf 136905372803301)) (lf 3424565))) (node (node (node (lf 92919001325701) (lf 3309953) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344107682) (lf 806234502379896840) (lf 128655344107682) (lf 128655344107682)) (node (lf 1728595) (lf 936833390257324046) (lf 1728595) (lf 1728595)) (lf 2056371)) (node (node (lf 2080579607) (lf 126457260146790) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 16577151002) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 139103322218709) (lf 96767358402586) (lf 139103322218709) (lf 139103322218709)) (lf 16980599005)) (node (node (lf 34636831121423) (lf 1008916278163537948) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953542837) (lf 16577790056) (lf 12953542837) (lf 12953542837)) (node (lf 15504007331) (lf 8117504231320823922724) (lf 15504007331) (lf 15504007331)) (lf 3178761)) (node (node (lf 88255274378863047984037892) (lf 9150611975841031946284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358554284164) (lf 738667307118739468) (lf 125358554284164) (lf 125358554284164)) (node (lf 16846266603) (lf 9445732885811436437596) (lf 16846266603) (lf 16846266603)) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3293529) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 9372026958916594040896) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035209) (lf 87970325725196) (lf 128107132035209) (lf 128107132035209)) (lf 1135039063399416036)) (node (node (lf 85771571798148) (lf 1026904287588679704) (lf 85771571798148) (lf 85771571798148)) (node (lf 11879686285) (lf 990890333708189708) (lf 11879686285) (lf 11879686285)) (node (lf 122609976631495) (lf 1153011673150554126) (lf 122609976631495) (lf 122609976631495)) (lf 974951)) (node (node (lf 87971199107208) (lf 1144050654458658936) (lf 87971199107208) (lf 87971199107208)) (node (lf 1515699) (lf 1112511164757819428) (lf 1515699) (lf 1515699)) (node (lf 9371954918370892693662) (lf 129752707727386) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841377)) (node (node (lf 35736342732825) (lf 8855220868584682405918) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 9445363544462503018504) (lf 4362592315) (lf 4362592315)) (node (lf 57731273252903) (lf 8560226095687728234544) (lf 57731273252903) (lf 57731273252903)) (lf 3277077))) (node (node (node (lf 106501) (lf 3228009) (lf 106501) (lf 106501)) (node (lf 89464347826477860678582308) (lf 1144046260170244208) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465167) (lf 8191246158425383026700) (lf 5436465167) (lf 5436465167)) (lf 13577380161132188991536)) (node (node (lf 114909770817673) (lf 864777999537930270) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737416622125) (lf 122057803939854) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248956272724) (lf 1044949469739221006) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 1121531563521933496)) (node (node (lf 981886983818403986) (lf 8264916047727113371672) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 13288128563) (lf 3825639465) (lf 3825639465)) (node (lf 70925010313297) (lf 8191291205416773091360) (lf 70925010313297) (lf 70925010313297)) (lf 70926620958785)) (node (node (lf 123705863938201) (lf 9371810772940340330536) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356162593) (lf 7674584199774221926408) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642341) (lf 8560226107782356140102) (lf 66528037642341) (lf 66528037642341)) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 128105521225897) (lf 9150621013826612281444) (lf 128105521225897) (lf 128105521225897)) (node (lf 132506252353743) (lf 8560289126291302236172) (lf 132506252353743) (lf 132506252353743)) (lf 9445818463007429755056)) (node (node (lf 945853788618670227) (lf 1080959577745129518) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030849681) (lf 891811142845382682) (lf 132503030849681) (lf 132503030849681)) (node (lf 16846151899) (lf 87971265249306) (lf 16846151899) (lf 16846151899)) (lf 2072701)) (node (node (lf 10537361549) (lf 6420223628153316507676) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 16577691740) (lf 16711622809) (lf 16711622809)) (node (lf 141302345375905) (lf 140748226822176) (lf 141302345375905) (lf 141302345375905)) (lf 9482770506747171700928)) (node (node (lf 1351843) (lf 9150666016837537234984) (lf 1351843) (lf 1351843)) (node (lf 141300197695665) (lf 8560280116893024223240) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474212521) (lf 120960238452816) (lf 128108474212521) (lf 128108474212521)) (lf 3424567))) (node (node (node (lf 110512261243017) (lf 131954818023435) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 999897532694511624) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 1153006175592333326) (lf 14295916691) (lf 14295916691)) (lf 9224480056518695862450)) (node (node (lf 10671562903) (lf 139651399680126) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 1112479278651703328) (lf 417827) (lf 417827)) (node (lf 1135030266232520916) (lf 8560181047596826542106) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16980549869)) (node (node (lf 86441664369572064459407374) (lf 8855401011470265925660) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980074677) (lf 1153051258992459884) (lf 16980074677) (lf 16980074677)) (node (lf 59930430971941) (lf 8191345250811324891172) (lf 59930430971941) (lf 59930430971941)) (lf 3293449)) (node (node (lf 125905424130211) (lf 1008916279371497518) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027664488512300269574) (lf 999876089398542348) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 129757136912476) (lf 1941613) (lf 1941613)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 1080980472224153684) (lf 15503581351) (lf 15503581351)) (node (lf 647179) (lf 7674584201973245181964) (lf 647179) (lf 647179)) (lf 1135039063399366828)) (node (node (lf 9961448981879698046982) (lf 1143997877900525592) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906218149) (lf 12013633548) (lf 15906218149) (lf 15906218149)) (node (lf 1108003719927611542) (lf 999895880608120846) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023655)) (node (node (lf 101165808427144) (lf 7084252369413516525592) (lf 101165808427144) (lf 101165808427144)) (node (lf 2023609) (lf 16577232932) (lf 2023609) (lf 2023609)) (node (lf 53332690051153) (lf 7674584212968361459744) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808577)) (node (node (lf 10625756950164884652056) (lf 1080973872335814686) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 1062924286097997832) (lf 8523341883) (lf 8523341883)) (node (lf 1108013067185963206) (lf 8560280138883256778800) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 9150666041026793046100) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448519) (lf 9445624755439914237964) (lf 14027448519) (lf 14027448519)) (lf 141303419347153)) (node (node (lf 936836693155217544) (lf 1116979578671136798) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 62126769446959) (lf 129754385448974) (lf 62126769446959) (lf 62126769446959)) (node (lf 1549304248956256280) (lf 14764703758) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8389615675)) (node (node (lf 18143888236557) (lf 1008916277895102488) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 999913478498795600) (lf 3825541145) (lf 3825541145)) (node (lf 6510223393) (lf 8191345248612301635616) (lf 6510223393) (lf 6510223393)) (lf 141304359002353)) (node (node (lf 123705863905425) (lf 1080973873006903336) (lf 123705863905425) (lf 123705863905425)) (node (lf 11806492703664705503264) (lf 90169080578056) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282160193960349040680) (lf 8560280150977884684358) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359023))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 9372063014101892137072) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123709085524113) (lf 8707908114877520871436) (lf 123709085524113) (lf 123709085524113)) (lf 2056437)) (node (node (lf 5704687641) (lf 1008911879311720512) (lf 5704687641) (lf 5704687641)) (node (lf 132504104607917) (lf 990890334647713818) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810525) (lf 8191093043734633545754) (lf 1810525) (lf 1810525)) (lf 70926889492573)) (node (node (lf 121506840682637) (lf 900814493943431196) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104751532957909018) (lf 1112518865231642718) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9445746397716005126304) (lf 8191147092427720228900) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 9482761497348356702400)) (node (node (lf 1351717) (lf 1008916279237279788) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 8707863076682223829000) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 9445732879214366670928) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391803))) (node (node (node (lf 7379454317793297612932) (lf 1080987063388209219) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450157) (lf 1062947927477813256) (lf 1450157) (lf 1450157)) (node (lf 1744981) (lf 936836688792256526) (lf 1744981) (lf 1744981)) (lf 16980582645)) (node (node (lf 14429642899) (lf 1080981567977685078) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 990890335050367008) (lf 1466531) (lf 1466531)) (node (lf 1135030266232471708) (lf 8191291202118238208026) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2089087)) (node (node (lf 122608365609119) (lf 9371954881531346681884) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980123821) (lf 630578715562180616) (lf 16980123821) (lf 16980123821)) (node (lf 15369789605) (lf 122056797306916) (lf 15369789605) (lf 15369789605)) (lf 3244301)) (node (node (lf 125905424130181) (lf 9150666023434607001652) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035941177416278150) (lf 5903651734897633214476) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 68727060930661) (lf 129757271130206) (lf 68727060930661) (lf 68727060930661)) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 1080987069293920352) (lf 31339370061861) (lf 31339370061861)) (node (lf 12175328519692063621130) (lf 7305703363693911605260) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 62129722695729)) (node (node (lf 81605370723245044522893318) (lf 810733704497758236) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189316623) (lf 135800021008398) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120885333) (lf 936857579513495566) (lf 8120885333) (lf 8120885333)) (lf 8658034793)) (node (node (lf 50029859676187) (lf 6346391613663047041048) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564839) (lf 12013928496) (lf 1564839) (lf 1564839)) (node (lf 8657838175) (lf 7674638256163890004000) (lf 8657838175) (lf 8657838175)) (lf 70926889590897)) (node (node (lf 88521357631633) (lf 8264916056523206393896) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114341567) (lf 8117261021547782684680) (lf 17114341567) (lf 17114341567)) (node (lf 1108012517094375590) (lf 8707863098672456384560) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490079))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 8855473100950141190230) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 8707800028486463782924) (lf 1712209) (lf 1712209)) (lf 141303419314353)) (node (node (lf 7674638256168252833928) (lf 1026913083681701928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446953) (lf 1466382) (lf 62126769446953) (lf 62126769446953)) (node (lf 8255152219) (lf 14898937870) (lf 8255152219) (lf 8255152219)) (lf 16980599019)) (node (node (lf 51129237069837) (lf 8855401009271242670104) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 13960110160) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490653) (lf 8560289137286418513952) (lf 141302345490653) (lf 141302345490653)) (lf 141304358904001)) (node (node (lf 8264866511433774596240) (lf 8855446054063609479208) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575585) (lf 8707655911099364409352) (lf 12953575585) (lf 12953575585)) (node (lf 136904835916005) (lf 8707863110767084290118) (lf 136904835916005) (lf 136904835916005)) (lf 3211569))) (node (node (node (lf 1188972293469052932) (lf 3539325) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8560118009301034107016) (lf 806221308240166920) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1008921229322158224) (lf 140746884644876) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023651)) (node (node (lf 10182981059645553180690) (lf 1144019868133081152) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8855301943827497320616) (lf 1062947928685772826) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839492372788973043740) (lf 7674638252865355120666) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 14020102025498824900700)) (node (node (lf 1302559) (lf 8855220867485170778140) (lf 1302559) (lf 1302559)) (node (lf 1532059) (lf 1062977067421630568) (lf 1532059) (lf 1532059)) (node (lf 15504023779) (lf 8191246171619522560036) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 55528894308389) (lf 8855392013067104190508) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369674885) (lf 129751499767816) (lf 15369674885) (lf 15369674885)) (node (lf 1925227) (lf 140751448047696) (lf 1925227) (lf 1925227)) (lf 3408193))) (node (node (node (lf 122891) (lf 774702708455473176) (lf 122891) (lf 122891)) (node (lf 11611185293) (lf 12013600776) (lf 11611185293) (lf 11611185293)) (node (lf 7852499029) (lf 10737680398) (lf 7852499029) (lf 7852499029)) (lf 16980549861)) (node (node (lf 1253401) (lf 1144037460319125600) (lf 1253401) (lf 1253401)) (node (lf 7852171301) (lf 10737836064) (lf 7852171301) (lf 7852171301)) (node (lf 105784551419033653416149022) (lf 120956614574106) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1153061709118619870)) (node (node (lf 999887088878043286) (lf 9372062967922403770396) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 16979959965) (lf 6493884492663606050824) (lf 16979959965) (lf 16979959965)) (node (lf 15638241445) (lf 140748495257636) (lf 15638241445) (lf 15638241445)) (lf 3162383)) (node (node (lf 8412526037914533249156) (lf 1080973874617516096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 8559982881516640485388) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749317144620) (lf 9445795942803289505896) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3211609) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 9371954901322555981888) (lf 6912598055) (lf 6912598055)) (node (lf 15638077641) (lf 8191075021639542636556) (lf 15638077641) (lf 15638077641)) (lf 139104396091627)) (node (node (lf 1206988891270258698) (lf 954846693550620696) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879686309) (lf 792710503654096908) (lf 11879686309) (lf 11879686309)) (node (lf 5839151175) (lf 999889283538255886) (lf 5839151175) (lf 5839151175)) (lf 16443416757)) (node (node (lf 2214797321) (lf 1135039057157390448) (lf 2214797321) (lf 2214797321)) (node (lf 516153) (lf 891811143516471332) (lf 516153) (lf 516153)) (node (lf 8265145767599913156766) (lf 8707908122574102265882) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 2105473)) (node (node (lf 18144022470681) (lf 8264916051025648255006) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135009372759752860) (lf 8559919828922833928200) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 9003074085041039229092) (lf 8707755012281399296048) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3424615) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1117019164847833190) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 96766418878476) (lf 1695823) (lf 1695823)) (lf 70926084153393)) (node (node (lf 114909770817677) (lf 783713206245113886) (lf 114909770817677) (lf 114909770817677)) (node (lf 104465417232550) (lf 114361222430734) (lf 104465417232550) (lf 104465417232550)) (node (lf 6510256153) (lf 13288128526) (lf 6510256153) (lf 6510256153)) (lf 1153058410315284712)) (node (node (lf 837756402579759250) (lf 900812294651707416) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023575) (lf 1044943977214443590) (lf 2023575) (lf 2023575)) (node (lf 6510321745) (lf 7674737335355692335136) (lf 6510321745) (lf 6510321745)) (lf 70926889394241)) (node (node (lf 123705863954577) (lf 8265006128515753967656) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325167) (lf 8191075019440519381000) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642343) (lf 129754184122416) (lf 66528037642343) (lf 66528037642343)) (lf 3326241))) (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 9298276029010826690656) (lf 128105521160357) (lf 128105521160357)) (node (lf 1513271053890756686) (lf 8707854071681992327180) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1085497268139327664)) (node (node (lf 10403111059) (lf 1008900884195442732) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 806234503587856410) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846135515) (lf 1153051255569743886) (lf 16846135515) (lf 16846135515)) (lf 17114816699)) (node (node (lf 88521223397517) (lf 900806797361922076) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 14764703795) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474257) (lf 127554087092256) (lf 141302345474257) (lf 141302345474257)) (lf 141303956250849)) (node (node (lf 1335331) (lf 9150611973642008690728) (lf 1335331) (lf 1335331)) (node (lf 17248559281) (lf 8560226073697495678984) (lf 17248559281) (lf 17248559281)) (node (lf 132506789388457) (lf 140750776959046) (lf 132506789388457) (lf 132506789388457)) (lf 3522869))) (node (node (node (lf 92919001391241) (lf 131951059927107) (lf 92919001391241) (lf 92919001391241)) (node (lf 128655344124066) (lf 1112479277041090568) (lf 128655344124066) (lf 128655344124066)) (node (lf 102157552558725185994768402) (lf 1044919782924828686) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1859795)) (node (node (lf 5838675991) (lf 131954818285680) (lf 5838675991) (lf 5838675991)) (node (lf 1466419) (lf 1153019921233346586) (lf 1466419) (lf 1466419)) (node (lf 123709890928797) (lf 7674737332057157451802) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653533)) (node (node (lf 52229017165839) (lf 1035937875927810076) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953542813) (lf 15838576691) (lf 12953542813) (lf 12953542813)) (node (lf 1053968771944571042) (lf 8707800041680603316260) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3211529)) (node (node (lf 88255274414891845003001860) (lf 9150666019036560490540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15302557828) (lf 891789696731037708) (lf 15302557828) (lf 15302557828)) (node (lf 1941739) (lf 8707908158857985982556) (lf 1941739) (lf 1941739)) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3178845) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 9298276011418640646208) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747592) (lf 9445453618654073847820) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1080994218402152620)) (node (node (lf 94567664820356) (lf 1080947483117223960) (lf 94567664820356) (lf 94567664820356)) (node (lf 15906250925) (lf 999897532962947084) (lf 15906250925) (lf 15906250925)) (node (lf 122609976533143) (lf 891809487940616206) (lf 122609976533143) (lf 122609976533143)) (lf 974935)) (node (node (lf 101165808427158) (lf 1144052853481914492) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564857) (lf 1062947929356861476) (lf 1564857) (lf 1564857)) (node (lf 9371950412022486253726) (lf 9445795899922336022554) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841345)) (node (node (lf 53328528777241) (lf 8855301933377975222302) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592303) (lf 693629111150690312) (lf 4362592303) (lf 4362592303)) (node (lf 13208400238713586335782) (lf 8707800048277673082928) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3326229))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 89464347790445215167578120) (lf 1135043458961997944) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 6375989319) (lf 8560181039900245147660) (lf 6375989319) (lf 6375989319)) (lf 141303419347177)) (node (node (lf 114910844559497) (lf 109961767157790) (lf 114910844559497) (lf 114910844559497)) (node (lf 62125695688749) (lf 127555362160654) (lf 62125695688749) (lf 62125695688749)) (node (lf 1549291054145634328) (lf 13959299086) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1153058410315186360)) (node (node (lf 981886983952621714) (lf 8855211858086892765208) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 13289021510) (lf 8120639541) (lf 8120639541)) (node (lf 53332555735073) (lf 8560226086891635212320) (lf 53332555735073) (lf 53332555735073)) (lf 70926084087873)) (node (node (lf 106113677893777) (lf 1008916278968844328) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862469153) (lf 8117306057544056471560) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129454227497) (lf 114362497499206) (lf 62129454227497) (lf 62129454227497)) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289417) (lf 9150666049822886068324) (lf 128104984289417) (lf 128104984289417)) (node (lf 123709085573265) (lf 8707863078881247084556) (lf 123709085573265) (lf 123709085573265)) (lf 1007733)) (node (node (lf 3556974611) (lf 109963243552820) (lf 3556974611) (lf 3556974611)) (node (lf 97318390276241) (lf 1112497969947000858) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967070875) (lf 6493992588950267789338) (lf 14967070875) (lf 14967070875)) (lf 70926889607261)) (node (node (lf 121506572230797) (lf 7084306414808068325404) (lf 121506572230797) (lf 121506572230797)) (node (lf 9150449853405299277976) (lf 1044957171353976926) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1153045214564942032) (lf 7305703376888051138596) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9482770506747171569856)) (node (node (lf 15235063971) (lf 900818893063749676) (lf 15235063971) (lf 15235063971)) (node (lf 141300197630113) (lf 8707854069482969071624) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506789159081) (lf 9445723872015111913552) (lf 132506789159081) (lf 132506789159081)) (lf 3522871))) (node (node (node (lf 6198790635083801870468) (lf 131954818023491) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 1044933528968298504) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698602707) (lf 738678302235164686) (lf 14698602707) (lf 14698602707)) (lf 8389599349)) (node (node (lf 10268893319) (lf 1080980468466057300) (lf 10268893319) (lf 10268893319)) (node (lf 417811) (lf 1112485875721568288) (lf 417811) (lf 417811)) (node (lf 1008927827197329564) (lf 8707755000186771390490) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16980549853)) (node (node (lf 88521357615255) (lf 8855446047466539712540) (lf 88521357615255) (lf 88521357615255)) (node (lf 12550774941) (lf 17180917811) (lf 12550774941) (lf 12550774941)) (node (lf 15638241507) (lf 8707854084876131860516) (lf 15638241507) (lf 15638241507)) (lf 3326217)) (node (node (lf 125905692565667) (lf 1144024268192858158) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 1044912086343335948) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722712165) (lf 140752253354076) (lf 62129722712165) (lf 62129722712165)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 1008923977697722454) (lf 15503515783) (lf 15503515783)) (node (lf 745539) (lf 8117306059743079727116) (lf 745539) (lf 745539)) (lf 1974385)) (node (node (lf 9961593097067773902854) (lf 711654512695427100) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130303739076749) (lf 9396215820) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553853078) (lf 1044931877552914446) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023639)) (node (node (lf 1269787) (lf 900805697581842456) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 1153019921904435236) (lf 1564851) (lf 1564851)) (node (lf 70925010329693) (lf 8117306070738196004896) (lf 70925010329693) (lf 70925010329693)) (lf 70927023743073)) (node (node (lf 10625756967207516225564) (lf 8265105202209998159902) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 9126920200) (lf 4228243487) (lf 4228243487)) (node (lf 1108013067185963174) (lf 8707854091473201627184) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3277083))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 8412724221582542372950) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966989007) (lf 8117504218126684389388) (lf 14966989007) (lf 14966989007)) (lf 141303419347121)) (node (node (lf 936845489248239752) (lf 1134993977180651550) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416605737) (lf 129750358917134) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 1153042459476590606) (lf 1794139) (lf 1794139)) (lf 8523833403)) (node (node (lf 51129505521691) (lf 1080973871933161496) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 1044949474772582480) (lf 8120639529) (lf 8120639529)) (node (lf 8657838113) (lf 8707854082677108604960) (lf 8657838113) (lf 8657838113)) (lf 141304359002305)) (node (node (lf 123708011454617) (lf 1117002670025932840) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268019740704) (lf 7674638242969750470664) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860044840) (lf 8707854103567829532742) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3440943))) (node (node (node (lf 9740061028098481635332) (lf 3375485) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 9372081028500401651824) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132505178546321) (lf 127552744914956) (lf 132505178546321) (lf 132505178546321)) (lf 2007267)) (node (node (lf 5704687645) (lf 1080969473349779520) (lf 5704687645) (lf 5704687645)) (node (lf 132503030800529) (lf 999897533902471194) (lf 132503030800529) (lf 132503030800529)) (node (lf 12839492374438441861204) (lf 8707601877799440515098) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 14020102025499227619436)) (node (node (lf 14832378013) (lf 8412490002516081475612) (lf 14832378013) (lf 14832378013)) (node (lf 1564859) (lf 14898937907) (lf 1564859) (lf 1564859)) (node (lf 1153045214564843680) (lf 96768029491236) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162371)) (node (node (lf 29140078338083) (lf 1080973873275338796) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369674953) (lf 122054918258696) (lf 15369674953) (lf 15369674953)) (node (lf 8855486620552901755048) (lf 127557308317776) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522875))) (node (node (node (lf 7379454317793767399558) (lf 702645114417414168) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686285) (lf 1062924286836965384) (lf 11879686285) (lf 11879686285)) (node (lf 696403) (lf 999887084514967566) (lf 696403) (lf 696403)) (lf 16712114405)) (node (node (lf 10671546503) (lf 1080987065535823968) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 999897534305124384) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 8560226083593100328986) (lf 1826911) (lf 1826911)) (lf 14093889002893577470014)) (node (node (lf 122606218076311) (lf 9150666010240467468316) (lf 122606218076311) (lf 122606218076311)) (node (lf 12148121757) (lf 5682227753418909384712) (lf 12148121757) (lf 12148121757)) (node (lf 15906709733) (lf 127554355527716) (lf 15906709733) (lf 15906709733)) (lf 3260685)) (node (node (lf 6641602578041397330052) (lf 9150666026733141884986) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789254) (lf 7305604284502109274124) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129722662957) (lf 9445795937305731367006) (lf 62129722662957) (lf 62129722662957)) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 1117015866312949856) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794255) (lf 7674638245168773726220) (lf 1794255) (lf 1794255)) (lf 70926084186193)) (node (node (lf 88520417976457) (lf 864776900026302492) (lf 88520417976457) (lf 88520417976457)) (node (lf 34637904994319) (lf 98417028366350) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167513) (lf 990900775847247886) (lf 5839167513) (lf 5839167513)) (lf 8121032761)) (node (node (lf 85231410240267290920763402) (lf 7084261376612771282968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564823) (lf 16577331248) (lf 1564823) (lf 1564823)) (node (lf 6510338081) (lf 8117360113933724549152) (lf 6510338081) (lf 6510338081)) (lf 70926889590881)) (node (node (lf 123705863954589) (lf 8412490009113151242280) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 8191047997842755108872) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 122057602613296) (lf 1908841) (lf 1908841)) (lf 3178785))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 9150666042126304673878) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271053890756686) (lf 114358605185036) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 132506789224625)) (node (node (lf 1204243) (lf 1035920282936459304) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126824) (lf 2023438) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6241869851) (lf 1062977062656868366) (lf 6241869851) (lf 6241869851)) (lf 16980599003)) (node (node (lf 2214830093) (lf 8412724187497681911832) (lf 2214830093) (lf 2214830093)) (node (lf 12416622745) (lf 16577593424) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212065) (lf 8707863089876363362336) (lf 123710025212065) (lf 123710025212065)) (lf 141304358772929)) (node (node (lf 8265006124671624773784) (lf 9150593959243499175976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691323553) (lf 96766150443016) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659625) (lf 122059079008326) (lf 128108608659625) (lf 128108608659625)) (lf 3309873))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 102266259734690) (lf 1112466082901360648) (lf 102266259734690) (lf 102266259734690)) (node (lf 1080978823360086160) (lf 738675003700232206) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2023635)) (node (node (lf 10182981059645284696068) (lf 116561655496788) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 8855234388183685070992) (lf 1112518860668239898) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12839492374438441811996) (lf 8191147086930162090010) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224768221)) (node (node (lf 18144022454287) (lf 900825489059872796) (lf 18144022454287) (lf 18144022454287)) (node (lf 2056379) (lf 1112518865902731368) (lf 2056379) (lf 2056379)) (node (lf 15772459235) (lf 8707755005684329529380) (lf 15772459235) (lf 15772459235)) (lf 3326211)) (node (node (lf 55528894341157) (lf 8855401020266358947884) (lf 55528894341157) (lf 55528894341157)) (node (lf 15302557896) (lf 9445795890026731372552) (lf 15302557896) (lf 15302557896)) (node (lf 8255283307) (lf 8560289170271767347292) (lf 8255283307) (lf 8255283307)) (lf 3440961))) (node (node (node (lf 221195) (lf 810731505474502680) (lf 221195) (lf 221195)) (node (lf 15906218149) (lf 16577003528) (lf 15906218149) (lf 15906218149)) (node (lf 14832804051) (lf 1153009474127265806) (lf 14832804051) (lf 14832804051)) (lf 16980549845)) (node (node (lf 1677910025) (lf 1135032460087623780) (lf 1677910025) (lf 1677910025)) (node (lf 11363716797751741530148) (lf 12013797408) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123710025162911) (lf 8560289133987883630618) (lf 123710025162911) (lf 123710025162911)) (lf 1153061709118619838)) (node (node (lf 999903581619609754) (lf 9372080982320913285148) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 864793395117523100) (lf 7305541231908302716936) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16443613413) (lf 7674737344151785357360) (lf 16443613413) (lf 16443613413)) (lf 3211535)) (node (node (lf 8412526040113556504708) (lf 1117002671636545600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 8707556834106585333772) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314407980) (lf 140753058660456) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p30429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c02c805b012e02641f680e7072e080c70e4f8780923e1a7b9c7651ee53de603d8f789eff027c7bf4f8780960ca270eced300b20cd470e4f85814a39627c1c30b0f9a213c3db82a09f0300a47b94f7f82aa3df6019808c9ef3009c7bc476f8fb21dba7bdc69d143d3de6041877b8ef61f6440184429eef052c4d64f758ee621543b38f73820a016203cc24f00ef01dc00b80789e8f151c2304f4380863b4a421c1070a56066a3e5c0431ea1091e185865110861f2a100c247065107e6100801b03f13c66262866c9ceb3d1c78c425184a20ca23e7c30b0fc61f3a3c9c8550f251e967a187a4902339d44084f718bb617642ae859c9edf08a402e4f6d8ece3dae42a87729ed307c412b4f67820e04344474f6580863d8e0148f509ec300f41f14f49804e3d227afc4c309dd3d7636287009eb7101c3224f598ece01627abc8dd11aa1c4c46c4f558a62136a24ac69709293d4e3b988550ece3d4608380589e9f09f47a6c1cd04c9209e42788269e9711a43364f49845238b2412c01f03f51e76412879c9e8f10bc6e94f458ad217f27a1c83d0ed53d0623d84d89e7f058428f8e1a9e7b136479dcef50ff520d641a88550ff53ab63bd87d910063ab279cc7670f1321543c44f1d880e3c7279bc7771dee066a79ac10312813cce01e83e69e63028c7854f2f8206036a796c5050d2e03e424a4f2b805a00a45bf478b90921e2a794c2291e4f041402ec02900b93c962f484249e4717ac78f4f21884a3c7e2f4866c9e3b18ec22d4f1b83261e463c888530f3d3a762618e9c8f4f1f643d34e818d2e3a0278ccdaf1e2f10ac6df4f158a921172789c35104c93c46267812a9e1f00d4085824500f13c362a48f0b8812117277cc0391df13c2613e8e609e0f073412f4f05839a07da781c01902593c0621182669ca709f47294ef1807207347784eff899e04ba77ec54108c13bee2be81fc9d131f643bd4415882a10447444ef984fa024a77bc83d0f493bd642a88109de714d42244ef184fa07da777c4c30a153bb601d8eeb8afa0f8a774c53308913b9e26781289dcb1dec3ec880308913b8e01380849dc3104c7614edf8d2e1a4c2874edd8d2e1a4c2824edb839a008a76cc3190cd2165a76bc15703893b5617c81fc9da7009c02d4ed186ba04aa767c1351d66030c7424797907a1e5a766c1cd04cd3b2e01b80749d9301341ff83f49c7f088471f4ec784f63b160e681fa9d873aec0424ec1850e0b6a75fc839102d3af617b82f500453aee70685fe83c3087c0f04eb98a4e14d469a47bf90421efa75bc8031032110420884d89d6b3ad475b851b0a4e379275bceb51b9e144c6ea4eb58a3a14cc2948dc89d6701ec016813f01053ac603980710692043a757c03707c53ab629784489d5700b40448e0d0bf920e641088389d5300f41f2450d8692044a284c50d083e1422753c4210846141a752c0f5092539c634983a31ce11c0634987009d47055c2414ea180b21df63be88530ec93a7e189830f03053a7629f84f09d37021474cc4411d2f1dec3ec88029c971a44725476990921da2357c6910d5d3a5623a84ec9d27215441a4e2b8d2238aa748c34d1c550d5617583549d1f0c4c187817a8f871f0c1d84e8d898205a40904e8b863e0f42744c0c302413a1e37884f09d0b0484741ce110ee1392e2e88e4a9d0311a424a4e7f864605ea3e2c84f0f891f4e42f87d29cfb083c2cc4e7b8c5618846ed467d8cfa182c3794e1d845a0c2c70e87ae8f8f1a0418247618ec21f1a426c6930d761bf20bfc7df109e21320bec17d063e05fa5fac13b17e939e60ca8e778ee639d642a87a08fc31d843f048418d2219ec1a086a88ec71d8c42086509ce715742cc47c38fba216c3e14e718d8e1c023e4c7630f920c2a737c7df0f63213c3d84e6d8d0a0c12735c693074e1c0a734c2f30d261b1c336430585e20c12733c6b506a70bac1a94e658d761bfa731c5e71cc307341304e45925a25042fb893e8f1b20f43c649ad899204a24d5c69701e211a424946558d2219dc724434b8d220d2a2b2c6911c89084e34a82130aca165a08ac6550cc6120a086c115062604324d3c9ad134e1c4c4d54e5f8dce1d54276834b869619e43564e5d940e29143958a489cb72824529870f14a939660aa8e5780760232417c73f073a1c021e6c34904b50f061e683c106511d763ae882e9cab0a5c729c039011d394601d83e29c9f1a447254e4d8076023a725c34b0d5d20ae41a885510550a26144808e84bb083c2cd425784ae0c4412e4e4986961ab2723c34d0d5d39161a686ac9c8708542ae85969c8319dc3534e3f805e09ac04282bf0ee621543de4e3d8eee205641e88149c7700ac113805a9c73179c2124e378c7211823d6c8210f5938d61ac8171024d1eae01787ab010b01ec0424e3381523892718c6310c1d38be10f8e2d8086016a715c6750d5538a6142808e9c4f01f404c4e2584ee023a711c24f00e538861a482549c3f0d141e8484390b6210a3f2c8530fc9387642f87c89c3704040ca4e19808e026270bc7711c2b214c3be4e1382120ca2708c8530f21383e3c988550efd383641c88210ef11eae0f2877510921eaa705c56d0bf93826210845c83eb07b40fa80229c0f08542ce4a51840e0a824e5ce0714a216bc4e54e078b4216944e64e05841e165a701c0f109250936126823d0651) (ReplayFast.packedGroup 6 0x42ce7b590b1805a020a857d0a90f9542b63e580431f8310bc7e050ab898613b2854c7671ed63c5a853c48d08e5429601390730f95428e81f866c8f831d8c19687c105fd42860b084c10241427e09f909da0363d4284dc21307f1426614581f8a12f412c2125095897e057c090879103293d4e0208f52a12712fc0af8fdd0241424600f81fca11f1f243d782309e5f11ec797508d82ce147c845d07d2113065477b8782a10f00d40388075048202e2842c051065141f6219907ca10702d4840c10d10ed10560af8415012d41fe06180daa0fb059c04b507b820204344425079808e10c40af81351c2f025c70b8082a0ef07347cc4e2d844e38b283ac1071d0941ce3b390719ed63aca837c39f054d41b628b84d6a0d700ec834c2850125419e01d8092a0cb0a5c01c8092a0c7020c830c78d0eed417e2c983f6a0bb09ac042505b83a6159a81ec67b207941660b48830a0af15dc7574079815601e282ac2a304c1414e011905188da120a827c54b09e141367b58084a0971794824c5e30cd9411e06181390ded411631b86e70c21410e3f48812a0830c7c732503f89a60d8c09650178866405a81ec3410d5540ee12b88baa07300840fd50378b063d8280cc26b043e40647a150359c2a40ce7f88e18a04b09ac10f9024a06309fc0fd502f84d6087c816cee31eda3b4a7bacf751dc540ae14d90298bce09e4130502784d20212812cee320471dd43b48f26a04301043b9501f89a219b280ec0430ee7009c0a281050ee6020a80dcf6d010540667b68ee2a02f05a404b50158bce09e47f250138bce183a808c033013e38a23ecc6b30fb21fc27f1c0371fc5403e373860ca01b0ffc2c18eaea0171dfc7b58086a0130a147265007814a40161488e4ca00700f42c183e6a0031d543a986bb0e093ffe1d186c70e093ff62ae85969ff710843074ff988d2124a7fbc4bf02453fd625c84d89c27042c7094fcd89723f320ebc1d70ead3fce74480829fe30a6c32a4fef89fa3fb640f87ea9fd715fc309867f07cd3fa626184391c713f9e3f287649fcb18cc2bb860e9fc70ffc02680709fc3030c09d812081ef0ca407980f700453f7e70a80969fbb1e5c3c180969fb71b5431086029fb3087c0158fd580823f527ebc02b1fab041402b4fd38536389a7e8c3e11f9f1a0c2c34fcd8a2613627e5c47b01c13f2602680229e8b3d141f14fc7819a008a2ffc6d50c4217fa789c0c3097e01f47e3829b1c4e1dfc3c980151f4e071c7894fc784c2098c0e383510eb61e540914fc58efe1e4c7e1c0c302413f0624487650fca0fb27dfc7f710253ef640784d89f773e1c0374fb9814a3ede13b8e4c9f6b04f40434fb3879e02ac0e147dd8b220fd2171c0ab049e0b8a3eac3b30faa1f72431c1cb00451f5e3eb88629f63106c26d47e18aea161433646518fc219427d7c10904753e7601b804d1f393eb60a280869f57384425f812300261d627d4c47b09bd3e9e25f80c302453e9632887d706a5039e1df80e69e2f009c0414edb867e0ca276cc4c110613b3e02080969d5709bc7714e8d84de216a742c04100b139d60208e2690cb1a744f3485f9ed6216e016808490b302140008e2690ab011c429c48907d9213e0b486f70497002c04b423b8476092c1944849808e0fb2423c7711c2a389a422c04d1db520f603f8ece906701ec7554831805a3a12416c4291ef1208621484428def01fc746458f8d1a163a350c6890d411a2e34586f6823f01fc08f412380fe048a1f5c3d307d50fbe1e983ee824301fc090409b80fa026a17fc2e905fd025603e8094813b01f404e409780fa025a1f6c3d307d9020e03d8082810f01ec043408980f602223f9ce750fc710a478b47d78fc61f5a3d9c7e30f651f6642787f28617213c185475f8fb21d7a3ccc7d90f311e3e3ec878e8f0b1f643c247d190aa1f4200ac85500291ea642a87a89037216c42c47d590b61f523dac85f0f690cee410833a901720844324809907a202a233c84908cd1d6e424875a900b212441647f7909220223f4c8490fd11d6642987588eaf214c3ab47f590a6206a328c8470ca11fce42286508bc320cc2f047f190621782233c80508cd10763fa841c8fdf1fcc20e47d18fe210723e6c7f708391d663f7841c86771f4419d430b8f9a0c2a00ac75900291d7e3af80148eb71d6c00a47578eae005270cc43100fa3862748c6911d2139f634a8e7c9d4b11c47524e658d263992739c6951ce520be349882e9c8f1a447234e418d223902724c6911c91390e34a8e4284bb1a5412e46fd8d261bf2382c6930e091bfe34986fe8d5b1a4435646a98d221aa2353c6910d4d1c0e3498702819b0bdc06646ab8d221aaa2ccc6950b31381e34a8e068b3b1a542ce45958d2a1652702c6951c09165e34a85968b371a542cd4e038d2e380a248c6970921126634b849889271a5c24944978d2e125a731c6611db1195613f8e628b97172c32a4fa388ea13ba40fc83d103d3a1603d813901863a140444fa181563e7e026803504823e761ff80729f3709cc7304f9984e607ea7cbc24303f53d6604287738ee621547ac4f95807a12042c283e69e33131c78c4f938d3a241276dc0351db53e4613981f69f1f15840114f8d891210741f687f110aa1f9a7c5c56f0af619b27c4c40f07c538761528f8681cf0f2c7c34099808e01f41e987670efe)) (q (ReplayFast.packedGroup 6 0xa04047521f8a66110290ec40b1d5d467e1fd83de90931f9470a80471092025c242919ea43707341ae826487df010c1f752198a76117290bc26f01094856866866ca3e70ebc8f952138ae215fc78c84eca423104c13885fc9f4704c47d1520f84de3b82906c6c30dfd42be0138143215d482e07c8492a4130fec1f0520780e20fcc0788eb0a40b136c7f9cff31031480e058846288e7032c23952018a8218d422d51ff8cfe120a8f6c535020e47b42244eeb87fa3baa741ce83010547f63748614a23b130c29e911ca333466404351fb87fa40da8fcc02723d1417e028905ea10b013c84251f7805a020c74b8820893310d421b8498888f14cc22351f580760f9a8f9c537033547c63ff84409d333a6404151ef80823e028f6d11f00b947ae07884948aaf0fcc22784390aad47a6020842d23cf450402c51e5808227e28f1c3ef2246110a8f0c4290a6a11028efd09100dd477601b83e6914710c4424489d90ee227406a88a2a3b710b422051d982d23b3a8ebc4e50cfe1bca8e6c1590125443624a910d09250ce6344833901ca0c2a8d9d1b3136e169c4d95191808244f402d516b885646427acc0c3005a45ac09149ff85e60bc48e649fb82ae0e124fcc0271eb1060e076818281df27ec4ff84a113f103ae07780eb004547562168e26a3a710b4750c0411d42389a8e8caa3008229928e7c1570dd613d28e6c15707921bac1c151cb844227128e4c61b0885213e7088e150866213a8e3c085238b186c3bd51c381ea008a8e0c2f503a63c628dfc1cd006a07f28dec0d113e145ae3cb87770111218634383049037010404a46b18d6245ac36c881b10c10ede1c782b104060eda8ddd1bb237a24d42508938a37b12942518a1ea377285c49984ab143546e6216809a813b011c218809ca36f146c8dac42b088d43c611482211765217633890f08ec31d8442e51b38b6616a451351b18846024c00d8264a35f10b422151ad809e0fd28d5c0410e0146a60298ebc8def383c37b51a78c5220828d2c47b2335468e3118444a34317c43ac4fdf80823f7c3b8519f82ba141a8cec24b0241466e0a29171233338f426c51979d323aca8cac4b908561f428c9c04707dd464628d8440a31f149c22050c9826643228c6c13504de021a8bdcf6b1c2a45ec04150e1806643828c5c80f09b502460ac828d012146261a482589d773aec0445187878a0b828c2c4cf02e6141a7f0c4bf1fc1460e2f38264a30311ec7e645ef8bea17bc89d517f8f3220628bece97088945ee0008096a2f304b48bbc02104c945d63fd91739ed645c60168145010545be02183eca197040409980c301b61e1c70a8e1121950ede19883b69c930d7409645d18ba23922737c2150b2d08460118ebd04220ca21dbc2311cde0eda35fc6bd0d7e10928b6c5cb06960f92706c02f0ada38321aac6b706a945ae358868a9447288c4db89b30b4626c2511ca230b6216ac5104a23944e169451151698c462082380c42d08861e1471346bb8d761c028b3c0a90121459621a840107be0f842dd9163802e0fd28b0c63108b53e5e01e81cd0afa3e5a7c4c03d1f11457e01782710109457620985fca2b720843c28e18a2b3448c410512182864484893515787521c128aac6cd09d9454e2ee86cd0c210a2601c8288a2a31084753850507521bfa8a7c4230c1d45360a584c909dd452e14d8e18a29302fc4d651479d123ada8a2c0272287050c0415141a23e110289fc4c9025944f67ef8764a277107440a84d68bab1a442ea50498c2a183c35e9048a2731d6c3ba5137805a04e406180830ee21dd43f2878b218f0fb486384a301b5434e7e684b921a53b5676a80dea25f3dac89787fb088144d627691338bca178c240913188fe19b2897c0430ee21dd43f2876907da128c02c512d820a036a895c3cf05c91e163c28802a253057c04b51278a5e1102892c61b005638b4410911f8ede200a416c429223e20b284fc027213d447637384eca133160c84c4f898b063e2288dc7790ee21eb43f283ef0b5216840f2504d8852009c88d904d2239448e3f487fca2433a5c041511d80861d9c3f3911c9e773cec26f511f8086020c3b887750fca1da488ec3ef0b523d0a706c5fd1c1a021288dc0272233208488bce970109445625f87d0a22715842ae802307ee0fd421c8ea4a22314f4278510f887226aa886c43907e9442e70a90faa213007403a5107899e0602882c1e5001a016a881c3fd1dd944062078e50a1ff086416f50cd899a433287ec4cd099643523e6c5fd10721f3287dc0470862025a3f7c7e90fdd43e63c2907ca18b041c86250578816415a87bc48f1d6143d60a7808ca1e71b5429884dea1e30cbc35050eda1da036a877c4f109de19fc35e866ca1db002c02c50eb81864282874c50f0a7a439e36383a30dfd43962648181074204b2871c81b0dad43860508291011d437e40487eaa1bb11a424150db82ce146484550d989a6134486a50d78f1a1dac02c50d58ae215fc33650d3902a1072868cff520fa433e3c28818a19b17ac21250cb80821052864c02900823d443b387650f26385420a50c789360fb2862c0412119430e2448a18a18300ec0508e24a17f1fa43ca50bd8ad21eaa85dc0f9092d094611f82509f7b12fc85085191c223ef285cc78f103140c60e69030a16f127c0ca50b588e212527fac5191fe9) (ReplayFast.packedGroup 6 0x188c3148b6720ae2d8298ec04114f604c40a7815515c22bf486bc10326393dd60f0906703c2023c53d8029008201f43ad83d3165a00ec7269209014e11d457e90cb0f2b0534570428981523932052c0a5005200c453d8b1101420a22052c1e1014a01043ca40a583c202943caca7b01423932052c1e1264604c472680a515fa040486b8eea8eb70bbc17687570eb61e1c3ca8f74a6470784833531f8eae1fe48934f7585d604c47758afd02aa051c98f4eeb85de0ba408080d883c3078458d8eeb14f601049918269004e3dd2991c27715253bae0f08b1b1dd609cc5884eeb83c22c6c7759322a04f0ffc7574eeb83c22c6c13b8a93005e09a417682e9204e1de43d68eeb03d1409e0f08b1b04ee2a4c0179026a64b1024757532384f22d9a0f0c28103c144e61ff80330146494403985c325cd3bae2b4856d243a2d82173c54708b50786134807d15260b9c53d804103c21de477141e1804e09a43d681e1162209fc5b39139242e0f4c3ba8b2d0ed200f476982291dd62d820f0c2ed05d20782173ca9305ce2cec216827b05062c445b392810c461dea94fc04707a601f417782ed253d0b9e1348a5b05ce4c8c5889325165a100c026843507e62114238803524123abc0f887e11d9643344d5532584d24c8c588827f16ce01f41e98047005a44e617782ed2272485a991c07d05de0bb40179323165a0f4c023929ea647100c01782ed05d202143bc87ad03d215a47575321898e435298fcae11f4e2d1a98ec2ef05d6418c549931d023e057c55d531d80660bbc17487950f2e1e2c3ff80d901ba00c423a8b1123ea0f8496090030afa10245968b6716c24abc59d506385de0ba40169062a63710a41f75251886a494298cc4c902a213ca71ac1491c693ebe98c80711f5e01ca98cc04b0092384c11d8076a62b05cc98a531784ea0d5c152825ea62b133c0a48128a627179c1ab8262a62312e48cd530f84e20222986c00b0f421e2406d530b8a3e122421784fc88c314ec23053098c72117a983c6ab0cae19dc2ce85d6a60b0d34355530384de4c069358e9725154bfe01b840b1c454bf6216918ea5f7185c8d752f98a6a498297bc43507e5481e0518033009a10d42019206a5eb0a1404752f3887210927bec0a31ef94bc6215851508814afe21592bea5df010483e47638972136a36cc76310ae1b62976c4c9084943ae09990eaa5d70a5c30952e99d6e1dbc3c790eca0ff04cc83f52e7886a0fec22f52e58cf21a9a971cef51d261364970c41b0bf94b7e20392daa5bb10a4013912f010943fe14d90fea5b715f47b04f49804e3d247b69216a5b31fb43b78f80a5af1da43fe918ea00b02a480252d58086214a969c4c325a310dc71c5161880e4582967d2710ee94b36203857707c54b2e02187710fca214a964c4d9085647c640a91f0a58f48bc962d11f1e4d451e2939171028a11ec8a352c38bce0982960c03707fe0f82923c227248d427e020909ea2cf09dc8b352bf8a46110295ec02720e94aee2169126a57310cc04b52b7886e118295ac13f21894ace2348490a563102422f52af8c362082956c42d23914aae1358088a117059c8455265886e49923ebc3950d6e0d4c345c7d70d15218e028886290a710bc42952a981e2043a733c7031ce20e741c24e2b8d6a1b62350c3370d411f4e3e98e668ba319e42e847438e860d1c71552a7827231a2952c1570d0919d633a86a6a3af04548eb52a3885a3f7e7ef8f16a54319dc2b2529fa2720212854c53f037d1a1637584f08cf7009c02090a900b507ce19e868503e60c121a0c67b06821ab294ec63725371ba430852998ed2015a94bc6f10c214a5628884449d0f055c7435063a0c60362399c7331c55023e051808ea5271a7447c5291868a043a37dc6790ac905d637d81750a154a3e474928d9c8e393c03b48f38a3a23ca945c143010d4a2601a8301048a07da943c28123994a160ac8ef8a507053c0495281805e417293fc42d008208a49214e498992392293ec6eb0c8949ee377866ca4e7130c21b92729da313240a88ed0a4f3087c13582c2a4ef10b42969234a4eb1dd43b48f28a4e714ec28552718ed23e028ecc43323b149be10f92478056491a936c0a71cad49ae29784449c37050470d5269a23e1122933c02b0f9549160219244a4cb150c22e5245a48a2082931c61702c549860818194a4bf14d421f4f4f86a23d3a0b1d071089101160228163012d44f689e8058a4bb057407e81be91bf11ec46f525b80823d8a838d0710ff549660828926904b005c4125257803e084c1fa4e2d805638b292ac03520ed389605780331c49494e21a840324a301341fa45958aba1652927c25f249b0084096524ba2ea110a924c15d01fa06ea923c42d0082110c922d11f00b5490e221911f1da54906410911f1e8548fe3fe87691ec5023e019808ea47b04bc010825e9daf0f1476b4121829e3df204ac15f032e1e843cf87931c2a026c04a8411001604820b7c0c702de04a291dc27b1cc148e612080ab05c9160614a85e7243515ce2c085730cd948de14a861306da07e291ad17d22e148ce28a91b4a4630f241e2864a87cb00dc1f2522f8c521122916c35d04c521262188848a45714d408391e8a45318c422f522784fe3d3287cc855008e43e43f6522581520a221f6c04309123fbc1f65223897e04dc09052218066))) (q (q (ReplayFast.packedGroup 6 0x4d0e3c990a09e37058478d90ea9e9f17747a75341873a1c0a8a0d1410f95444626191109d8b00e413e8ec49287250c52784a514754cfe41c8602a67b0c3c087533b85e20bd40fe4d938a5e364a99cc00524454cde122823706514cd624484fca66703b419453318c36368a6d2c61b0c3e3692997c6291bf54cb62a88a1ca65723d4034893c9f8704cc7e15327897e4c9a994c19b1022137a993c13709b13c0e07680c7135908e60e68f02840308e410051b1818e04ba781c35d04f6097a27ec161098213f2049c28106ba05348d88f0301254c8e0a7931f899204aa98ec35d07094c668778424999704e409f8145199540e600c9038a62712fc09e84daa6130f141c452fb8846184294fcd030a42344293fc28f0de2185288bd117088549462148d289a8714542968d42a46f1a541fc5227851e4a5a910c1431fe9486e306842309d9480617b82f30259379629185391bc9473e2ee87589d2b144474a501f89a6407a8dac1390105464e0ff836d0c2545ce29191b48933179c24c51398042049a889c4230c2543e63fd9232a1af1a7425a50cba2fa020a2eac6950ba942c637881571d394256076810e9f5f02ac7d750938cba444a20ac1330829418e09b9092a0bb04dc84a4e67909a399a42cc42d10b10fb621783eca0b710c487c50598852449a7fbc4c120b13d6609c8f58905b009c4164e0d84e238327dec1371f790bae20682ea9fbb013489c4fcb8c5249fa0bac54502e92156218885488cf00a486543d587aa119a7d5c28326253e9e21891929f4710dc9004f9784f6486a7bac0a324413bae2a591ce872b09cc7cb4355872a0d52754c13b1f4d3a962f392269c6f00ec1f04e238bd2416a430c33f10c12aee0788e80921f1a5c752490d814a2aea181c66d060607fa46ec90d11ba1c844874b6f81562d9e1e282e496c3100421a922896af02c471b4b47886e150c71b4b3b886a100c22f4b2d8992052c2784b1b82e23b42588c0af26110e661cc82a695c31fec53dc53523b5296e378931881c302b407049db8de227462f3861091e712e427e475b82ba04ba24cc35d22ee049a175c0af1c4507a617782eb1fed0786244811f8d3a286a070c43508063c52052c0e116760294549811f14f600dc20483e103c245c45a3847f03d204c409f813915fa2b8405685490992499478a84f102de2d5c21a84990dd62cb45b7848911e507a60528a932162078608f8a7b01c22cec0528a9300fa1dc43ba878b03c207a2091c55d024507a601b840907c211d417782ed05d200b406f875701fa040c01f8071015a2bf20f0c7750f16047c53d803701c22cec20483e108ea3abc17782e900120f4c5969251009a157406f80fd1d96048e2df8e04823f029454982ef05d2009c08f8b4722e205143ba878b020a036208fc041014a2a4c17782eb03c22bf408f84b70992130c5708b570272048c21981691fb90786013813f1dd61e343bb8eb2823f0294549811f02620414831411f81c22cec2a480a51526009c02082ef05d213bc23a810501be1e343b58f8081c307843fe876901c247bc53d40e193a22bf40528a93005a07843fd8f6b010604c40708b4702722b84264811f16360f143c4842d13b61f9417480ab006e07a429f8b5710aa2cb402683ff204e233c0f9807283d30bbc17484ef0eb607120f0c0a51526047c58d81e901c22d1c4e88afd085a078452d84410886144430b921f0a362dbc5ab83cf09862d8453d80ab24720b94588824f04e2397c5b34b61805a0bbc1748041020a3e043b38f6b0f12020c7d180de93b700b43b887f9010604c409c8ae10992110490f85110d0a2dba4e8c0a5152600b417782e91d6604fc3ba878b0206036242fc4c30a7e13ba070c11f1636029454981e105de0ba442f87fb13a22c440169171028a1dd43c580e108ea400c5b38f97255a2d824e8c85f0ff607a408f8b1b014a2a4c21681e104e22d9c80a92fb0bce2d8430886e916de18944e7c52d0889217e0529173152507a60528a9310be07a23cac4f308331b3430144178afa3aa20f4c7fb085a0294549841716ce47245b0811f1636078417682e9005a216c94f8779165a1eb47cb83fd162210640f4475b88ea03f406f441985d60ba422189cf13a217d41b689da882f179c08f8b1b085a078420b86110882149c2998b470dce2dba20bc6170c6e11142998b6e823f029454981e105da0ba408f8b670bce105c588802f04d641743bc8f6b0f5a1fec0f4856925f6183a20bc11f16ce0294549842d082e2d8431484430ff61fe47b58e150caa0a6c71380010b02020c09c8ae0882f047c5b385e7055215e432a9227073e0a9c1059236823f188c08f8f6b0ff646ba08fc0a51d1a2a4a052c1e105de3dd459d842d014a0004012802914f6024c7268131013e2bf408f8b4721261e520a3c78b0f45047e098814f21ae2b82052cf75167610b417782eb264604c498e80a5168e053c0aa8ae115fa057c7ee811e814b4c7499181311eea2cec21680a503c201f417782eb05d2393420b8a7b01761d6c0a3841915c23eac3c38fca882f393417782ed082e027c5968afd07a64c7a20bc2ef05da0ba472692c1013e11d457e80e10a5e1e1c3c587571026105c26c531da64604c47ba8b3b085a029458d81e105de0ba40238041165a29ec72692c1013e11d457e80e10f1a1ffc98e8b4724d6) (ReplayFast.packedGroup 6 0x496c5354a81a182107252ec41d059250c4860942d14c51076164842d15062a048838131083a385404b8ecf14b910763cf92f8859310b4164841d151a1e5e54787f9257510760af842d00fa2cac09980c3288a14bc25f90632446003c3cb8e110ffe10744078b4524d5511e0198fc8a88b43248608a6aa8873bd4216807d0a5e04dc25f926b0fa22d162f884da96572d1421680c32192418c53a804700663f2459542c9952a0bd417982f101220564146837f0592097a52eca5d287700fc4115201a8762c72547ce151c22092a540c15d05e60bdc5408a8302ce04bc2678a8ea20f0c5c18d82f305ee049c8839200a8830a2c9fe510ba2161dc2a1fd07d02ba50f2536d07d012e50ac536543d85e60bdc56a8eff168150ee17a82f304f2460a77dc2f505e23beaa1cc39704060cd40728f82a1ff009c21687710eea3dac70a87690ff643fa0c7c18f025d4ff612093fca86f04c40a2813915ea50845625435844e3c9aa19c3fd28154c8629a8162a13b10a49904e83804e3a0c09a800b21393a660168e989f930bd417b8fc8a863053ca10542f8852010c91f9126a85b00a4915542b82ba3bfaa14c1512841509e0268822a84b00fc0115423888249c693887fc9c5719cc715542189924802a0fc107044e0172a0ec79f0329506e3668ec2a8330ff496d45638ac6165a6eac1511359373e6e785191ba9505e09790e70a1550568e28eb2a82709d49275411805e446271ece3d09bd412e017912084bb09742ca821303f517562ea904aa1f3465487c42e5849a0f0417251558ffe49aa2fdcf95007a0f9c2b485750bf63c648aa540f86c204ba9cec52f24694d1e36684dea643009c8a051fd850e4e7249fc3c7268d07660ec875692631314990492da25e02121bdc63d0aee47f20efc92d127e0dec0ef8930a81b3c6429e84ed0ea211fc37c866ca81715dc1ef51418a6a45023f7c7ef25a9493e2648151249d502682593c289fb13f487551e19d663dac3fd91e0a80f05147d694059c7a4602411c0371d791e663ff923289fb13f43cc8822a08b10848225403805e445a4cfc56d133d50062448a38a7ff03c424b525f9ed61fec92f51978a6a465a402c5b5100a1ff29fec035276927962978515180d278e2158c50933f278c4cf85ab13c94fee5b48b6b06514fe61e7854b03894fde7368380a7eb18946be53f38de24dc29f8c6eb26e149ee372927a9e0705447814de58a5e37926e4c5311b914fbe13a8260a7db45f404253eb9d3e06ea512d1b3145228942d589b4a7d3441c09650d78a66435a9f3c52921ad0db60fc903906d9092e0af824b24454f9608c8014a7c74e2468053e1803e4c5a9efc367025d4f760e38756a5ef013420192f6a4ff055c1e2828f0de20e2493f81f316dd4f6e19193d98622043a9ebc0cb02594f56373854b24354f3e7ea829b04324f3a927c35d249d4f4e29f88f8a7a30d740974f1f8992055c1ae89fb025a1b94377802101963c7c132409d82ba02729c4c4370a764e223a1ce910e8607129e7c2dd03720b7a9e6c2790c214f2e1278633051e2dba824c28f0c2a1bb482453c982c23192897c429225d47f614791fca60f118c9db8547260e3dc29e3c43322793d7e29d8f5e968f02c45a34b6781622d9a202c40507e52b867b58ae09f570a947d5418f884609920c4c189031e44f29e2c7b5054143fe8d7861721fd4f0e3788612a1ff3f5487f8e74a78318cc9dfc5e7244d3fee3198ffaa77b0d3408753bba07a1aac33b81fca773150423153b78d2a1a442ec53b585e20bd40fb539d878e4e721ddc2a507760b6a724c1511c914ece2a08848a76304e4666524d86ba48b412f842324994ebe200843508bd1dbe3b78e84831702147b587fb0ee2385421693851d9e062c8ed53ad850e054481c89aca7571f943b853a9a0e24afa9d3c3c705b9061e21687fb0ff21ff47b58e150ed23c5c76781871d094e9629a8baa9eaf1bd47ab87150e3623e29d1c3cf0c7a0b8a9d0c2f305ea099a9cfc4b7025d4e76121863d05c93b061e28ec0a72f09d49cb47c7870a1f1c1bf533fa67e1de29cdc81509b94e6602683f6a4ab16447114a718482495204ec29b013929be5388a6f065108d611a939785460b6a9cac54909e144f6020913ca72712e426b539188a6190a1b6c36d02594e3e0ae9352a71b106c26b538b883e117a9c4c4c310914e1e30f9380a70b3b8c7b68e84a7070a6c16d5377878a4dda3a9c6910d261d4a9c0c42d222d3c460b9814906ba3c42076c1c501da07029bfc6990d9a1d529bec64101621fa29bdd01f025d4de60b993528fd3153423147818f021fa442a4fbb9c263eea9bbc28705c94dd68ab81be9eab050c36a8f54a6e724dc442845912694dc6264815109e142ae29d90aaa6df187c774536d84923b1a85bc1310375126e24d90b69dab00440e38ed4a6d704d40ca47638a321d8a9b4c14b263d4d9e1e48149037d3aee0a286d51d753b666e88ed919ed428630e8dd69d0704d474190a0a6cb0ebc0cd53638a4a0ebc0cc5361899204ba850c135214146868d084daa6bf055c27a535d84d6357a9adc1391a0d4d662f58260a6af1dec42d5355820a04ec06d4f4f9e9e3aa29a9cf9706ba0524211812aa6a346dc9a7d12310a54d3634b86930a114d2e1288e1300ed4d2613d83848e6f1cdc73253478dd61d529a2c8350c05)) (q (ReplayFast.packedGroup 6 0x149c7a054c582624ba2a61c683090553060148527297f04148f454bd81564bfaa5dc7651f0152e6013912f1e2d45062149140a8d310b4a3454b7885e010c7f6c51b1fd94ade2a192b6801f10cc03e8e150eb2003c83e54b5a5163a5c97e5453815a514aa59c02d270152c62be9026a95f09ac88b54ad80163cbe0a08f2ea957102c77654578ff6515c3fc54a982be2522a53c6370dce4bec3ff54a58886447c74254a3845218a48f64b0f843e2c3a8f3c42923cd4ba60148527020a4ba2a50c6670b0d527e13681e4a93b04c426f549b80764b32a4cc4210c19525e01d8e32a92b199c32b8482a927011c3b95491886a0fec78a548f89ce38daa46c3fb206d522e2a384628243028c090543b8c7e02ca027c04f018e0fcc07c89ac837b06f4a1d81c0a91313fc7fc5487815a103431d87e8a6bb09bc9ae4f4d84f63d329ddd3bb0bb5521634e8a28a907122430e8a38a903006400e8072a8ff0e940c1547d803e006c0394a59873e0992507ca571cb6282e52b8a588e231c2c72d8a5714151c2e38887190e16283a52cc72514b1295e395871514ad282e38887091415295e3908a56a8f70c6c33584928f8f0c3c1de839f0f8d498628f9260a1b7050486d547982d23f8470790faa80b45c40a29404a5b3010c96c92d4842b08542b15477a442050c868881900023a248a154758502419aa39c4b90a364692a38d02707fe0134849943ca69f04e474c4feda69e1102429c8531fda4c2a3c8c79121d551be3b491eea8db192c94b546b827e39e475954698a361104827d12310a91ffe373904e832f059c28a84b909b2203c40c88151c2a1e9c3ff809b032e0ad49195467806e3abc1f08683289951962f28421009a4b0495c946388d20fcaa30c5e728bf133ca2ec43708494bce26792f2a8b70a648e654598536471a974c47b25d1515e3c98e150495515621c804d07ea048c039545388124992028c01700a23ff41f1545188124862a27c5e7289b17a42c3544b85023932a24c1531cad486621b9218a88b05cc7bb543f8aca1d3a7aac26f25161de43bb8839102a17fc20d8f54a87b409c7e792c0a8770d140885427804e0222a12c14d1df150860af90faa6cb021c3bc8777107220547d886009fdf10cc2448fef1145292633c90dc940f06dc1a292a88e5f171472047298b064c9238bc7290e2e280c38c8a488e2f1c5c3978a108e531cac3948711140d4d8638488da91fb3d5c47e531186460c4408852b9a1aa409a848c035212201d252ec13d0105062e0138a5d04d2062a935c53126c911c623880f50199497e02092b8a2b3456498d51db957a476c92f82f505e649ac9888701053609d412f5311807e208c8e8526ba4d60a6c951c2f505e609cc12f526b807a46bc3fc8e15085a0bd417b94251c4d497e8c1861b16262d8c77dc03d04863bea8edd18324be187c55e918304e200bc0428f6b0ff6476c0128b7113fe149c5a4525fa30609c40179381157948fe30d802f04e238342099116a44710b473a4ae1899e0bcc17b8ae0a4031bc49af4fd3807e3f4a8e9c14b2841441e17982f1051a441a8e3c029020a474a8c6c57707fa0f8a8c1d0ff16d1441e1e2837e95c305cc0974ab58bce4e8242cc515262119861548319061a0bd4178826904da2a1401e81ff03ee15f412d402595c22a548c180250cc22a7c55a826f10b21fec7b58087231a04c48838a9a90b300948c18661156a188c7798a9e8cc3460c0128b690c4609bc57f8859010a463400080090cc22b8a42cc42d24bd01963fd87f91ed6385442c406180ca018401151a18aee18328c1c025055245ee17a85e705e6099c18b8319054d43fe1418f0185ea0bcc8c14b5384fa2b72570c02505522b82595c14d220d2c9609992f8961f188c9224ae185022b7618c831705ea0bcc153825e951b00a4541c6290452491253aca7d043e2c4a531c0bb1ca5009658e8aff24020092423c03b1d7900960128abc8593009c8e34025885a0b24012815f026a29ec108c7fb22f61fe2012c2c9004a0f4c0238211108e2a3c531866114e9211e10882c915c22a0c0438131220d1986216807d05e60bdc8838131010e1dc43bb8f6b1c2a20543fd809720fa0574540812f164a50f2108c025008e0fa4164842d05ea0bcc1348a5d04222b7453a910727fa04c4587825f005e0a6c4238082842309a4138821127fa2c4a108c319062e0c3417a866106360bcc17b805314ca097c01e821094bb0204216843d00aa009c05a818721fe11040c48f16804b0b240128a5d14c629b6013922a94bb0094164842d00fa441c0988eb30ee21ddc7b58e151dee20543fd8a8d14ba2a3c536800f16562d160ae92f896570bcc17b8a81025e29ac592c4b70a5e46849354a6d85e60bdc5364a8f804e062a546ca7500824a8c83e815d083929761348a7d085a0bd41798e750536097a012c2c914ba1dc454191070262020c0438025005e09a47e493fd160d2a0e56e915f158e0a1c9fe4a8185e60bdc9b04a5d9c2a10b417982f72876025c83e815d284e297220ec2f305ee2b7477f8b528593107486082c894bb2b3477f8b2485932a0470a8a5d059210b45418a6b008250fc7674a83883a2a0421682f505ee2a0c546803f0076008a546ce1505ea0bcc17b80971c4e057414d8f01025d2a0e1648a63008248fc95d4a8194ba1d943fc8a812576) (ReplayFast.packedGroup 6 0x19045b8863f061a196c35483170cca1bfc3dd82d5133a269438989a28f772dc418b86650dfe269c13a899d0e5a268a2e0c51911e50b0658e861729f253ec2e082c10f760c6418b82a705ea0bcc55a826716d210842ee94a9152a3834589933b0ad217f441d8e8910b51eee3dd8319062e0a9c186831b156a4fea3ddc5c105820c6418b82a729f2185c3dd8a7d05ea0bcc54a8f491dc62cbc3bc843507f620e41fa8267002e17747a247bb8b820b04a7d94f916a61eec2b68b128f7717b42cf865b0cd2161ca5288bd08ae39422e0d4f91cc616ec9928a7d062e1994a7c8e630c761bfc31894fb0632185c186831b27f62dc42e08a951dc61de43df8319062e0a9c17a82f315ba099c13d85dd14ea1ef43dd82be8b83398c2dd85c11ca10b06a7c82c10c762d8a160d4f9058245ec7ad47b382a649b2160c7b316c60c5c33286ff29f60c6415394f90c2e0bd41798631157a2b7413385dd05822da453e8b710f7653dc3deca7d004e02143bc87bf04f629d416147bb85e60bc41d582b1075e2bfc1408a95004e3b0c366870f0e4e0e0c46281b113810b0618c8317054e53e453e86310f76185c16083ab062e199437f8b7113d6116446547bb80820c5c33286ff06320c3418d87bd0f763a4c70a881b1c4e4fec5b8815d082610cc2ff8b5924e62d223d9c319062e0a9ca7c82f505e653f43d994ff0c7618c41338abd084210349298319062e0c3418d8b13165e4fec5b8950115fe0ebc46980a3152a00bc83c8f5515c650a45a4550196e20c5c18d8319061a4fec20686650cb602b478a86f311d62d22a7fc319062e0a9ca7c8ab51c1319a432d88518b0e4c923d9d4f929f60c6418b82a7061a2d8c206863b07a202b403b81b71c124e82350c7b310a21a82a7ed4fb006a09ec9da54fba9f60c3418c825529fa07c456e54fda9f253ec1868319264a096aa7dd4f90b8e4b7c18c830d264a094aa7cc617167a2af421684430ff63dac42d8add29ef0a0454a533b806a4ceaa77c3fb1ca152a632d866b081238dca478482a6af10a49ab515d90724572461c42b222d22fe46188bf0b4622f2a47cf7d1e621024a4754a5a86e0c6418b830d063629bc1108a64a89b04145be53e9804e445a41ac8352345425e1cb80e50f9141862bf90969a43012c039497f9a4225fc68f4ccb8c0a51325facccb17ea2fec0998c049d73197c24141cb806a072a3c3ce150f0d304609b94a897eb05045fa49b3805a26ca5bec42d2949293626484c50199288601991cc846f53bc1e841cb846e072a4e5cb7d1846089c60849b3828a45c483080e292fb1c7c386897c8b6716cc4b549b18042099a4bfc5190a2a34724bac51b1d7125ce389897e92e325c44b9870912e9072e0e581fa847b10d411e496784e63c1a4a8c21327311d2e34886930e9516ce4a885ab12cd16be30d91f68b5b4fa409345a18b5a272c52785b31499083610685a10b5228822d0c9b1041b16842d789b2841308341045355805211ec9aa54f58d3a26daa79c6d529e5448e4109123114553ce34e8a2ea83b057c427941ca8ab5154a6a54c7885a465a0c3c027030d510e01394c691d71b544754fef82ce146425c8fee9c37059c28c92ef0f063bdc70d43a78846143c75383a70a821bfaa0dc5f10ec54f762a08f1ca78f14a436a9312a61b059c846930d24c14d0ea0d90aaa66b44dc9a7506382ce4f1a79bd3890ec927be26494f093db45140a18f3693d727ac4f6871b13dd004e216815f20c6025c009877f1c2a1fe4a2150e3a7ba099a104c20900453cee31f92028d871b0c37e4bcd891214742564a4b826241a24e4c20b054d271e01e81cd1f3609cc9ac85e906071f84181475f85da0bbc3af485d8a5e3cec893484b8ce22174871884a9387179c13141eb8056015a0f1c1eb000e078a388c9c31aa61c445d749c39386365410f8bcc938708841138bb890a734040b38c68903b147c2608161085e4cd4429881d00164d0a2d9c5a9138d16b62d685b3138a168c4e445b38b6216ac52545ad8b66169c2d689c2847b112c2ed85d3047a1672a78c435084953be18e830f04a553b61408260a12f43f484b47a5826e41740af8005032a1e9483a514fa1fa453aa75c42d0f2d181e3038424a9d300bca73c2711d3519ee113867aa9cb3dac3fd94e38a4e1122a70c0272159383e8238e0f23b1410e8219180a9bf05749e854dd8ab2238a974c14125d1479e02191e6a9b714eca6cc43708b51b76081907e8db7008409744d389a613447c5464f88da11ac09643b9872205fa1dac6db0c9e1b72183c3b9060e0ed2a6bc0b3016e396e2a4845a8763107c21086ca82ff0ec40bf885c94af1bd472d8a571419535602683ff006e3f8c03989ab02464e62a69d2bf0f0a41f2a38c03728e1534601d828520d2533e72681550175533683e878522e538be0158e2ea91300dc1ff804d00e950de10f8711845235da37ac6f50e2146d601691b4877709d41dd423584e608d2850c62321414cbe311932ea663188c9984da58c46369224cc2830931350e2978d42a357186c8d5510782a6441a85ac13f286d118621b846081f303e4a4440f581ea42d2578c02515e13c4e09d8f12813310c404c4e5f8ea6397a876c02921d943be21190eea9971b0c2125299843e009c94087ab0eea003494c51998a564662a64c69d251d531e7a991449e83)))) (q (q (q (ReplayFast.packedGroup 6 0x3f124f5cf271e724d524e0c6291a89269e23883f291e709bc4798d4890c710d41fd920908d211ac23683f129e2218c2b149a58bd60d7c7a649a39f9631ea479c8f304d6160c68c499f886e132c212499d899e3332480c45308ae23e2479c2690bce184c134826b11e6240468b85e70d9a1ba468d899f245a2674666499f920209ac13488f31a2e1ba468d8f0115da1bb436685e705522674666835d04ca00840e981d126f60e94153499d828a00b4481c4bf0a524812480c269119523ce2f393c291bf1ba432548cb8bce3a940e68583007a464a462c7ab001a3b4a45fc30f054d21464eb8f69136910fe79e843e908f0a1496147bda58a110a3ddc46b09051e4631191188d53149c74d466981d6043a332c40b25b516861e3874c89d3186c923441d84e23b8a20ad3250aba50f21eec0411c750f6e20383e28637068484a4319873a3d7207bc3a501ed0bd61d2933285e719cc17f42d18cf24c12104c03704123b2a07dc0fb238508fe234910c80e718fc9d7407180e2012c024934a80e301c4039823f1c250b2e2168bf284b3030c82e4113963a044c11ec23d0cca2cf211ec037051202bc992840925ce117c1f08421047a0a2405784630cd2196c186866b0636120c2a4810f00ee09049138586847b0a24057865b06320c34335824f260e120a089cb1d05a2096417a811316c63bec20384e914ca47441688289047a2c1c16580b1256e4b6458542cba14a2baa11ec2d105122a8c17982f7086a4b9c22d80b10a2242d4575808302021dc43bb908b1c2a384477b8b0b082a0654a158ac68227044c53e419f8a82116a089c2f5163a09641ed840705a20a24334865b06320c3418d82f305ee044c058937d24064b9c95b845f27161aac2a48053047a3af41ee82cb025a067c09742cb91be0b2a089c2f5163a09641ed811305a10b2e5a08aab1c1e2b52089c31b062e044c0c0841d059645142958777102a11ec0a182f305ee488426c84b7097e04bc56b42cb86360c5c0c090b505962a042d08ad721922ab22d0d0c515361e4479f441d86360c5c0c08a9f15ee501457a8a811c1e2b12089c40705120c3418d843729b6116c2a081130cb60c343558aff0a2200bc14482f305ee041c20e8aab1582050c8a289ed0eee3bdc40a819502ba16849899205273e2a6a2d0c7250e42251220ec1070a222d2402084f705120bcc17b8143228a1dd43bb87691dee07ac0ca821902ba057c2ed85690aee107413893650daa3bfc57343db85a20a2418c8317061a0c6c17982f7155e29bc1ed843525ce0fec22d80b10a222bec2d08b4f29b62d0c0a19145020e1ddc77b819502ba057c77f8ada8b432bec85a90c487b70b44186831906360c5c537802f05122c9c1ed80b1256e4b645a743db955e2bec1ed944320ea3cdc5a143db95f653845a742f5963a096417a82d107b619945348aa7166e3bec8c18ae1166a10cc013808105e60bdc42880850ee2385473a85a124bd19968ed82d08b43057414d812f08464e821edcb1d07b60b42178c0c326a9096658e82f1004a2cf42cf8e6304b113a6013802f14c90b2e5558af514d643145a042598cb60c342cf86ad05120c6416592e707f6289416292a304b10b2e32d830d0b3e1ab416582d586360b52165c59f05120c64186803d0596096451242f189d202c418c831b05124b9c02982f11d7913a627482d123b629a45999021154d13a616891d307b7476c5348aa715a2009c082813920363a1217ac02516790bc6334859f0632166432d830d0d5a0a2401e8259144a0b2c20742d5863246a2165c409080e0c64186803d07b6096416542d185a22a5416a884706320c6c860805285ab00eca2391071c6629a45538af11656432456842d185aa2a52166c6f5141e284a165c59f051219a432d8319061a0fec35685990b410b0636a8da885130a24160826915b90a261448a9505820b4431f863905120bc427482cd0cb619a40ea8587061a190435483170cca1bfc731826905ea0bcc1388b6d04be0b1c1658a2308a63d5c45f89030b4a2402274ca9104e22d72166c2c104d20bd417982cc85e30b4431f82c104d20bc416b84e9117a35da178c2d10c8218e4332865b0f760bc437944e985a218fc186865b0c821aa47318639058209a433482d708ae22f42c38a2285e30b0413482d10c7219043dd87bd0c7e0c3432d86a9062e199437f82f506360bcc178942904be0b1c16588bd06fe2a8c0bd8b1715d62b1c274815f1eae22e245ec2f505e200f40fb47bb858209a417a82f305e20e04165825e85130b44160826905110b46160826905ea0bcc16887bb23060b0442888bd23b62a1245ec2c1230609c454a4851961209c454447bd878a1ef23ddc2c104d20bd417987ba8f7b199432d82f305e20e041bf81570de51eee01e93b5058e097a168ce4d059b0b3412f42c185a22cf416087bb23b62a523ddc2c105a22cf416ad10700490b46160865b061a18fc31c86410d520b4416a87bb04e638223ddc31706360c6418693fb16c6398c334865b27fa161c4cf8b1285ab0b0431f82d10c7219a432d824110a10b4616086410c7e0c3432d86a90c722d8c731866905ea0bc416a939105a2288c3dd858685a30b0417a82f305a10b5653e82c105ea0bcc16a82d1858e0b4412f42d5858218fc5b182f505e20b541138b130f7700f47c842d58582) (ReplayFast.packedGroup 6 0x4dda46ac30506ae0dfa385c131027204fc6668ad508320f1438580ab0a96070427a93f909023a74a3f818327460ea4a1f470b826204e409f8ccd15aa1064055870b18da3a74682946919e64b04a6a90268e1704c409c813f199a2b5420c82a9022621341e28375005a1c2c0988139027e333420c802d0a66235481e8269261123564628e9a8e171c2c46280ab0a66235429f8e6b11f2190c57a890511f71a7456648f98156093c17182db0c2e09a49f648d591f623e439088d495eb1894566cc6719fe51a467688c39f3e51c2385c0ab11ba3d5c28886f50e16190c12788c3118a11143fd8f6b010a09a44fd839f05b523162168c6a91872b9401b840b1f5d213637890b124fe0f149e5828f071227ec31b8fff068234240558d110c9b1a7446e890b0e1e236220cc8c5109a2b5409f8139199a00b4098864d11861064288853f0816487496d8569159a343c6808cd70c5610ac56fd17d25012b36311826f242e286c8ae87788833106456648c38a96230c566d18315be218a461c54b0833188c13792170ef220e488c88c3243a231c2b4841909e1230e5668acf10c51936462884d15aa0dd409f8139199a00b4098864d0a962bd4461842915aa04fc09c8ccd0a9600b409886eb153e13c457d80851ed61fec8d3935b19fe146c50d4afb898e0f24375854b04d20e244fd834106ae1c143a748c38a9633bc54f862304de230c6754af58d0a231e960847f0902409c02683ff006e107c2638b131f92424c336464d8c9a231a578c42b0a42286a56dc533245d231e4638c690c4609bc90b8acb0ef2104c2158429241e20e42fe86cd0ad23a748138cea918f00dc564842d118e2b2c6838d0f0c521a742998a409597188c13791169593390497283e6918f10b4288853f1436231c9728e4123b9286e90b8e972345231e6838d0f1a0218a434e946914520ffc67748c582723392431c037081648741f0856f0af611fc78c927b09e121360988139027e33341ba8ad5005a218c14190570de2213488986150ffe192a426d057216217b48c188c5010a3dac3fd884d22d62b62426d0570de217b48c1884c918b160c378826b15922132431c13f0272333456a90b10de204c41ba85ed230600b45658cdf20ae10ac28d8e9b04d2213649884f30ffe44cca36474387763eba1bac14515ea04e40298ba310c604fc09c8ccd0a9204c405688c5081a521c93284631e2a18fc20f93950e8621346888d0319ca147413788c706ea23f2462c13f0272333446280ad28a1231609f8139199a02b409888c5015a03842a48d0919e2340c76b84890812042c9ff937d0d5e286c34e8d10918b10242a484631e2a107c583939490c704fc09c8ccd0262218c68686f10a9202b49ca841f1e15218e09c80531745109e34e8bcc84bb179c141929680a700b40828adb118a014c21384211d420a6c91d405380aa2b6c46281cd026204e4016813f199a2b540828af119f2232c431803d00a63e542a48b2b1d0a2bec089825d166615d41eb8f1909dd2cce7ca8f331c4611fc58b425d807a4b7c13d825c80a70c9c192865f00a63f1a595cf95007a3d8422d83e10aea0a2423f8b170d2e0c9c18a8691022246ea58bcf192631218e2a48055010210d4a4883fb1ec200f47ca80b129ae15d4431828916263c6487794f096271a5c34a83f0919709fc46548c595aa04c409c813f199a2bc456d8cf9005a02044628b130a9210d45ab85e729e20154a4883fb22c2535c1449257098e1314378828322264b0c86a87c7064a0a9a589c549020a3a143b28e1516264b649c48e1915b20a6c378828325864e549af848123812c4e5668acf0de22c2e14189f9a72a24c64989112918b04e409f8ccd15e22b5456d8cf9008227e44628f8115f700b43b387651ed6485c67792d927c5231601681050a922bec7428765118a33449c48b0a918b23146864b0b99a24b6466a4afb9d0a1d9c7b58b0b083a338c57d8d06961735dc57d8cce93f304c409c813f199a2bc456a8adb19f23434020810513f210d42a483fb08b60a24a4880b11596333c4628ce122ca2b9c23f93951e4a49ea259c69d0a3a12ca584c0b129212c1e378927c95f718fc203920293f309bc4fc4af78c6210d4200845a95eb04e467e4af195ae2b52576c47f0cda3e2c92a4ae7898a131c7c583df09022b9a575c26b25312b9e20f84231e3216442b3801f07e92b8692e809695af04fc09c8ccd02622b5c5708ce504d204140168ae71a1a09c466c83951a12186c5be8c6a95cf041485894a7253e47a46354ae1820a00b49c28adb827231aa56bc105005a409466c8ad7010a1dd4897876919e20174a0c82291a112b5e134826f1196343256ac139028a33f2568c6e90c5e1852563c313061e0602462c271005e02143ba87690ada089c4624ac584d2445a55ac4b90daa41b2557c2850bce184c83283711d492ab60a6828d20cd2aae18e830f04b5140e281920a954f0ff423f83de95470e6c0c044998292126254fc4c325491e1621680970f0a4aea54dcef50fa2454c26d4a91820612d2542c02b22812a06021805b0b524c6a53ac51509724b22537c279208a38e2535c03728a929a6899900e94cb00dc7578f7707c211b47c54a13a1f61e1495748bf841622fc12d4863a5be218a507c03d060527b679e91a28763133437c83b10a1513068ec81690982)) (q (ReplayFast.packedGroup 6 0x49145be833504592bbe897915e88e7131423f8472925b3494685892d155d2a0e9389168925b34945778d29203230346948aef043e00ac49692450c2e18ac0128a830aee347c8fa4aef925a00947048d1315de387e2c190031f2a11fc3424e099a5224b40128d0f0c2e18ac68c85832006347e5818a691a99345e2c186149a17343c694492d9a4a34a449680431a162abe3118d48925b34a4557892d0052149c704492d980a347c01388f312592abe6948aaf1a2e34e2704c10523cd346e14291f508ea419c3098131268d345e2148d251a2b4b5c7174a839a4a2a0c6a34aaf955e3464a6290649a1f010c685d27110412abe68b8583155d341602a843d1f1133fe0fd81f9039e1a1c33642efa5b230a2176c2ed05de1d5a19ec687067a0c12107c20f0b7e39ca4c6c5110bda460c31b86e70ae215fc3a58f1909da44cc9e6498b9fa23aba4c1c169086604f470b49819302260c4c582b3131d26064c68981056a26124c6c2b1057a2632679c6831e9533b697b9253264a140c09189ab2911338e8bf8fc28e1f48d4208919a81c711d41f240dd8e1e1c54485400581c6001406e4cdf87fe51949794705863a1c12402c56d100a4aba66bc42923c52f360168bcc99ab0f4c25c8f8c99a32f6c1108bb498db130c3634bf9826a2fe2478d32511e2140a5fdc4370a7610947928edd21dd2fe68059420979b014c0444b718862011487d8e1902ca3e0a543ca8716c7186c509912322b603a45b14b6d8536456a133c35d029244e41334051886a0fec1f9805107e12d8e1cb8f8296bb3d7c5acc43715a92d5e1e4875496a704a40294b4fa6364eac77147d5862a39b23b0c09319991b5e7628d148d43024c0be45ab8ce60bcc3b086d6871b053483443379d1e4252118c337040a16ac350823086a70e343ea835296931a44349874c959b0c4c191825a8d6b0e7c75243538d6a0e341a946a38d4619b20c5c18503152a7e21191509417179c56642f78c560bda1bac15706e92316147929c8e6f14f454f47198e32282a330c66102250d1621b93dc86370d1418d450388122312237c46f0a050e761ce87368133009c04c4b43a3a63c7a5a0c02d1d752cd69db8f709417185c505466184de1982184c1331e3508ce0b48ccc845f08cc184822e96670ea473242f386560bca595d02b1c312bee107859c846f0d0c11b4af5a0b21ff43b4925a82ff0cac0bf43318a5e0cc2116d0970f5e08b2574cff122b52b663148dfe94cb411c85f8854892b0134024849491f70c4c7454405809a1012399d0df095d1b1e01b84cb1d5e530c1f04609a09e46da1d1cbf9027630da17bc61f1b4d06ee56c82f70212042c01b8ae908723abc1f0860901ea120423680cd029605cc9b48e9d269a14243638e690e660e8c532855d11f61cdc0e08067144a3dfc62b805503752ba617b8109006e3abc1f08609090211b42618425019a3b742af814b162d2b6629f8609806e3abc1f0868320a106ee55d8bdb15b206ec23f86fb090214fc751860895b314fc0a5817326d23a7428483a30dd6399256ac4c3090211fc1c74acf897e04ec7a046db8bce0d7414186db04c92b361ae828322f126c624992f3092925ae1e780b492cb18946d4460992c625ac25089648b331824a334217809a085c2cc47ed936204b23b7d2d50ede1fb2532c40b14c92a767498ef50a5a1b549c685fe909b0d2442648fd839a09ec94448fb8e6a399247cc245006a01dca3e833f03ed0ed61da876105fd23c6a4a8fce81d70c447fe4061869203ac03081108e7b08141184451898613c21e8c77b010d0b6684283f883670e7439e81b30d8a1bfa0d9c2d90e7a06cc1ce88f107a202dc22894cb0dfd23c614c80a70c910f460d980ad07a248c2280c05317f50f460d980ad05b21cf482b864883671cf49a082d9073a1cf40d983d1068e23c422b88f90a0211648dd48f9a41a5172478c2d90e7a0a0c32441b38366387a3c3d4210f0e41fa46ac5830c1d0e3e8668f20866310b4a2b844484070e3c1018331211d231601b83e0906b14b441a8fda909b082c17a47c7852a1852385d47f03811a1614a9408883310b49f643bf9482290c3908a0080a7014c09c81bb17450dd62a5868486b706fc74f86ac837706ec09c837519f108ee1ad8382837704e409f8ccd15aa1064055823b1fc606ec54e8acf1dae51a429f8ad8837704fc09c8ccd083202ac11d8fe302622b541548113109a1c2c37583c50dde3b5c46a81bb0a7e1394353815d077e23ec6878c6d1a16284c67943bf91e2034c448423b8e1604e409f8ccd15aa10643758e9101560f1411d869315d22a7429988fd0a7e139456c92c128d22b3a11dc419027e04e466683c50552044c1df88c50e162b54098884d0dd63a4408480370156384c11d8faf11aa0ffc47c87c719de33b491f823519a11f1e56a813f0272333401680470f8e343c9ad853328d21a749e98d008f8f1f1c88b870104d24e0a47ccc6918ce48fc11a8c5e918b00dc2168429153a318c1ff8fae877f04c409c8ad508320aa4089870b06422354462813f027233341ba841902622b54426802d0e161bac377810b077d235601b840b10c613941f043bf815623540428f6b0ff623e41828275077d1f1e30f861b1a150efe1df87c706fe0b841d08617252a070247cc0ab11f123561df80ab04d2235447cc2410c86) (ReplayFast.packedGroup 6 0x238c47387070e760d7447687d711a13b163118c269d8709d41ae923c9d6f0d8c7c5478f83be0a445f943b98852449c40187a70ffa1fdc3fd8ef50a5e0504081847b0f1e4be40cd84b521e60ee274bc0bf00623cba747c1df052231225fec1df0522316a57ac0f5025d27b605f8f2e8fb311b4097429195ea1f641488093045653ac684429184560a4457a8bfd0fb227b4049840b1c6e48742b494eb2182339423a852f0852188c8d1826d0ff64b8c68dc13128e927b6a75809319b11f665fe822b15ea0a444f68d1b01261f648608da28fb314bc21491a30ff63bd43ec4d1b8456102c71b8475243a15a42148d1b2182326a68dc52f0c46468c13687fb02824b8a4f6c22b085235dc049840b1c6e11d42978c5f026e12fc4f690c119012ff657a8291045633145fe8dfa99c305047fa4bfd8816024c2978e3708ea3434a1090cf264d2bd6148822b196a37b48608d9915ea024c67e4af58c4650843c2ce150ff23bca148c22b05221e1457a8bdd17fa10f464bcaad029a02ec72b4bfd808e004c5d1478f8a5e11ec0818eb70f1e00123c2c22b052250bc5cb46db8d1a1a3c1f54291845635c45428bd083bf08ac0ef8c970522415c8708bef008e416ca758785189a1b6c5fe484b8032442236dc15d0c2b133c36d42918456325c0ef8291109640540ef429184563a3c1488429045618cc01d857720ce0f9c30a813115d311d45744c9783be40546f443b985f60ee2611c5e71189212e6bb8a85170d1f665678c6683bf08ac0ef884b0fb22b4682b8c568fb3077c5688d7718461f645c34ad1887a02f429785770506043456881030ab2222a425c4290456346c82b91271096325c0498ce0992f515c64b484b8852449c40187a70ffa1fdc3fd87891dea14bc2f6814108f6040c7a0800510ba12d493584bd1095346e1158d1b1d1f35dc5428bda9a3708ac21491270ff63bd42978577173b179c68d41df9892077c82b8de883bf10f46f4803b0aee47d423a8535053241a4568814d021a15646b88b9d0892185c5e88615020e077a5cec7fb0ffa1e243b49267173a1b7601886dc95d31b3442e47d9a0b2447c71744db9dea04dc25f807f0fb2136a03fc07f222908ae1158d28867300dc1208ec285030f5c534422b95d208ac1408339006e3a3c1208c0d1a8e009463e8047160651a46a08e9709863b0c6a4861b14261c04891815d053612147cd8967084243a47534ec38516400c2c1847f2266184c3718cfe9d770a1c9d34e8f84562ba41408e8e9d2326744244e8f981a34640178e8f1d2209c46a44e91810a3dac3fd8d47255e3522747cc0d1a3200bc2148c7d1d2e09e42f38d4728d235042618a6f1a9a1894299915b21960a6c91693b08d5310a43544e8b8a363a6a742c24f006e15f47cc4e7f86b204ba574c33904563a141ca8e91081600dc63e8ae91d5e0f842bd856f08fe00b40238429004a2c0c68c866d22be09c4a3493350ee23a3c74d8d41199a385430f851106c643ec6a6815d0dbe0ec2574c4291a72346429394e884573a141158d251cfe34944798bab1a9231f482b8e8b15d23a3a750c57d26d93a5e8a38d389d23415c6a44e8fa8223462745c6291a8d0cfe19f86689d0b0a046064e7f8c4623cc9ab4e75899e4f7c7734d3b9a8634ea735c429231d382e30d8e0a8def1bdc80b4e658ff64bf2140c2812895398e14d86170e0138ce240857b23e9382630d92af0ada4d12140c28101420ce2140c281087a352e05d8d0b80664a1a580c5dd0bf92bf681a87f88503349421e828101751f4631184290f9b2bf422142819a1634a43b08d3918fa2abc92887cd050212fc02383d300fa35246a392af22b61fec14d87d10bba3c2458047cda95648742b484bf008e0f4c03e8d491a3209b41408b010bba1f32685c03320d2053414c8d291a72494466683d30bce232c63e8047160334640188f1295fb1fec77a8ace95df3854540c7f925f9270631189c0925b0e9473f82a68f3300ec943462f8972145426d88150f310ce61158baa845b44cc317900e84570ce4116822b1a5200ac5778c0c80b700ac02183d30ff20bb43fc805b0fca1a3498d4339925a09dc19c428d851a473219cc22d045634a489284291a722bf45808af918f908b6115892d1a5210a46858339045a38246058d451c5a089c416904d0ed2490409882690ffa185c31284411a96144437583c7150224fa711c625248d382611683391a1608ac4968d29181a351c11392410c2e4efa68fc9e51809344e2078e369a170ce4496827784ee00ec8e64339845a08ac19c8d289a0b13e48b7433998fa34e401584291a8e491c19c918e95f3463c02dc07d0056010c21483d30ff61fe43fe8e150fca1da470c90fb263645bc02d8207072e03a4111830b0f9e1e6c414858f0ab61f448ca84bf02d508b649690151a9108ae4968d291a1608b457c8d470c3645641548c0d15fa49042d2822b18f92be668c8d0b00aa10f47c48d4895030d041c443398ff21ff43f28769150108b66858af91a9208b430d8d46845b34a44968d0b15f23524154822d15fa31f46828569045746ac509839722b2163441087fd0ed220043ae868d16c60a8411587b700ba0ce42dc4d059a16015421e9100845b4564346822c95f3342c6828d18845b20843fc8e1515f231e470c822d21f5342e49683951a3108b60149159040e))) (q (q (ReplayFast.packedGroup 6 0x130c11584f102963304684804726691e3e1358739805e1aa2116d2811ed61fec1359019005e10a41f48739045a415c4768a9d243e465c6fa8e010e6e08aa116c42907d229f453f879117ba15dc88c921f232e185c5f0822b045a4f5239cc26b203200bc2148acb1d36149c5e890571bd9182606f83e9108e35e43c78027213a52dc897822b1aea3c5c1dbcf1100a503be29781432195037e0778aef07d2037c0ef429f891223d206fc07f01be2a1462d8a83091206ce8588c5081bf01fc62b842907a6188c1368b0f08862e2c3fd88010ff2200c01b921d1d261e243d487bf1c2a1f945f985691f4e228c03e80470c12389c301848b18a20a7414f86cd01be3a74061814b180103be57783e903be01fc624807f0852149c22087fd0ed238bc542807f18ae09b4214852708821ff43b48e2f0c46149c03f84291716102c0718bf300fe31745c5842908821fe43f28e15030a011c3048e2721f6228c628815d090a151428488e3143a275439c81b3237603bc03383b7135d2bbe03f8c1a95a3451c5d74a9d88523a2a546d14719092a0e2148e2f1fce45ba4e7c62b139d298e2148027159523b6138802f0f21237e8cb822a90af478411548478c4609bc9ab48298c3e148420c482785362bbc70c47d384d600bc315852d08311f3e25f8f5901860d4487140e38a5a468c3fd8835153a15a4071478589963e2c90e475f8ff61ff47b587691dc60ae47694757a5e214543fc8e9b1c2a0abc71343d1885209bc31183d08d7300b4565458f8b3e08a4668455b8dbe13c226dcfc11c5d11f65c780ba85f715a45804285887a298a10ec03b0719079e2b6852f255e1fec30d826d0282079a0e4c02920c501fe049803b250e01fa06fc68d00621d5c3af81c90b1e20a43e782fb043a078c161856906660f9c23a80de84c70aa4476407f80fe0a1413190c11b3111e671587d310ad098e03f8cfd07d2098c115808110ba1e1403f8cb48727237c309428580fe33f41f48263045601fc5e890c91969098e3f88fb900fe098c5e88d9900862a0a131c0c900fe37b2064c03b150101fe1f4807f019208ac8608263285e2e8a131c07f019210a41f4822b224e1fec77a808110ba167c29790c1087a2ff2064cfb900ff01fc14280c908f2339421483d304c61fec067844281930a1403f91a7151a1fe470a839308fa00945d18c6b11fa269477c81cd04fa00e470c829b1cc23c1c57285e906ae0dac1818f871de2008c064933688fb2a3413e8e4d013e2e8a23cc8cb00fd0e4e03f8285234e1fec21483d304c50a1603f808107d207a442e42638f262b420f4c1531df101fe03f882719c9033e30d8da680ff156c067807f104e33641f487f10456050429791a70ff618a4686826d0ada079e23d92e283cb14bc115407f951a469c40087bf0ff61ea4749862900fe2e845cc826d0ada00c41108e0b057e07942ee829b038e53b203fca8d176a469c3fd87931fc23aa41c983d3085201fc35c813b03d220043ae8ef50c520fa41108b8f045614bc993847508f211f48fa85690b7216d4344858b1f49033e2ad8263104e33648d387fb1dea0fa4808822b0a5e05045ce856918d6088401891a710061e9c3fd87a90c520f4c03e804722b60a6c42381c703ca079c00a82ad019e066a131ca8d17462a348d387f91c2a1fec3c9842907a601fc75485dd06a2136c1428263053638645c844dba34e1fec3c9813b03d20f4c214803b0bda20043ae8ef50c520fa41108a81045614bc993847508f211f48fa85690b7216d4344858b09b5156e04083e910ba156c3f88827173653046304b8f82a651d2540c15320d1156e04083e910ba156c4138a810fe2317c5c78b0f18d12a06413855b1502415c6334a81904e156c62f84291a2a2e3a413c4290fa3149c8f88ace8ab702041f4885d0ab61f443f8c09f28911f46a608ba28ab739943e8842907a61e4c03f8ea90d722a0470a87e51c323e9c14e855b0b1e209c3f84e55813e394a2f0c7cf0bc11bde02386f69a2710a47f64785a84218a43c24bfda64e11d46894b758c522302568cf4f00fd21760ef885d15a2312411581df007a315ca17857d26da2e2a568c22b17fa33040238de900265094684485d83be10a4115885d15a231546228bef15fb2bf48934ad198b610a41158c49224e1fe470a9033189210a489387fd0ed2415c7b28b7490bb08ac5688bfd1bf610a48328583200604c423a885d0d9a179c9754bfd887a52ac1ca8a6295a337a421e8ded2956395480a80ba950b316c5688b8a800f001c76a45ab897a16aa0bdc327064205ec76f41df97fa077c11584290a6a11043fd87891836315c5428b8b006e102c1f084750062040c83f8c01085214d422087f91c2a2fcc87d815d1da13a3e2648e8e9dff132471c4c538a72148c6294ee78bce0a0c9e14e8f82a2282a5fec1df045600945fe8e8f150a342c7734efb86c64c7a773c43d14f61fe470a94211d6f325c5d14e8f808e35dc58a905b14f635d43fc87fd098638543b4942121f633640ae814f263e04a40658f63176a3adc90e4bfd8456322c5428d0b172d2c3e0158b0e91db10f4a6848d18076516a3c7cd7720ae2ed2148c10d05210ee65ed905719810a46081888483bf1e3c1158bfd1d1e077c1488c1b11a20aa41dc48d1950a011c009843d01723b14297843d1716315c600840b29ba) (ReplayFast.packedGroup 6 0x1894021807b005e0f4c1768e150eda20b482681ad213a52dc24584a303be464470c839714a21edc3dc87b506161e743ed816b060e04640eb833a83bf0fa40ec802b247e10a41138e2d0eca49043b487fd088210f402a859f081e1f948b783ef0b12077c662923f0852089c71692410c4a1da43fe8441296e185c8c184f90409077e2cf82572366083433b85650946249a0ecd14700561aa40ec81df005e01ec21483d3196a011c1028625243e14cc8ad87fb0ff2432c13c85e7053638549f7922d21f6071c9f28cfc83bf07640158429035a36620ecc6a900560ec41f48857247e460c0ec86170c4a1934a3481df04d21b1c8588df88d8f1b9c2a592fb0e9644d4308464d83b2189430b923f230600bc32682691992055ca53464d88523a6c54e84f9957e332427c8cbc83b3061421481ad005e01ec1e98821222e1fec40087f91ed61d7470a87e5010604c43268047014a456c89190fb1f4e51a41cb868f01d2163415087b70f720c2c3ce82250d3e05ac2dc811903b1193613494a70b3e332437890b1078a399c98483410c9a02ac5cb43b18d5200ac91f9183085206b401786c70c2e189458f8da90dce326c02394691b3e444488e853d0bce04c423f860d1c2e43540ae933507620d8c67246c7805610a4017859f087a0fa441091170ff609a47b580830e72192c36388ec8e733b9c2bf944f252d1b1e1c580528d5300ac91f8ded0d5200ac91f842907d23314a348df511be189491f87371c011aa6017802b10421fec7b58083026248fc214911704d233148ad83b985364934029438b8a964fca196d1290455081691f8ded184637ba0efc047005e10a404291170ee2446c70a81c7165506b60178629295d037e49884f2805701fc01581ac80b702fca22402b80b60fa40ef818501be0cb4102802b00fe10a45498a9715f23122015c02b00fe1cdc62e8533297d0cb602d860885c738543f28d0521f5081606f804300b601fc6898c50835b016c60d40df80b6037c03f8c5681bf016c06f80e780fe2e2a06fc40b07d2016c0ef80df00f2042c055824f11760aa4089807f006e52f475783e1009615bc7368abb0b3a233c47088e505d20cb4347848b040a1cf43d787c907162a647d7405ba3c2016c06f83e90456039c0d682e3004e44bc8b88d7085c7009c897808325ba09a4a3482e300a605cc76842e3961a08be1e28b4300a506b606f8d7707d208aca3482e307722b44127840b0156520403c86c7045e068c0d68b5311410ee68a38d6c85c751a402380df0552044c1f4822b1aee10a4171853f045e4cd47888b98845f0aa4127840b015622ec471822f0a661ec41e287df060e234a171cb0d04462ec2116c027008e01ec1e98ee3169e1dc47b5868d05da0262111c24f006e102c055874281cf037c1f4822b00b635dc54680e704462e44013912f1e2e0edc64342238852093c20580ab297a321ca40803f266a511462f40e781ce52dc5da40e7a97a00fc689405b805e039c02d8223085244846f44223805e037c1f4822b044609c41169147008e01ec21483d31bce51a42f38ddf118a3c446f58cfb243e1fec3fc8f6b1c2a020c70c90fb02320a6c1dc422da28e32c2111c02f0d5237a2103c28f230d016e073820723c2037c1f4822b04461ce4116805b25f908b6134827105c600bc80a946925fa2f543fd8f111ed608b2171c24f01560f1441382da8447037c111901504e237b2111c3e90456037c15482e304462f42316c52d0c3e10621dcc015038e40a202dc07b00b5081e0738206845b29745d04207a28e32d2073c0e707d2215a073c0df087a0fa4073822d040e09a41dc94690552044c85886f108762d444988e3887730ee4a5b90b11971081e11685ed005e037c1548429010a3a6c88b87711c2a1f944c68fa71c3243ec10383970a6618b49e2883e931b00bc21491170c2e3a6c11680e701be0aa4089851b0a662ac465c8cc309f32634534911c845b039c06f8429045a09a41388b5f078a32fc5a18047266a341a116ccc1005e10a474d80850ee2385487d87e5114613e488b8dfb1be6187c26183751bfd039e06f901501ce037c4ea826904e22a1453c83c5005e44bc041946904e22b2c1168b54959700bc897808304d22d0c56b4a79878a011c2148a7916864cd45d04a858156093c01b840b117601dc1f081db10c2233a4eac0df055200bc21480851d36445c17182230ee238543f290fb114613e44ea4a8389920dd24eacbdd17ae187c39b8be08447011c017807b07a602148f2902d0ee2088c10d8e150fca0bb470c90fb1f4e0e5c072868d1f050b8e06f802f0852021488b87710c2e385470c829b078a0b8a073c0df202a00bc06f80e725ba44bca5b8271010608b465d40e7972e275430b82a9022602ac1278037081652f49db807101ce0a9417149d5805e10a441091170ff609a41388f6b1572020c1e28b43254d26be02990ca91db04fc115479181861bda304c07f17e5037e06f860900fe309a304c0df0c12451c6cc460981be355c0178da307d21e445df909d25ba52dc11582711b3e42c430447919aae00bc21483e920ae369c13891971d362a7411585331b3e1cdc6d4478f9dea135a304cbbd1b3a44bc041822d9e222b5a06fc0df0c124a047b587fb04d600bc21483e9045a1e3c6f49119153a487c74d932f1be637fc28885350dce)) (q (ReplayFast.packedGroup 6 0x1c01583e9028a014c09f822b0676089426483751b4a2db411c4225805608946ca433b8396326a123c02b0cca091c02d833b255e368a19dc00721661fea181ca7b20e2001a123c05b07a2001a112d38f1425072e02d8847000d03a60558ec080b7016c00380e92306072c015824107d208946628b6b28d204fc0298df5045605cc181422580b6460c07481cb000e05146f6405b81d2460c0e58cc5008e001c21483e9005a020c3b887751ed61f943c587fb044a37b4a348a7b266a3a648638df50456016c6864225a30603a40e592fd1989072e003802b087a0fa482b833b0396091c55f822511d9072e19d802b0482426480186870516160c41281cb207200d400383e9027e120c115865f015601bc7098e3500a50cee015828b04820fa400383d504562dbc30b91f681d3001c01580e90766369c19d81451bda19946fd91a70ff2385487d815d1da2014a19dc0e91b4e001c19d802a87ab478400343b381d2331219dc665265e47da185c6291981001e03f80070c120c2ca168b8a8617001c304807f061600ac33283b3067609040c280251532315c509815d02be0c0c60043b3867601fc185802b000e06140128a990672316a19dc07f0c12011c214833b1d8a1c04221829b0ff238543048007284200ac03f823918010ec6073840e86770c2c0158f95000e0614012807f1532316c2c182810d090cb637887c68607132401e828702a24eb44d6812b0aea0084065836106050c2e1f48007030a2174185807f0c12011c62d861b0e020a6c62494eb180208e4015430b80fe31243048007005610a457e4307881e02f447342e980d23cd200ac5152725001e1f4822b00560c1c185824305d21824196807f1716011c03e802b08520f4c01e857d07ce11d47c0810500521d9c89e878902ba001c00a80bf01863ddc600432d8cca00aa185c0e900fe316c1f4822b005610a476282e908861fe470a87e517e6011ca34870121f6228c628829b02ba121418542e980fe0fa4115802b085231241748bf2860f03a403f8c5b18ae4abc3fc87e50c360fa4115802b17e6011c50987011146057414d8485060e3124a348c51061714fc753923a860f01fc5f983e9045600ac21482e9a8d231443e8937918010b8e24b81cd01f50a86a5e801f1d090a0623f9002848f0ce47c4422580560a2c055824116de3b0430b8b6c81d303a4102c3e9005610f47c4802b040a160c53842058056160c13f86551d4a072c83740e98056039e81b803d0af2073413f85e703f6173c46a40c5925201ac49b402b80fe03a460d80e9005601fc073912518b600ac0738e2d0ed21ff4074807f018a091c62e40c580fe00ac0738e2d01d20a0462880c5189208943b28e15040a43ec0ae84290fca45bc24286370a7a1b9c753861101d200ac073912500fe316c13c8224850300ac0738e2d0eca081421487690ffa0b8c220422581ce01541f4843d0056167c12b822700fe02dc11242478c4a3ba2112c40f1175075e23d8a9083671a7c34d824681cf039c062c4290a4e11043fc8e15018a03a403f83e90366081487d815d18a2075c11594570c2a30020ebc7d11e2230020b5c5e702d506ce074807f28d22fca0b5c2832459039e0b580e901cd05ae062820502d603a403f8c4882d706cc2f6918301d200ac03f83e902d6185c3128a9918ba075c115905b18a2447489988c483af09e4363416b83660aa402385ed230603a4015807f07d24d4401b81d7050208ac29a844910021fe43fe875d1c2a1f943fb8fa7014a2a5c2c68103044a317486b847507ce15a40b58b70844b18dc29e8a1d128201a41124281808e4d4401b81d70bda460c074802b0b3e01fc055853f044a2b2462e85332525089631b86e7223a239c3a5828083af03a403f8c50836703a4015807f03ae03a403f83e9036608ac29a84490ff2385487d9421041b05747688c008367011c9a880e900fe06ca0f3c4750db9075e3148c26818b0834015861b255e15b4400875d02d6075c01592af10021d7430d856d02d603143fc87e501d201fc10291231f4e1a3c2c68a87255e1fe43f28fa70b16186c89184870d1e011c3808a13072e20043ae856d02d61efc3fd87a90852088413681e7106a16e470482c303c61a6c36883b305d21942102c0e90c1103160628205041b03a403f8c5a840b00ac30d856d255e20043ae816b03af00ac95787f90fca0aa4074807f15262a5c5f98fa70b1a2d8a0b5c2250d3e16e2062c0e900fe309c074807f18b600ac110862901d201fc957856d04da382440287fb10021ff45498a970b163a4c3d4875d0bfa078c2dc841b0bbe19c434e86d9090e11dc06283d48233186ca2640e9a28e08340eb820501d20464015842907d235c46ba84c304f229bc6be8625243e456c89187f90536121470a89c321f6439c0ae85090a7e237a074c1190056081410681d7008e0aa42148d790c36284c380912319ae03a41cb858d05421ee43ce9335232e05aa106d4690409075e8a3820503ae04646ab81191ae200ac8d387f91c2a1fec7b5862922b60a6ca348047023210a41f48d7510b609a44e1835d21620cb466c42058232322a0efc7fb03b33dac74641d78232355c08c802b234e1fec7b58e8d1af10466015842903b238b43b487fd231e00ac0ec8227248210a471687650fca0fbc2d3858d0d1a1da43fe844122de) (q (ReplayFast.packedGroup 6 0x35a23d1d21324351e768ff94328f0b35846198adf1b111e06813877d8db24b0239cc007183a500c6a7472d9b8630cc0d68d60859b0b340dc86ba8e57014c624813b18011bf60808bc08d8b024c18046c38d861bf43628424842304fc10847038a6610a601784288cc72f5c65e92471be5183605b825700b6230212ac637059a02dc38186c30dfa0c74187860d0cc61b147fe8255084a10ec1ff94891c064e6238dc72b0e72375a38bc28f13a11c4e21d84248c9b1c5c32687130e5a1c6c52a47138c9a1c5c506871314111d0e13f858320251cf60a493d682570524095471593fa28a438a8a2c85170a2c68b47398c4e3642395c62b0772368a392c6550d6b1ad44e4472388ea400a067d331019d075e29581d6899b13343c24339a8820ce238ed43719a11c662618bfa83f339040fc45398e0e14e2384c69719e51bd626590a68dbb2d24a0643b58ce60ed2101c2b104051b6e1fe8ae68413012c10446d987ae29aa20ac41524a51aa695189c6874f10841d3452587fe5192192cdb319d2213c64f425b862a0c9412d43c380a60f0a28bc22b1a4d0f0e615813b17ed0cee6bf8c1d067636020d7c1af037213c21a7c5250a72145c6e48d2c860308cc9e48c74848b091418083c302160d3a34fca410d52290a31bc69f0c6e1c94395890a8c6f236438e88da83f3210472781f88a4b18dc6e78d328a2f149428b8d2a8a7314e46a185211a691b464bf85231b251aee48289090e12241a354c70914891a7e48389050e42235a34dc47100451a3e347896112a60ac44ae468f8d1e0ad4159894e8d1f253415e895a877f0efc3478a470e562812347c7250e461c74501468d8562226206ec8dd01ba4d8446c468592e225f44b9897a8cef1a5c91b4671925e279c25289de8ca3407c094464d8e2e3974520871514010b3637a82cd14ae1c6438e8a108c6f379469d4615808210cc7ea877d1c4d183e96284488c1336a434e8d94865b0cb497845f7817615444ba88e28bbf10b45c945d58a6636a22e7d2691c750ea61d486ba8b830a0c49845af8eea1da47ea45a9a86e2dd22bcc51b258d14f613489da8a1304148f244f997de4bbc60444db885a463c88f8fd8895f09aca03449b98761a74620448782be3044045898687ab1ddc40a8ef70ee21fd40a1816708660f5491044778f421e7c3c98e15233910a61358418881f040c25740998132409a12cc52b02060962019c03307190fbe6c094eb19b50f5624d85c087a3374467b81691db10ee63148964876726aca4482550626124a1b6c51509723cf4919433b90b2360a196c7fb1dea005202cc059170d0c0e9598491098a13ca155d0c709b109861b08382848f416c5f440438086136a119c167046508160238204848703ec24b42358292282a116c0c313d508163c090168403410c42a41cb950202ec71441c784c2183c0e390bc8317050c8cc405980b208845bd407f8a56040c0a0869d24d601fc0eb4189948211545144099a1b2109203fc7f70f45016e02d8bc700b62edc1108bac80b750dc6c682271aa10166a1b89ca8057186c6f44007800e091c0c48a630056016c0ea807f085210f40e5818b0b3e15f41008099045a0164221861f0bee17e41ca8da9016e1bac47f42018056062c1ca82008317072c0158f95000e091c0c48a63022610a41f48205046a02640c58f1700b208ac22092ad0a22014c8a6847f16ca3c8c7cb423583120c0c30d8cc0840b091c0c484290402026402c93310885080600382470312298c64d41cb800e091c0c48a63046a00ac0e583951b31072e1238189046a072c04c8059255a37a20e5c235196906261f48429048e001c1d980991e2e009c02c8441031208ac2888ee308860aac1348131230600ac102832d039615f40298b1b09924dc40b7836d04862c64100432d846a37b4102c02b01ce072e123800707d20814852822b06060cb40e5805309920dd46fd86251c01033e0678da0865b08d46f643039a1e091a176d2710885072e0e5824787720bb402d802b048e4abc1ca8bda85db016c1dc82ed07720cb4181805b000e10a43fd87f91ed6385470c829b0d720cea1dcc32d0606016c0158bdd0772208430b82b88773001c016843d07d200ac02d8f890b0640dc3fd87f91ed63854759885b010643ec115826900a605747bb82b90b9e40e219dc85b236a09a49278b9a85db0bb4410432d80b610a412384410a4e2f42123c7fb1ed60c0c003885b04d2091a181c05b172d0a067ca82a90226160c7c482810516090c31985d51fc90bb63118bbe8573160c19642ab85720abc7a1877d1c3102660038027008601ec01581d508520f4c3b887751ed638543f282ed0ed21fec70c86db07de3b4c22182b30b52026202cc0071dc6009c021807b08520f4c3fc87fd1c2a1f9417687691c3243ec36d8ed300b20aaca1c4247800e00b43fd87f91ed638540418e1902620ee211ac00722ea39aa112c1c1038a213417041cba972001a02dc02b03960e5411280470056072c143824107d2016c1158b6f1cc603a202dc05b027e001a074c24101d1089601581cb00b6001c1548113048200d41f4813f045602ac1e281cd262e23f411a8abf1f75016e02d8047048e00ac0e5824101560892123c3e904560c0c02dc05b198108961438b6f1cc63b0202dc0070b5e016a0e5c02b006a3a840e5824700b6) (ReplayFast.packedGroup 6 0x2e9428f8551178a28e425c85ee808716fc0d68bc90dfa010c6d746fda5b23562177c08b02822462080c10128320bba148c26f0521174e25c818a85df30fc1778eab0eea1da46578fd91ad113ae23888a085df16fc5e44291a80e2f12080c5bf035a2f2417781ad0b7e04042758bc90afa00f475587750ed21e2c2e983e708ea0a446d8810521da2a0c02945d3835a16fc5e48eab0ee209bc2e985f5a80e36aa2e9c7e525aa06b22e4c26f280d13ae2df81ad17920bbc75587750ed20a446ac821f1e4d0c0e2e98afb0bb504062df81ad017a0c0c080810d0b92154428f84ea8b9315f401e83e72566147c2e48107111e222c44684e50bea224a2e4cbc10912040c4444101835a16fc18180bd0202146426a85510b9117360be83011161172608684eb8206222a181cba51806145c148d2cb1d5504062df80bd035a043440888590206223c08092b311120a442fa889309d61bac43b813f18810a4642c84890df9040623885bf017a04340d68859020621f444782910202221c44685f511260de41be887f01ae2272080c1ad10b2043423880bd0ad217342e481010206221c447887d112221ec24e82bd0dd62224441837306050a461488859974a4b6428b48119b564b645e247b7869e23da37ecc291782356437e8aea820331046998bcb1ad6040457545bf835a102c3db8e511c6e22eca23885911b232bc26a851308ea15bc20581150e124e642df948901fa34c40b38141032a20447fa48d9806e4a1c6e648bb8f6e1fc420587b71c6e11d40d688bb103e233c28b94790ec1233e46780930016011c7de8ce691771edc0d6840b1c6e4acc65788bb1a161eda45dc5511b5634ac244851f02ce040c4cb893b10e32b1c84a481f98ea21c44078e1121d622ea3c1c48919391dfe023816720fa1dfc3c18e93103e4b8498548d38aa21ee2467cd1b21a122ee0498c6490e3338463a45ef946e21c42f747b78cca1eda413c0b90f911ede61f81ad08e21edc2058ddd167e2cf4a038dcd1d5e15bc2bd88268f6f06b43db8471119e03f46988d691176147c94082bd0eee3bdc09f819a919f11c420580b900ee086445dc037081634c46b4802f25021dd43c58eaf07c215a423a813f0206036c00887aa8f6f19943db8c3e8b7b102c41f9489258226ac9cc85bd243920fe2e5921c8f6f20fc23887b7035a377445088b3918e0dd2450d4071b990bb61768daa907f102c0d6883f109b30a42448037109a286244cc47b186d21462a58a38907f102c0d6883f28f6430c590483f8f6e102c42888991d5e15bc2bd81ad1432122441f4899835a00b490b87710fca50146d588551955214601b884da5660f8241fcdb11646209e78c83748f7334ac6d5851f28011ede205883e8cc7218419e80748bbf154428f8a1c88e309b41378c1485db30a49ae9406835b374c0d68d9d0f72366c30d847117763254216804105d911c66ce85df0fe236746cd8663250a11c2331c00728e2360a2efcc210bbe355400380cd1b05177e91f8d9a88e3001c6c183ff0c36209a0d6cdf508e2177c0f481ac8c1f214472841ad9ba606b43dc86230cc635d22efc1ad114231443db8bd68b53408c75541ad88e21fc46e980070f7216a46de8c4f019a32ec2168df1035a35ca2d4c5a9000e32f42ef80cd87fe013401b88451f92243c9cc83f30d2a10841f183e10aba16147218ffd08da19b4766832306c603322efc623185a09bca5945a99be651c40038c2d247e3572238c5df0f72374c2388d3f1be2226469f8df10c52001c6de94710b524a146f045a999760cc4a128d0088e3374c2ef87b9114222ec2388ba70c1e095c05d85a88c1f2e9c307928512e9183e11486230c1d11c645d803b0c4602ec426880521ea05f4459815f29462e7a0fac04d135611c40fa94889177188c45d822b07fe4b0481394710d06211413e846d13ae1fd424148bb917651c429a92c107fe188c50e855109ce3be245dc0071b7d22863dc8df29133528c5ea45df9ba61ee42ef8df10c52313c9908d3e8bbf374c3dc8899017a228445d85350bbd22ee69e8c771f962e9a2efc62304de232445d827b0bbd2136a518b928bbf095c42685a90bbd22ee65c8a8f17a522866038c4d29462e1244ccdd311321df61ff80b90efa3aba44cc007045630b43f19196907f02e447347b99b3e374c003883f0f7236fc6fc854b10bb27fc1ba83c90ea61b6a42cc09f0f9120fe41f8b8f0f7120fe41f8df4908f010497e875f11cd20fe6e9883f108d215e05b88e6908f211c628484d8c462b7c50d80271761211e3118de317ae5394755483f9bea374c41f94b1197a35d43118c511bc621062938428907f374c3118007185a20b66d987e324951ee63dc8d9e904f1b4499647df800e360a3dccdf51a82374c3ef87b91a1602ec3118825821a040c44747f584d228823efcdd30f721f7c3fa8df4904302ec40247f58fea02ec31188058aa225d447b47f59a821f24a0c855112ea1fd41368d748feb188c4f0808b1bc605044b747df8456001c6d98dbd1942188c198809319d51f6e08a87088fa3041c08689408f73367c3dc8df48f931df490e47c79d5a4a2a3dccdd30c4602e40038dbf07fa239a0fecf230849073e3758f95007a0f241ba8eeb0a96131c2628f190eaa1f840e78341069607f23dbd2751d551ed605b87b184f623223d7c26b1196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18406ac0cd28e1031604f878080c3016c3f8806080c700dc71b949513150186021805b01aa018c0308db116422c8c0e74061835a010c02d806101aa07cc10b806323ba122451d80c5187631042a58a3903fe28fc2d884ab137601b449e41ff86820d2c8df40c5891228ec12191dd0b4a376459b81ce80c706b4021805b00c203540f98217006e0a7c06281cd03f607fc031868720a503160628c2904de0b8a062c48913be09bc062429f84f60352121c6950d220d1c59c421787ae085c121829f04d209bc45e82ed98822a2c0e7429f87ae16142ba856905da122414f80fd26550bb66d88b2118522c8c2a58f19229a0bb4276429f89120a7c49e8a311c82129c42842ed8d9a4cfc5e6424384f60bb4137824285db277c4ee849f125e01a446442e38bea30a210bc06d0b9607c4338826f053e30a20f9c03705c50356030805b008606b406a81f3042e0c041ac83c905da47742a589ff093a0dd424087530d5a108c78c91c10622166c2b343019b5a06346ac42ed88e20bb41e88301031a501c6b2421780da085c8ee85d1092e12741accd6b06b2376224ec54b0dd62d5a10bc06b042d125e6d68d590ada250a1e8cc3b182a0d662b6848914750d1e51f85a3147907ce95991dc81ab018402d8043035a0f5c03a849101aa01b40348347042d035603a8491035a03540f98347868e3bac6ec43479dd636c46b58489044226ea0f9c1ad00ea124417680c509d606b206ac06b03e60354775821681ab36c4244893d146203544f942ef9b5a0a7e244893d147e12a45184217853e0bb203ac6592941018601b81ad00c2085c76381ad0086018410b807527fe16142b2859505dd090e61480c59132122451840758aea00dc03a80c5003e090c177834104f607da123cc3b0b92372a10bc0371d5e07c40f68243042e09bc4eb4217a18630a2030ceaf008606b41a386670cae15742488061042e15941774217808601841e883470cce12442ae8569006e016c0d6807505de091c01f8e41042e152c1ac83e087a330ec60a822113690d66238802d242e1de43b888391c2a180c80b86cd165a0f442d28ce6842f525410b42ef944a430c6d64061868e15840219467006e016c177835902120184526871286b300dc17783e1008645b41a386670922016c0d6835906ea430c6d8435989c246ea177c347292a0bba1a3c043006e262a180d4071b950bbe0d6821788e228544508898841f3ffc1c1417182e20d6409540c5842e39f4765405b808642840d68043041e031402d8d2f174a08a4177810d020a24a4942825685df34bc5d282290aa234ac28989bd159a1434082894080b7010c10780c505de4a1412b805b021a040c49442ef835a03142a8851f0fa22f220f7c5f30ec5031602190a1041e00ec02181ad018a511c02683ff204e4b04a38909303de0bbc579884504fa07342368115141d07be81383ff009a00ec3fa86fd03de07c40119489121e03ae33480eb27310bbe2a8851f092d091e3c18a18818b083c02181ad048e0bbc95980c51a5e145c2448a1907ae01ac0c686d6818b0bbc95984750b7e03141eb806b093a063494286c4831b15b48e540c585de11d495985bf0fea39442b485d3250a394401d87f50dfa022c24085870aba031451286fb0d5a212c5638347135a0c044a58925031a263a062ce510432019c0f98969237a03122dfc5510b7e147c51c88cf0f050bbe17782479cae05642a8824711ed0bbe8fa85690076127417787f50dfa022c2f7851718ea081442a8ccd0fce132474987948bdf38dc034806b250a17ba37ed283060205f44c445ef8d8a08842f746c59ab2416c64145ef937224a44d080d30116254a177c5510bde144c17744978d8a50940be8998841f010c10780bd214204344478103020a2e92183c10723c9083e3be820e848f147c2898d2a841f010c1078247035a010c10783070c3a34bc6d694e1178d0c1e021820f060d091e61d861d060d083e02181ad041e091c95984971876300c614861d0912040c50c893d07ae1bec0368a3b147e16c44dd4497a1424acc1378475092e169428b885b005a04fc08187710eea1ddc708878b1dee43ac06d926119ce02fc0ae8dd48b4b10bc2448a1911ea0f5c0358a3b137616941f581d983b21f9a24bcd2f1b5a147c244813f1472139c4b64247806e010c0d680b9093a187424b8c03048e30a224ecd2f1b5a416c656449784de0f9c477849711ea127c24e888f2542241224bc4910cb2199c24b85868ba734bc6d6877f1959125e9ff8497062603ec35681ef13ce12a4497420f808606b42e9820e8bdf36ac695905b1955174e2a892b30b7e144c2e98c3b290630a22e9d2b30b7e144c25c84750aa209bc2f7861d1472174c24485168bdf062c69745bf9b961874469420f808606b42a8820f0a26172461d861d05df11ec519420f8aa2372c695861d0f72147c08193ff12810406739820f1a41010e0d685bf0202010c5c782ee8ab7152c36d855b1f150bbe1fe803b05de02ec87a817d060222ba0fec6db03f90bbe5e48dcd07fa38dc23a80bb103e395c020813121a234c2021c1010b7e06b402181e90afa4a1437e8f33256615442f78dab0a2e144c0838517021a0bba2f7cf3308ea122421783d31022043442c81070972144c2f7894085df222c1778e448dfb3ccc959847517820f4c2178489250a) (ReplayFast.packedGroup 6 0x24c66e817d0b9a04dc243884f133217e48c542e3971e073a15fc0071b110a760038d4e839f0024613829d035a073c00493a91a490af61fe88e2853f186c50e40038286148c2159301219618bc2f98002853b0024613829f001236a414e86eb0792152c3a8849d1dd6055c42e83750df6131c9ba429d853a073c0d680091b520f24a398bb9004e146c8b587fb0ff23dac70a8f1702622ee405b8c9323d2492492f429f839e002414f81ad039e10ac0048da9057a1bac2a58b2d000e336c28d934e857b001ca398d80853b06b40048da9053a309a14fc00718390a7608981ff05273bac24e867907921bac5a481570a96218c59686fb06b5091e1389406842305147a041ffa80a36620f7c0071b0211ec19d41cf801236420b1c41f06e9058634a83f68257059c2158211257d027e02094cc811b04c40464063885e1fba021c04b1669005627c8b8680130054004804300b3001c6e24015801206b4021801500b21e0404f879900c503960a78361264644fc1c180f31545018e960847507fe10ac0958551143a2abc6f68cc50282065a02cc015007600248c18043035a018c02c83fd1c6e039428d80bb1cae43d4273817d11ee22c4557816110a503961fe8e511c6e11fc0aa8e0116d6156a02cc01500c6002402181ad01ca146c997816317520434081928504ae0164494416388921ff43b4928500b23ca48f68d4481cb4cbc0aa851b01ca2f7c2a58ef902c5039622487fd0ed247bc7948cbe80c70054004804300c60ff47768ded17ba35e426d8cc480c7005400481ad008610ac03180e50c5227046f38bd9224e041c3fe88030ed21e9c02e82bd00b2210c0988ef882c7095c02c89bc81cb146c2a8810d128202f608281031751018e021800900c618a40b14063808600240d680150a36112440087bf00c607a412b8059052626f40d881b5034e06e48338929130a26a413482bf017a379c5ec8cbf09b635da05ec39106660394434886b0a3611243fe876910021d7405e847507ae27147938a7314ee2f3c5ca8bb321f20cb414e856b0d66178205ed1f5017a26e20b1cde717b2530465f40bd8ad202f423d8bce817b08a42dc84a900b9018e50e88e70362419c134860f03d2016200ac009002a018c46380bd0f9202e41ba8e00817b0354031c00900c602f40b183fd039e302c83d8b8882c7018c021800902c6302c5c494a318a9058e0318043001206b4997851b02c62ea44d18d4480c700240318c5b039f50646bc902517b9018e0218009035a073c62a851b245e1ff43b48062839f010c9978043001200540d6842b0a3646dc56f87fd0ed2073c12b8059048e35ea0e7c1cf1bfa3ca45ef412b8a2a148c69b4015802a07bc00481ad03fe316a093c35d029204ac093841f121e10120ffd4b11af212bc6f641ef81aa00560ff81ef0012005405b8c5b008600240d6842b053e2f3c65980410ebe110214fcbdd07fa211c66241ff83fe07be00a8043001206b414f842b03de18a462a8bd9197e009c020875683df10ac22287fd0ed207ba14fcc47179e379c7e58cb283df10ac0f7429384ae016446041efa46a018a0efd2351add018e5c48f2918a90166a1b90f117b10056021851b0359002600a879903de00240218623035a016420581df0bbe08aa02cc1ef0012005402181ad00b2077c4ba822b0c46154440282e900c501663118e55045615444ba8ef9026245cc3fd8ef50ff2001c4398875284a016419242678ca63ae20f7c01500764a1c00a80090f02027c1ff80430c4606b499685150a4634e2004c0150f3207ba001c003001243e202cc05921f1091e2a589bc83df010c311882103bf2e3c00a405985263be44f0813103dd00560218059002a090a02cc059008606b421580150456148c0ef4015802a01643be41f3844215b4a4f4059835a010c00a824703e6016414880590c4651c40f9851b04ce0ffc50e8c5d0a963122133c62307fe099c50e81b50f91099e21591a310021efc3fd83ff0c4652247f1886f04320afc14d8a1d034e21b48ca8bf30bba26540b4826718010166a5880cc802b010c31181ad002a02f40038059053e08ac7b38b7e853f188c05e829f104a2de214fc42b0a36468c3fe8769017a188c14f8623017a3d9a14fc8e707fa3ca460442178a46347a00ac043002a001c0d68059171a30d410b8c59045215e202cc1ad03e6010a00ac043035a00540f98b8b000e188c02c8c13236e087c9624059842e188c12b8059016e2302148c26d1835005600a8043035a085c123c1f30487001c61942178c4607fe1fe8856802b010c0d680150a96188c28d81fe802b010c0d6842b042e14448d187fd0ed2091c1218511048e10ac8d187fb1dea0a4425c847b1e822b3c00a813116ee1b341ae83c926910a462888247085614448d187fd0ed23ca462b42478856077e0ef91a2842f010c31181ad0856110c3fe876903e6085c121cb831e52311210bc6230a2a07fe05b88f683e710ac35c4059a86e0162030c04d08da11a44a880228087010c6ed405b8452408ca134043808642840f9805b03d201820e7c9ff0792152c3a981ce80c3010c02d806103e607fc10b8a8905d9085e13787b483ff07cc030805b008606b412381ff04521ed41378c41079202dc5f488d7055a00a430a41ff85222e020f9c0432142016c5c780430c1a018602190a10086)) (q (ReplayFast.packedGroup 6 0xffc01b92c10cc611fc8138569118e18847e494710f920b2c29984450ff62a647498f8b0c061b340d78157090d035e0378c1b00de01b40d580d104da31241ff82cb01c50346037824300d901be03681ab006e034403780d71f92231c81392c10d0611fc0168af11aea2c5421c838e81af001c6b0406f835601b40688d7101ae0ffc03781aa81af06ac036862101a2001c1fb8d5a81a34a047b587fb0c423ba2037c26f093901b60d58621006e1c1c19781a107fe102c0d18ac900de305461d849b047606341eb806d02ae0bba037c1a1081600dc0d5870715921884037806901a23e4c6bb40d1835618840d083ff08160cbc0d1806f00da042c0ab80370e0e03441f380751cda47ac42f84971b5a374424489f31462035c4b640d1835618840d0840b006e1c1c56483a880df0684205803703561c1c19783ff03462b24310847102ae0bbc21d8d770d3a25144f3897701a2014c4fa8e4909923b4419e8379003a13c40d3806e85df1c1c56483e700ea217c24882ef0d3a251451a849f147d0bbe1778dd08877102c01b8707159218841d4c3d71bae08ee34e856d149d068e31087071aca372c34e818d1c9610ea0d0c32f08e206ac31080370e0e06845448a8b186e0f840d182d110c206dc24d8a288347055c4b4803707c2111c49b86cd01a23a744f88c39067a522442641a18c4200dc3838dcd02ae0f844b480531c9213247888ed1003a198c4f880d1126e0b440d181a10e2a0ea427841b782ae00dc1f0847f1d5e15bc4318f8b24f606d40db823b00e1121e1af8382865f11c40d58621065e06ac36a84d508e21884383849d113214a45158a1523ae2872197c40b065e121a223c93713ae111c515449d8c420fac7d684750ef20f9441c85691fb5125e34e818c890f11c43108707182a30ec24d82210ada16e44158fda831b08840c68e4113990d1e01b8346888f0df41bc91bd12d10ade908844683f309a40fc8a2914820adc482443b80d624121f7c1a900a50ade03581b9139a0adc50443eb828a1b547d68b410eee106c9cd41a984f6055c264935306ba1cf47cb8b430bd206a4877433b80a6256214fc4c9053e3b42197c5291682106c8d2429f82ba0d7404d829b0fd90a4e4bc81b1148506ae3f8832f03560a7c14980070bda460c6e3804d0872409c33b90fd0a4a1092149c32f053e0a4c15f829f052606ac197829f000e415c2a2834b06760fac29390b118550fae82b8c2f11ee287403589bd11960884609433b865e0a7c82b8007194e370c2169147067636e21a5c6291b850a7e14f832f035636a415f8439163a013433b83ff07e6123c7648c6d02ea0fbc01b81bb07a10a7e19781ab053e460c62d80591c0210e41ff804d07e6123c7648c6d0cee05d41f7932f07ee1cdc6f6429f865e06ac1f5824318ba0a7c0268823009a10e433b834b18910a7e1ff8c6d087205d42a2804d07e6123c33b8ec90a4e0a7c41183ef18ad0fae19780070c4606ac1f5843b19522b04561843907ee0d2c65b443b83560cbc1f584050876013421c8677006e3af41a58cb48877188c1fb4405800e188c1fb8737193d0fde23d85270e1d0fbe2c982511c2652221f5c26f0c4652ca1e8c3f324ae1a6a197c7f1065e30fa1dac5910d450cbe19781ab2162377419781ab037633e41998dcd195e0ece25f8daf0862011c23d913723350cbe1978d9083770f242a2931502e60d649b3806903750cbe1978c3e87472b541f0435b9e220e8a197cddd065e376a1a5cad525810cbe0d5832f06961cdc6e6435982e605240e0434b828a3c4413780870eee20543ba878b0792151467c84bf005a11ec06184dd01b61b3407e8755006e0ffca448347907e45b2197c32f1e220d1c39b8caa868f014c1e4826f0a8a36bc1718dcd02ba130c0b18eeb02ae42a455d8506865f0514788832d805a01ec6ed8daf195e33e4137808907a610c425f832d239e1dc2196cfad0ee23854016807b1b5e32bc67c83d3008e452c3e741ab835a40440d54211800e36e20d5c1ad04220cb43c0833303563172196c2110486084461f42938f0206ac1994211835a17b4149918304220cb46d4854b0dce1d2c3d184812266403c2b88f191c7210ec0d58780865b17b401b9057065a0ffc960900d009a1e0433181ab159237e456c84d50856146c56f8a1d13e228a4272832f076a28aa196c0070fe636fc2f69183000e415c19686290a3645ac56f87fb1ed6216c13486c71196358a19dc629000e17b48c18dc7005a2b14363432d800e370a108c293035a415c19683330fe61f7c6d18d891b32146c244847b097208440a2880f102610fc3f287f707d6169c256432da0ae001c19683330fe636ec6d9862924950cb6003905708560ccc28d832d0c522b7ca0288cb1ab50cb6a028db485270a4c19641ab918e415c2a586e70ffe06bc0d58e5f29110a4e6ee8b3d05250cb66c88dd3065a06b2199c03720ae0ffc96090270afe0184241432d8f5e2282192c02f25550c0619183b285db10b465e42e98e4a40c2171d10b010d06b60d680091b4d073e6c780071b0d06b60e787990012326c1718551035a00240e782e91a4a1b440b382ed017622c464b817c85db0ba41718551035a002436881cf05da34940b383ff012605f44c942ed800e323c115809307dd0ba617181cf001206b468e8d8b1922146425c81670aa2) (ReplayFast.packedGroup 6 0xecc6e641a38342019432582890c8e1ba40d1837519f2014c06186f7155217020d1c1a11b9a32bc0168047130633e20d0c0650c9605241e486470dd20636141931c8213415c084412780ca0ccc323410980ca191c07194890212046c2dd902682370ffc0269399047e4b02085c4392199038e2e3902681af10ac17640d38dce152c1448295216248c41ba89fb1ffe131c26291130e9e1a442b940c5a2ee40fa035c47100d630f2036c64700c901ae238826b1acd0196035806501ae3fa40d5870700d6019482b80d701a6231c8068781018a1bc403640d780d60ccc032406d8e0e06bc12a406b80ca232c032901100da01940d5870720ae1c6c03580e301ae323c216853d0e71038e036806503561c1c82b871b00d6035c6478c1d24ee360206bc00700db3644035c06d00d603460038ca680db019403581ab0e0e415c38d806d0572400c23a90110a6603360038c330e1e36e2036c06500d6415c216800720221cb2035c065119601940d5870720ae1c6c8089057187e375c6b487af044238fc14d85e70506071a032c1ab00da460c0328d8f163201ac0628c25193210b406880cd0f9214cc01682f7219604c402988631e22069c09340d1835601b40328d8f1b2e14b40358c99085a031461282f7246903361ff87071b42034c1dc948480d701b40e7806580da460c0d5806507fe034403588c71d5e4b04341847f01ae506402680cd087219dc1c740d7818a316c662862b0a6610a46bc406b835601b4032806b01a1034e1ff81a280d7031438383ff00d6042c14f406b8c5614cc62d8cc5085a10a40ef406580da00dc0d5870701a218ac0698f7f01ae199456480e30c561c1c0038ca518623704299869d15b652140fc8a4100ca01ac0dc89cd0562282206bc0d31efe06ac068806d0c56001c6528c310e06357a069c7f101a606ac068806d0e0e092406b40e3920a001c34e8dc081af14cc3158707000e30c46528db71b8210b44e7869d0ff607e47b580651f6a0a6c11c8cee81a71fc40d580d100da001c6188ca51abe1f4c6db40d19bb601b60368e5500da00dc0d5870701a219947ca8ac901ae2c7406983ff118e409c960857508fe364430f878102ae0a4c27881af036a0b34a448e6903e227ea069c1ab01c6187c06b80d1006e1c1c03686651592055c06986cd1d3a06840d4823b0e0e069c00382cd1b0a39c434e89f726d225dc4cd811b19b5034e0d5861f006e1c1c3328ac904761c1c0038d850a66521434e8a41031a01a452984e5128a034c51a40e39b22035e07181ab01ae1b3431080d1006e1c1c03686651592055c74e81a103521aec31b89a5105d038e0d580d70d9a188406880370e0e01b43328ac90361035e1228781048a038c0d58621006e1c1c0368665159209ec06b8007120a1a74617424581c606ac068806d05220912149c6e524f61c2434a93988523199414f424582ae001c31080370e0e199456482450a7e14cc520896f0d3a2ca46178b2707dd09160038621006e1c1c3328ac90fc614cc8d187fb052230bc34e827b04890a46749803704de180c2b48eaf00d63b1a0d8c1571d3a06840d481b9059a39c413d89fa83531c1c27883bf06321a7a0d0c6cd0e0e144438f87270e1a13c4504831914a9038e0d580d100da30fc31081570cca09bc071869d16722cdc13d81a90675038e1378621006e1c1c3328ac904f6279a068c06d006e06ac38380e30492034430f81b103420a4436a860912090a460d587070362034430f8907053a06ac383803700da09240d881a101c6034430f823b800e241434e8d848363038c0d5870701a2175430f806d0492001c0d886d50c1236041ff8291143906c606880e303561c1c0368249053e001c38385d50c3e08ea068c1ab0e0e01b412480e3006e307c6c58d8d0daa14a430c869d028a06340d080d114a506361498675148206c44bb40e380da06ac38380e30492063436a8007053e36e20d1ce4703450a7e1ff804d019a21147888439134d0a4651481b503470d1ca44418d835601b40d1862103561c1c0c641a383561c1c036862103460a4214ed2c10cfe045437941a381a2068a148c0e3000e06ac383806d0c4214cc11d42498816042a122c1f913cd08ee0688a430526153c78883c283470ffc515418d81a2241a071c1ab0c4201b401b870701c6068c36a8c3704de08ec20581a1048a09ec0c6423b8e0e042c9468f931b95068e07181ab00da1c1c0688621120d0686723903d1c9e39048ef40e3835601b438380d10356038c036410b849215f420b85db207a0b4484840e38c421c1c0e688fd04f6038c36a8c3704de0634205810a831b1c1c35788651b95042e01b82490afa4eea071c27b0c421c1c4f4826f186e14a4521829306b6153a06bc26f119103464d280d10ca61bca068c1cd04f62b744d286f30cb2195c507406d8fe201b461380e30356034430f806d163a035c81392c10d0611fc0858b05190214cc216802d2196111409880530ff23854791829e8217409c2b4861f22be1de47b588390ff60ada071c06d184e034403681ab0e0e175430f80e31aa63204216923481c7187c138802f0832324c36a802f04e2457c770917c81af0344036829d01a201b40d587070baa187c138802f0832001c64740d180da3642037c6d522be1ddc40a81451f5101b60d5806d00de035c0688291009a))) (q (q (ReplayFast.packedGroup 6 0x9c0d3802b2832378c6b8851b29cd069e62480270bda035c21e8cb5034e3ad42a7844521961fe40988e15037e02d415e81ae837f0f140e741a7989201041e3802701ae10f4221870124862df488b87fb0ff20a6c10c80fd04d209c47b58e1505ba0b6c78b8097016a04c40ae81bf0e8a0e148da81a7047214020d3c35d19a5005600a8217034d058634b8160842f185c12e80d7049a331462d82170a66146c6fb4217842e0f140ab8255804e3a6c22082690ff21ff470a876924464f3c0e7424d8c2e097462d80270c2e035c66282551d3609a412641a7834e37b2126c24d0881092674d82690499069e0d3828f0c2e035c14584410e860922145c43d18463ad2124ccb50082312430b87fd049a1da41248e3b1bd109fe967827e84ab146c6fa424d8ffa1da43fc8e15004e10f49118fd50536086416e896b05bd09269fa8d76842f009c08291e9232e31ea0d4ca5b06c2120423f8305062a4354a04409f8aee50cc1fe91a129322c4c8994015813e00541458bff17e2313c8ec8e150ff20934224401584ea035c2f388c5002a009c0d482171dce1bc44d78511049204c47bc424989e213d420f893107ae2c4a10bc43d069e2fd486541a98bce23140d88275078a085c378815713f60e241af8ee70ae215fc37881a91cda13cc18a9130842f10f475a802701ae432c22281310ff2385406b843d0a9e32d40e7c04115c247e200ac5e7118a40540d881cf042e095400a42178de240540d883c502ae08ec28881a909e1073e1248c430a42312a04fc275042e009c0e78291013e3b44724924f074a03ce0798180813f32cc6f0809f1a6d0a4613a83c50292493414d82911686471c55c429184ea0524926829b238e32ca0e7c35d04ea035c21e8e8f202a179c7d588c504ca008400d81d31fd6073c1a790cb0262282c2d68327203d085e13a8217188e2fc4a2c924e842f09d474781b1202a073c10b401588921fe43fe8e150ed200546268bed07ba306200ac01505222f94a0f8be2852308cc92f4217842e0922145c0d70ef609fe0298f1684ab314c6038521181d085e10b8c42849b146c6274249988a2fac60b80410b9d08ee22487fd0ed208ec8f78bee84773e04020943517c90426084823b177d09162f382831c72453c87e83928253243c24984d1025108fe21e86170c3e06b211dc1092982326a0fdc42d193504ee01e86550b0609fc0e688bf03f5042609d81090443001c5e14109827604220f7cf6b0f264ce48a1417583de2e2a084c109172e10f40ba82210c362f6c1fe8e3708ea3ee45d5852f192e2e8c25f815f19c64c9a110cb97085a10f45ee90071756325c3cb8ba283f3400c574828a82eb2e5c21e8fb917560cc475b4109822605d408441c78bf24812084cb8b087a02d40fc8a7f172e2f745d581430372185c30d861f17b62f841fe91fd176a457c3b887771c2a20540078bd708720f1c13a81c7054a0422007d41b001d06e6216939c82eb044c11081f9171629fc5ee861b0c3e2f6c5f081ef02ea06e45d1422187ee2e2a0fcc4d51716069c5ed83f70c4a308c5f041efa80a2f5a0efc477032906ae5678ccc818b05241e2827506ba06ac1bf86810189074600e83f8839f0d742f382350932099420f846f003e426a0e3c27505b60b842e191ad07ea4f8412640c58de617ac06241b9a2e21ddc40a8ace836f041444541b587fa50cc2bb8a490bb506c613c85e7007a160c32a88d5058e41da0bac17302e906be2ac864311ed06ae0a4931c834f18cc1fe9433231a15dc1478267002e3feca319048834730cc8038dc48277530409d41758a8a10e431e83fd099e46140ba850b091e123412686f91f16176c1da85d6831b00641f1413b827606320d0c271191506368a38bf282773ee409d416ba64e42e483f413ba5d2530463e400f8972003a093c13b0981042621c829b0546475401f83f3091e0b9206ac279138501b687f82830bce05ac1ae8265004207440e982a707320c8418783a526f61bb49fb861280d7192c2aa87b680cb0194036805920ae0a242058eaf0af615bc2e2806b0c91034e43081b680d70f2437583750a961d3c3498f1880b301ac02c80d300d901ae02c87f1187d0166035805900da042415f406b9b22016603680371d420354003806d20ae01ac08480650c2e19246b08db920ae0164420840481ab01b482b806b021201943248dcd03760514196406b80da00dc75080d500da1fc403581090485035603681090fe2019430b87f300d607bc00381a30a3620b2035c7f1187e364403690570fe201ac4508dd281a704243f8824280db0194144864b079203540ab86eb06ea01b406981a881ab069c0d080650c961fc430b80d50376049c0038c2b17ce2fdc21687cc81ab063419980d4831b1fc40d381a100da278c032864b0dd20f2430b8007185a30ac28d84b908f61f3421f8bf7026206320d3c1a100ca192c30b8647034e06ac858838b116600b402987f3000e360c28d90ca835701940d386470342185c199800707ee36020d3c0650c96191c37483c90512069c0ab80d306ea06a61418ee712621f541c441a780ca191c19981a100ca191c46580070fe2329c216872c8347001c56f92351ab50686032864b0342068c1ba88c71b5d068e032864703420ccc6d741a18fe230fc0d180650c8e06848588dd2834332bc0d083e919f2) (ReplayFast.packedGroup 6 0x33e0678015000e027c3118ca724de3582067c0cf002a0aa421e8108819f072c00a8007019d072e0f480e7802a0aa414240858396005404f826f004e02147b587fb0102039c31187e30885072e0408015013e09bc01380851ed61fec07380070c4610f40e58ef30a2d072e00a809f1d563dac3fd80070c46538c9b78db90e6e371a073c09f002a072ca0c80e68397005404f8eab1ed61fec31191af157a538c10b8cb481cf09bc311821b27d1027e00380e7013e2f0a073c00701ce027c6e240e7839e234400a8007013e30cc0e58007204a039c6b041cf839e40dc21e809f0761073e00a8007013e033e0678db88397370c0bacfcb194d033e0038d6109b6329a04fc09f019e2f7204fc17503f6005415481d12306033c0ba8fe9002a2e2c5da8bd725023dac3fd91b70c2e18ac11d809f0dce2f820a5c14b039d05d60e58015055205d40e8d1fb027505d68c180cf03a205d45e841d197a210f40e8801504ba149c13182a908720912131c01514c2297c2148a6684bb0ff421c918d002e0fcc246879d0aee179c141861283a3185c0e8823a84ab179c1328613003647fc1f3423b802a18a45ed421b8856278c8128d74819f0054154843d019e086c13e847d1c99086e067803b250e086c00a8cc51af2136c6f6421b8396033a0fdc2630029072e00a82a9087a00ec0e540cf819e316c00a80cf03f633147e58dfa84330aa4a1b82571181033e0fd80cf002a0aa409d821b03fa3fa410c8c510a3608ea10dc0411f9640bc6bb40cf83f6460c0678bf2843318a462b40cf887a005415480b7061604eca1b82571182192c0678fe90dce035c10c826904d62a946438e8f1262317c1ba8e8318dd086618593e8819f0054067826b1915033e7718f6b0ff60c2c9f484490a4e033a0fdc01503f6316ca0c90251af107f662484db183507ee15485e705060ff48c685772866006c773861325860994376839f21ba417c15341d18bce10e471c94332342132c8ff41af855210f430b862b001104760ab828f0de24c2476b88612401033e2168cb4802b00540678bbe81f315ec23f8118819f033c3cc80f882330ff458981fc82133be413e94ce819f005464d80cf002a042408c8d9e8213005461340cf802a326c00a80f9087a001c067811d035e04240e88f891b0d07460898fe9163229b41268d22835f50640738d86823b001c613811d2662086208ed4191b11033e21e8007016e033c6c48fe91b4d042660e8fe91849033e0fd8007087a17b46138109019e191c4338d89004e010403e84c30872109488b84430e02177413482710ff61fe414d8759249e3dac70a8ccf1e2e04747674109800e3624089821681f300540848d98802b005411080f90076042400a828d17a104ae0af8b2481f300545cb801502122f4407c842d17162f747f48bd70a363a6409880530992282a07cc113002a04245e880f9171610b40958bdb282a2eaa095c217175604ac5eb40f982262e2c0d78a7f17b6069c21680f9174506bea0c821714fe2f5c5da802f04e220a47fb8be11746052c0e7857b0a9606ba0e7c3fd154e0f7c92a83e30902006485140f9a38a46d200ac015021209dc7dc8d39285a32d200ece37007643d40a7932308a2444489f80f9003a155a0d3c3c5039d061e96a80df89121cca04bc28f0de2055c06f40158212044c00a80970422034400384c3087a061c6e28281202a29bc6b08dc31c46371a0c3c00704862cc40d38d61072a370c30d91ab255a061c14d87fb04561aa47cd8e930a7e11fc2ee85fa834f107407fd46f0ee9025e00a8109012e03fc65a8fe9198903fe0848015012e069c089821b004e10e47f482171bf62dac9158ad51a92217c07f81310cf635e207fc2731f2a085c26184391e4a14fc76e8ad504aa074442f819d1cde03fa10dc097043606c46f6421b812e10e40898ded1ae22d3413c90151c7237a48a78617248d061e0c391ae812f069c0898097196a086ca0c8cc10c3609749908c7c84bb2afc12642559f2a506401e84c308723c9412e81d084933b7456a421b82262afc645923f037e330204bc1a7087a044c04b82552832086c05a824904d23e54a0c803d098610e4792825d03a219dc0bd801d1c910746261843915aa0e3c24681d10de909760e68e051cde07dc16d836504bd0956013821b042e0924138922b1a31092621682c9151e351a10dc439098614fc76e8248812f069c04b8027072a00aca2640ff88723e6c4b384231dbe1aa42468ea70a1e15148734097834e2434020842d1ae210743b88e15012e488c1cb8271169640b48f28335043603fc7c141a7834e2fca126c43904932b54117c15710bd069e0d38041059608bca0c8c5724e24722117cc4902262a6460d84e9037e315a10bc43907fa2c4c0dfc3fd08722b5486683e107be006437a8f8a834f31247f48c5a802b00541218007194e001c6df81198a3604148fc40158212044c00a81bf034e046465e80d7042e465c63e4217804e035c55f916b0a361fec74d8f6b04d208bc78b4119837e069c10b80270a1209c46ba9419023237ca10bc02701ae0924a2686170c3e0104a6982171a9903ce7688e49054a03ca124c0d7078a055c10c86170a36095210cc0272899085e013916b0a3609220e7c275168506fe5f980d70082314428d9422835f1b6c27884ef0dbe2bb20d3c0d71892)) (q (ReplayFast.packedGroup 6 0x2c0018025008a01840098d4880c300540098cc51bea038ca3b401387fe3abc2bf85710f024b0402681610a4a415c01b827900c2004c336939913563b2c16282d701aa1b0438b4045802a027c00580030666316a015c3330029008600a800b000600841998dec80430054005800300420ccc6a44021802a0ccc00580030042331401580e704d252d2015c00b000633142168021209635e2010c439002a027c01283ff009a05841658bf3181a316c292809925fa515c600400b802a0ffc0268161006e10f402c94bd047a02ac7d78f9d063e0c7408d8ffd1c0a52541f240038016035c05d85ed087a000c11f86d1088a1fec77a80210172366421e85ed019e06b400a83ff1c6e11d455a8d9e8043005421e806a8007005402683ff087a027c001802b004235c2015c0030016378c69c8cb502ce148c5a58015013e312448680d7009a0ffc02a915f005e09c43b887770832385477b861b0056011483e91b9049e003476580fd204e06642b482030f55008605090868007005404f800b07fe013421e8003210e028400a4003804a0084001800fa80a3502001c085001e09c46ba8d770c36000a007c14325161f1c3b887770c3620546f9800f198102162978143002a01341ff824f1d9603f40428271034235d484584b9000600040e34085802a0ffc026824f1d9603f4813856901ae14bc0a1816125161f1c9b287710eee185c3668e151c223bdc40a8195033605741d580851fea038e23a92c0810b32f412582751a060b74269835d054a0a8c8d88edb0701008600a809f01ae17b41ff89e518a22fcc6068167010a519c62b861b088a1fe470a91b9053600849f740a1850e090401b81cd067e3c1204fc3ff0142394436c8e36810b14bc06b801507fe01343e4824f01423b2c6288bf301fa059c0a081950f421e7c77b8ef5001e4552010c1d32879004e10990551ff9002e05d800b1b3204dc0058d39002a14d465a8025010a312405d8d9907fe013421c83f3091a123c2428ec902c235c48af802f04e21dd420c93870fee185c0158def0b26093c1e08ecb01fa027c2ed8f8b0df21b843a6400b816e038c0108015004a002c63e8d1922be00bc13885270eee106431688150c2e186c6a68d47049e04240d5400b81c6008400a8025009a0ffc297811904e2322c0dc86170c3e186c6be8d77049e04247658cd901fa004c005905c8233038c0108439002a01341ff803725161f1c3ba861b0f16046492b8d77004600bc4f6411980424a2c3bb8ef70eea1fdc3e3861b0c3e14bc0a1801507fe013405d824f1d9603f40ca819b07220ffc0268ecb01fa10e41f9848508f626cc0bf84b081c700541ff804d08720fcc2478025010a00dc21e813701c5027e34c92c108ea12c2010c015004a021401b82cb013e2fcc60681550042005401280850176309c04f8c0d17e60b2c1ff804d0c2e187c30d8c5d18ae093c76580fd023204261ff804d1d960584266843907e61234247810f0d4a176c2bd8f8b1e460d8c37c86e10d95008660d8015009a111419881091006300401087a7099e0d74096812f02622d120aac015004a021405d8c27026f0a1c07341199802057c25f813703bd042622287fb0f123a5c01140e7802a0ffc026843907e6123c7648025010a10f4120908701ce15742be93d90b2d039e1ff804d08720fcc2468161006e0f9408a8cfe81c702e475840bb8176188c15485ed002a10f407180b900d71f24323806b0e0e06b2071c0bb01ae188c15485ed002a0ffc21e8e511c6e15a423a80cf035a1c1c29c855501c632d46f18d3902ce1a844cc40e3906a1b544e782690ff6419c77a949c819f00541ff8e371ca2013421e864701c616ec76589ab273102ee15480b7804a005421e80850172005401b83ff0872013487b83f2813f149c29a8c04810b0ffc026843907e6123476481611ca238dc2ae8683242900560428221013e00540428a7f14fa146c2938bd7049a2f4204fc0b7002b005405d809f04de216c00a809f0c463b9205dc0cf171e0054154843d0175033e0428b8a816f4e94042c015000e021405b8175023102de0848085802a0464114809f0b52046400a8229013e188c04280cf13c61ef2042c015087a033c15480b7013e188c2f680850c8e046411488c1117e233412d8aab01ce10e40e6815504d219841568e6126b2235c2f48343141e381424682d882ab005404f8623019e10f415480b70bda021432387b081cf10f40678015055202dc07341198232027c00a802704de0214311938119810466067808518ad039e042809f0bda188c3238218817702eca2540cf819e07a407380cf802a0aa421e8085013e17b4323862308fa0862042c0cf010a090ca0c80cf010a027c00a862317e649bc60d410b89020462067c0cf02160ff48818e511c6e15a40e780d7039606dc0aa906704d2146c00a809f234600a43fd87fd0f521da40e8821f220907468f78c8a836f072c00a82a9087a02ec0868e5709ce146c0db41cf87fa042c5c78015055210f42fb41cb81ae005404f862308861ff43b48cbd1fb235d2085c10b2832072a085c43d0216005415480b70396021404f8623039e10e41fe8b1311ce0a240df41cf802a07f45f9410b971e00ec0e583fd07c615bc21c83e1002a027c31182a9087a02ec012810b0e120fc42dd88e683970214084c0071866) (ReplayFast.packedGroup 6 0xca022c0450a0d06b69c494ba835715249ca8b33073a07020d1c1a71d3d000e0018dda8343000c6eb419d80062b4a0cbc003187d05fe0018c3c82eb000c698415580062cf20a3c003167d04de0018d908257000c61b41238006374a08dc003179104660018dcc8213000c6ee40f1800633e2077c00319e903ae0018ce681cf000c6d740e1800635a206bc003195d033e21a94ef007601441fd92090d06495c23f80fb0926033ca6d92851995016692992c1204e048c2ae805929110356144854901aa06745ae40d585123bbc56a87352155034e05680e10a92140ca2884092566238c47084a30942221437d88e881a3147447140cf8872130c21240cda8a633b205dd4ef00a200ec90480b7a92a1f6a042c4c90c0e2cb2022cb330a0900ce261853b086e3b740ab8b5c80570dac35a81f6804b0f3c895875304490086a098e491da20a8c4258ac705e900562648014803b1a7425984fb0e6100560a784f08017057c9b5400788f6103a001c015087a002c032801d20ae02dc1158003000e36241a593208007007405b8015000600dca2d8242803b10f400a800b00ca008400380250cca00741158d89265e4c82012c00b0042001c040843d002a0194015921d0ad2209c21e801500ca08ac6c48dc5005a4d743118535027e286c20988328043000c0109285003a090a010c003002a00dc01283e928e24a1c0104025802a000c01b8007250e30ca00ec003002a199421e800b00ca009401b83ff009a231c96090270db203440b0847f03e2048c05c87e125064e6400e81f48057020400a80070176033a010c59f087a0054005806501720332005c0150006002c05b90e1004208ac00380d28043005411e80ab03620182005c015010a001c06b80d501ae005401b8003010a001c11e80cf081648741f0847508fe002c0108cc518fa329c55f8c8b22be04fc29a88c71f1600bc081877528d61e2c0ae907f01b631ac05f940e804300540018037010a001c06b80cf243a102c1f0847f047a002c075804d02c23e2c127948901fa11d4016802b1a9214d4010946b01ce3432015c003010a005401b800701ae033c20583e108ea002c11e80eb009a198c127948901fa487423f81611f1600cc016856f04e24e1c0778617008a3534010802b1a2103be8af8f6b0ff609c400a840b009a05840018419236e14d40df8d40806700b42168d191af204fc29a80212196336430f80331af903ae0018015006e102c1f0847f08ea48741158b31005a3e2c29a8103004251ac67880e782ba054477d400b8006005401b828d010a001c06b80cf08160f8423f8475243a15bc11e8bf3181a30cc54c80cd183601341498f8b020600c4331802118020544005836105a60e0a06bc015006e000c1468085000e167c05d824101a208ac069cca7298e30ca042c015047a000c00380d701a6199404240d3815600dc067840b0f920f8403c8b3101a5035e0038015006e000c146859f010a02ea06ac6650482370c068d2c1204e52242ba80588177167c00a94710175033ea388dc2819b30cc3e48c5681773714619923f1ac1018614786f1078a055c1c48061062a194c1824061851e1bc41e289fb02ae0e240d480970902018205bc5ed2306005482b8003006e10f41ff804d118e4b048138781201a0584899847f0ae24ae4371809f00ca02e400e80592912048c9cc83010235027e81385710f024b0482b80ab00b2522416b82cf0c2101661ff803700b203ac95480f10622165c08d401d88721afc1e884250d92007204cc0fd1f65021600a82410156000c21e806b82ae0f1407493770c86152c9fc873715061c2a030c3c502ae4c2474e886127d60c1202cd257221e2542022d027258211fc1ff804d02c23e2c36f80370cca198c2b78481078e1b742de893f0b42139c10740338dbe0f1c0a8826080570a4c13a800a804341fc0a3812a801705441b083868007000c108800b0042001c21e801500b217b4001914703450086005800301a2000c0f2822b002a415c2168007004200ac6c4834b019a1c8c3c2402b8456001c00a9057004230cc6e1842d0056358401780ef0c4a179c4628dc6805708ac003801520ae00846198143085a079493181f88043001c00a90e100663624678834b0661004e147823506ba436426882548017000c005822b002a10f402c80ab000e329c6e280131f6e30ca009c007002a004c6b082a11b86186c1fb4013885a001c00a802f22be09c431687711b8e3854009923f1b85004ea5e8fd32745002e0058003000e36246538dc50c4610b41988cf101264c0c619400b800600540038ca71b8a002c8608c328017000c00380150372185c30d861f1b86371c205824f002635848af802f0ee21dd413a8e150f16002a009c57d082e004c2eb400b80164e9a009cebb292a381a005c29b295a4752001c02b00c2004c0058015087a000c040877c800700540228003258211d43c090570016004c0108037087a02e46928d411a8e18a4525836c8007002c0018d48808b011400a92c108ea1e0482b800b0026008421e80b900d605040428a751b3d021606b830b0c52065c6f9406b81ae00542978037088a1fec77a932702820db41c68d02808b002c00980210006369c62d81af198a0cc40498d0c8043002c05b8013802a0084005802500260114030c00b000637b2022c021002a)))) (q (q (q (ReplayFast.packedGroup 6 0x434081815b0016008667e90c917a1002e09f852b0042002c48c809d280a1ddc01a847b102a150415c42c599fa2f4409a80271ea6020a160d2bd17450afe5d18cd907ba342215cd0f31a2100d65eb8de31a06041c295800a8037006c008840905724b7c02c80211d66093c3b880350406367c9c48d88806b366405780348573004420481130462093c14d82b928ce517c0c78d9e8573140c23f93250d06044c06c856f163e367c33684370a761afc9b8429b91e206e46cc42318022140c23a93250ad21354295814328ee23c40dc8d571b3e09c41a282c126c9006e00882310035093636a86008463044c010909f17a23acc127877117ae00f41fd9389178500f621b8a7f007a0e8a00dc1130022006c84f8bbe8037040c00d818f033b35c40ce8bd083df0fec8f28bc327122f5a07dce79010d03d609f90c517a1006e08184d50a56050c04e877707aa3bdc0ca815d0036079c07d843728be133c1ae90cd1d8604bc07a83a683cf40845eb40fb86ba09d407d401b89aa006a050d44317ad006e1ae8275003502768af8bb5228a35c2008c00300220ae404e81370142067e01682bc813b004415c809d026e3acc3b880a1023238543f2814701ce3864451829b090a067a04ec011004307540a1852b02063acc23d89b30eee3bdc40a819b032a43cc26f832b05e605943e14011826e0ae4008802d057a03840788eb30eea4b043c581e680230ae4010801128e2039c08c8eb30ee2385404e40118572008402a9471005a450c3bb88150eea1fdc3c587710fca050c29581a101c2039c081847b01b60014138856d21e612d400882fd1f4e08c43d54021849a00842058037005a03840738119020604fc759827105c61dd40ae83e10f1611d406d81512291008601081188017057c0f787a100150af6078907901cd0ae684f811a852f3cbc05f852b032a0dbc3ad4039883a3db41ee402b8072419414b8ea50caa0734015400188f6050408190db00020a9215bc03b259a53bc05d92090afe19ac2414279814609e2158c0cf01750a96081930c83fb18c482b8407044a07ec2bb80b3086a52640fe8463292a154c3a083028547040c73b926a838f00dc97b81c7016d0a769ed82a7052b0c7c99e40ef82be03ba139c03d0b060ba2132c63b2771093e09f8eb302ce1ddc77b9260842b0fec246829c833f11cc354418f82a2392407980cb81961c62079c0f3282503ee21a83fb24ae03ec10a91628037067c00c801b031d067e20383db07c215bc2bd8267090611b49bd40fb886a0fec02892091626495c1f180fb08d21a0c14a40778c82067a01ac24128fa01dc01a827311f219a2050c241014252220dcc24f015e3e740dc424d8a56050c016914308f6466c3ba8777096e05863c58ef70a56040c7978195017e537a026c02d20f10086154811328e20ffc026824f042e05840104221844210dc126409f8552044c96083ff009a409c23f816121aa1b8c04f421584ca085412f40b787f6482405b83e2853f4b7c01e843507f6084c9048b1315a90a763f08f60852b3c8c4d84293852224dc4a08455111d0a4630b937308a6115c445428d886e4332145c437133e4182143d2df04a6084a101c0af048200d410142859fe63f32140c0a7201109f60a9916684f3394c478426386a23d320dec47b05e242e426f416f82de06f2036c58100d9018e1e9806284c300a489640078a56001a004c2a900110976268873c83671a240d9425b885e3352124c4c30491095635f86f281ef00f407b41c38a9a19048004183807a514c07bc409264a140c2c28241016201dca4083c507763ebc32f82671d4615247248183038103a607480ab11fa0f141438241039a4e5c07b824101560a8c1528fbb1c263ebc1e581c3247215149c84253a5be00f41fd805124123d84246858509050096058854d0c82009211fc5290daa08fa03cc173099e01e2126c4090c7202bc1108463084223142a9424b8c6a4ada122c6350fd106d62c98ff9036a0c4c12942438a9a3c7211fc4bf05e242e426b423d828a460211dc48903c907c613883ea83a3051410040dfa5aa11ec082851301bd01e68c281f10a15010e06684090a0600dc478937d00f20bac31f824f05a2010a0d4c5492405067613891e481b3093c206863f039602bc03b846303a215249ed409782ae0a3c1e286f107120be41c281a900a6001406c84750186067404b40618156018211ac0370812262c32e8fae812302a404840e5830a057c0998911125a244a00ac14f2862101c71b847f00760f6c2b78e331f1649ec1b08015263e14ec563830501c903be0b380ee8457147ca0e4225a0ae101c059922884431024588421b8c7e02bc206845e843318d47a34213886a0fec7b0803d00a248242ba846909260c8c2cb91ac84230d042e58f04841f151c9f84203881201dca3e88fd0cd107f631884072452118c2bb81fb09ca5262085d3af051210d408541fb880e502a0fcc53b07f6536490c810d05ae249a0fbc64105cd07d649990bb124107c68738af483d34e243b2907483cb28642268a1683bf2d6428141d38a7611420e8cb35069a4c1a0e7c64129150276768809d2825027e292809e839702bc31f8b3a838f101c9928ced24a614ec2dd94d88373101c12780af0c7e4bfc03b804b00924ef459a41b78512042e8b2847f021506be2a494d90512) (ReplayFast.packedGroup 6 0x2a6375854709ea02a423a8d0308ce2f5a096c3af0322248c2a3812b8266344205cc0930029026e261853b086e011401e90411d01005604d80150756002400582a9020604ac62d8b691a1a00b483c83091b8a37d41fd80b901664862095c09b0196040c00a83ab0012002c154812b086e130c0e4817b0166053c0bf8e8c81370054004800b0552083c47d809b041e05442649429086e14eca2f81d31ebe3b7402286ef06d211a47408b17025a0fec2af818c813723ec5518ed0802b002400582a9002a316c5b4802d0206026c686815f20f237141fd80b9021a02cc43c921902f902e60e380588137040c62d813f041e02e41d78e00802b005409a800b09aa00241548103032610dc261817b039202cc0ed826f1d6600b43b887751c2a1e2c0b0815f057220c483f809b083611d415a934283b7002421b84c302f6053a0e4c10308c2185c0e4826f1d6600b418387750f16076c0af883120fe106c23a934283b751445d141c998024324a288b8a8327032c081800b075a0ebc00482a902fa043c0c980b3033209bc12782e319da36fa0ccc0cb020630041158c5083270aa443c8897053a229c15688a506ee0dbc1be88a9115611e445b4135802a002400582a90206032c0958437098605ec09a80b3029e3acc0bfc7771dee064c0af816195c6077a0a7ca9503bd04d629d84c3086e220c2309219084a043419b840d08063a9c5838abb215504ae065810f03261e843cf8f6b1d1a30044278c50821f057c0b38d02819704fc0998c00802b00240059429099205440818015075e083c62e8b73049e3acc0168df90eea10dc29d8f5f28be074c3c5804508ea19fc35e84690cda04fc15480cb0166036c01b9325092a02fc7c740cb82a20aa443b8f03053a043c44d83490d1900560a894290012002c1548103017204fc54c80cb0166005429d81d30dd6317429b86211402218c58340158012314428f816703321e7c70a90fb186610d400a40cb82a250a44418f03021e3b4472480cb158d02e60a882a9113e2454059806912bd002605c8799032e00241d5800b02063acc09f87771dee47cc0c9810902be053c078400980160aa405c80090c9204241d78e7b02c2235a05cc119017203be12c80f08173046404980030016065c13781350246133c09540098dd6002405c8159222102e60a780f10006002c1548197017209bc5fc80e701e243243c0811a8013053c26a870700160aa409180090a3e03bc0b0cd4b0171053e37581512222048c1278093032d03be38380ef02fa22c43a387450e921cec45a88b7115a22e433783ad0d6104d61ea928a813b09bc3ba8777013a21f2095c141005a3a343ba81610eed04a614482d507f6536a027c61d052500f629d84c31e5a49ca01ac3af0daa4ca200ac40325ee013c48790e50251002e01e800b006a04ac5df8b1f026e2c7401490c919ca053c00a8d9f0a76517c7af847f21de157ca7781e91b1100560958bbf219233940148b1f026e42b46c480cf28320052095c1371efa028c090813119ca481c6c49451103a367a054c51f02ce248a01ac0a9001700f413b803d001604ac0cb8035171604340148197006a2e2c083853b086e41d43b2938918660fec49a81f70a6e3172095cc5102ce040c09581c9171504ae62881970a06102467692b3186612240fa8871132100f601e8d99007a04dc01e812b026a028c3c08f7d02fe367c6c49479029a33920bfc503264a1a0c24184750ad2028c204808f04d23df40988437133e3cc422f85dd0a82185c6d48da70bfa3afc8794135807a04ac5df90c901263392095c03d0153002c613403d801600f40548135218204aa09ace25189102a601e800b015204d4860817e826b389462d40a9807a4304005803d015204d2003c8a321be001a0e5d08921f504d600581968153389405781b90f024c942048c5718663fbc628843708be19043978c5d0daa1a74517808d8d7e19f201ec03d0006525c01e800b18b500f601e800b292e3124295808d17160104083810d028211ec2338c0128be17740548c5724b60a4414987670ed6186477a880918ba137c0eb8541078e4dfa054c02902824b7c1a28c1b18ba1b548798817102620e43b4878b00ae00140ee81db0c01023609a8c4917a2378c054803b011a431209ad497017b314470d8b8a807b002c08d8197023214ac0838aad0f4a03c2008c02d027e0a92005c00b0022369a00dd2f7042a1052008c00b0022006c01e80af017a3714a28905b1be902f605781cb118500f600d800b002200f45ee8dc5020e009c83190751e6e37d201ec01b002210d400583fb021a02f40fb8bdd1c02009c29b9063126a14ec6fa401b8016004401e801b015e37ec6f68503081214ac23a94771bea238c2a094c91c0102763c58ef7052d00f600881b90037002c5ee94431bd9002e00d80110016140c23a803d25be0164081802d040633943c38d88807b0044005850308ea08c414d8103005a3acc12787750f1641fc6728d03006b02bca28400b822600440058103049e027401a80fb026a057c15c8fdf17ae00f401683fb20f22f0a07dd0730581027667290c9177d00d61278035086e027409a815f05723f7c5da8eb304e21dc407d81ef0a6e07dc5f042b9882220f204ec24f006a336475982710ee21dd40f7876929b618fc15f40359a0643245eb400b8102)) (q (ReplayFast.packedGroup 6 0x3034013804102ea004469493891ee5004600080091756002c57f8175020a07e4113829f1a31002e0008c0d00122eac01381751a82002c05980111a8e04143b7810b1a5100460008c0d001634946a0843300122eac0138229232205747688232801700046a08c0d00122eac0ba8aff1c1e063c6664009800205d457f8b0303be000460681751a82002469284090a0633b49598d29091200b400088f310aa274c3f38f6b242e0a0c6a44009800205d405780d91a8e1024281805908ea34a442a87eb1012109c0e78d4c800f010413f4001800e002400a81310016007c0868103006a004414c82b7000210dc01d82d5200a526c010852b04b22b945d18ce51a1233c47b7807f05221d94688914f276500060878001025643140e58dbe803f002c003800900220a6404780688023002c0ac801480170054003800902b61bc40058035002210dc2618045215605ec1ec8425025244ca008c007002a04c4005803502060434004815b0de205f40878879016618e49138423009a007c0088e95039501361fd8920806b03c4864811a80170024003801502b6415c00593250812140c02c847508fe138c008843729b605ec1449060802306640088d03009a36fa005c007002a056c00481970016067a00ac00920d6017c00380cb006a0054162825901f5017e00380cb006a01a4004833320ae4c9420487290a06165403384371f462c4497280cb0206245c9ed805f1c4216cc6d1406981de046201ac0690206043401a8009000e4b4c0be810f122101a601a8009000e4c9420480690196019a034c1d30c16536a033c00702fa043c4a34035800e00240cb80cb020600b415e800b2105005660082591891001e004821d000d00065eb800117a1001e0038009006a019ca30801480cf065c08d94430231013e8108118806b005400492d30069011690c94db0c7202ca01ac007020604340cb80b5027e054443b4015800e00d40228103002a04fc00f8047211a079c6f14015800e00d400a800900ce0144a3d804e80cf002457b81fd06f6154a027c3fb086a2c4c02880b7002e0fd4027842309a243644d8919f064652542cb404f886a0fec02880b7002e0fd44878b1329e217942f1856306460c4418e87050926060432c84690ca204bc356919f06ce0dc4302874d0aa6116a022c0bd189100d60038009021a040c00a8eff27e6113c2258884803f2f0c6df8f2b20c500560cb811b256a048a003c009002a007c26792d120ae02940a38155032e068408c8cdf01ce050c295810322e2469400381cb0ee21dd425e84bb091605943f287f71f4e075c2c6858b0365007e00a801f00120884036401f832e048c08c8fef28ee038c07340159d1e0022005c09f0ef9002600a801f008a0024005810300d2019c03a8f75004214ac23d82591a1a00d46888345009e342203ac009002a007c0228f750219019e0348103008a0024005817d021e04ac033810d10f2248c22c892512220654045879f123a385415d82af103602545d14069828204cc67e40678256040c0048f7d240e04c40e580f4808b1cac0ad800900160aa408180e5008a017c204891680bf10dc154872b02b6039419b93250a061024341811518da120c234850f0a0e150414a86fe808b002c154872b02b6040c072800902fa043c0958897122225240e5806900be019c14e844f08b203d41f98a070135007e049807501420054004800b0552040c05c809d0756007c05980e506e621f4022852b08f6222c0cd85410f423dac8b88c5b006a3172022cded04de312200fc2a9264a140c20480450d06099c1b3837309062b742368e7504120e6c0bb83990652097c1a1801f1d95027600a80b9020601d405084cf0012002c15480a90166039444183af018e14ac445854117c231747008029013a4512063cded18922f446f7826f00b60d146f440a98172040c26782a9264a140c204945f022a1a0c241835d08da11a4104812f25ee05740bc82a7047223c41a28a9f0a22072c6dc80c718663d546e24075814202a400582a9053a4f6c08680fd099e005400480b9264a140c204945f0d06099ca4a811509060d7411c866b08da11a403a812f25ee0d140ae817902ee167416886f3153e094437f85d90a2211640e580dd018f150427f92f71b8d02a618d9291018e39d2050c093002a04ac004800b0552040c05c80a901420d9c0968117016633b4992850301ea1a0c0e5848302ba13443ec4117911622042a9873f0e0e1f5c44a40a1802a002c05c81030256002415480a1016633b499285030d06099ca4a84830cd611b407a81cb02ba0d749bd40f59b7e00046dc40a18016002400a812d0152040c44183af075a03d408a8135022e21e40b38c510142378a08bc117024a455c44088950d6e1a2c1aa41358812221207ac1030a06221c23d8de301ea3122096c0150012043443893250a061a0c24184d108da4f42095c51f0a56378a054c015001602e408182a9015203960599080817304fc0a08c48815300540228008813726043478167027e3142022d3250a061a0c241835d0c9d0056004801502b23df405c80a9086e130c29d81d31ebe05ec37586e5008a11a404d803b019e53bc0948f8a815302e4004801502b23df40868103250a002c154817d021e21e4488812d123e02a411b891b025614dc4918459124a188415980e51a19) (ReplayFast.packedGroup 6 0xbe0009491050e0672012d40503cd008600080b117b62f5c0108bc310aa122453287eb1746202401281d117a1009605885491dae083c07e84b317c10086a48828717a2091c5da401f801e2e2c001801f184e00a408280410002009496f8c1b043e015c3b387651dea1e2470a8021189211ec1788c011e22314496c8ab51866317421a8242804b04140008c5704523dbc3b2876b1c2a1f944048021189211ec11693e718023174788835d0a9a3144035825d0a260fec0288e03126900860208a95153200040ab8b5d18a2497c80b820c803f000c00080b1001e007c203863f24ca4df40d493af018a01fa00fc001078a02c45c58c57003e312423d802118a24adc2a183590c82300411f8c5c804311ec5c58c570002041454a81270042300462e814904ea009200fc3c501622e2c584854902ae30cc0e281c101da04441a6801f18a2130c7af84370e6e06ac23f803c803f0c3c2a484f725aa3a7c0e187eb229a31744048475084d000e0078003032e046c00f8009026d007e0cb800f0236013c02081470002069c13f400f801e007c28184750002514c0178c5b1bda37d40168145050900be00f8503264a1a0c007848308d619ac08a8267005e15a400080ad0812514c0668037008623c4a4380710de60c3c1de8171060a01fc1ab838104d22f343bc88390116378c6cf8fdb1bf1022ea038ff719f901fe6198c51189251e46004043803e140c9928683001e120c236866b04ce00bc00080ad081200dc787807f0a9a010c22e407f8a064c9434192df000202b42048f0f090611b43358267006e191422f80438842073491d827b004629647c3402f8002007c00782a90226514c07b8042801f000400f9453081200bc6fa807f0a9202b406c937d1bf64a340078e00805f00bc03f408781a6000203fc001003e02b4204854908c60a24022945302ae058c322886316e603445ad402f803e000420480cd28a6140c959854926fa02b406c928d2376118c1448617008a107c23a93250ad20f140ab81c1272a1b34017823510c22c6c1d0837f04d2180c41b883b0fee3a245e68c3318a2315c2138c5c80d730cc42a8c50805f02b4204854908c60a240c1401f832e01ac070802f000609c400f811900023eb43b887750eee38443c58815010e01fc078408788f6051403284bf01864f1c7f084d901b604240ae8511013101fe03283c5280e048c05583590376144408486d500b101ae00080651f42039c00f8119028a08040918065054205540a3803701d1007e001806b01c200040ab806504e202ac3c08155028e069c13a8223003e014c4aa81a1024615b411783d712ad01ae000806504821994055806a80eb2f0c5d1820517ad01a613780530daa14a404387790eee20e440a8fb10bfd019e34e8229136e0f3449c405f81624ada02cc14508f638f47d6404d827a1b544814045815a3c3201dd2e51c82467a01ac13d005a11ec7d680c30ee21dd43bb87e50f1620541554021956a3efc9f3401f803e4eac5e6401f9fee2154075400f8a3a3dea005c1d910a9002601380ff242d0006000800b02ea003c606949b1a8e4014692801f175608a40048d39056e34a479392d9009a1d9c3b28d410c4e1e2421b8d4d05e21504748401f8002002c0ba801f001f00040078bab008200243b98d38801f00040048d3900162bfc5818175264a179c145800e803f4bd4606400b8002007c5d5800b1a8e05d496f8d190012008460680351a4a087c0208d39020a07ac3b3878905e21d82010c001003e2eac0058d4702ea4b7c68c8d49083a1dd43c587690ef220e41388041001234e4082847b2926501c4d982f103d634a46a081dd199a0d149798d4d0bba093200fc00102ea002c6a3803b181a3f7404780a31efa002428184071a9234e400f863b004100ee0008d490016351c0ba92df1a3200240dc8d2504da4c942b48d39005e485c3bc88391fb635341a294071a8100866a6837d11d5002e0008d490012167c00580210076349430e80451a5201360008bab0082002469c8175021a041496c8f81052635043b387650a2210dc3c4884905e22672022caff017605d201dc001001600d6a4b8174804300040ba800b0b3e002413c400b8002352460680211a4a002c0088baa801700046a48c0d0042349430e88f302ea167c0048d3915fe2c0c99284090a0600d4694800b0076109421b8d412566144c11d403b800205d499285030d0600243dd400b8d0600dca278f23039a09ec47e8469042219a40054035800201640ba4021800230340048d39004240845d54021800205d40048d39264a102428180af0f02007c320872f1a9a14a434e86d5143e28bc226808c803f0004694804708ea002469c817500fa117c23184370a22350495984b90912215412d81e50fce17c43c74015920228ba008c0271d5608a42d7400b93a624ac25289d880130004004817516062bfc00584370022101c56a8e36802300040048175001610dca478bab020a00446928d47019e00547b74011812205d2005c0011a82002401d8aff02ea002c5d5810500521dbc69494ef086a482407c82b0801700040ba800902423df49038ccd02621e446944009800205d4004800b0022351c20392192876536a008c00b000230340048bab008205d400880b31a4a486411483fb1da6005679b8d28802300040048bab0016))) (q (q (ReplayFast.packedGroup 6 0x7c0078020803f00240018639000202c49738b470022006400540118012000c00885770bce0a0c7184017a59a005c96f84070c6207ec82b843515ee0fd41f98e5b0a8606d2008c01f0016000c0048011177e00bc5e18431008e179c09d8bb504d600f45e88025086e517c71c8ba3096e00d201ec01f0022000c017800925a601b403a402f977e2f6c001800900020fec21a903704ae163c01780398c6a153422d402f87f62f6c5f0803b29e900460048409000202b4001824528a600446fc928f0d3a37ca008c00b0012000c3948001019a514c20480ad048a140c959928d005e00440e88d891ac212bc6df402f810e002200fc00f0012000c31c800101624b9c5a3800b003e2f5c5e1848911461f9c77a8021047a2f42010c0b10a92047200fc0010012102401b82a90226000c31c81a90a06099c009cfab1f5d00466f18db91bd207846f7400f8362000a005c00300120004140801100aa00240018001001e02c40058c1b25be04ea005c0090002003c0588c270016004408280290082000c10f80570ece1e24178806d1801003e005847b0022041426a80410012000c000800f002630cc96c8f8118a21d9c21b854304961e2403c82f11801004e613805507f60a1c5b094372075003e31c8b4725ce31446198513030d002e00880410012000c000800b014e02c4624800f18664b647c08f3718a1003e0828549184e01541fd843515ee40dc72d8c57286e095c31a892718ba00ec9888066801700040058e59001d002e001800900023124a488c3300164b64008c0010012000c00882811715004600080090026000c06684090a06514c82b824525664b943f88c3300223142009c0a7015a2e2a008cc570912047c62e400f8012000c00082811891002e9698c508013000c00080c900160464004811b2042065a005c0090236041401480410006002c09b800f01c2087c02b876729a23dac0cb826b011201b4029400f801609cc001400b8006002408d8105005205540a380011f0a065c70f80e12782025c0d0878d0ed60f72004c0030002019487081970012046423d800b01e212fc2f388c5021214a48cd400b80ca05540a38012801300040328155028e000c19c80608007000c5c780008007003c0048c5b17ba00446e28003292637b2001c00f00122f740088dc5001601040d680028023002462d80111bda003c8108bdc80230024001800b07f62da45b581bf0012000c000800b24ca02c42a194d9086e2dac06a8644801700240078bdd1bea002c96c8dc4801700246fa8c5b00160044a028dec80230024001843507f6003c5ee8b6916d6316c0008e5b22ca383c240847f1a1a3c8c976400b801237d42198c5b001e2f740138003000237ec10980511af2243c113919102ba05a46868f77204237b2004c0030002007c0058407002210dc2a183451e760084013803900f200bc0048d991b520134672402f80220004017822e8073007c01080410006000400885430016101ca6c86171e760d1496f916508ea00bc01c8eab0eea1da41378027020a015c10f8d7107d635f201ccd571b3207c46d4402f8006000400885430016101ca6c8289086e0922010c0030016101c00080110a863ceca6c8345086e007c0078be1177e00840d7807900d22f42010d2df176a09c41a28be10512185c8b28475042e0fac5e840118006002c96f801f002201040108039005e010496f80431d561dc470a87e5007a0574027902f1ae9013e96a91d91da233c2017c04125be00bc01cc027020a00e475587750ed2015c10f8d75280a35c201cc1ff1b3d00be0008435080e06dc72d4021880e0004058863f03524ebc00cc04f292650146df40118006002c96f801f001e2f5c5da8011177e457c3b887e5003221545e14019a5be2ed48af8779107209c4000843504862f843108a7f14fa00047fb940517462f440a582fb25d9004600f800300164b7c0078bb504e22f5c20380010c7e06a4a038bd08017007c001800f0002008400584370a86006401780110012368a008c04100020044810827f1b322a0c03c402f8032000c000800f003e0084005854307f6536432280010016150c1fd94d9086e2c4c9328027008200bc6d18eab020a1dd43b480570e3a0354143402f800200bc39b82868033003c001801f0042002c5df80191786011c218826f0002150c21b8e8d0ee221249c484b7099e2f4401a8ba2803300840078bbf003e000c000800b0a860feca6c86450e0e01445ed861d04de29f40c28e8d0ef220e43df87ad0e6e094c05b8bb50e3a00642b68e0d0586180c0f1841b06560d4c98a8f591745002e00580390012010e6c492d91b3d00e60058041042600bc6d18d771d561c743ba87691fad00be00880391aad002e5df8bdb17ae09bc30e802f00162f0a017cbd717b6084c5da8e0d1fee00942ee8ba313de2f42010c01f00060004058802124ca4adc320802f0082000421b83fb0a8601e413f402f8002008400180b124ca0fec95b86410552044c00f800f00fa2f0c218926507f62f0c1e984370a8601e45d18be1256e185c0198bd108f64f1c36a8529097e0fac407913b04e238442ee8bb504c63aa2010c01f0006003c00080b1005a00840208105004a00bc13f8f810ece1d947b58e15010604c401e815d0086013e6f192d91b71010e2a484c902dd00f692f90fb1b7d) (ReplayFast.packedGroup 6 0x120c236866b19da099c23a8037010a00847e6802500e201ec0169407013a0294134826f0bba073491d928900d238740114025803e3dd40034021803e04c40a2801d9efa01c200cc019003a007c003806500d633b42818409010a4acc21784890a3e13f403f812100e204fc50b84e712c5006600f8019000e0334042401987d2007c00e800700d6140c959801f000e102400c8617091201140f2851d02c6019a00ec01f086e14ec2618edd000e1024a6d828903bd003634e86270079002e00b817500f20d140234007811e002c038800d00c200a423d8105003a054c0a68065000e01fa00ec00b00e2007c00e800b00e200340308ef900860084049807e803b1ecc032400d80161e64038400b811e0034034801d00ca041c0058061004e007c759810d0ee21dd470887690f96021421a83fb03ee019c29b8291003e0fec03294db00d643ac079807e803b005c00f800d001601840348549016200d41e28ed702ae070407681a30221002e0068069011e002c029801d00ca005c035802501be0212012c01700d6144c00f80b100a60fec039937d0426019c0378042803b007c01390af010a10d41fd847b22861ddc40a8143003e43cc142806700ee01aa005c00d00d2002c80a804e80170034034828f003e18e403d808f0b3e007400b80b100160f145b3806b25ce082c25c8513010a018c1f683d3085e4b542ee815d0fce235454d9189216d0076013801f00ca041c8a190af0eea00bc3b4948d00ba089c021400d803e023c02b806b003a01940068053004a15340284025801a014c00e806500ae01ac0478025280a0182012c06b00ce007c2a4809b02ae480437893f30076107c03f86310d8604e4019400d803a019402b806b011e013400f8eab0ee21f9496a8085086a1dd43b487790eba1eb41378027001a013c0128549280e0182012c01f25be010c10f83fb086a00d4012845b22ca5014082806103d6055c36d847f007e13c43ee927a809b0074032801f0a9a013200ec05700d6023c15480270102007c0c28107215a02cc042801d00a63aac3ba87770ed23bdc7b7804f00b2019c31d92e680b304fc8f9401d803e009c8568085086a147c0838b61009e3dbc3b3876d0ed63dac4058ef710124514030821900ce0ebc9b186270039015e04782a90102007c00b843700ca02cc08380570ece1dac7b58ef71d56014c04c813f23e6019a02bc01700ca041c013801f0f963dbc042804f16c21004029921904ca01847aa8066809b005c035808f009a014c028c635007700ec96c8084809b005c035808f1d561dc43ba87e50ed24b5404284351e3a3ca4027403d812e062201dc43507f6116a019d2e50d0900be0158071004e015c8a287750ed21e2ca568f50802f007c00b87b300e1005e00b801f28a6023c80e802e802f007ca29805f011e00f40198081002e00bc2a1843700a2016ca4683fb04ae50dc6bb8fa308b64a04135803b009a185c3bc85290f7e26fc93c872100b1014600f945300be023c01e8229005e10dc0288e39099e01f2028c01f086e150c02f83fb08b60a240198081002e3e8c01d8051091a2c4ca29948d04ae023c01e8229005e135483083df144652542cb931124b100f60198068801b0fec30e82291da6003401f81f307ea16242da85b70ad21a747b0803c80bf0edc02f80a100660224013802f003e150c21b80830eea1da43c5810508f60bc47b7826100da002405f84cf02e60d14a0b405f814200cc01780691d561dd43c58f1105e201fa019c01f00be007c5a38053003e150c058803304fa01c401783c506b201fc09e809f00cd029640c80431d124c3a050c01f00bf514c047402f80c21cdc01740338c82017a017c01f0a8601841468033061a0c5c32d8289005e1aac37f92b70c9a0694939409f8daa14a40de409d87a610bc869409b8a923a1a04cc6351df900ae00f8099008648940154099a0d60264047809d00d2087c04d409da00a007a04dc099011e05340ac807f045a018204cd2f5003d01f6116807c802b095400a409788ae116450f400180022ada04ac001156502460008ab8811f00045cb408d800205b2045c001194902260008c98810f000463d40858002329a03fc00118d501f60008c6280f3000463f4075800231c2038c00117e501b60008c6880d7000465e40698002326a033c001199101960008c7c80c3000465a405b8002328a02bc00118e5014e0008cc4809f0004660404d8002330a023c00118f1010e0008c8a80830004644403d8002323201cc001198d00d60008abe80630004550402f80022b02012c001157900862958103006211ec0b5401f8002035a00cc549015a118a00bc631086e101c010822480270a2c99240118c6a179c141929a801f102401b8012801702c431c82068013000465f40078a5605aa001c26f0c420faa000c00b000600240008011001e001c3188407002e007c00c80218a86536200fc4070c6215dc72d86f12931001e00080030012002c0088041001e001c02a813b003e179c0408773003236646f48d7128be09ac395805a803f007c96992d90de2055c14190ff16b627e200fcb2f16621bc40ab8b0a800f003c005801100820024001800107f610d481b80390076001c02a82570ee637a438894f51bdd001e00484350002000c2a483fb1cb6021400880070015003e00480030002)) (q (ReplayFast.packedGroup 4 0x40c478919b09be00140cd81d50b55002e00f800f0a8210dc79880710a064c942b484750042190430b806904de20cc20d818a8013007c09881430039000600f8003000202bc3224001801e005c001801f0812000428192e500320454992867d002223c400580088023011ca798078801707b4a3e40098206007c204800f18da10dc28180370042000c00c9325084a1774341848308da23c413380010ad2185c0118049009600240058e5300e1002e1448617002e0204419815b04d24a2419481791cfd00260078017003e3df4038883304d223e433489168003007c28193250d0615a423a803708120a2430b8003001e10dc00b80190012021c0488095000200e40108531022a23c497284830036040c34e81d508ca022c01e81d7002a0404403880d0d9e1b4c51387890eba162c00287c10b71000e00f800f068a000c0128071000e003c00f8021086e005c96f905704360104043803901120a8c1924003804a01c400f80070042003c00183450a0611d48b88777102a43cc0334003800e003c01280710b3e007c21b80170a06086c0058475000601d2007c01900c201ac0138513003e001c2818019264a1a0c241866b19da4acc1338409010a014c244802b206e01c4021940704d6285c034800f0022154a013c01f000e140c00c93250d06) (q (ReplayFast.packedGroup 3 0x15043538075001a01e2002c005011e007c004800f086e00049584009803e001404785030032003c00093250d06120c2348409086e116c2a0800318da028c03880090a2211d48b88777102a137c3668ef70eea1e2c8cd84bf005a13dc0818f2f084a26cc0cd819501820be433983ab065605741c8850f011a1e6c3e282ff03aa16648738380800b01540034001800e0a240078017003e000400280310bce004a002c001003e18d40078503264a1814a2f8475005601c48b88777102a019c298932700fd000600f8001001e15043838003086e005c00c80211e6201c4032800b22e21ddc40a8ef70eea1e2c28184750a56) (ReplayFast.packedGroup 1 0x200640304001803e003c21b8017000600040028047000e102428193252562116c34180af0a22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30429 : (runProg 6 (evenMask 217) (s30429,get4 s30429 0) p30429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h55 h71 h74 h85 h94 h98 h102 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,Z5734,Z935,Z935⟩,⟨Z1850,(R (R Z6930 u55 55) u119 119),Z1850,Z1850⟩,⟨(R Z2778 u38 38),(R (R Z7852 u55 55) u119 119),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z247,(R Z4739 u8 8),Z247,Z247⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z6030 u71 71),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u98 Z2160 98),(R Z7083 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z576 10),(R Z4893 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u94 Z1344 94),(R (R Z6343 u55 55) u119 119),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2420,Z7389,Z2420,Z2420⟩,Z3260⟩,⟨⟨(R Z775 u71 71),Z5194,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u94 Z1548 94),Z6723,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2585,Z7654,Z2585,Z2585⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R Z5774 u36 36),Z1002,Z1002⟩,⟨(R u101 Z1896 101),Z6977,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2874⟩,⟨⟨Z391,(R (R Z4758 u8 8) u36 36),Z391,Z391⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z6112 u71 71),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u44 Z2229 44),(R Z7140 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3074⟩,⟨⟨Z640,(R Z4927 u36 36),Z640,Z640⟩,⟨(R u91 Z1389 91),Z6570,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2443,Z7429,Z2443,Z2443⟩,Z3277⟩,⟨⟨Z809,Z5323,Z809,Z809⟩,⟨(R u91 Z1591 91),Z6776,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2648,Z7682,Z2648,Z2648⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,Z5847,Z1027,Z1027⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7015,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2905⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4795 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1225 u8 8),(R Z6166 u71 71),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2291 37),(R (R (R Z7168 u55 55) u71 71) u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z684 10),Z5038,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1424 91),Z6654,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2469,(R (R Z7481 u55 55) u119 119),Z2469,Z2469⟩,Z3302⟩,⟨⟨Z827,Z5402,Z827,Z827⟩,⟨Z1641,Z6848,Z1641,Z1641⟩,⟨Z2679,Z7791,Z2679,Z2679⟩,Z3563⟩⟩,⟨⟨⟨Z175,Z3882,Z175,Z175⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5960 u71 71),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z2061 u102 102),(R Z7056 u71 71),(R Z2061 u102 102),(R Z2061 u102 102)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u10 Z484 10),(R (R Z4860 u8 8) u36 36),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1251,(R (R Z6285 u55 55) u119 119),Z1251,Z1251⟩,⟨Z2356,Z7339,Z2356,Z2356⟩,(R u94 Z3188 94)⟩,⟨⟨Z728,Z5144,Z728,Z728⟩,⟨(R u94 Z1483 94),(R (R Z6693 u55 55) u119 119),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2523 121),(R (R Z7537 u55 55) u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3339⟩,⟨⟨Z904,Z5490,Z904,Z904⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6883 u55 55) u119 119),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R (R Z2722 u21 21) u55 55),Z7834,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3727,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z964 91),Z5747,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1857 98),Z6942,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2786⟩,⟨⟨(R Z272 u38 38),(R Z4743 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1133,Z6070,Z1133,Z1133⟩,⟨(R u44 Z2175 44),(R Z7092 u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z596,(R Z4900 u8 8),Z596,Z596⟩,⟨(R u27 Z1364 27),Z6370,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2431,(R (R Z7393 u55 55) u119 119),Z2431,Z2431⟩,Z3265⟩,⟨⟨Z781,Z5218,Z781,Z781⟩,⟨(R u94 Z1552 94),Z6728,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2594,(R (R Z7658 u55 55) u119 119),Z2594,Z2594⟩,Z3413⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3792,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1008,(R Z5783 u36 36),Z1008,Z1008⟩,⟨(R u37 Z1959 37),Z7001,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2878⟩,⟨⟨Z395,(R Z4771 u8 8),Z395,Z395⟩,⟨Z1201,(R Z6140 u71 71),Z1201,Z1201⟩,⟨(R u44 Z2239 44),(R Z7144 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3100⟩,⟨⟨(R Z666 u69 69),Z4948,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1393 91),Z6588,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2447 44),(R (R Z7459 u55 55) u119 119),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3281⟩,⟨⟨Z813,Z5369,Z813,Z813⟩,⟨(R u91 Z1598 91),Z6790,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2654,(R (R Z7687 u55 55) u119 119),Z2654,Z2654⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z5851,Z1031,Z1031⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7025 u55 55) u119 119),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R Z2909 u119 119)⟩,⟨⟨(R u65 Z447 65),(R Z4809 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,Z6240,Z1235,Z1235⟩,⟨(R u101 Z2311 101),(R (R (R Z7172 u55 55) u71 71) u119 119),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u94 Z700 94),Z5066,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1428 91),(R (R Z6666 u55 55) u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2476,(R (R Z7486 u55 55) u119 119),Z2476,Z2476⟩,Z3310⟩,⟨⟨(R u1 Z840 1),Z5408,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u94 Z1648 94),(R (R Z6861 u55 55) u119 119),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2687,Z7803,Z2687,Z2687⟩,Z3572⟩⟩,⟨⟨⟨Z185,Z4297,Z185,Z185⟩,⟨Z1095,Z5998,Z1095,Z1095⟩,⟨(R u121 Z2093 121),(R Z7065 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4865 u8 8) u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6292,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2371,Z7364,Z2371,Z2371⟩,(R u94 Z3199 94)⟩,⟨⟨Z739,(R Z5153 u36 36),Z739,Z739⟩,⟨(R u94 Z1530 94),(R (R Z6702 u55 55) u119 119),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2541,(R (R Z7544 u55 55) u119 119),Z2541,Z2541⟩,Z3353⟩,⟨⟨Z908,Z5504,Z908,Z908⟩,⟨Z1765,(R Z6893 u71 71),Z1765,Z1765⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7838 u55 55) u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3743,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),Z5751,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),Z6947,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2803 u102 102)⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4748 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1137,Z6086,Z1137,Z1137⟩,⟨(R Z2217 u108 108),(R Z7110 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4904,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1380 91),(R (R Z6393 u55 55) u119 119),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2435,(R (R Z7397 u55 55) u119 119),Z2435,Z2435⟩,Z3269⟩,⟨⟨Z793,(R Z5269 u36 36),Z793,Z793⟩,⟨(R u27 Z1559 27),(R Z6734 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2623,(R (R Z7665 u55 55) u119 119),Z2623,Z2623⟩,Z3441⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3805,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1014,Z5792,Z1014,Z1014⟩,⟨(R u37 Z1971 37),Z7006,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2897⟩,⟨⟨Z399,(R Z4777 u8 8),Z399,Z399⟩,⟨Z1206,(R Z6156 u71 71),Z1206,Z1206⟩,⟨(R u44 Z2246 44),(R Z7159 u71 71),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,Z4984,Z671,Z671⟩,⟨(R u27 Z1399 27),(R (R Z6596 u55 55) u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2451,(R (R Z7466 u55 55) u119 119),Z2451,Z2451⟩,Z3289⟩,⟨⟨Z818,(R Z5376 u36 36),Z818,Z818⟩,⟨(R Z1628 u30 30),Z6801,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2662,Z7775,Z2662,Z2662⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,Z5863,Z1035,Z1035⟩,⟨Z2047,(R (R Z7029 u55 55) u119 119),Z2047,Z2047⟩,(R u57 Z2929 57)⟩,⟨⟨(R u10 Z471 10),(R (R Z4839 u8 8) u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1240,Z6262,Z1240,Z1240⟩,⟨(R u101 Z2320 101),Z7311,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3166⟩,⟨⟨(R u94 Z707 94),(R Z5078 u36 36),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1447,Z6676,Z1447,Z1447⟩,⟨(R Z2483 u108 108),Z7504,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3314⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5444 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1657,(R (R Z6872 u55 55) u119 119),Z1657,Z1657⟩,⟨Z2693,Z7808,Z2693,Z2693⟩,Z3586⟩⟩,⟨⟨⟨Z189,Z4621,Z189,Z189⟩,⟨Z1114,Z6016,Z1114,Z1114⟩,⟨(R u121 Z2106 121),(R Z7070 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z548 91),(R Z4873 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6318,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2379 u102 102),(R (R Z7368 u55 55) u119 119),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u94 Z3204 94)⟩,⟨⟨Z753,Z5175,Z753,Z753⟩,⟨(R u94 Z1536 94),(R (R Z6710 u55 55) u119 119),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u98 Z2573 98),(R (R Z7555 u55 55) u119 119),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3372⟩,⟨⟨Z922,(R Z5613 u36 36),Z922,Z922⟩,⟨(R Z1812 u97 97),(R Z6898 u71 71),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2755,Z7843,Z2755,Z2755⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R Z5764 u36 36),Z989,Z989⟩,⟨(R u37 Z1883 37),Z6954,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2870⟩,⟨⟨(R Z323 u8 8),(R Z4752 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u94 Z1141 94),(R (R Z6096 u55 55) u119 119),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2222,(R Z7115 u71 71),Z2222,Z2222⟩,Z3052⟩,⟨⟨Z619,Z4914,Z619,Z619⟩,⟨(R u91 Z1384 91),Z6484,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2439,(R (R Z7409 u55 55) u119 119),Z2439,Z2439⟩,Z3273⟩,⟨⟨(R Z802 u8 8),Z5294,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1584 91),Z6765,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2644,(R (R Z7676 u55 55) u119 119),Z2644,Z2644⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z5819,Z1019,Z1019⟩,⟨(R u101 Z1995 101),Z7011,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2901⟩,⟨⟨(R Z403 u71 71),(R Z4783 u8 8),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1214,(R Z6160 u71 71),Z1214,Z1214⟩,⟨(R u37 Z2278 37),(R Z7163 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u10 Z676 10),(R Z5018 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1404 27),Z6616,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,(R (R Z7477 u55 55) u119 119),Z2455,Z2455⟩,Z3295⟩,⟨⟨Z823,Z5386,Z823,Z823⟩,⟨(R Z1632 u30 30),Z6823,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R Z2673 u36 36),(R (R Z7785 u55 55) u119 119),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3542⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3874,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1039,Z5872,Z1039,Z1039⟩,⟨Z2057,Z7033,Z2057,Z2057⟩,(R u121 Z2933 121)⟩,⟨⟨(R u10 Z480 10),(R Z4856 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1247,Z6276,Z1247,Z1247⟩,⟨(R Z2351 u38 38),(R (R Z7318 u55 55) u119 119),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3181 u30 30)⟩,⟨⟨(R u94 Z717 94),Z5098,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1476 94),(R (R Z6682 u55 55) u119 119),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2487 u108 108),Z7531,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3319⟩,⟨⟨Z890,(R Z5470 u36 36),Z890,Z890⟩,⟨(R u98 Z1753 98),Z6878,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2698,Z7814,Z2698,Z2698⟩,Z3613⟩⟩,⟨⟨⟨Z193,(R Z4734 u8 8),Z193,Z193⟩,⟨(R u85 Z1125 85),Z6020,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u10 Z2124 10),(R Z7078 u71 71),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z557 91),(R Z4886 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,Z6333,Z1307,Z1307⟩,⟨Z2389,(R (R Z7375 u55 55) u119 119),Z2389,Z2389⟩,Z3240⟩,⟨⟨Z766,Z5188,Z766,Z766⟩,⟨(R u94 Z1544 94),Z6716,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2580,(R (R Z7564 u55 55) u119 119),Z2580,Z2580⟩,Z3378⟩,⟨⟨Z931,(R Z5709 u36 36),Z931,Z931⟩,⟨(R Z1817 u97 97),Z6924,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2768,(R (R Z7848 u55 55) u119 119),Z2768,Z2768⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z941 27),Z5735,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1851,Z6938,Z1851,Z1851⟩,(R Z2779 u38 38)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4740 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z6038,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7087 u71 71),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4897 u8 8),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u94 Z1351 94),(R (R Z6344 u55 55) u119 119),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2421,(R (R Z7390 u55 55) u119 119),Z2421,Z2421⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z776 u71 71),Z5197,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u94 Z1549 94),Z6725,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u98 Z2586 98),Z7655,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3386⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3757,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1003,(R Z5776 u36 36),Z1003,Z1003⟩,⟨(R u101 Z1901 101),Z6978,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2875⟩,⟨⟨Z392,(R Z4759 u8 8),Z392,Z392⟩,⟨(R u85 Z1175 85),(R Z6114 u71 71),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2230 44),(R Z7141 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3089⟩,⟨⟨Z643,Z4930,Z643,Z643⟩,⟨(R u91 Z1390 91),Z6572,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2444,Z7431,Z2444,Z2444⟩,Z3278⟩,⟨⟨Z810,Z5324,Z810,Z810⟩,⟨(R u91 Z1592 91),(R (R Z6777 u55 55) u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,(R (R Z7683 u55 55) u119 119),Z2649,Z2649⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3835,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1028,Z5848,Z1028,Z1028⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7022,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R Z2906 u119 119)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4796 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1227 u8 8),(R Z6168 u71 71),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2304 101),(R Z7169 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z686,Z5043,Z686,Z686⟩,⟨(R u91 Z1425 91),Z6658,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2470,Z7482,Z2470,Z2470⟩,Z3303⟩,⟨⟨Z828,Z5403,Z828,Z828⟩,⟨(R u94 Z1644 94),(R (R Z6854 u55 55) u119 119),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2680,(R (R Z7792 u55 55) u119 119),Z2680,Z2680⟩,Z3564⟩⟩,⟨⟨⟨Z177,Z3886,Z177,Z177⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5966,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z2063 u102 102),(R Z7059 u71 71),(R Z2063 u102 102),(R Z2063 u102 102)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 Z485 10),(R (R Z4861 u8 8) u36 36),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1252,(R (R Z6286 u55 55) u119 119),Z1252,Z1252⟩,⟨Z2362,Z7340,Z2362,Z2362⟩,Z3192⟩,⟨⟨Z729,(R Z5149 u36 36),Z729,Z729⟩,⟨(R u85 Z1493 85),(R (R Z6694 u55 55) u119 119),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2525 121),Z7538,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3341⟩,⟨⟨Z905,Z5494,Z905,Z905⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6886 u71 71),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u101 Z2732 101),(R (R Z7835 u55 55) u119 119),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z5748,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1860 98),Z6943,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2790⟩,⟨⟨Z287,(R Z4744 u8 8),Z287,Z287⟩,⟨Z1134,Z6072,Z1134,Z1134⟩,⟨(R u44 Z2179 44),(R (R (R Z7093 u55 55) u71 71) u119 119),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z608,(R Z4901 u8 8),Z608,Z608⟩,⟨(R u27 Z1377 27),Z6382,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2432,Z7394,Z2432,Z2432⟩,Z3266⟩,⟨⟨Z784,Z5224,Z784,Z784⟩,⟨Z1553,(R (R Z6729 u55 55) u119 119),Z1553,Z1553⟩,⟨Z2597,Z7661,Z2597,Z2597⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,(R Z5784 u36 36),Z1009,Z1009⟩,⟨(R u37 Z1960 37),Z7003,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2879⟩,⟨⟨Z396,(R Z4772 u8 8),Z396,Z396⟩,⟨Z1202,(R Z6146 u71 71),Z1202,Z1202⟩,⟨(R u44 Z2242 44),(R Z7146 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z668 u69 69),(R Z4956 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z6590,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2448 44),Z7462,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3282⟩,⟨⟨Z814,Z5370,Z814,Z814⟩,⟨Z1606,(R (R Z6791 u55 55) u119 119),Z1606,Z1606⟩,⟨Z2656,Z7770,Z2656,Z2656⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z5853,Z1032,Z1032⟩,⟨Z2042,Z7026,Z2042,Z2042⟩,(R Z2910 u119 119)⟩,⟨⟨(R u65 Z450 65),(R (R Z4816 u8 8) u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1236,Z6248,Z1236,Z1236⟩,⟨(R u101 Z2313 101),Z7301,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3155⟩,⟨⟨Z701,Z5069,Z701,Z701⟩,⟨(R u91 Z1429 91),(R (R Z6667 u55 55) u119 119),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2477,Z7487,Z2477,Z2477⟩,Z3311⟩,⟨⟨(R u65 Z859 65),Z5409,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,Z6862,Z1649,Z1649⟩,⟨Z2688,Z7804,Z2688,Z2688⟩,Z3574⟩⟩,⟨⟨⟨Z186,Z4299,Z186,Z186⟩,⟨Z1107,Z6006,Z1107,Z1107⟩,⟨(R u121 Z2096 121),(R (R (R Z7066 u55 55) u71 71) u119 119),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4866 u8 8) u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6294,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2374,Z7365,Z2374,Z2374⟩,(R u94 Z3200 94)⟩,⟨⟨Z747,(R Z5154 u36 36),Z747,Z747⟩,⟨(R u94 Z1532 94),(R (R Z6704 u55 55) u119 119),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2545,Z7545,Z2545,Z2545⟩,Z3355⟩,⟨⟨Z909,(R Z5532 u36 36),Z909,Z909⟩,⟨(R Z1786 u36 36),(R Z6895 u71 71),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7839,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3745,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),Z5752,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z6950,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2804 u102 102)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4749 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u94 Z1138 94),(R (R Z6093 u55 55) u119 119),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2219 u108 108),(R Z7112 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z616 u108 108),Z4907,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1381 91),(R (R Z6394 u55 55) u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2436 44),Z7399,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3270⟩,⟨⟨(R Z798 u8 8),(R Z5270 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1565 27),(R Z6743 u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2630,Z7673,Z2630,Z2630⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1015,Z5798,Z1015,Z1015⟩,⟨(R u37 Z1973 37),(R (R Z7007 u55 55) u119 119),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2898⟩,⟨⟨(R Z400 u71 71),(R Z4780 u8 8),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1208,(R Z6157 u71 71),Z1208,Z1208⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7160 u71 71),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u10 Z672 10),(R Z5013 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1400 27),Z6606,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2452 44),Z7467,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3291⟩,⟨⟨Z820,(R Z5377 u36 36),Z820,Z820⟩,⟨(R Z1629 u30 30),Z6803,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2665,Z7782,Z2665,Z2665⟩,Z3515⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3866,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1036,Z5869,Z1036,Z1036⟩,⟨Z2054,Z7030,Z2054,Z2054⟩,(R u121 Z2930 121)⟩,⟨⟨(R u10 Z472 10),(R (R Z4849 u8 8) u36 36),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1241,Z6264,Z1241,Z1241⟩,⟨(R u101 Z2322 101),Z7314,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3170⟩,⟨⟨(R u94 Z711 94),Z5084,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1469 u21 21) u30 30),Z6678,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2484 u108 108),Z7506,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3315⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5465 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6874,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2694,(R (R Z7810 u55 55) u119 119),Z2694,Z2694⟩,Z3589⟩⟩,⟨⟨⟨Z190,Z4657,Z190,Z190⟩,⟨(R u85 Z1122 85),Z6017,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2112 u97 97),(R Z7073 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z550 91),(R Z4876 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6320,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2380 u102 102),Z7369,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3205⟩,⟨⟨Z754,Z5176,Z754,Z754⟩,⟨(R u94 Z1540 94),(R (R Z6712 u55 55) u119 119),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2574,Z7558,Z2574,Z2574⟩,Z3373⟩,⟨⟨Z924,Z5628,Z924,Z924⟩,⟨(R Z1813 u97 97),(R (R (R Z6899 u55 55) u71 71) u119 119),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2762,(R (R Z7844 u55 55) u119 119),Z2762,Z2762⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,(R Z5765 u36 36),Z992,Z992⟩,⟨(R u37 Z1885 37),(R (R Z6957 u55 55) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2871⟩,⟨⟨(R Z324 u8 8),(R Z4754 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1148,(R Z6106 u71 71),Z1148,Z1148⟩,⟨(R u44 Z2224 44),(R (R (R Z7116 u55 55) u71 71) u119 119),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3066 44)⟩,⟨⟨Z621,Z4921,Z621,Z621⟩,⟨(R u91 Z1385 91),(R (R Z6485 u55 55) u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2440 44),Z7410,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3274⟩,⟨⟨(R Z803 u8 8),Z5307,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1585 91),Z6767,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2645 u119 119),Z7678,(R Z2645 u119 119),(R Z2645 u119 119)⟩,Z3463⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3817,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1021,Z5824,Z1021,Z1021⟩,⟨(R (R Z2009 u71 71) u119 119),Z7012,(R (R Z2009 u71 71) u119 119),(R (R Z2009 u71 71) u119 119)⟩,Z2902⟩,⟨⟨(R Z404 u71 71),(R (R Z4789 u8 8) u36 36),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1216,(R (R (R Z6161 u55 55) u71 71) u119 119),Z1216,Z1216⟩,⟨(R u37 Z2281 37),(R Z7164 u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z678 10),Z5029,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1420,(R (R Z6621 u55 55) u119 119),Z1420,Z1420⟩,⟨Z2463,Z7478,Z2463,Z2463⟩,Z3298⟩,⟨⟨Z824,Z5393,Z824,Z824⟩,⟨(R u94 Z1634 94),Z6824,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2674,Z7787,Z2674,Z2674⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3875,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1040,(R (R Z5946 u55 55) u119 119),Z1040,Z1040⟩,⟨(R Z2058 u102 102),(R (R Z7034 u55 55) u119 119),(R Z2058 u102 102),(R Z2058 u102 102)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 Z481 10),(R Z4857 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1248,Z6278,Z1248,Z1248⟩,⟨(R Z2353 u38 38),Z7334,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3182 u30 30)⟩,⟨⟨(R Z719 u74 74),Z5104,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u94 Z1477 94),(R (R Z6684 u55 55) u119 119),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u57 Z2499 57),Z7533,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3321⟩,⟨⟨Z894,(R Z5471 u36 36),Z894,Z894⟩,⟨(R u98 Z1754 98),(R (R Z6879 u55 55) u119 119),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2699,(R (R Z7815 u55 55) u119 119),Z2699,Z2699⟩,Z3614⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4735 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R (R Z6021 u55 55) u119 119),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z7079 u71 71),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z558 91),(R Z4887 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u10 Z1321 10),Z6334,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2401,Z7384,Z2401,Z2401⟩,Z3247⟩,⟨⟨(R Z771 u71 71),Z5190,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u94 Z1545 94),Z6717,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u98 Z2581 98),Z7565,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3380⟩,⟨⟨Z932,(R Z5710 u36 36),Z932,Z932⟩,⟨(R u98 Z1845 98),Z6926,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2774 u38 38),(R (R Z7849 u55 55) u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z5736,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1854,Z6940,Z1854,Z1854⟩,Z2780⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4741 u8 8) u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1131 85),Z6046,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2170,(R Z7089 u71 71),Z2170,Z2170⟩,(R u121 Z2981 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4898 u8 8),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1357 u74 74),Z6356,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2429,Z7391,Z2429,Z2429⟩,(R Z3263 u119 119)⟩,⟨⟨Z777,Z5204,Z777,Z777⟩,⟨(R u94 Z1550 94),Z6726,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u98 Z2587 98),Z7656,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1004,(R Z5779 u36 36),Z1004,Z1004⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6979,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,Z2876⟩,⟨⟨Z393,(R Z4769 u8 8),Z393,Z393⟩,⟨(R u85 Z1176 85),(R Z6116 u71 71),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2233 44),(R Z7142 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3096⟩,⟨⟨Z647,Z4933,Z647,Z647⟩,⟨(R u91 Z1391 91),Z6582,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2445,(R (R Z7432 u55 55) u119 119),Z2445,Z2445⟩,Z3279⟩,⟨⟨Z811,Z5326,Z811,Z811⟩,⟨(R u91 Z1596 91),Z6785,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2651,Z7684,Z2651,Z2651⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3837,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,Z5849,Z1029,Z1029⟩,⟨(R (R Z2035 u8 8) u38 38),Z7023,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z2907 u119 119)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4798 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1233,Z6234,Z1233,Z1233⟩,⟨(R u101 Z2307 101),(R (R (R Z7170 u55 55) u71 71) u119 119),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z689 10),Z5051,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1426 91),Z6662,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2471,Z7483,Z2471,Z2471⟩,Z3304⟩,⟨⟨Z829,Z5404,Z829,Z829⟩,⟨(R u94 Z1646 94),Z6857,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2684,(R (R Z7794 u55 55) u119 119),Z2684,Z2684⟩,Z3566⟩⟩,⟨⟨⟨Z181,Z3891,Z181,Z181⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5974,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2064,(R Z7060 u71 71),Z2064,Z2064⟩,(R u121 Z2941 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4863 u8 8) u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1253,(R (R Z6288 u55 55) u119 119),Z1253,Z1253⟩,⟨Z2367,(R (R Z7341 u55 55) u119 119),Z2367,Z2367⟩,(R u94 Z3194 94)⟩,⟨⟨Z732,(R Z5150 u36 36),Z732,Z732⟩,⟨(R u94 Z1527 94),(R (R Z6696 u55 55) u119 119),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u121 Z2529 121),Z7540,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3351⟩,⟨⟨Z906,Z5496,Z906,Z906⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6887 u71 71),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u101 Z2734 101),Z7836,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3730,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z5749,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1863,(R (R Z6944 u55 55) u119 119),Z1863,Z1863⟩,(R Z2800 u102 102)⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4745 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u94 Z1135 94),Z6078,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2207,(R Z7094 u71 71),Z2207,Z2207⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4902 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1378 91),Z6384,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2433,(R (R Z7395 u55 55) u119 119),Z2433,Z2433⟩,Z3267⟩,⟨⟨Z789,Z5231,Z789,Z789⟩,⟨(R u27 Z1554 27),Z6730,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2604,Z7663,Z2604,Z2604⟩,Z3417⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3795,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1011,(R Z5785 u36 36),Z1011,Z1011⟩,⟨(R u37 Z1962 37),Z7004,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2881 u55 55)⟩,⟨⟨Z397,(R Z4773 u8 8),Z397,Z397⟩,⟨Z1203,(R Z6150 u71 71),Z1203,Z1203⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z7148 u71 71),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z669 u69 69),Z4959,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),(R (R Z6593 u55 55) u119 119),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2449,Z7463,Z2449,Z2449⟩,Z3283⟩,⟨⟨Z816,Z5372,Z816,Z816⟩,⟨Z1614,Z6798,Z1614,Z1614⟩,⟨Z2658,Z7772,Z2658,Z2658⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1033,Z5854,Z1033,Z1033⟩,⟨Z2045,Z7027,Z2045,Z2045⟩,Z2911⟩,⟨⟨(R Z455 u74 74),(R Z4822 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1237,Z6258,Z1237,Z1237⟩,⟨(R u101 Z2316 101),(R (R Z7305 u55 55) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3158⟩,⟨⟨(R u94 Z705 94),Z5074,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1430 91),(R (R Z6668 u55 55) u119 119),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2481,(R (R Z7488 u55 55) u119 119),Z2481,Z2481⟩,Z3312⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5412,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1650,Z6870,Z1650,Z1650⟩,⟨Z2689,(R (R Z7806 u55 55) u119 119),Z2689,Z2689⟩,Z3575⟩⟩,⟨⟨⟨Z187,(R Z4573 u36 36),Z187,Z187⟩,⟨Z1108,Z6010,Z1108,Z1108⟩,⟨(R u121 Z2100 121),(R Z7067 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4867 u8 8) u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6296,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2376 u102 102),Z7366,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u94 Z3202 94)⟩,⟨⟨Z750,Z5168,Z750,Z750⟩,⟨(R u94 Z1533 94),Z6706,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2554,Z7552,Z2554,Z2554⟩,Z3357⟩,⟨⟨Z913,(R Z5544 u36 36),Z913,Z913⟩,⟨(R Z1787 u36 36),(R Z6896 u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,(R (R Z7840 u55 55) u119 119),Z2753,Z2753⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z980 91),(R Z5757 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1881 37),Z6951,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2805 u102 102)⟩,⟨⟨(R Z321 u8 8),(R Z4750 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u94 Z1139 94),(R (R Z6094 u55 55) u119 119),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2220 u108 108),(R Z7113 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4910,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1382 91),(R (R Z6396 u55 55) u119 119),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2437,Z7403,Z2437,Z2437⟩,Z3271⟩,⟨⟨(R Z799 u8 8),(R Z5273 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),(R Z6745 u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2641 u119 119),Z7674,(R Z2641 u119 119),(R Z2641 u119 119)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,Z5811,Z1016,Z1016⟩,⟨(R u101 Z1985 101),Z7008,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2899⟩,⟨⟨(R Z401 u71 71),(R Z4781 u8 8),(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1210,(R Z6158 u71 71),Z1210,Z1210⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z7161 u55 55) u71 71) u119 119),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z673,(R Z5014 u36 36),Z673,Z673⟩,⟨(R u27 Z1402 27),Z6610,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2453 44),Z7474,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3292⟩,⟨⟨Z821,(R Z5378 u36 36),Z821,Z821⟩,⟨(R Z1630 u30 30),(R (R Z6804 u55 55) u119 119),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2670 u36 36),Z7783,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3536⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1037,Z5870,Z1037,Z1037⟩,⟨Z2055,Z7031,Z2055,Z2055⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 Z475 10),(R Z4852 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1242,Z6270,Z1242,Z1242⟩,⟨Z2329,Z7315,Z2329,Z2329⟩,Z3172⟩,⟨⟨Z712,(R Z5092 u36 36),Z712,Z712⟩,⟨(R Z1470 u30 30),Z6680,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2485,Z7507,Z2485,Z2485⟩,Z3316⟩,⟨⟨Z883,(R Z5466 u36 36),Z883,Z883⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6875,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2695,Z7811,Z2695,Z2695⟩,Z3591⟩⟩,⟨⟨⟨Z191,Z4659,Z191,Z191⟩,⟨(R u94 (R u85 Z1123 85) 94),Z6018,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨Z2117,(R Z7074 u71 71),Z2117,Z2117⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z554 91),(R Z4879 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6326,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2381 u102 102),Z7372,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3211⟩,⟨⟨Z760,Z5177,Z760,Z760⟩,⟨(R u94 Z1541 94),(R Z6713 u71 71),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u98 Z2577 98),(R (R Z7559 u55 55) u119 119),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3375⟩,⟨⟨Z925,Z5647,Z925,Z925⟩,⟨(R Z1814 u97 97),Z6917,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2764,(R (R Z7846 u55 55) u119 119),Z2764,Z2764⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,(R Z5770 u36 36),Z1000,Z1000⟩,⟨(R (R u37 Z1888 37) u38 38),Z6973,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2872⟩,⟨⟨Z326,(R Z4755 u8 8),Z326,Z326⟩,⟨Z1154,(R Z6108 u71 71),Z1154,Z1154⟩,⟨(R u44 Z2226 44),(R Z7137 u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z622,Z4922,Z622,Z622⟩,⟨(R u91 Z1387 91),(R (R Z6486 u55 55) u119 119),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2441 44),Z7426,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3275⟩,⟨⟨Z805,Z5320,Z805,Z805⟩,⟨(R u91 Z1586 91),Z6773,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2646 u119 119),Z7679,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3465⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3823,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1022,Z5828,Z1022,Z1022⟩,⟨Z2011,Z7013,Z2011,Z2011⟩,Z2903⟩,⟨⟨Z405,(R Z4793 u8 8),Z405,Z405⟩,⟨Z1219,(R (R (R Z6162 u55 55) u71 71) u119 119),Z1219,Z1219⟩,⟨(R u37 Z2284 37),(R (R (R Z7165 u55 55) u71 71) u119 119),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z680,Z5032,Z680,Z680⟩,⟨(R u91 Z1422 91),(R (R Z6622 u55 55) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2464,Z7479,Z2464,Z2464⟩,Z3299⟩,⟨⟨Z825,Z5399,Z825,Z825⟩,⟨(R u94 Z1635 94),Z6826,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2675,Z7788,Z2675,Z2675⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3879,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1041,Z5954,Z1041,Z1041⟩,⟨(R Z2059 u102 102),(R (R Z7036 u55 55) u119 119),(R Z2059 u102 102),(R Z2059 u102 102)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u10 Z482 10),(R Z4858 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1249,Z6282,Z1249,Z1249⟩,⟨(R Z2354 u38 38),Z7335,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3184 u30 30)⟩,⟨⟨Z724,Z5111,Z724,Z724⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6690,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u121 Z2516 121),Z7534,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3326⟩,⟨⟨Z898,Z5477,Z898,Z898⟩,⟨(R u98 Z1758 98),(R (R Z6881 u55 55) u119 119),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2700,(R (R Z7817 u55 55) u119 119),Z2700,Z2700⟩,Z3615⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4736 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1127 85),(R (R Z6022 u55 55) u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u10 Z2136 10),(R (R (R Z7080 u55 55) u71 71) u119 119),(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2977 121)⟩,⟨⟨Z565,(R Z4888 u8 8),Z565,Z565⟩,⟨(R u10 Z1327 10),(R (R Z6341 u55 55) u119 119),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2404,(R (R Z7386 u55 55) u119 119),Z2404,Z2404⟩,(R Z3258 u119 119)⟩,⟨⟨(R Z772 u71 71),Z5191,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u94 Z1546 94),Z6719,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u98 Z2583 98),(R (R Z7566 u55 55) u119 119),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3382⟩,⟨⟨Z933,(R Z5713 u36 36),Z933,Z933⟩,⟨(R u98 Z1847 98),Z6928,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2776 u38 38),Z7850,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3726,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z5737,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z1856 98),Z6941,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2781⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4742 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u94 Z1132 94),Z6053,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u44 Z2172 44),(R Z7090 u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u44 Z583 44),(R Z4899 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1363 27),Z6366,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2430,Z7392,Z2430,Z2430⟩,Z3264⟩,⟨⟨Z778,Z5215,Z778,Z778⟩,⟨(R u94 Z1551 94),Z6727,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2589,Z7657,Z2589,Z2589⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z5780 u36 36),Z1005,Z1005⟩,⟨Z1958,(R (R Z6980 u55 55) u119 119),Z1958,Z1958⟩,Z2877⟩,⟨⟨Z394,(R Z4770 u8 8),Z394,Z394⟩,⟨(R (R Z1199 u71 71) u119 119),(R Z6138 u71 71),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u44 Z2236 44),(R (R (R Z7143 u55 55) u71 71) u119 119),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z665 u69 69),(R Z4942 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1392 91),Z6586,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2446 44),Z7453,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3280⟩,⟨⟨Z812,Z5366,Z812,Z812⟩,⟨(R u91 Z1597 91),Z6788,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2652,(R (R Z7685 u55 55) u119 119),Z2652,Z2652⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,Z5850,Z1030,Z1030⟩,⟨(R (R Z2036 u8 8) u36 36),Z7024,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z443 65),(R Z4806 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1234,Z6238,Z1234,Z1234⟩,⟨(R u101 Z2310 101),(R Z7171 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z699,(R Z5063 u36 36),Z699,Z699⟩,⟨(R u91 Z1427 91),(R (R Z6665 u55 55) u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2475,(R (R Z7484 u55 55) u119 119),Z2475,Z2475⟩,Z3307⟩,⟨⟨Z830,Z5405,Z830,Z830⟩,⟨(R u94 Z1647 94),Z6859,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2686,(R (R Z7796 u55 55) u119 119),Z2686,Z2686⟩,Z3570⟩⟩,⟨⟨⟨Z184,(R Z4035 u8 8),Z184,Z184⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5976,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2086,(R Z7064 u71 71),Z2086,Z2086⟩,(R u121 Z2942 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4864 u8 8) u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1254,Z6290,Z1254,Z1254⟩,⟨Z2368,Z7362,Z2368,Z2368⟩,Z3198⟩,⟨⟨Z733,(R Z5152 u36 36),Z733,Z733⟩,⟨(R u94 Z1529 94),(R (R Z6701 u55 55) u119 119),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2537 u97 97),Z7543,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3352⟩,⟨⟨Z907,Z5503,Z907,Z907⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6892 u71 71),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7837,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3742,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z5750,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1869 u108 108),Z6945,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2802 u102 102)⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4747 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u94 Z1136 94),Z6082,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2214,(R Z7109 u71 71),Z2214,Z2214⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4903 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1379 91),Z6390,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2434,Z7396,Z2434,Z2434⟩,Z3268⟩,⟨⟨Z790,Z5264,Z790,Z790⟩,⟨(R u27 Z1558 27),(R Z6732 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2616 u55 55),Z7664,(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1012,(R Z5786 u36 36),Z1012,Z1012⟩,⟨(R u37 Z1969 37),Z7005,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2896⟩,⟨⟨Z398,(R (R Z4774 u8 8) u36 36),Z398,Z398⟩,⟨Z1205,(R Z6154 u71 71),Z1205,Z1205⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z7150 u55 55) u71 71) u119 119),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z670 u69 69),Z4962,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z6594 u55 55) u119 119),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2450,Z7464,Z2450,Z2450⟩,Z3284⟩,⟨⟨Z817,(R Z5375 u36 36),Z817,Z817⟩,⟨Z1626,Z6800,Z1626,Z1626⟩,⟨Z2660,(R (R Z7774 u55 55) u119 119),Z2660,Z2660⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1034,Z5857,Z1034,Z1034⟩,⟨Z2046,Z7028,Z2046,Z2046⟩,(R u57 Z2915 57)⟩,⟨⟨(R u10 Z462 10),(R (R Z4828 u8 8) u36 36),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1239,Z6260,Z1239,Z1239⟩,⟨(R u101 Z2317 101),Z7308,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3161⟩,⟨⟨Z706,Z5077,Z706,Z706⟩,⟨Z1446,Z6674,Z1446,Z1446⟩,⟨(R Z2482 u108 108),Z7503,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3313⟩,⟨⟨(R u65 Z866 65),(R Z5433 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1652,Z6871,Z1652,Z1652⟩,⟨Z2692,Z7807,Z2692,Z2692⟩,Z3579⟩⟩,⟨⟨⟨Z188,(R Z4575 u36 36),Z188,Z188⟩,⟨Z1111,Z6014,Z1111,Z1111⟩,⟨(R u121 Z2102 121),(R Z7068 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z546 91),(R Z4872 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6304,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2377 u102 102),Z7367,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u94 Z3203 94)⟩,⟨⟨Z751,Z5174,Z751,Z751⟩,⟨(R u94 Z1534 94),(R (R Z6709 u55 55) u119 119),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u98 Z2570 98),Z7554,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3359⟩,⟨⟨Z916,(R Z5550 u36 36),Z916,Z916⟩,⟨(R Z1788 u36 36),(R Z6897 u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2754,(R (R Z7842 u55 55) u119 119),Z2754,Z2754⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),(R Z5761 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1882 37),Z6953,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2859⟩,⟨⟨(R Z322 u8 8),(R Z4751 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1140,(R (R Z6095 u55 55) u119 119),Z1140,Z1140⟩,⟨(R Z2221 u108 108),(R Z7114 u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z618,(R Z4911 u36 36),Z618,Z618⟩,⟨(R u91 Z1383 91),Z6398,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2438,Z7405,Z2438,Z2438⟩,Z3272⟩,⟨⟨(R Z801 u8 8),Z5285,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),(R (R (R Z6746 u55 55) u71 71) u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2642 u119 119),Z7675,(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3446⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3813,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1018,Z5817,Z1018,Z1018⟩,⟨(R u101 Z1986 101),Z7010,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2900⟩,⟨⟨(R Z402 u71 71),(R Z4782 u8 8),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1212,(R Z6159 u71 71),Z1212,Z1212⟩,⟨Z2276,(R Z7162 u71 71),Z2276,Z2276⟩,(R u57 Z3118 57)⟩,⟨⟨Z675,(R Z5017 u36 36),Z675,Z675⟩,⟨(R u27 Z1403 27),Z6614,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2454 44),Z7476,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3294⟩,⟨⟨Z822,(R Z5379 u36 36),Z822,Z822⟩,⟨Z1631,Z6821,Z1631,Z1631⟩,⟨(R Z2672 u36 36),Z7784,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3539⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3873,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1038,Z5871,Z1038,Z1038⟩,⟨Z2056,(R (R Z7032 u55 55) u119 119),Z2056,Z2056⟩,(R u121 Z2932 121)⟩,⟨⟨(R u10 Z478 10),(R Z4855 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1246,Z6274,Z1246,Z1246⟩,⟨(R Z2350 u38 38),Z7317,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u94 Z713 94),Z5096,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z6681 u55 55) u119 119),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R Z2486 u108 108),(R (R Z7510 u55 55) u119 119),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3317⟩,⟨⟨Z888,(R Z5469 u36 36),Z888,Z888⟩,⟨(R u98 Z1752 98),(R (R Z6876 u55 55) u119 119),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2696,(R (R Z7813 u55 55) u119 119),Z2696,Z2696⟩,Z3596⟩⟩,⟨⟨⟨Z192,(R Z4733 u8 8),Z192,Z192⟩,⟨(R u85 Z1124 85),Z6019,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z7077 u71 71),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z555 91),(R Z4885 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6330,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,Z7373,Z2382,Z2382⟩,(R Z3233 u55 55)⟩,⟨⟨Z763,Z5187,Z763,Z763⟩,⟨(R u94 Z1543 94),Z6715,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u98 Z2579 98),(R (R Z7562 u55 55) u119 119),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3376⟩,⟨⟨Z930,Z5702,Z930,Z930⟩,⟨(R Z1815 u97 97),Z6923,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2766,Z7847,Z2766,Z2766⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,(R Z5771 u36 36),Z1001,Z1001⟩,⟨(R u101 Z1895 101),Z6974,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2873⟩,⟨⟨Z390,(R Z4757 u8 8),Z390,Z390⟩,⟨Z1156,(R Z6110 u71 71),Z1156,Z1156⟩,⟨(R u44 Z2227 44),(R Z7139 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u44 Z3072 44)⟩,⟨⟨Z639,Z4926,Z639,Z639⟩,⟨(R u91 Z1388 91),(R (R Z6488 u55 55) u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2442 44),Z7428,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3276⟩,⟨⟨Z807,Z5321,Z807,Z807⟩,⟨(R u91 Z1590 91),Z6774,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2647,(R (R Z7680 u55 55) u119 119),Z2647,Z2647⟩,Z3469⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨Z1025,Z5832,Z1025,Z1025⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7014 u55 55) u119 119),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2904⟩,⟨⟨Z406,(R Z4794 u8 8),Z406,Z406⟩,⟨(R Z1224 u8 8),(R (R (R Z6164 u55 55) u71 71) u119 119),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2285 37),(R Z7167 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z682 10),Z5036,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1423 91),(R (R Z6624 u55 55) u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2465,Z7480,Z2465,Z2465⟩,Z3300⟩,⟨⟨Z826,Z5400,Z826,Z826⟩,⟨Z1640,(R (R Z6827 u55 55) u119 119),Z1640,Z1640⟩,⟨Z2677,(R (R Z7789 u55 55) u119 119),Z2677,Z2677⟩,Z3550⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5956,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z2060 u102 102),(R Z7054 u71 71),(R Z2060 u102 102),(R Z2060 u102 102)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u10 Z483 10),(R (R Z4859 u8 8) u36 36),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1250,Z6284,Z1250,Z1250⟩,⟨(R Z2355 u38 38),Z7338,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3187⟩,⟨⟨Z726,(R Z5138 u36 36),Z726,Z726⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6692,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u121 Z2519 121),Z7536,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3327⟩,⟨⟨Z901,Z5484,Z901,Z901⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6882,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u37 Z2708 37),Z7833,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3616⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4738 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1128 85),(R (R Z6024 u55 55) u119 119),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u98 Z2148 98),(R Z7081 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u44 Z574 44),(R Z4892 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1329 u30 30),(R (R Z6342 u55 55) u119 119),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2415,Z7388,Z2415,Z2415⟩,(R Z3259 u119 119)⟩,⟨⟨(R Z774 u71 71),Z5192,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u94 Z1547 94),Z6722,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u98 Z2584 98),Z7652,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3384⟩,⟨⟨Z934,(R Z5714 u36 36),Z934,Z934⟩,⟨(R u98 Z1848 98),Z6929,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2777 u38 38),(R (R Z7851 u55 55) u119 119),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30429 ok30429)
