import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s34349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 140752253354076) (lf 57349)) (node (lf 8560118009301034123400) (lf 9297969744653746339864) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1712333) (lf 8412724206189379584058) (lf 1712333) (lf 1712333)) (node (lf 68726792429613) (lf 7674539163777948139528) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961593097067773902854) (lf 3195229) (lf 8560280156475442823248) (lf 9961593097067773902854)) (node (lf 11363716799950966136882) (lf 8486313007608072929308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951430) (lf 1135043461646352504) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8892402629997261095088) (lf 8191048000041778364428) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253513) (lf 1116976279800709144) (lf 1253513) (lf 1253513)) (node (lf 68723839311931) (lf 9298122870339612098590) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664121374) (lf 1153019920428040206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833435) (lf 9445426598155821203470) (lf 8523833435) (lf 8523833435))) (node (node (lf 1302685) (lf 1144031962425442390) (lf 1302685) (lf 1302685)) (node (lf 96718788228421268288241712) (lf 1080981569856520236) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273482311) (lf 1112518863621029958) (lf 57731273482311) (lf 57731273482311)) (node (lf 70927023841345) (lf 8191147086930162090010) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1105927) (lf 3260721) (lf 8560181059691454447664) (lf 1105927)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 9298167925027583557696) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007367613317292) (lf 7305703361494888349704) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1450121) (lf 3424615) (lf 9445732885811436437596) (lf 1450121)) (node (lf 1515671) (lf 1144024266984898588) (lf 1515671) (lf 1515671)) (node (lf 1549304248956272664) (lf 891787500996575240) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 837756401438113822) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 900815594260381736) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051153) (lf 13289021510) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889492573) (lf 8560081961807954444302) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15235080355) (lf 136355548954691) (lf 15235080355) (lf 15235080355)) (node (lf 14295867593) (lf 8412553062806469427246) (lf 14295867593) (lf 14295867593)) (node (lf 9076870068535266164902) (lf 1071971067906097203) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358969537) (lf 8707800036183045177370) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 8707908134668730171440) (lf 13356032135)) (node (lf 1450033) (lf 6641539521041959993372) (lf 1450033) (lf 1450033)) (node (lf 22549241934) (lf 131956832010342) (lf 22549241934) (lf 22549241934)) (node (lf 131407411994799) (lf 8707800026287440527368) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295474323) (lf 3482023) (lf 14295474323) (lf 14295474323)) (node (lf 8120639541) (lf 1080989265364287516) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 12013633548) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 8707754992490189996044) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286285) (lf 864786795295408174) (lf 1286285) (lf 1286285)) (node (lf 139100905971885) (lf 131954818482216) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345474257) (lf 15972810803) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224653501) (lf 8560226076996030562318) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3154452519) (lf 1080949682676662296) (lf 3154452519) (lf 3154452519)) (node (lf 127008023044231) (lf 9150620984139798331438) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404841) (lf 1153049059969204328) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162371) (lf 114361021104176) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106507) (lf 3342663) (lf 9445669823322025230406) (lf 106507)) (node (lf 16174686381) (lf 6862963500321660567580) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 1117024663345496150) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 6493893502061884063756) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 6862999530218191224862) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 1062926485860220940) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023639) (lf 8781650055176219508748) (lf 2023639) (lf 2023639))) (node (node (lf 10551960982613777367054) (lf 1144019867797536832) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575611) (lf 7084360466799689891884) (lf 12953575611) (lf 12953575611)) (node (lf 1603345246266892386) (lf 891816085010481203) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 115457138711704186097745982) (lf 9445795893325266255886) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727649128457) (lf 1080956279746527256) (lf 57727649128457) (lf 57727649128457)) (node (lf 745551) (lf 8486511179185817124916) (lf 745551) (lf 745551)) (node (lf 9150666052578913616040) (lf 8707493781512778776584) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326221) (lf 120959567364166) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 140752387571806) (lf 155655)) (node (lf 59926672416781) (lf 8412553050711841521688) (lf 59926672416781) (lf 59926672416781)) (node (lf 1941709) (lf 9298167921729048674362) (lf 1941709) (lf 1941709)) (node (lf 13429788191944845590572) (lf 8707556831907562078216) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222791) (lf 3342685) (lf 8560289163674697580624) (lf 11745222791)) (node (lf 12685090997) (lf 7084387479601361141788) (lf 12685090997) (lf 12685090997)) (node (lf 9076798001593970114710) (lf 806221308240166920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007715) (lf 9445426597056309575692) (lf 1007715) (lf 1007715))) (node (node (lf 32437673631771) (lf 810733704162213916) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 9150593953745941037086) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612375) (lf 846761400327438362) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980599019) (lf 114358739402766) (lf 16980599019) (lf 16980599019))) (node (node (lf 1581215) (lf 131956428505155) (lf 1581215) (lf 1581215)) (node (lf 12953575613) (lf 1080987067414741036) (lf 12953575613) (lf 12953575613)) (node (lf 108203214782563847118569510) (lf 990906273405468723) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70926889590881) (lf 7305757414586021543962) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 8191291214212866113584) (lf 4764803079)) (node (lf 61026049777679) (lf 8412724187497681911832) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448519) (lf 1144046259633373248) (lf 14027448519) (lf 14027448519)) (node (lf 69826438324271) (lf 7305757404690416893960) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 936845489046913160) (lf 3309929) (lf 8781713149551467921500) (lf 936845489046913160)) (node (lf 1466519) (lf 8486466129995403804700) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 990890333439754248) (lf 6241869851) (lf 6241869851)) (node (lf 1728691) (lf 8560081960708442816524) (lf 1728691) (lf 1728691))) (node (node (lf 1279055281468424204) (lf 1026907585788018718) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 139101174472891) (lf 6862999535715749363752) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329681) (lf 14765416540) (lf 70925010329681) (lf 70925010329681)) (node (lf 68726792364093) (lf 8117414147233648443406) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12148121763) (lf 1144052853146370172) (lf 12148121763) (lf 12148121763)) (node (lf 125358554317000) (lf 8265006131814288850990) (lf 125358554317000) (lf 125358554317000)) (node (lf 57731273498665) (lf 999920069864292403) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224751841) (lf 8560280126788628873242) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9740061028098481635332) (lf 3350935) (lf 8117459208518689669180) (lf 9740061028098481635332)) (node (lf 35737416605737) (lf 8412426952121298173980) (lf 35737416605737) (lf 35737416605737)) (node (lf 16174948559) (lf 1135043458961997944) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017742) (lf 8560280116893024223240) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295670941) (lf 3539315) (lf 14295670941) (lf 14295670941)) (node (lf 3825541145) (lf 9298194926834138529820) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861204) (lf 1112492471449255948) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549861) (lf 8191291194421656813580) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832345229) (lf 1026919680415924276) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401697948) (lf 9298167911833444024360) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564942032) (lf 17181892736) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104664395965) (lf 8191345238716696985614) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11745435815) (lf 6420178589958019465240) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575462789254) (lf 900822192135553076) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789388489) (lf 1153057310131617900) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 129754184122416) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171595) (lf 3260747) (lf 8781641079862801956934) (lf 1171595)) (node (lf 16174817457) (lf 6641611578635998052380) (lf 16174817457) (lf 16174817457)) (node (lf 14832804051) (lf 9150621011627589025888) (lf 14832804051) (lf 14832804051)) (node (lf 141303419347177) (lf 8117206980551277395980) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 9150395795362336374814) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811278492) (lf 1153019920293822476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 113643749955258445950943288) (lf 9445795892225754628108) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14966579355) (lf 16107765771) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 900822191598682156) (lf 12819325087) (lf 12819325087)) (node (lf 15906676963) (lf 1071960077420576828) (lf 15906676963) (lf 15906676963)) (node (lf 141304358887615) (lf 108861986488346) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11342766217) (lf 7895981166252251250712) (lf 11342766217) (lf 11342766217)) (node (lf 12175328519692063621130) (lf 9150620987438333214772) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8255283307) (lf 6936615357632695353352) (lf 8255283307) (lf 8255283307)) (node (lf 3260687) (lf 130855172161606) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 130857722298476) (lf 1138823)) (node (lf 11879686285) (lf 963880281621315608) (lf 11879686285) (lf 11879686285)) (node (lf 15906480269) (lf 1135039059975962682) (lf 15906480269) (lf 15906480269)) (node (lf 132507057823917) (lf 108860778528776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14026924173) (lf 3514795) (lf 8707908152260916215888) (lf 14026924173)) (node (lf 16443220149) (lf 7896071240443822080028) (lf 16443220149) (lf 16443220149)) (node (lf 8120967255) (lf 1112473779482869768) (lf 8120967255) (lf 8120967255)) (node (lf 2056437) (lf 114358605185036) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957988797898440714) (lf 1026906486276390940) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221977629) (lf 9298194927933650157598) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194702) (lf 1112503467505221658) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816731) (lf 129751902421006) (lf 17114816731) (lf 17114816731))) (node (node (lf 1843357) (lf 1135030259721961539) (lf 1843357) (lf 1843357)) (node (lf 141300197728433) (lf 1117024660526923820) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777095) (lf 999913472794427443) (lf 131407277777095) (lf 131407277777095)) (node (lf 14167680482238421467232) (lf 8781496940485470027802) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 8191345257408394657840) (lf 9597689991)) (node (lf 131404458762415) (lf 9298167903037351002136) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 1008923977697722454) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538449985582) (lf 8117459179931387346952) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269907) (lf 3244397) (lf 8781695136252470034526) (lf 1269907)) (node (lf 1368215) (lf 9371909845535072895004) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 1112516660436992008) (lf 16846135515) (lf 16846135515)) (node (lf 8121131109) (lf 7305757406889440149516) (lf 8121131109) (lf 8121131109))) (node (node (lf 10537361549) (lf 1144001176099864606) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021037) (lf 8264979106917989695528) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838161) (lf 14899142750) (lf 8657838161) (lf 8657838161)) (node (lf 141304224768237) (lf 8117459183229922230286) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15369412777) (lf 6420169582758764707864) (lf 15369412777) (lf 15369412777)) (node (lf 15302557900) (lf 131954818531374) (lf 15302557900) (lf 15302557900)) (node (lf 1621353597059760168) (lf 1044957171353976926) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 141303956250817) (lf 8707863086577828479002) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1188972293469052932) (lf 3506497) (lf 8707854098070271393852) (lf 1188972293469052932)) (node (lf 1369129474381414440) (lf 6862945485923151052828) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16174948553) (lf 9150593983432754987092) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762097385646) (lf 8560289124092278980616) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 116560313417874) (lf 3424633) (lf 116560313417874) (lf 116560313417874)) (node (lf 12416622761) (lf 9372062967922403770396) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441811996) (lf 936847138179645452) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443416757) (lf 9445669791436188024844) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832607389) (lf 131953878720570) (lf 14832607389) (lf 14832607389)) (node (lf 4362592303) (lf 1080990365681238056) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 936845487502917680) (lf 15369789603) (lf 15369789603)) (node (lf 9445872513900345000124) (lf 9445723835731228196878) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503515811) (lf 8412426949922274918424) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 1080966177230372916) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803273) (lf 76974940848136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227913) (lf 114361826410556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1206988890263601156) (lf 3211601) (lf 8781650087062056714310) (lf 1206988890263601156)) (node (lf 417827) (lf 8264925057125391384604) (lf 417827) (lf 417827)) (node (lf 16443482325) (lf 9298276029010826690656) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347121) (lf 8781289767206029213708) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7895918115861830975622) (lf 3277185) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004373065261234) (lf 8412553054010376405022) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701911) (lf 846775145766289422) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445854497302812360888) (lf 6936669404126758780942) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966579343) (lf 1008922874092453972) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 9298023798844391161900) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 936857582130823238) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099734106334) (lf 127553684439066) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12416589993) (lf 9297933715856727310360) (lf 12416589993) (lf 12416589993)) (node (lf 1679499) (lf 8265006138411358617658) (lf 1679499) (lf 1679499)) (node (lf 16846266603) (lf 8559928836122088685576) (lf 16846266603) (lf 16846266603)) (node (lf 3408153) (lf 127557308317776) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335435) (lf 3506479) (lf 8707709976285125509168) (lf 1335435)) (node (lf 15906349229) (lf 1135017067461705752) (lf 15906349229) (lf 15906349229)) (node (lf 7449747535) (lf 1144024269400817728) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368016167084) (lf 127552476479496) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155209) (lf 3457381) (lf 9445804936808404729936) (lf 1155209)) (node (lf 93696104730989123072213014) (lf 9298023790048298139676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510256153) (lf 1112485874110955528) (lf 6510256153) (lf 6510256153)) (node (lf 2056439) (lf 129751768203276) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539944263818) (lf 1116978478823964700) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311901) (lf 8264916056523206393896) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 12616958003) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9372081034554964132026) (lf 7305703364793423233038) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1008911880251736216) (lf 1117018061242564708) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 9445602264933595545776) (lf 8264952088618760306734) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 1044949474772582480) (lf 131407143297191) (lf 131407143297191)) (node (lf 14167680481138641207360) (lf 9445624763136495632410) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 9445723854422925869104) (lf 10134610055)) (node (lf 1071961176731410598) (lf 9150620972045170425880) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714383) (lf 1117015866312949856) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 8781541966586139164680) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161240211) (lf 3162479) (lf 9445795942803289505896) (lf 14161240211)) (node (lf 1515577) (lf 9150593952646429409308) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 1153019920025387016) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 7674737324360576057356) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861595) (lf 783720902490964012) (lf 12684861595) (lf 12684861595)) (node (lf 106115557073053) (lf 8265006128515753967656) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101321437) (lf 15570231400) (lf 15101321437) (lf 15101321437)) (node (lf 139105067049149) (lf 8781541969884674048014) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125356406538402) (lf 7895909108658213191704) (lf 125356406538402) (lf 125356406538402)) (node (lf 12027736546106338197510) (lf 8486511175887282241582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835916005) (lf 1062977062656868403) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506747171569856) (lf 8781713113267584204826) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13490266249) (lf 3211591) (lf 8191291226307494019142) (lf 13490266249)) (node (lf 16174686383) (lf 1080956280014962716) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 9150593984532266614870) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 8707908112678497615880) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910023) (lf 3187075) (lf 1677910023) (lf 1677910023)) (node (lf 12416524441) (lf 9150341752166807830558) (lf 12416524441) (lf 12416524441)) (node (lf 121510733455517) (lf 1112511163147206668) (lf 121510733455517) (lf 121510733455517)) (node (lf 974935) (lf 8781641047976964751372) (lf 974935) (lf 974935))) (node (node (lf 52228882882575) (lf 1026926277485690944) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 1144046258022760488) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 1112516663121346608) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 8707908115977032499214) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 6641584554839210524696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1080969475765305396) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063144) (lf 7674476113383164837896) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195149) (lf 129754989428796) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13758734477) (lf 3342673) (lf 8781713137456840015942) (lf 13758734477)) (node (lf 1466531) (lf 7084360458003596869660) (lf 1466531) (lf 1466531)) (node (lf 6376054855) (lf 9150621013826612281444) (lf 6376054855) (lf 6376054855)) (node (lf 132506789224625) (lf 6936669403027247153164) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1261038683667218440) (lf 954846693215076376) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548349) (lf 131954818400286) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 1044933529370951694) (lf 69825364451359) (lf 69825364451359)) (node (lf 2056315) (lf 8191048001141289992206) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 1008923973604081750) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222010417) (lf 7896161321232462676012) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 1044943972181000243) (lf 16443613413) (lf 16443613413)) (node (lf 9408965512754617893054) (lf 6936768489915630878746) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15637881001) (lf 7896017195049270280216) (lf 15637881001) (lf 15637881001)) (node (lf 1925339) (lf 131954818629690) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 84671522357256) (lf 1941613) (lf 1941613)) (node (lf 3277083) (lf 122060555403356) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 127558247841886) (lf 155653)) (node (lf 1417261) (lf 900822190256504856) (lf 1417261) (lf 1417261)) (node (lf 14832771277) (lf 8486511182484352008250) (lf 14832771277) (lf 14832771277)) (node (lf 1639378441399517284) (lf 8117261021547782684680) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9961593105863866925062) (lf 3244381) (lf 8707854109065387671632) (lf 9961593105863866925062)) (node (lf 1387172460663054386) (lf 1080962877084827676) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1108007568553951382) (lf 1144050660901109880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445818464107209818288) (lf 8559982881516640485388) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1515673) (lf 711654512359882780) (lf 1515673) (lf 1515673)) (node (lf 33539064504365) (lf 8412724190796216795166) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424395685918) (lf 10335182874) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523833403) (lf 96766553096206) (lf 8523833403) (lf 8523833403))) (node (node (lf 12953313437) (lf 1026943869671735392) (lf 12953313437) (lf 12953313437)) (node (lf 11806492703664705601592) (lf 9150548925446248644652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 61029942616135) (lf 1112519963132674118) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023808609) (lf 8560081968405024210970) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1006706695) (lf 3309873) (lf 8707755012281399296048) (lf 1006706695)) (node (lf 26941189316623) (lf 1080981568514342936) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 9371954901322555981888) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8117360100739585015816) (lf 1957999) (lf 1957999))) (node (node (lf 1712265) (lf 3457383) (lf 8707908158857985982556) (lf 1712265)) (node (lf 2023609) (lf 9150539909450900865052) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 1112497968739041288) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 7674638245168773726220) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069837) (lf 864777999202385950) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714830349899516968988) (lf 8264925063722461151272) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329693) (lf 16577511494) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492541) (lf 8707655914397899292686) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11611218083) (lf 138554572365948) (lf 11611218083) (lf 11611218083)) (node (lf 15369609417) (lf 8486340039101441851438) (lf 15369609417) (lf 15369609417)) (node (lf 9076870067985174806694) (lf 1071971068510322768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358904033) (lf 8781587012478017601562) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 8781695110963702595632) (lf 7305658333200028598407)) (node (lf 26941189365801) (lf 6862900449926877265948) (lf 26941189365801) (lf 26941189365801)) (node (lf 184724396580942) (lf 136355549610104) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773485231) (lf 8781587002582412951560) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295670931) (lf 3359091) (lf 14295670931) (lf 14295670931)) (node (lf 4362543145) (lf 9150611967044938924060) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605853) (lf 16577036300) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114405) (lf 8781541968785162420236) (lf 16712114405) (lf 16712114405))) (node (node (lf 1548445) (lf 1026916381881040942) (lf 1548445) (lf 1548445)) (node (lf 139100905906333) (lf 8486511172588747358248) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101305041) (lf 15973376110) (lf 15101305041) (lf 15101305041)) (node (lf 141304224522429) (lf 8707800029585975410702) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6912548903) (lf 9150287705672744402968) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575865450695) (lf 9298194936729743179822) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136904835915977) (lf 1071986465699643500) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195139) (lf 120958090969136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122891) (lf 3162443) (lf 8191345269503022563398) (lf 122891)) (node (lf 12953460905) (lf 7084324429206577840156) (lf 12953460905) (lf 12953460905)) (node (lf 981902380739747986) (lf 1135039061855010902) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419363537) (lf 6936615359831718608908) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399003) (lf 8264952079822667284510) (lf 34638710399003) (lf 34638710399003)) (node (lf 9298167940976811344076) (lf 1112518859728715788) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2039929) (lf 9445732841830971326476) (lf 2039929) (lf 2039929))) (node (node (lf 10671579287) (lf 123158725222496) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 900818893063749676) (lf 12953575599) (lf 12953575599)) (node (lf 15638241507) (lf 990895278289027123) (lf 15638241507) (lf 15638241507)) (node (lf 141304358985967) (lf 9445804900524521013262) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57728185999369) (lf 9150341748868272947224) (lf 57728185999369) (lf 57728185999369)) (node (lf 876623) (lf 1080987067951611956) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 5682236760618164142088) (lf 1925227) (lf 1925227)) (node (lf 3162383) (lf 122059079008326) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3375401) (lf 129757942218856) (lf 548871)) (node (lf 59927477723149) (lf 8486340027006813945880) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679501) (lf 9150611983537613340730) (lf 1679501) (lf 1679501)) (node (lf 1639378441399468076) (lf 8781343808202534502408) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 11745353871) (lf 3162463) (lf 8707863116264642429008) (lf 11745353871)) (node (lf 1515701) (lf 8264979100320919928860) (lf 1515701) (lf 1515701)) (node (lf 6510272597) (lf 1112466082901360648) (lf 6510272597) (lf 6510272597)) (node (lf 1007667) (lf 96766418878476) (lf 1007667) (lf 1007667))) (node (node (lf 50029859676187) (lf 109961632899100) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860077) (lf 9298167906335885885470) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099679) (lf 936833390257528858) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599003) (lf 120955809267726) (lf 16980599003) (lf 16980599003))) (node (node (lf 1843359) (lf 1117015862219309152) (lf 1843359) (lf 1843359)) (node (lf 17248559295) (lf 9150593961442522431532) (lf 17248559295) (lf 17248559295)) (node (lf 108203214782563297027211302) (lf 990906279244038224) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 70926889590849) (lf 8117414153830718210074) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 8560226095687728234544) (lf 1543626759)) (node (lf 61027123585039) (lf 8486511163792654336024) (lf 61027123585039) (lf 61027123585039)) (node (lf 14966989007) (lf 9298276011418640646208) (lf 14966989007) (lf 14966989007)) (node (lf 69826438291503) (lf 8117414143935113560072) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 3539307) (lf 9445795936206219739228) (lf 1204243)) (node (lf 1564839) (lf 1080981568782778396) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 999897532694511624) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 8707655913298387664908) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1279072875734867994) (lf 131951999672350) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 103916399665325) (lf 8486313014205142695976) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321745) (lf 16577691740) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672658419772) (lf 8560136005003482988558) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15369347235) (lf 5829873772398985314328) (lf 15369347235) (lf 15369347235)) (node (lf 14228750536) (lf 1008916279371497518) (lf 14228750536) (lf 14228750536)) (node (lf 66527500754985) (lf 999920071542030428) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224751809) (lf 8707854079378573721626) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1188963496369373188) (lf 3375425) (lf 8560181066288524214332) (lf 1188963496369373188)) (node (lf 1369121227842879528) (lf 9150296715071022415900) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16174948557) (lf 8265105231896812109908) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 8707854069482969071624) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966516727954) (lf 3252619) (lf 98966516727954) (lf 98966516727954)) (node (lf 8120639529) (lf 1117024659453181980) (lf 8120639529) (lf 8120639529)) (node (lf 12839366271999406669852) (lf 891789696731340812) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549845) (lf 8560226075896518934540) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832607389) (lf 864793392365174842) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808194401632412) (lf 9371954888128416448552) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 1112492473865175088) (lf 6913040483) (lf 6913040483)) (node (lf 139104127525053) (lf 8560280120191559106574) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11342766215) (lf 6641539518842936737816) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575865442438) (lf 7822257255745224917044) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789388457) (lf 1153052358504087662) (lf 132506789388457) (lf 132506789388457)) (node (lf 3383707) (lf 130853695766576) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1269899) (lf 3293515) (lf 9445723866517553774662) (lf 1269899)) (node (lf 8855301943827497320616) (lf 6862972507520915324956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1745107) (lf 1117024664016584800) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 8190993956846249820172) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 138001528627387) (lf 9297969747952281223198) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298154428528259072156) (lf 12013649934) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303956283625) (lf 9445804899425009385484) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10671546511) (lf 16107765899) (lf 10671546511) (lf 10671546511)) (node (lf 17114325179) (lf 9297996777246626889772) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 1112519962461585468) (lf 1876195) (lf 1876195)) (node (lf 141304358756543) (lf 114359544709146) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15637749927) (lf 8264916047727113371672) (lf 15637749927) (lf 15637749927)) (node (lf 1695949) (lf 1117024661063794740) (lf 1695949) (lf 1695949)) (node (lf 13355992209000642732130) (lf 7305550239107557474312) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3293455) (lf 140750776959046) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 140753327095916) (lf 1204359)) (node (lf 15906250925) (lf 1008916277895102488) (lf 15906250925) (lf 15906250925)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 114358336749576) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171593) (lf 3539297) (lf 9445777915210640457808) (lf 1171593)) (node (lf 516153) (lf 8265006121918684200988) (lf 516153) (lf 516153)) (node (lf 6510272537) (lf 12013600776) (lf 6510272537) (lf 6510272537)) (node (lf 2007267) (lf 120955675049996) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 1035913685531148316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723839311925) (lf 1117024659587399710) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 1112518860668239898) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816699) (lf 130851414065166) (lf 17114816699) (lf 17114816699))) (node (node (lf 1581209) (lf 1144037459983581280) (lf 1581209) (lf 1581209)) (node (lf 17248559293) (lf 1135039059036438572) (lf 17248559293) (lf 17248559293)) (node (lf 131407277777063) (lf 999913478498795600) (lf 131407277777063) (lf 131407277777063)) (node (lf 14167680482238421467200) (lf 7674737332057157451802) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 8560280138883256778800) (lf 10134560903)) (node (lf 131403384938639) (lf 8486529178191163850776) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 131955758268502) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538181550126) (lf 8191246156226359771144) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1728659) (lf 3260781) (lf 9445777922907221852254) (lf 1728659)) (node (lf 2023591) (lf 8412724189696705167388) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 1062947927477813256) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 8117414146134136815628) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684861595) (lf 109962438205480) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 8486340035802906968104) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695248) (lf 16577708126) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224768221) (lf 8191246159524894654478) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15369412781) (lf 6641530511643681980440) (lf 15369412781) (lf 15369412781)) (node (lf 1630279) (lf 1117002670428586030) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311464) (lf 1112516666208354398) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 141303956119745) (lf 8707908122574102265882) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11342520455) (lf 3522881) (lf 8781641074365243818044) (lf 11342520455)) (node (lf 106114751783081) (lf 8264898035527627112476) (lf 106114751783081) (lf 106114751783081)) (node (lf 16175079633) (lf 1080990368634028116) (lf 16175079633) (lf 16175079633)) (node (lf 9372022478413690945710) (lf 8707863076682223829000) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 116560313417880) (lf 3449251) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622837) (lf 9372080982320913285148) (lf 16711622837) (lf 16711622837)) (node (lf 123709890978005) (lf 1112503466565697548) (lf 123709890978005) (lf 123709890978005)) (node (lf 991351) (lf 8191345237617185357836) (lf 991351) (lf 991351))) (node (node (lf 121508719730829) (lf 1116994971498381370) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592287) (lf 9150620980841263448104) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 1112503468981616688) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513899808129212) (lf 8560289127390813863950) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745419399) (lf 8486213926217247342616) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035271) (lf 9150422829054728552500) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 6493884492663606050824) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293449) (lf 120958896275516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1206988891270258698) (lf 3244369) (lf 9445732873716808532038) (lf 1206988891270258698)) (node (lf 417811) (lf 1080959578549895196) (lf 417811) (lf 417811)) (node (lf 2007253) (lf 9372063005305799114848) (lf 2007253) (lf 2007253)) (node (lf 132507057660081) (lf 9445372553860781031436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 3309953) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 8486340030305348829214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001951) (lf 891811142040076302) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315284664) (lf 7305604285601620901902) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14966841503) (lf 1026937272601968724) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751483038) (lf 131954818514988) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16443580645) (lf 1112503470458011718) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099734106302) (lf 129752707727386) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11879653513) (lf 6862972505321892069400) (lf 11879653513) (lf 11879653513)) (node (lf 1794255) (lf 1080969476167958586) (lf 1794255) (lf 1794255)) (node (lf 16040943843) (lf 8707502788712033533960) (lf 16040943843) (lf 16040943843)) (node (lf 3490073) (lf 129756331606096) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335443) (lf 3522863) (lf 7674737344151785357360) (lf 1335443)) (node (lf 15906218125) (lf 7896161310237346398232) (lf 15906218125) (lf 15906218125)) (node (lf 5436465167) (lf 1080981571198697536) (lf 5436465167) (lf 5436465167)) (node (lf 8855504637150434525356) (lf 129751499767816) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026907785) (lf 3539301) (lf 8560289170271767347292) (lf 14026907785)) (node (lf 1515699) (lf 1035937875927810076) (lf 1515699) (lf 1515699)) (node (lf 8120868889) (lf 846775145363636232) (lf 8120868889) (lf 8120868889)) (node (lf 2023651) (lf 130851279847436) (lf 2023651) (lf 2023651))) (node (node (lf 8043618171440365453450) (lf 1134992877333479452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33538661785629) (lf 1080958479843557416) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371950412022486253726) (lf 12617932860) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2072701) (lf 7674638246268285353998) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1135032459752079460) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 8486313017503677579310) (lf 581699) (lf 581699)) (node (lf 9076870068535266394310) (lf 1112516665268830288) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304359002361) (lf 8117504225823265783834) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 8560289146082511536176) (lf 11208351879)) (node (lf 1071953480082833550) (lf 9298194924635115274264) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1712209) (lf 1135030264822464608) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 9445624753240890982408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147957907) (lf 3211631) (lf 12147957907) (lf 12147957907)) (node (lf 4362543157) (lf 9298167905236374257692) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 806222408020246540) (lf 14698569883) (lf 14698569883)) (node (lf 7852564565) (lf 8117459182130410602508) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832345243) (lf 109962706640940) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472877) (lf 1080969474959999016) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490641) (lf 16577790056) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224719085) (lf 9445624756539425865742) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125356406571170) (lf 8264843990133075312664) (lf 125356406571170) (lf 125356406571170)) (node (lf 98531217821735768159698950) (lf 1080987067548958766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659657) (lf 1062977067421630568) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770506746634698944) (lf 9445795899922336022554) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 8560226107782356140102) (lf 110512261243017)) (node (lf 132503030833321) (lf 9150341751067296202780) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698586323) (lf 9298167937122211463254) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107185) (lf 9445795890026731372552) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 8264916051025648255006) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928845) (lf 1044933529236733964) (lf 123709890928845) (lf 123709890928845)) (node (lf 2040055) (lf 9445723834631716569100) (lf 2040055) (lf 2040055))) (node (node (lf 52231030431759) (lf 131954281373760) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341883) (lf 900815594528817196) (lf 8523341883) (lf 8523341883)) (node (lf 59930430972003) (lf 1112518862144634928) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023726687) (lf 8781695092272004923406) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1384489) (lf 6862945483724127797272) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 9298023803242437673012) (lf 14027399305) (lf 14027399305)) (node (lf 8855486620552901755048) (lf 8117197971152999383048) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244301) (lf 130854501072956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 918828892453707914) (lf 3227993) (lf 9445795924111591833670) (lf 918828892453707914)) (node (lf 1466515) (lf 7896017197248293535772) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 1117024664285020260) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419117745) (lf 7305604284502109274124) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253527) (lf 1008889888743620632) (lf 1253527) (lf 1253527)) (node (lf 35738222026805) (lf 9150539910550412492830) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 1112516660839645198) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523849851) (lf 8559982882616152113166) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592731) (lf 1026938372113596502) (lf 122608365592731) (lf 122608365592731)) (node (lf 70922862567473) (lf 8265096202707324796972) (lf 70922862567473) (lf 70922862567473)) (node (lf 1941733) (lf 1044943977214443590) (lf 1941733) (lf 1941733)) (node (lf 2105473) (lf 7305703371390492999706) (lf 2105473) (lf 2105473))) (node (node (lf 15637749897) (lf 8264952076524132401176) (lf 15637749897) (lf 15637749897)) (node (lf 1794187) (lf 1117002671233892410) (lf 1794187) (lf 1794187)) (node (lf 68726792478821) (lf 6493947543058389352456) (lf 68726792478821) (lf 68726792478821)) (node (lf 3375389) (lf 127558113624156) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3408159) (lf 129757271130206) (lf 548869)) (node (lf 33538393350157) (lf 7896044216647034552344) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906513101) (lf 1080987068354265146) (lf 15906513101) (lf 15906513101)) (node (lf 1639370194860933164) (lf 8191047997842755108872) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9961593105864873598986) (lf 3277149) (lf 8781641085360360095824) (lf 9961593105864873598986)) (node (lf 1387172460931489842) (lf 9150395794262824747036) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1108003719927611542) (lf 1144052859924365436) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445818464106941382832) (lf 8707556834106585333772) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393353) (lf 756690508633669660) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504349) (lf 8486511167091189219358) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195735) (lf 12013748250) (lf 123710025195735) (lf 123710025195735)) (node (lf 8255266875) (lf 103363622961166) (lf 8255266875) (lf 8255266875))) (node (node (lf 1302681) (lf 131956428505099) (lf 1302681) (lf 1302681)) (node (lf 11806492703664705601584) (lf 8412724198492798189612) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 108203214782563847118798886) (lf 1153030368271532102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70927023808577) (lf 8707655920994969059354) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1543577607) (lf 3326257) (lf 8781541988576371720240) (lf 1543577607)) (node (lf 34637904994319) (lf 9150548914451132366872) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 1117024661869101120) (lf 6375989263) (lf 6375989263)) (node (lf 69826438324327) (lf 8560081958509419560968) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202697) (lf 3539303) (lf 8781695135152958406748) (lf 14027202697)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 6376104027) (lf 936847137911209992) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 8117360102938608271372) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569883) (lf 963857191004717086) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187765) (lf 9150368779262130241576) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338129) (lf 13960110160) (lf 6510338129) (lf 6510338129)) (node (lf 70926889361469) (lf 8781442890692871716878) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12148088995) (lf 1135043454868357240) (lf 12148088995) (lf 12148088995)) (node (lf 15369674953) (lf 9150422825756193669166) (lf 15369674953) (lf 15369674953)) (node (lf 1908841) (lf 1153035865829670992) (lf 1908841) (lf 1908841)) (node (lf 141304358904001) (lf 9445669799132769419290) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1122313) (lf 3277117) (lf 8781713125362212110384) (lf 1122313)) (node (lf 35737416622125) (lf 7895918118056491204636) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580942) (lf 138554572865660) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 9445669789237164769288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295474329) (lf 3391859) (lf 14295474329) (lf 14295474329)) (node (lf 4362543129) (lf 9298185919634883772444) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057693) (lf 1112485874379390988) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114389) (lf 9445624755439914237964) (lf 16712114389) (lf 16712114389))) (node (node (lf 1810589) (lf 131953073414190) (lf 1810589) (lf 1810589)) (node (lf 7084401006900703232156) (lf 1080987067146305576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 17248821469) (lf 16577839214) (lf 17248821469) (lf 17248821469)) (node (lf 139104664527069) (lf 8781587005880947834894) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6912598055) (lf 9297861658262689251352) (lf 6912598055) (lf 6912598055)) (node (lf 963883583378350214) (lf 1117024660661141550) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136904835915945) (lf 1112519965682810988) (lf 136904835915945) (lf 136904835915945)) (node (lf 3318163) (lf 122057602613296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 3195211) (lf 8560280150977884684358) (lf 221195)) (node (lf 132504104607913) (lf 900814493943431196) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 1080989269927690336) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 7305550241306580729868) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893319) (lf 3539325) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751533025091634) (lf 8412526032412612132894) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8265136760400524181660) (lf 1071955127001006092) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8121131113) (lf 8707908114877520871436) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671579279) (lf 125357748478052) (lf 10671579279) (lf 10671579279)) (node (lf 17114341567) (lf 9297969755648862617644) (lf 17114341567) (lf 17114341567)) (node (lf 15638241507) (lf 990895280101228604) (lf 15638241507) (lf 15638241507)) (node (lf 141304358985951) (lf 96767358402586) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10920940896786848227366) (lf 900814493674995736) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 647179) (lf 9150593965840568942644) (lf 647179) (lf 647179)) (node (lf 7449976939) (lf 78074452492296) (lf 7449976939) (lf 7449976939)) (node (lf 3211535) (lf 127556637229126) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3408169) (lf 130857453863016) (lf 548883)) (node (lf 1351139265865973805) (lf 9150422813661565763608) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 15906611405) (lf 9150620990736868098106) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639781) (lf 96766150443016) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7600842271574514024582) (lf 3277151) (lf 8781650092559614853200) (lf 7600842271574514024582)) (node (lf 1548469) (lf 9150422815860589019164) (lf 1548469) (lf 1548469)) (node (lf 8120885333) (lf 806222407751811080) (lf 8120885333) (lf 8120885333)) (node (lf 111830139851395718072385586) (lf 103363488743436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 963856091493089308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860061) (lf 9150611968144450551838) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579599) (lf 936847139119169562) (lf 140202699579599) (lf 140202699579599)) (node (lf 16980598971) (lf 122055320911886) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286297) (lf 1135030259721961483) (lf 1286297) (lf 1286297)) (node (lf 12953559225) (lf 9298167914032467279916) (lf 12953559225) (lf 12953559225)) (node (lf 131407277777123) (lf 990906275217506384) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889394241) (lf 8560136011600552755226) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617368583) (lf 3506485) (lf 8707800048277673082928) (lf 2617368583)) (node (lf 11142328850567662002214) (lf 1080987066072563736) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040730831) (lf 9372081002112122585152) (lf 16040730831) (lf 16040730831)) (node (lf 13503584176538450182222) (lf 8781496930589865377800) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10109185075051814371347) (lf 3178861) (lf 9445804943405474496604) (lf 10109185075051814371347)) (node (lf 1564823) (lf 9150548916650155622428) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 1112511162878771208) (lf 14967087323) (lf 14967087323)) (node (lf 2007157) (lf 8781442889593360089100) (lf 2007157) (lf 2007157))) (node (node (lf 1279072875734867980) (lf 1116979578335592478) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 103916399665309) (lf 1080962877890134056) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838173) (lf 14898937907) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658288700) (lf 8781496933888400261134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12148121769) (lf 6198808653873847435288) (lf 12148121769) (lf 12148121769)) (node (lf 15302492360) (lf 1026930677881012270) (lf 15302492360) (lf 15302492360)) (node (lf 66527500738601) (lf 1112518865097424988) (lf 66527500738601) (lf 66527500738601)) (node (lf 141304224686305) (lf 8781641055673546145818) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1188972292462395396) (lf 3408193) (lf 8707755018878469062716) (lf 1188972292462395396)) (node (lf 1369129474381430828) (lf 9297870667660967264284) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 132506252353737) (lf 1080981572540874836) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855513644349823500462) (lf 8781641045777941495816) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116558702772370) (lf 3375481) (lf 116558702772370) (lf 116558702772370)) (node (lf 8120639513) (lf 1135039057962696732) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861148) (lf 891811141905858572) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549813) (lf 8707800028486463782924) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861581) (lf 1008908580441292858) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808193998979228) (lf 1080989266169593896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 1112497971423395888) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345131228) (lf 8707854072781503954958) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503532199) (lf 6862900447727854010392) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 8264979113515059462196) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 5239505895649074839560) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178761) (lf 140749300564016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155085) (lf 3342667) (lf 8560289158177139441734) (lf 1155085)) (node (lf 434227) (lf 900815593455075356) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 1135039062526099552) (lf 16443482325) (lf 16443482325)) (node (lf 132507057856689) (lf 8559928838321111941132) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 7822257243650597011486) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976408625308) (lf 16577052686) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956185273) (lf 84671925010446) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966579351) (lf 16107765827) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 900825490133614636) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 936857579513495603) (lf 15906709733) (lf 15906709733)) (node (lf 140204578824415) (lf 120956614574106) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 128104984289447) (lf 1080958478769815576) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794253) (lf 1135039059573309492) (lf 1794253) (lf 1794253)) (node (lf 16040960235) (lf 8117206978352254140424) (lf 16040960235) (lf 16040960235)) (node (lf 3326223) (lf 120960238452816) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 8117414165925346115632) (lf 1335431)) (node (lf 130304812916909) (lf 131954818351128) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 1035937878343729216) (lf 5436465223) (lf 5436465223)) (node (lf 132507057627309) (lf 120955406614536) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1450127) (lf 3375461) (lf 8781713142954398154832) (lf 1450127)) (node (lf 466967) (lf 1080969474154692636) (lf 466967) (lf 466967)) (node (lf 8120885273) (lf 16577003528) (lf 8120885273) (lf 8120885273)) (node (lf 2007251) (lf 122055186694156) (lf 2007251) (lf 2007251))) (node (node (lf 6862900449933387776138) (lf 131951865454620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738221912093) (lf 1135039058096914462) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194654) (lf 12013928496) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16846250171) (lf 140747018862606) (lf 16846250171) (lf 16846250171))) (node (node (lf 1843353) (lf 1035953267949748324) (lf 1843353) (lf 1843353)) (node (lf 17248559289) (lf 1144046258291195948) (lf 17248559289) (lf 17248559289)) (node (lf 128108608413863) (lf 999913474472263760) (lf 128108608413863) (lf 128108608413863)) (node (lf 14167680482238421270592) (lf 8560181047596826542106) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 8707854091473201627184) (lf 11208302727)) (node (lf 131404458745999) (lf 9150611964845915668504) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 1117010368754810966) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 8560181037701221892104) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 3309933) (lf 8781713150650979549278) (lf 10403111059)) (node (lf 2023575) (lf 8486511165991677591580) (lf 2023575) (lf 2023575)) (node (lf 14967070931) (lf 1112518859460280328) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 8560136003903971360780) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832345243) (lf 1026913083346157608) (lf 14832345243) (lf 14832345243)) (node (lf 106115557138605) (lf 1080966176425066536) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212113) (lf 15570108467) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224768189) (lf 8560181040999756775438) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 98967590600866) (lf 6862891440528599253016) (lf 98967590600866) (lf 98967590600866)) (node (lf 12027736550504854511682) (lf 1144024268192858158) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361843598295080) (lf 1112518865231642718) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 9482770506747171700960) (lf 8781695098869074690074) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13490004103) (lf 3547567) (lf 8781695117560772362300) (lf 13490004103)) (node (lf 11879702697) (lf 8412471988117571960860) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906966728) (lf 1117024663211278420) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107241) (lf 8781650052977196253192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 6862945487022662680606) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218715) (lf 990890333708189708) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040503) (lf 8560280119092047478796) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 1135009370007896122) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1117024660258488360) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 1112510066051481648) (lf 15504007331) (lf 15504007331)) (node (lf 9335178535360133824700) (lf 8707863079980758712334) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503581351) (lf 9150296712871999160344) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 9297996781644673400884) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 6936606350433440595976) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326217) (lf 122058407919676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9887652997285959254020) (lf 3260753) (lf 8707908146763358076998) (lf 9887652997285959254020)) (node (lf 1482931) (lf 9150368772665060474908) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 9372081019704308629600) (lf 1761367) (lf 1761367)) (node (lf 141303419314385) (lf 84671790792716) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910025) (lf 702645114081869848) (lf 1677910025) (lf 1677910025)) (node (lf 1126003273486450842) (lf 9150422816960100646942) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701855) (lf 990890333842407438) (lf 69825498701855) (lf 69825498701855)) (node (lf 1121531563521933496) (lf 7674539167076483022862) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87421577519247) (lf 131955623551060) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 1117002670294368300) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 990900775847247923) (lf 1908965) (lf 1908965)) (node (lf 9445881521099733975230) (lf 130852219371546) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637815465) (lf 9297942723055982067736) (lf 15637815465) (lf 15637815465)) (node (lf 1925327) (lf 9298023806540972556346) (lf 1925327) (lf 1925327)) (node (lf 16846282987) (lf 8781289765007005958152) (lf 16846282987) (lf 16846282987)) (node (lf 3162395) (lf 130855843250256) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 89070240874630) (lf 3178801) (lf 8117459201921619902512) (lf 89070240874630)) (node (lf 130304812884109) (lf 8265096191712208519192) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 1080987068756918336) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368015970476) (lf 130851011411976) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1450125) (lf 3359079) (lf 8707863122861712195676) (lf 1450125)) (node (lf 1564857) (lf 131954818383900) (lf 1564857) (lf 1564857)) (node (lf 8120967193) (lf 891787497708085256) (lf 8120967193) (lf 8120967193)) (node (lf 2023603) (lf 140746884644876) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 1144000076588236828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570810925) (lf 6641611585233067819048) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 12617441340) (lf 1843297) (lf 1843297)) (node (lf 68727732019293) (lf 8117360104038119899150) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1368227) (lf 1144039659006836836) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7822257252446690033710) (lf 680003) (lf 680003)) (node (lf 9076870068535266394278) (lf 1062963873282097232) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304359002305) (lf 8191291202118238208026) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 8707863098672456384560) (lf 13355835527)) (node (lf 1071961176731410574) (lf 1117024659184746520) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 184724396580942) (lf 1144037464077221984) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 8117504215927661133832) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295441555) (lf 3285391) (lf 14295441555) (lf 14295441555)) (node (lf 3825639465) (lf 9371954881531346681884) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 1112467182681440268) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 8191246158425383026700) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386186381) (lf 1026915282369413164) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 963880282695057448) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321425) (lf 15839158380) (lf 15101321425) (lf 15101321425)) (node (lf 141304224719037) (lf 8117504219226196017166) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125356406571176) (lf 8412417942723020161048) (lf 125356406571176) (lf 125356406571176)) (node (lf 127008023060679) (lf 9150593962542034059310) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 1062977063395098728) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482770504547611443392) (lf 103365904662576) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 900812294652502150) (lf 3260743) (lf 8707800060372300988486) (lf 900812294652502150)) (node (lf 12953460909) (lf 9297915703657241051164) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 1080989269256601686) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363561) (lf 5682236762817187397644) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080563219) (lf 3375485) (lf 2080563219) (lf 2080563219)) (node (lf 16711622809) (lf 7895990176750040891422) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 1062926485121556492) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089207) (lf 8560289126291302236172) (lf 2089207) (lf 2089207))) (node (node (lf 10551816850382935736334) (lf 1116998270033264704) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 8486285994806401679404) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418583777378) (lf 1071955129416925232) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 115457138711704186634747966) (lf 9445777878926756741134) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 26940786663433) (lf 8264898033328603856920) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638012041) (lf 131954818580532) (lf 15638012041) (lf 15638012041)) (node (lf 9150634525732254580904) (lf 8190984947447971807240) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260685) (lf 140750105870396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171471) (lf 3277145) (lf 9445804931310846591046) (lf 1171471)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 1117024664419237990) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445818464107210014928) (lf 7674539165976971395084) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893321) (lf 1026904287253135384) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 8265105202209998159902) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664186958) (lf 1062947927880466446) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389615723) (lf 8707556835206096961550) (lf 8389615723) (lf 8389615723))) (node (node (lf 122608365592719) (lf 131955757334539) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862534705) (lf 1080980470344876076) (lf 70922862534705) (lf 70922862534705)) (node (lf 2007269) (lf 1044943973187911750) (lf 2007269) (lf 2007269)) (node (lf 70927023841401) (lf 7674638252865355120666) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 128105521225897) (lf 8412526029114077249560) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925259) (lf 8486457139288823463994) (lf 1925259) (lf 1925259)) (node (lf 59930565189677) (lf 6936669400828223897608) (lf 59930565189677) (lf 59930565189677)) (node (lf 3391773) (lf 129757136912476) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 130856782774366) (lf 90119)) (node (lf 59927477755949) (lf 8264979098121896673304) (lf 59927477755949) (lf 59927477755949)) (node (lf 1810637) (lf 9150593969139103825978) (lf 1810637) (lf 1810637)) (node (lf 1639378441399517228) (lf 8559982879317617229832) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 81605370723245044522893318) (lf 3293533) (lf 9445723872015111913552) (lf 81605370723245044522893318)) (node (lf 12685090997) (lf 9297969746852769595420) (lf 12685090997) (lf 12685090997)) (node (lf 1108007568553853078) (lf 2023475) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445818463007429755056) (lf 8781343810401557757964) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416393353) (lf 783712106397941788) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 1080987066475216926) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 16577151002) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833147) (lf 108861181181966) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100797081) (lf 131956428857440) (lf 15100797081) (lf 15100797081)) (node (lf 11806492703664571351088) (lf 8486511174787770613804) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 108203214755541699262988326) (lf 1153057307581481030) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70927023611969) (lf 8781442897289941483546) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617319431) (lf 3375413) (lf 8117504237917893689392) (lf 2617319431)) (node (lf 61026184060943) (lf 9298122867041077215256) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 1135039060378615872) (lf 7449731087) (lf 7449731087)) (node (lf 61030076833839) (lf 8707655911099364409352) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1712305) (lf 3211625) (lf 9445777921807710224476) (lf 1712305)) (node (lf 1466535) (lf 8412679153700431380508) (lf 1466535) (lf 1466535)) (node (lf 8255152219) (lf 1112503466297262088) (lf 8255152219) (lf 8255152219)) (node (lf 1859763) (lf 8191147079233580695564) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 1008893187278503966) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 9371729708147047514152) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838175) (lf 16577593424) (lf 8657838175) (lf 8657838175)) (node (lf 68727329366109) (lf 7305757407988951777294) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15369314467) (lf 1144050654123114616) (lf 15369314467) (lf 15369314467)) (node (lf 15369674957) (lf 900825490267832366) (lf 15369674957) (lf 15369674957)) (node (lf 66527500755045) (lf 1153057308252569680) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224751857) (lf 8191345245313766752282) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 22541666164741) (lf 3309885) (lf 7674737350748855124028) (lf 22541666164741)) (node (lf 35737416622121) (lf 8264852999531353325596) (lf 35737416622121) (lf 35737416622121)) (node (lf 22549364817) (lf 139654084493438) (lf 22549364817) (lf 22549364817)) (node (lf 140203773255855) (lf 8191345235418162102280) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295670937) (lf 3473779) (lf 14295670937) (lf 14295670937)) (node (lf 8120705081) (lf 9150620974244193681436) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 846775145632071692) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114357) (lf 8117504218126684389388) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861581) (lf 1144009972192886830) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401697964) (lf 9150593959243499175976) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821457) (lf 17181335680) (lf 17248821457) (lf 17248821457)) (node (lf 139104664527037) (lf 9445669792535699652622) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11342766243) (lf 6198817661073102192664) (lf 11342766243) (lf 11342766243)) (node (lf 1035941177416278150) (lf 7084387492795500675124) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136905372803301) (lf 1153051258992459884) (lf 136905372803301) (lf 136905372803301)) (node (lf 3514795) (lf 127555160834096) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155211) (lf 3244363) (lf 8707854103567829532742) (lf 1155211)) (node (lf 16174686377) (lf 1080958479038251036) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 9298185957018279116896) (lf 14832804051) (lf 14832804051)) (node (lf 132507191877809) (lf 7674485122781442850828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 8486313008707584557086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 1112519959240359948) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034793) (lf 8781713105571002810380) (lf 8658034793) (lf 8658034793))) (node (node (lf 12819095707) (lf 126457260105830) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 7084387488397454164012) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 1112510066856788028) (lf 15906676963) (lf 15906676963)) (node (lf 141304358887647) (lf 103364428267546) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11879653543) (lf 7822194189957278826520) (lf 11879653543) (lf 11879653543)) (node (lf 876635) (lf 9298167918430513791028) (lf 876635) (lf 876635)) (node (lf 7315742819) (lf 6493893499862860808200) (lf 7315742819) (lf 7315742819)) (node (lf 3244303) (lf 129755660517446) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 140753058660456) (lf 77978150488493595035746308)) (node (lf 12685025453) (lf 9297996766251510611992) (lf 12685025453) (lf 12685025453)) (node (lf 14832738445) (lf 1117024661466447930) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091621) (lf 103363220307976) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171597) (lf 3318163) (lf 9445732879214366670928) (lf 1171597)) (node (lf 16443220149) (lf 9297996768450533867548) (lf 16443220149) (lf 16443220149)) (node (lf 5839167513) (lf 1112467182413004808) (lf 5839167513) (lf 5839167513)) (node (lf 2023669) (lf 108861046964236) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897477251082) (lf 1008892087766876188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738221977645) (lf 9150620975343705309214) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 936833392875012122) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816747) (lf 127552879132686) (lf 17114816747) (lf 17114816747))) (node (node (lf 1581213) (lf 1135030260728823904) (lf 1581213) (lf 1581213)) (node (lf 12953559217) (lf 9371954890327439704108) (lf 12953559217) (lf 12953559217)) (node (lf 128108608643271) (lf 1112510068198965328) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926620958785) (lf 8707709964190497603610) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4764852231) (lf 3522869) (lf 8781587024572645507120) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 9150593950447406153752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972615) (lf 1117009269243183188) (lf 14966972615) (lf 14966972615)) (node (lf 13503516619794991923246) (lf 7674737322161552801800) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237139) (lf 3195245) (lf 8707908159957497610334) (lf 1237139)) (node (lf 2023615) (lf 9298122869240100470812) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 1044933528968298504) (lf 14832853203) (lf 14832853203)) (node (lf 8389599349) (lf 9445525676248111906828) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286299) (lf 1134993976845107230) (lf 1286299) (lf 1286299)) (node (lf 139100906021045) (lf 9150395800859894513704) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313297) (lf 14899634270) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852565098911132447113276) (lf 7674737325460087685134) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15369347241) (lf 6346382606463792283672) (lf 15369347241) (lf 15369347241)) (node (lf 15302557896) (lf 1035937877135769646) (lf 15302557896) (lf 15302557896)) (node (lf 1621361843598311524) (lf 1071977669606621276) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 141303956250849) (lf 9445723842328297963546) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1188972293469052934) (lf 3440961) (lf 8781541995173441486908) (lf 1188972293469052934)) (node (lf 1369129474381430824) (lf 6641584557038233780252) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101206729) (lf 9150548947436481200212) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762365821102) (lf 9445723832432693313544) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 116560313385106) (lf 3408249) (lf 116560313385106) (lf 116560313385106)) (node (lf 12953526453) (lf 9298275991627431346204) (lf 12953526453) (lf 12953526453)) (node (lf 12839492372788973043740) (lf 1112497969007476748) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443547861) (lf 8781587004781436207116) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345229) (lf 1026922978950807610) (lf 14832345229) (lf 14832345229)) (node (lf 4362592315) (lf 9298185926231953539112) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 936845484885434416) (lf 15772459235) (lf 15772459235)) (node (lf 9445872513900345131196) (lf 8781641049076476379150) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745419427) (lf 8264852997332330070040) (lf 11745419427) (lf 11745419427)) (node (lf 15638012103) (lf 8486340042399976734772) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 5682227753418909384712) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211529) (lf 108864268189756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1206980094170578948) (lf 3178833) (lf 8707863110767084290118) (lf 1206980094170578948)) (node (lf 483379) (lf 7895990175650529263644) (lf 483379) (lf 483379)) (node (lf 1810645) (lf 1144046261780856928) (lf 1810645) (lf 1810645)) (node (lf 141303419347153) (lf 8707502790911056789516) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 855787295844221082) (lf 8264979101420431556638) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 846754799298174990) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284712) (lf 6493947546356924235790) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12819095695) (lf 136352864755832) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 8265006130714777223212) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 936857586157355078) (lf 15906709733) (lf 15906709733)) (node (lf 140203773386943) (lf 122056126218266) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 128104447402121) (lf 9150359763266782461976) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925325) (lf 9298276004821570879540) (lf 1925325) (lf 1925325)) (node (lf 15906726115) (lf 8190993954647226564616) (lf 15906726115) (lf 15906726115)) (node (lf 3358995) (lf 122059750096976) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 8191201142220318539824) (lf 1204363)) (node (lf 12684992653) (lf 1117002668952191000) (lf 12684992653) (lf 12684992653)) (node (lf 6376005711) (lf 131954818678848) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368016167116) (lf 122054918258696) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1712271) (lf 3391845) (lf 9445795929609149972560) (lf 1712271)) (node (lf 516119) (lf 9150449837458353291292) (lf 516119) (lf 516119)) (node (lf 8120967253) (lf 806241099449761800) (lf 8120967253) (lf 8120967253)) (node (lf 2007219) (lf 127552744914956) (lf 2007219) (lf 2007219))) (node (node (lf 8043492070650799079562) (lf 131951864864796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311917) (lf 9298275992726942973982) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 16577331248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16846119099) (lf 6936768483318561112078) (lf 16846119099) (lf 16846119099))) (node (node (lf 1843393) (lf 131956697292900) (lf 1843393) (lf 1843393)) (node (lf 17248559281) (lf 6862999539014284247086) (lf 17248559281) (lf 17248559281)) (node (lf 131407143526599) (lf 1112511167710609488) (lf 131407143526599) (lf 131407143526599)) (node (lf 14167680482238152835136) (lf 8707755000186771390490) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 8781641067768174051376) (lf 13355786375)) (node (lf 855780697969049742) (lf 9298185917435860516888) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972559) (lf 131956429357152) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735787) (lf 8707754990291166740488) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161207443) (lf 3342701) (lf 9445795937305731367006) (lf 14161207443)) (node (lf 9076653869361316282518) (lf 1080987066340999196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846151899) (lf 1071955126732570632) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 8781496932788888633356) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361549) (lf 131952670171176) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472885) (lf 9150422822457658785832) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490653) (lf 15570722920) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180221) (lf 8707754993589701623822) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125355869667490) (lf 7084252369413516525592) (lf 125355869667490) (lf 125355869667490)) (node (lf 12027664488512300269574) (lf 1080981569990737966) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789404901) (lf 1071978769118249054) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506747171700928) (lf 9445777885523826507802) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13490135177) (lf 3162439) (lf 8117504250012521594950) (lf 13490135177)) (node (lf 132504104607919) (lf 8486258964412544385052) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 1080987070233313366) (lf 5839151123) (lf 5839151123)) (node (lf 141303419363565) (lf 9445732839631948070920) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 3539321) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 8264898036627138740254) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766869) (lf 1112510063635562508) (lf 139103053766869) (lf 139103053766869)) (node (lf 974951) (lf 8707854071681992327180) (lf 974951) (lf 974951))) (node (node (lf 52228882915343) (lf 1008911878976176192) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 1135039058768003112) (lf 4228341807) (lf 4228341807)) (node (lf 1053968771944571042) (lf 1112511165563125808) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9445872510601273245884) (lf 8781650056275731136526) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503515783) (lf 9297870665461944008728) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 8265006135112823734324) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 7305541231908302716936) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178765) (lf 127555966140476) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11611119757) (lf 3293521) (lf 9445777909713082318918) (lf 11611119757)) (node (lf 1532083) (lf 6862999529118679597084) (lf 1532083) (lf 1532083)) (node (lf 5839151175) (lf 1080990369707769956) (lf 5839151175) (lf 5839151175)) (node (lf 141303419314353) (lf 6493947545257412608012) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410057) (lf 837753102903230488) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998078618) (lf 1008916278297755678) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938719) (lf 1112510063769780238) (lf 52232909938719) (lf 52232909938719)) (node (lf 1153058410315186360) (lf 8117261024846317568014) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014032031887) (lf 1117009265149542484) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356260913) (lf 1135017068803883052) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443613413) (lf 990900777659367494) (lf 16443613413) (lf 16443613413)) (node (lf 9445881518900173848766) (lf 140747824168986) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12416524425) (lf 6862999526919656341528) (lf 12416524425) (lf 12416524425)) (node (lf 1695883) (lf 1008916280176803898) (lf 1695883) (lf 1695883)) (node (lf 1126030764565946594) (lf 9445372551661757775880) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3195163) (lf 140751448047696) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 872488965) (lf 3211569) (lf 8191246178216592326704) (lf 872488965)) (node (lf 1062952877965025420) (lf 9150539907251877609496) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 9298226494919463764140) (lf 140746616209416) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1712269) (lf 3408231) (lf 8781650099156684619868) (lf 1712269)) (node (lf 1515687) (lf 1135017067730141212) (lf 1515687) (lf 1515687)) (node (lf 1549304248285167640) (lf 891811141637423112) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2056419) (lf 6936768482219049484300) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 810734803673841694) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 6862972514117985091624) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338141) (lf 16577429564) (lf 6510338141) (lf 6510338141)) (node (lf 68727732019261) (lf 8191147080333092323342) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1859747) (lf 136355549110392) (lf 1859747) (lf 1859747)) (node (lf 811075) (lf 8264979110216524578862) (lf 811075) (lf 811075)) (node (lf 9076843046387410583718) (lf 1112518864292118608) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358969569) (lf 8560226083593100328986) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 8781650074967428808752) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 1135039057694261272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184724396580942) (lf 131956697792612) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 8191291192222633558024) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147990675) (lf 3309935) (lf 12147990675) (lf 12147990675)) (node (lf 3825639449) (lf 8486529180390187106332) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 9395658764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 8560181039900245147660) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719730843) (lf 131952939196460) (lf 121508719730843) (lf 121508719730843)) (node (lf 103915996946589) (lf 1008916278968844328) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821471) (lf 16577822828) (lf 17248821471) (lf 17248821471)) (node (lf 141304224653533) (lf 8191291195521168441358) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368103) (lf 8486204919017992585240) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 8486529190285791756334) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789404873) (lf 1071984266676387944) (lf 132506789404873) (lf 132506789404873)) (node (lf 9482761497348356702400) (lf 108863462883376) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1138699) (lf 3293511) (lf 8781587036667273412678) (lf 1138699)) (node (lf 132504104607917) (lf 6641602571436743295004) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1080990368768245846) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 78074720927756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080563207) (lf 3391869) (lf 2080563207) (lf 2080563207)) (node (lf 9150449853405299277976) (lf 8264925058224903012382) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928797) (lf 1062947927746248716) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023655) (lf 8707863078881247084556) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613777399830) (lf 1135012668542779456) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 6862999537914772619308) (lf 8523341855) (lf 8523341855)) (node (lf 1603345245998456930) (lf 1112519961656279088) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 115457138711704186634616894) (lf 8781713106670514438158) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112241161) (lf 8486258962213521129496) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747592) (lf 1080981570393391156) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150666052579047833768) (lf 8559919828922833928200) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293453) (lf 114362497499206) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9961448981879698046982) (lf 3178845) (lf 8191345275000580702288) (lf 9961448981879698046982)) (node (lf 1387141674337476658) (lf 8412526031313100505116) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 122609976533143) (lf 9298276032309361573990) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464107210014896) (lf 8117261023746805940236) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268893321) (lf 131951597019160) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 9150548917749667250206) (lf 35738222026781) (lf 35738222026781)) (node (lf 105784551419033653416149022) (lf 1071955127135223822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615675) (lf 8781343811501069385742) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140077751713934) (lf 131955757768790) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 9150539918246993887276) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 1062958375723958342) (lf 1892455) (lf 1892455)) (node (lf 70927023841377) (lf 8117360110635189665818) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 128105521160329) (lf 8486313005409049673752) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173398220938) (lf 8265105217603160948794) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 68726792478765) (lf 7305604282303086018568) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440925) (lf 130856648556636) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p34349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ce198870d0e9d11c616d820085df09dc177405f802e047c238805f0512040c065405f92ba1bcc415891f125a017c3d7892a80bf1bcc3bd891d12ba247c491847105f224841c2885310aa224c497811f07f60fc4033805f00d213a449384c503323a9478e80f3020202a4711843b003e008c29984252339247e379895d228e11c408f891d07f60fc41fb8069135213a448f85171349247e417901490571bcc4ae9147123a1b8c4aa882b124604244d4891f12952556379895d228e247449781091352255448fc82f0f7120ae379877b08e20be41638387109e234c41586e312ba451c48e86af0502258441787b913520a3448f49a980d214fc2a289a5934a048c78e81572061269603380691cc2055c753496188e2047c48e90148de725748a3891d1f9a1bcc8cc810912be20bc4a589550f16254a4afc9a51352257c3be89608de711c408f80170db61bcc14886c501a126a63c2878b1351268e4d1899ea33b0204891c04b0fc71f8c46c87cc92bb46744ae80671d1525768a381231f85255e4ae89572246262a8cec3f107f6047c0c584e8a3370a8414e817ea333248c497878b125945fe29c84e8a28f01ac7b2501780e21f6446d87cf009521b643683e8a02b0a341a4447180d611c47b24f7980e23c5e21f8d4b8fc2212443c42ef86d20bba238c067202a0fc408f83fb09d214e448e8069031611c40908e611d4e055c4918319125d11c61f883fb09d206540c585451f9a14e4275891d002e01a478b8d4b202e055c0658471124624bc3c5892d05a61bca48ec3fb07e2019c0cb818f09d2451c48e8f79202b405409281231d3d4056752812120293de603580671ef124768a381890326063c0cb890f11ea45fc7e6891d0f42127448c491d9206243c1fd83f70a2e247427a8fc4a2ff246c3bd918d22fe0b5c8c8c3650731451e0cb818f0326005c1c9838d1f9a46448a38919232e1b1406651978db61bca8c8d19107263f341f8819707f6063c2748189232e14b47e1519780d6249c8c9894ca323063c0c99190a32b1fec095519382123d928c8c017064a032a8c7c8cb0fa146368a389188def1b6c16b85d10ded462e36d86f69ef33de473b81271efd462611b81d50c91461e3f2918591b622ba86bc6db21ad460e8988280a3030b7486b517f921e1dfc48e517d8d8a45de2e9917685cf09bc08482e6a2f709bc1734921869e0d54490882f126145e642588e791d2239a4aec95712b945de36d82db0de145d62558157021945ce0378003021945c642b88aca2df43243eb516d81da45ae22c8484a2d3216c46587e6a2cf222c46c886ea27f01a489f516590a62154472516380ce01a4228805901514586469882a907b23a441e515f86da08da8aec06b065e446a8adc1cd0b3d456689a8280a2af0d8c0e48253046d455636d85cf0de1452e137835902121b4c16680d72295183e364860f0e99454e17e8fbca2a30dbc326514f930e267c3c7895a931f1b244c7514d85aa0d941328398a1a7079414c90d31015452e0af90ff853243fc4035147921e1e2448d482f86d6451a3e4c7c9105d0a061368280a2931b7438387709347268c3c5895aa28f01ac13b871305ed097e033825f043e006430881b8a28b184c3a948d191a6234212bc06904ae44fa8a1c019002218e431f81d88b9317248a0c4510d0d44fe31f823aa26f01ac13b9136a27b1c1c3a7498f8c1e1d3a4abd13d131e1e2c4ab513d8f121e3c4af513b8d3e1d3289cc6cd0ea144de1b082ee9147230445148c38db61b1c16986f08f971f2c461868ca26b20a43f851338a9a167a898c84d10532384414512f8e261dd2896d0d5050520c63e5883105312276474889ca257075431d85a0a2531f2445247f38e0e1aaa3e3c7c70fe5269e0338019037206dc1a0821e934b26944d3878112b9449e1058fbca24b1bfc172c26f05c9448e3c689a4847b1c1c3b9423b84760aac11e512193de125c4f3511f833a076288ec4b3022d1d5e0b38163023609dc1788699056d1d4e3ab86910ea5446e13b870d05e9446637080e708b2120a88bc6db0d86287a88ac27705dd443636d910ca2271b2c3aa4a218db62882888c6df03a215542ce510fa21e3d442958f46a21f14c42968f3ca21b0b6c36286f4a21730946408781190544260a2846f09c9441e5b78785171d0b6616c82008f8b1f14454510585aa0804881c2ab0731440616b86f6a1ff234c41a50fd8db60b6c37b50f9a1f20ab43bb48179182205a87dc7670a76193c1fc8510a1f31b7424186a10ee128960e685a0943f0b6c37a4a1d943a287c512848b145d43de16e86f694430b7437a4a1d943628842468a1c9437124424b8a1aa1eb07542a6859c92cf1b0c3774933926616ac4b350f380e243c612590ef8fb2236c40f50ed8fba43ae45e8884a1d3101400c842d21cf17b41ff50e58202032a871c4b50d55438632c85ed0c35437e01790dd844e020a86dc4b907fd01c60308070a1b300a402650d78d821bca041c0630105215e46c8856a1ab0a6441390d391d220c2868c02f0105433e3eb90cd91b21f8a865c0ff056d432646c87f4a18f1fdc46d87e4852f22d444787de852b0a5414b8382a18b0dac38982f2a18710e404650c1834e007285fc40b075931f663e85a916a942f60e6859c83fb039c24141ed83fa07b415b50bb8a9616120d1c1a30039) (ReplayFast.packedGroup 6 0x11528e7cfdf239e024420d91db011e47528edc4170836473c048871b081e05248bf808f1e6545fe256917ea3b3474c1ff516b8dc245aa8e9c5f50be61aaa8e7c09107ca0f8c8e791d31fc236ac7f351d782e2468a8eacf370e523cc28e9cec10e523aea8e7c091080e473c7ef871b082e41bc39190730a8a05148e8c46f09d9473e38d84ad0a7247360a284e8a397269415b86ed0f7d472612682510442076c0468015043e06da8e2c1b9227b0a2c15b50718832105c838409181223f3a191c4ad233a44f428b40918646024410391ad013e4172048c091013e47128e3c1e1009947161918fdea34714fc8d151c38ede145a8d7c6930d3e1d52048c323012246bc0518fe71d1e40e470851c18cc646fe3b3864ea37b1b043aa51af87ca0f8c82e8eb9235e3cbc6d58121084a415c7c99059096646ee29c9109880e44228dcc6cb0d5546de38682f0a367236c4578606a08f11bc066409181220c8c8d98097208d46ce19191ad012e024c8d951b584420dd412651b3a0ba3ae481c8e2ea3630f6c49051af87ca0f8c82e8da91d71024619180911fbd46b610382051d8146ae42487e086470c8c20d8f06a2e703cc06543238646105c0b88fe29103236c4404e39802a09f2191c41b083245cc20b841307c60f841918e391e723cdc7998f3b1e4e46743b386071e6222cc45e88850a7e145c25c8ef32353049429584cca09b15641d84e39a2e638e482680931c5240e40478eb09c7310648b98323082e104c1f283e3012646a471b8e391c6236ac0478dd6a35345cc04791a8890b1b8424251a99fce40e474751a7916643ac26651a5895a145a71cce331c7238ec8cec4ad0ece14dc28b51739f9e081c7f351478a5e111a897c539081e0524256851709ca13a43b691298d961d3a887c40b0aea0eb287fc0b122390c8e1f183230c0e22bc46d887121e540e600f87f88647106c79b904d06f6023c034904d0482104c760903911b6207c12682510442076c0468013002a00c471b801f00e21f7c447884704fa047c093812120ce44747cb427d864609f410f81b4a1e714c42235039812640e2856c0b10972045a850c7e1109221e422350398fb222bc1f186071c6e3b04727c01f00e130662238251154324bc43b47f987c6427a3b0c6e10dba146a38fc6e10dba1442171c2a70d4e1672087c06f0fae1f6446c88db0fea1f3c086800900990366203810f083610ec88780d90a560b8c087840908320fc41f5803d02e2023404a8093044214c4203840b07d642b476d90ab2072393c4aa820912c2429a171c52b021e1054203853120d508be00f804c821f0364087852b080e105420c841b0a3a0fb41f5906922e63cc20c1c8bd0ff1043e06c83ed07d6147408785110ece060c289410f81b2467489784090832106c28e83ed07d6043c0c185170ed614ac20383f107d6414c89490a9007a023410580950126088481b8e4d12c243cc85241838832106c29581712251043e203841b0a3a0fb41f587670a2e060c295822f0242043a117c17102d23bda0c1c52b02e23ca2087c3e107ca0fac1f6851d0ece145c0aa90a1080e105c20c841b07c614ac117820b0c0e01cc38f87df0fae223c46c88230fea043c1718767080e1dec117820b0c0e0c040c187609037199432747618ece101c0b88f1d228e0e5c33283bd182d08be0b88f4c83070fbc1f5824d04a208840e08653045e0ef440d885511de1d8460c818315410376087811101ba43fc0b0519d880e03642058419083614741f683eb233a14ac8b98ed8a3471d9c28b519d8a5639a2897c0d90812106420d851d08760fb41f5806d0a5644bc89487670a2e144437080ed08f6467467a8f4d072605cc8a383c10b2e16641de82b723421ee43dd82db05ba017433280a8a3431cd439e86aaa28f451c7a583ef07d6194c32482210cca3c7410489611bda467e01b83d1078d46761f683eb0ece144437091470a2e0fbc3a1839302e6052c3dc87bb09ce199488686c50dea288414f80a9006e01741de9199846e194a897c51d01b20fb41f5912f22e71d9c0b88516a28f0fbc1f5865d0b221922897c03d0a3a106406c84090a560fb41f883eb080e42a40b8808d012a024c11090371c9a08244b090a5079e0f1c2ca85170ed608e2894c4071e9d43ce1e783c703aa08e2850c8ad116a236444787f50fbe45ca84fc8a900e1036620480d89b571ca410581271b53181c14b80729353224c44349a587160e5415b495d84f609e400e48a9852e181a2c5c1e11681036620b840b080e03642adc52b1da5036620b840721e602544d48093134a0fac850909f007a25544ae801f03c2105420b841907c614ac84e8da91b56082403889610fbe1f6444788db116a208c45487cf0c0a094402680510ab60d4406c802701ee127414c85b3107644a42c550f3882e106c2958f48a143105420b852b20c5427e20b84190a56427a4d4c52b206126962958e4692c3007c0f090f292bb14ac84d49558b220f3c1e3494b82462a72497c88f104524b60b88512925721e4444843f07c2132a491c9231256149429590a09257248c843851f211d248e29385310a5a41fa082c1ff020a0172490c40708de0eaa48fc16b02de0ada48ec1c32175224e44788b48a33102c03d45158a320fcc28a48538c7a18dc1ff482b81d6120a3bac6dd06d644ba379c6dd0ee9)) (q (ReplayFast.packedGroup 6 0x1bc2377c6db0ddd1dde36e87768b3f1b7c2cf45a38dbe168a2cdc6df0b351a7636f90bc8b3b1b7c2ce45a18dbe16820fec6e103f91206370848089131b8424444838dc2120a243c6e1090d0b8e34e82e28b9f173c88b488d917a2232903c6e70b69481615b81030516032a901c40708da48062be83b0a3ff10c41ff51fd8eb6320a847c4b1211d211e0348846a3f711e41f483b710ca236c42c51f987d60fcc27248bf911e22fa8fac5630ae21aaa8f9c40723df0f7c1d651ed8eb618c2496c437095a14e449651cb8066472a8f5c3df124143fe03090fea39700d415b50d3845e012c16490d2a3931c6c8dec5590c1516be2c185aea34f123c02550ff803e43fa3eac8490fa944be3738c38a1ff01bc3f0c7e1109221e422046c98d921d3a877c72909994316014822e83f307e415b50ad88b612fa847c4af0d5507fe0ff82b690770a6442a883aa09b1eec8de87bc8fef236c3fb4fa78036033a740c4010755390e1048e8c9c7307840274da98f9e1f6646d87d89b4708247ec4d93803e47e245ac06b215922be13b90c4914f12b427248a18932133a442c8851da6049474048858242049c7d3484782ca43fa422c7110de5209639486069047007c0f0807121de0942087c01f021d0f9610f8b9286f31da411a864e86ef0f8c1f08729234d0bce34f85f50b3e194a048c27705e5012604884151fa20244210841500923c2213ed19d225d0126047804881bb234c45040498122107420a804902e23fba024c09101ba01a420e84150126012408f837704fa376409090ff1c010dde1bb907f024e3b221bbc11f06ee3b1c09290ad1cf90dde08f8121024e47ca13ec27d023e01a41bb8ec9024243fc7ce437780d20f942098539095a46743b091c306ee0de21f2c11f1d9a048487f8fa086ef0ddc20983e30e46181c81c88b707ca1fd6424882487cb33441bb806904820934128822103b6023400a803b00720adc10f828b03690de608f8ed1024247b213ec41301260dec13e8dd91c7e3914093919d1c7909f618c837b06ee104c1bc827d07ca40e4093908287cb3b1c768812523ae12e473e43799d9240e4845427d882646747689039212d01260498091082a03741bb841d07ca0f8c0248dd91c7e390413e8dab1c7909f6209809307ca0f8c8ce8e450e4636a2024c049012210541bb841d0fea09f483f8ec921161ca481c427d812201243fa841501ba0ddc034824108260f944228d9d1b3e420c76680730fbe223c4118847049a094411081db011a005401d803904fa1c9484b89a506f1211604880490fea10541bb80690482104c1f18845082a47d23fac41501ba0ddc034841d08260f943fa8ec91b26365c845903900e61c6c39187df211e223c2a28823049a094411081e1011a422401d80390cba26943dd876923951fd620a80dd06ee01a4120841307ca14e4256919d0ec21fd46ce8ecd00e61f7c4478823108e0934128822103b6023400a88b504f91fd620a837700d2090420983e30fea211630388af1166236c45e881f108a0934128822103b638e404647f5882a01a4209871b0e4636943e840498126024420a80dd06ee01a41f283e300921fd46ec8e3d1b5639023fac09100d2037420a83770126012420e83e507c647bc048806901ba10541bb809300920dec1ba83791fe6024420a841307c60f8430388af1166236c45e88a7110a40e476384cf08ca3b4429f876723ae0fb425b87f50eaa368636483b08feb1eec3dc865d0dc63b2c0f0904d0b690de620a83e50e361fd43948ecd212e007c29f876700e61eec3ec865d11b60de484847f5882a0f947639087003e14fc3b380730f761f6432e88db21020de63e791f880930dec20e84150826012471f919d1c890dde1038ff280930ddc1bc837b06ea107420a83e51b423b24845908f2072007c2a2807306021f5c3ec88d911b61fd43e780491f3a04d487f4049882a10746ca8d91005210841f283e1009136861bd8415082614e4256919d0ec2425c7688da5207222d638d87d081bb01a420f841d082a0f941f190951d9e42340b88dab210a037408f812123d503761f18415083e42541038ecf0826107484681710126390c00f80710fbe223c45a86050ab21f6446d87cf0fae23643fa882320720f946d5908500d2090406e91c883bb116435540dd883a107c20a908d0a7200a46d08da308420f941f0837506f20c041bb91fb009303740ee804901e605140cc51fb9f4604d48f551a7a34e181a8fcc1e121b12316462868ca3ef04dc05880d0a3eb1ca47f651f3a15a3e6a8f8c015036d47be83f8ec91b56422a404c89110112a4624a8a90a3db43fc7d251eba1fe3e8a8f4c3dd124147963b686aaa3c3132c8edc88110e1475645788db10e147461fc864ea36b1eec8da864e812302447e747d1880e4782048c0911fcd014646587d1009f0144000804ea39f10041ec91d4a39b08844b04091812247343948fe0a39b473c04f91cd239e02448d691db23ca1c8c8e885411e76109483951e59e6e109483751d188061c6c8f2811f23a147968f2840307ca0f8c03987df111e22d4302855923cf11bc1d851e59cca109475e51e1a3c2138a8f1c46d08ce474a8f0c46d08ce47628b6c6e122d9473604891cd239d477e32f8454a39b1c6c29a8403095a47328eec1c90471476e04b91ce85e309dc17851d58cea) (q (ReplayFast.packedGroup 6 0xada41bd221106d4c361e7910ea6170f7c85f530985e21c541ff53078e36187a965c47308d6032494f92caa60b12dc25a92ec91af20ec46b5303805e1084040486390b6218a980d1f703661462957c3dd255d4bfe21891d8a5fb089c04252b982364ae408b50dd884e437297dc2c10dd14be61588238a5ef055408652f589d2139436587090d554bce1b4811aa5e3225c39552ef897a12ec976c5670aee1aaa975d18503fd4ba631788bf0fd54b9e24583b6a5cb15d40dc52e388f230ca970c3d1124107fe2f2860483df07bc0ff52df884620d296ec4bd06ce0bc296dc233046a0ada22fc45f09094b6609d92d78162046a96ac43707fd4b4e1ff811b0e2a0bc2968c7cf0fb2484a967c0b308f6118a966c57523cd4b2e0de85d50c35210e41382808d1b210c34652c9807200ec15b52b788124ada963c3ed097a12ec962d2270761487620f921ca587084c0de52c1a53e0ffa95fc01503714af602082b6a19f0204867806ea1b717b403590daa57713ac08d92b986d222e295bc57b24b1434e21890d2a56b148c26452b38822086c03d52b18bda47fa943c6c7250d4abe20492ad8ada0eb2955c47925414aa603580b10196069400e52a781961b4406652a58a8a13a2951c57f07954a8620f858307694a7e2f8929d8bde1aaa8fec6e723f94a6e1dc82210afe193294cc71b0991220e42d8882a52f11e41db5295897a4852949c56d23cd4a4620483fea51f1b9c3c8528d884a4702945c1db009949b6204926ca4e710949395289833e163c2ab528785a6465a942c0b308c54a0e00d81b6a5030ee48b490d0a4ff393c6d4822ea4fb0594046460d8812159c2bb83a5211e13ac30683fea4f712ec35547458e8a423c1ff527982ca48ba93bd2771b2546e622d91b8a4b317b41099258a4ef36a472752758fb2393a939c157010149c62bd91e6a4df10241e8926d8af60eb2935c45d0a12120a8dcc70b237149a638d8616a4cf15ec1d852658f7e1ef438387788e270604046436b86d61c4c3bc48998a9a1672432c89910c9498e1f583f50c3549864518832a4bf0884125525d88b2120a92dc0c90379496632d861aa46b109c91a52578bda195430d50cb886e145a083c107219548fe252923ea4ab46ac037525390ae0ee2928c66d0ade186a27fc4ff111a2172927c4090aee187c36583b0a49b21643ec806ea4971b2c3a8524990ae1f32919c65d11b61d9c91952478ece1442922d0cd0101490e390860aa48316441e1523f8a3e132a86dc43521b548f601b801ca4770fe446d52398e42181a91bd119078909f621a827ca46b008c86e523387f21922918c12300e5470e0cf91c2a45f04bc90a43bb8ca614542bf8475077548b60ce801ca45711ac35548ef908623ba914c3e709994676097919ca44f15ac2be86aaa44b12e446d52238ece1eea910c8bf0c5d487e23284ca801b43242548111001a20d290ec5830771486e45f885ea433008c025521790860b9290ac0b1022d484e00f806ea3cf101c8f3521188f241c2907c3cf124148360118080a4170824727520981f6040c15b51d788620f128e1c5650b1a155a8e0c023010546de8b2872ca34710cc01e808ca33b02c40665181895e12c42b586aaa2eb01c40008082a2c71c4c1b582f0a2b7089c86848cb82ae232c0048080a1ff006c06550fb8bca089c31850f98a7212b421a8516a1a716441e350bb807a2152838c02f076d40e601187d7219a020a50dc4070759255600f90d28eaf01ac3ab4323886a0c8a179c69905e5247620a90fe91e7105422048f1840e390a474c2092071238621a90fa86f310e41bc48df886a470246dc4352345236621c91d691a710d48e148cb80ca45d2464c6d71239231e36e90f8918b127450d48c18dae42ea2c3c6d70b0d162636b85888b0b1b5c2c246e98da61ba23afc6d50ebd1d7636a875c87770e6c1dd411380ca044a088c06502210ed61cd83b487730e6c1dc48bd8b4e310a086c065021902160318084850b09b4142427f84da09fa141c26d050501fe031807e810f018c043408180c602021dbc39b076d01be030806e80e70184039407580c201d2423c12f108d22e613b91b691231054838485588622552424c4352339210e42a88428fdf234c3f747ed90921fb241cc8db1071003e46d800e90032244400489991822262455c8e11189225e47088de911f238444b481191c220423fec8e10ff902b647480ac900723a4401488b911e23ca43ec8bd11e121ee45e887c90d7232c43d485b9196216a41ac8d910691f0646c87c090d3236445c486791b2222a346c8c90d192196463868c8bd722ac2f543e990d20fa2431c86707d120e643283e8906f21ac1f4483590c60fa214cc839053120ce41b82988fdf20d414c47c390660a62056c7ef0159003e3e1800e8f831f0400750d18842018c86851558db6460228cc0670a311bde3d886f6a29b099c8b151338dbe456a415c45f105508f636e823c85b70b6c8aa512b8dbe44aa88ec6df2265445e3d2914ca20301ac88e50f78db643da4b3c6db12cd43d636d9100943f1b6c50f50c38dbe43d2512c6df144904660358118822b01ac08a411b80d6046a08ec06b023942f603490c2811b01a404647718dba1dc217bc27705ed0bd613b82f48ef31b743bc47738dba1dca08bc06b022d01ee033807a8deb1b6c37a46f18db6) (ReplayFast.packedGroup 6 0x522e017921ca913476c2665245a48a012aa43c023003e1104438886f10e61f64866918f24260204025811f290b05540798198a9070d9421b8776a9030484106547f8dce51f62968c38a8f71fac45f8630a8f3005488883c6a8ef107ca2054758eb631ca1eac42907aa00dc1e3459b8a9a166aa39c41b0046110499d804ca8e3110499d822ea8df23cc99d90c4a1b300a486c9249243951b6113946ba1e201caa34c0b502c6045aa33c28d0369519609c8178a8c7050c1c9834ca8c3048c086545fa1da01ca319c43310ee21bc45f88670a0213f40aa8475011a0f2c110857f0c6551760c5808ca7ef14849fb545b88820364223545987260e3c342536987da4da2a2bc2c1050522a639485e5115151561378359107544ae1de85bf2255161e0e18586a8a70a340dc801b04f251460ce92048b0f152c2c3544f86761d4aa26c439007a165c1e3544b8832110aa24c191256541c6210907091db23b43af52578ade104410d9256a53700bc86688572536020aa23c1b7037a067c14786aaa88b00a423c84ff076d510e1ee83aca79710041e683a8a0e3215c866802f20e2020423a93caa88300a41dc543f8e36180aa1ec20900e150ee0768482a87315bc30c543788020f341d55435899a495692a8888a78b4f1403a543383c208baa18d3c500e54d5e1e783aca57b007c9ab403f807e4af2a17c40b075550b66a588f2a857061428944458a621112a14c1211195009e013883096f72e2c24d8b7aa84f00f421983c4a48310c4920542581ce12129abc02308364d5c02550178046007c80b542387724cd42205421819e507e00d81b8a83b101c1d8541b884241c2a0cc41b087d505e259922ea82b055c906541382a2034aa08c4dd0d961d3298ac485262a120a531c6d3059a035c3f74a61817a007218dc31506360c245e34a5f94c22d8452f82fb14c52d8653082ff060a2d829c3c213270d2d9e011924500992d7e805820b1fad29865308b5f06222d9aa02c205224e3f229ebc27704ea50125b8d3d71d412dae0a5834a96cb50445b88b6505f62daaa08d41116ce0c1c5b0541186020c4c5af540f9e6a055c7ca540d828a11bc068540b8836020a891c0232246020aa04c27504f60342a03c14b0e86139aa02c14b07261d0c1a4540390de1102465d0c9219a10944655401804600bc6eb53ff805e4e229fec0eb00394fee2cb83ca986b0fe41f98a138dbe1b74329407f804601fa475c89711d528465088c351426124450b4c35892a124c61c4a119862284424e8c34810f00bc2108086a7f314949fbc41708894fd620d8440a7e70fe41f686570c2d4bee35992faa7e31f2447253ef88363c629f6c3f907e64fae36f86dd0c914fa6011804ca7cf048403953e5807e0f1a9f1c02327114f8605780ca98b30fec1548c5180862572627c5c30de9290e5268a41060e290a5fccbf9153a042457c4a1d943a2314625cc4b0926123c6284c4b989e126462c48c58936231424a8c4aa7bf16ec88e522181a6033413a9220a7bb472c02e53db83f602a29eccb41187e16b462153d788f23a9a9eac42d0cc611529e9c5e5083220d29e8c7671035140e0aa84750a054f3e2ff9343a686110a9e6c2090c0d4f2e0aa8512a793050c1c98198a78f048c254810ca78b43b426553c390e24eea9e0c4a5082e20e29dfc41b24194ef601783b889db4edc72744e789ce0fb427653bb8a5610fa9d8c7d9219a4ec403748a9915201d2880c13522014ee625c81690a254ede00f802323820204117804b06ba035c12181c112a94ed614480caa7671f7c3f580712763000404053af80520eda9d6d1db088518862eb8a1e8c3318641f78620a75718ec9d4c1d50b394e9e25c8118a74b00744ae81cf056d4e8e384870b07fd4e8600a81baa73f0f5c01b90d2a73b101c1ff539b881e052427253998b9e44341d746b78f7a1eec3608a1e898f1adc263872ca72f1bec3ae53958f024e4e1aa8382a72318e43bb538f86a60e0a9c6c8530ee54e2e20083aca2cf105c21e916709f94e2620d844110f2020a9c3c5ed0c394e1638386f2a70719ac9c0c40508a94dfe256843507fd4df6220937b87c618129bcc41908814cfe1cd933ea6ef00a49bad37124394dce3e2885ea6e34cd4479536f8a5e10f29b6c71b09c54dae41a88ad0c0d4bce9799214a6d30fe430d5367826a12cc272536587f213929b1c537248d4d860a7807aa6bf17c42f7935d88e648aa9adc13724294d662ba81f5076208440de80c900f524ae8d5892aa6af4cec21f5247886a491a922d2450f994d561f49353a1d613229a8c12f02d248529a7d29d269b1b6c2ec529d8c42186c384929ca69715b492b53498aea0ec29a2c7d9268a21c421f534788ce1aaa9a2c0290fae1f6c42b918f0096124c1db534188364d0421f48798fda21e29a1c83510dd4d0643790cd24194cfe90e85e510c54cf6437843ca6771f5443c53398ece1452961c57b25854cde2bd91f2a66b216c43953339a9601ba998c605265f4754479532da30a1812995d28523a54ca6449887708814c9e00f8605052e01c2992c01f264723cc990cd4b00e14c7e2548838a19705c4865531d8496021498dd0cd10394c662a8854d003a0f241e3842f10554c5e2ca82b6a62b10bc1e35313a19a4c0a988c01300b922d60d980d282f305e445a530f83ee07a40d19221815e)))) (q (q (ReplayFast.packedGroup 6 0x10241ec92ac925300a43eb8857098d249626584172759244620d812311fb484c3ec93c291df102493348eb87a20eaa471c155282d23462128080912f0f64490482f80c600bc99f472d88b21202334c4a525bd19461ec83ac8c9715648f3435b86b61c0c17288ef0eb9191e32883f50c9518ae05881148baf010491644c7883a4a5a1c0c7770eea0d941a5433f8c86191c1ff43318d7a0a02196c32922350cae1fe83f700d2462411d42c3852e01ca02fc83d2249016e02d805f067e24d212ec28d0375017e02f801903b606da12cd15901f1016e195899929aa017c02d801904b2266494381ba84b3017c49e806b04b21e3c3c28997130626740c5882f227e0644494894f12862444122919284b3017c49e805b1f9a0924a5c405f8586017c12e895906562664163832d13361e2c1988259129e0d3c1c0884f07050e06161806900be09744ac832b13320cb44cd878b00b63f341988259129e0d3c1c0894304761abc163916111a2533437489971292169431d81ad0d0e11444994381858e091c49a81ad296a2522198c05b05860cac4cc825d12b20cb44cd878b1f9a1abc02f83fd07e217e430b83311286091c8a6433180d208ec89f8623133a0d5437d939711d61caa196c32d0c26265a196c99700b60b0c12e89590656266419681ad00be0b1c4a494cd10522134198894f069e019c03483830f1e260c22993db0d0d0cb64cb8613134d0cae02d92870032265ca6781b884bb0b0c02d83fd07e2019c00c825d29a6266486b82d721ea465c362832b043e185c2e981b88657005c19c80d085971e24262872d2986238a12ec05b250e534c4cc405f80b60be402f8959031e44dc0cb81931222253c4c188fd060a252494394b680bf0b0c02d825d12924a1c0d6899900be24d212ec2fb2995017e03382f9043e265c309899b06021e2c4a78fcd124a091c4a1405b8ef6016c12e894f00be0964161c261132d0966417899d0662266c033821f05f20c9c195895912920d5415d86b92261017e12e894f00b601ac033893d00be44dc88d892512b2266c4a18317048a096474f91272031096600c833f036d017e12e894f00be0b0c12c899685870b2c12e894f065a244417c877b105e26748ae899b0df6017c120839112b20d5419f893505860e044268897098e25cc368884b11ce52fc9cb894304d618ac33b867b132a529c3dc89650316028449483df09f60ef44bd42cb84ba253c02f839105f20b2c19fc267132d0b2e1208959105e26741aa877b12920aec1c0884f22c201ac49a82cb0502266435c899b0e1a1e9c17b836704d5017e49e8019037601a48ae94a1065a2564488805f0492091449a894303920d9c11b425d867e256412e8269132d097602d833f12b2536412e8019036e454c33485d684bb019c12e8940a9b30cfc4ac805b00ce535c12e8393043d535e00c81baa973265c8a6d14d126918863628620a96f12744cc433f867e00640db8997229b45344b2515380b22592334c06700d2151c05445d793062594a5b94b90bae266219fc34f00b61dec033899704c2087c17c833f109e0e0c15d82c30cd10cfe033805b04c2087c17c877b00d24584468915313320b1ca668949068206b44cd8935067e1abc12386e9128616ac11d863b1329454e033805b04c2087c17c87a71336535c49a81ad22a5535e033805b04c2087c00c806903b60cfc0dc8247051e250ca53865d0475454e4a482bb0d8f1ae4140405b80b6265a334c935035a252202dc77b00d219c432b823b1286016c4cc86690d8e253c8a994d592b2534e0cb81931306127447e515386ae17e48b2899b0c2624f41229152a2cb0b1c35783010dfe0e0c8b2872a8d8f2664035882f226e445417a911b0f720ab435081950a7e23f4241849512f519a633880690cae08ec4a186690cde17e43bd82f90e8251644cd89590d5e0b1c1a88383109a225c39586ff0df6253c417899c80b719c403480670cde02a433487af0032016ca538a1f0371016e4c180190d8e016c0dc54d180d6445417a829d0d221bd2a67c5d321f90b2e1658949299b1acc14050d78f560b5c86b54cb8626253c198899aa9931b9c772405b92ca016c47e849d093226648868972a98f052ca5654c58d821bbaa61d161050124960358924a9830dbc3bb54bf8f021bec3af54bd869252ee1b382f6a97352dc4cc86c7143d52de24b849d12e6031c47e54b58d6644c61409131070552ce1b3864e867f019c10f80190372269c19f805f122152c600c928721fa06e2198c06b0662446aa57c72d112e233aa3dc42728f5518629c8198a2df12a4a30916f00e552b63a184e8a08f005c82352d1803e008c968804ca70f196c9c34941866a087a483c941031e241aa55c3d321a552a636394a6805b00ac01687eea94f0b4c37a529b88424a6aa52c34109d5528e3f78815045952861929136a3234754303492586ce445227ac18111b513c627884f512491e8616b87a12321527e3628a20a93b1dac0b98516a2d345a490e549ba85a01caa4cc37b0e4a1e52a4bc24b058609320a9c15300f55256102812700e5524e038948f8fb221c49bc47498e921aaa013c4ad0856523a012c025004d043e030810ea92300f400e548f8a6a145aa46d235044e4c6aa0ac42528294c6e98d824a80f7085c03d4633807a21dc31988bf07ce18b2a3dd47b0105) (ReplayFast.packedGroup 6 0x3e9c0c680d0a68b10549a255ab88323d5a3abc757242956a639284d0914f14d445355a78162569609780caab474824a6f55a1a6d24ae430c559f865e0342acec3d70789563623e851291c7238c7b94445ab1a4754222559b86ca193aaccc155022904e609c9214ab2f09d413c81b4ab2b055498155938416383a8e2d4f5002a00e48e24e0b8faa48620bcc1791c15564601d8592ab1f0e4413554f981e6537a932c68f0d321b74a7c4a1f824e04847cd4779a4ca1adc50f86910ef155c60979570ab1b1c8ca825457841e515aac5d539117e21dc9bc55898b2249049f2864922a2120c35086f2ab0f1c84a825585a356393aac1c03707915606350874c810f08840434cb1996232bc15b557f807e11fc1e5524580464912abec6dd0c8d55ee25284c8aaf30a2415b511fa23e4de2abbc86f10e643348c793b6aaeb0a34ab7557387ce1322ab8c0b1240955be87f9466aadb250c7cd556b84163c12ab4c3e30c0d559e36d86dd0f79559610790c68453109c01187d70fb643348c78081010608a402554b7841e52daab1c0710fb221c49fa55618e36177e3ac87ba846319dc21885910bbe4f9411881ec8bbf19dc2ef555f87d6144aaaec7e710b64842aadc155010d22a609388a8aab3058c9025557a8ce050c14690fea1a715cc36681bc8bbf10c42c890d30bbe4f9402086ed056e08c611887690c8d25560aa822100fd08a606b835d045225522a0c4030a824f52aaac03d0789554e36a86d70c59537e14694de933300a44cc54538286514aaa8c1712465553e32e876707261eeaaa6c1c908e1537609a94dc91730d8419488b8aa970514273554986760662aa3c1e121b155160cf801c958316b456045a183aa1682aa1d0f1287954e620c9538a16b105c85a5541843e2dcaa9fc539095a234aa9ec141019554ee21b8171011920de2f28836aa73179431755378516034aa9ac4850a3554ce29594f7267b106499e5531a7f24cd4263552fa3aa10f2a96c6e10dba1452a95c2070e52182aa94c1711091549e0a1828d01a5549639481250999548e0498dd0aa4321cc9fc551f86c60e62a8ed4c3107d546e42b893caa3311640fe80caaa2f179420f8834aa2b179420f8838a3ef081c39491f6aa270d943bb55118e2a0bd2a87c599079554361a080d28cd3001c334550b833e155aa7bc06529ed54262958446aa0f081c39495058bca181aa81c76d0e3154060dc94ff80360342a7ec645079553ee068801b03754b5e09b92d691ab228c46a48ab9156227c46454f98eaa1edaa7bc4a927a54be615692f8a9eb09d413c81b8a9e717947e554f1888253be550824aa9db07dc0f482b6a9d704e408d54e98492091459154e7851a087a929c86f0002494aa72c0fd015e03c298bc3d7020a4c5c1e3436786ce08e2a09c05714452656146941282fb05f40bac235234504ee034813b282e02c4068817502ee2652829c43320a552961038824a6d720ac00e51f78bca4daa4bdd1f7026e103c25991d9294a25eaa70d4e10c15538e11a817d2179447e9e9886e83f307ac0fc45938b26447aa70c251230a207aa6fc0b10272032aa6ec4b30231529e03294a6a9b74bd41ff54d990d2207296cc4b325b15356034803112b9534e13a8279037553360f8828b03794a2e010928b23e1532e8768074a97f12a409184cca9731b7437081710a3552de1468143071e0d32829c6df0dc200f41e54fada0a604840938faca0a73e440919052888b10642224e058952129470254b5882a105c7195321a6421102a58c6df0795529e2558834a94319b4a1c549d80524872a2bc1f1050d3e7625484a51f3903a613d82770235038e07480e3019551162329430a80f02c409c828d01a149ee25e927aa80b132423280d2a7f70fb41fc861ea7cf21c49fb53db9e2e01ba143c28703794f0e1f583f50c3d03b637080ed056d4d3636f934ca63310343a5814b22fd47b621191ec905f107c41748a9841622a234dc69b26310036032800c870345241c05175883645d28b7c12322dd45963c5916496c31074a22431b86362d82980d30123854ef620c936ea46710d49194dab80c236aa9cbc96729614e0e29f949ca4231084908536184164f9a9acc2f928094d461049126918b03cc4624c59854e316296fc40b26b149461099250815b09cc05648e18cc6238295dc355297d4ab621093bc8b0f16a42c352978d66515a933c43127f5313e3628c4ea45b1514a03522582d24892464c5a91191477e21b817d06de02328ecc40f26c1054e2078152a387102c1d851a781ce45aa8c9c5f3238520ae370882a85b71b0c16d50c7851a06f2147c6ab051e06ea089d0c702254626259813509d145a6080812f255201728aec101233945468a886488b7b15342de869ca2b312b429c84e4a2a70a342eb914da412032a89fc575075d44f61e883aca2630f6c9c550df882a510209fc4b3027e13aa86bc13305d2059c08a501982d212e409981169d3f00bc210916921bd0b7616e91969b5321c44d3c41b2775267621783fe9337009442583829333469c1db40bb817600724cbc203253926562eb913c930710b48ef497b881e053c05884b325764d6a4b9c21b0c3d259636286ee92b34a6c3e644d388ce134c8ec494f87b215d49c54949803e364c6d4943c928712e49a8494188120ec249ec029098d24d61ec93829267)) (q (ReplayFast.packedGroup 6 0x26042798930861f13bc49142fd85fa0c5c1878bd4990b4c048858c851851564623284c8aa3f0f4401b805ca6b34d64b2653018eb2588a952c7852a3d459620692a498970b149c741eb83d656422c9c1eb0b250d3e1a79164918b23146254137826e4c0287dc42721f54e6e29c939aaa7f15a4b2454e585ae5832979c0b125e54b3e25a92cea97305cca9f54a1806653926cec4372971117e10994a081d703ac22f44db925636721ddc4350775134e26d84d2a2a7050c8a952d380d64b4a319c4230c65511ea7a9446a5eb0fe497a56598e1e0ffab2bc46b23e9595611d8bb0830f12cc23794172212061c8ce539b895a4e6ab29c02f0ece10d4940c64f0c9208842bf9280ac43106cb105317806e4c5aa8bc39b2a2d4f4621a93d0aca31f64b27c8712a1136a63ec8da8ac9b4d447ec523787a200dc0fd857500ba44f41d783eb246d592e10d91d8ac93067c2cb960aac8f0504959533b844e4e2290cc44126764862118c3cf0461591610d861aac8707fc8c3d18722b559068a88236ac7f19248a8884489db216443087d90faa1fb4276563d8a8e4f529e6c5e5279958ee4b389650761260e1ec8982ac7311bca1b52fd884e4bf2b1bd3e524b958d614e8236ac67310cb18c495142958be3738c42ac5b1f64a1e562b8dce14b43c8521ba916486c20fc5830bca107c31756298952147cb13c15709fd589631f836f0ee5503ea07906cac47442cb118c858f0a3212b11c77d184d32163c58c84aa3f1df43c18c208d530aa4354848284a7094c16a951ea6374c6c041497b88de25ea96cc64103aa154a3b5c4bd0ed504fe96c813eac43149421f933524214a9639f92a4ac3f15648e1529988ca4a62b0ec4350ca619343b38686ac1317c41fa803711d6582422c83c4933b12e4035899ca37712b48dd561ba19a4372b0cc92f0499585e020961591320eb2114c7d7219a48d4114510182d24402911c53f2445478e8f19606a43f1f74875921f286d584e29d93d4a9fb1424a7e56118246484aacfc41927750b9641e82e4827b04f403d455583a215542cf460980e61f7c3ee889321d648a430452d982a202c4acf92d889ff109423c84ff2835583e140812b100220b2b06c7b10b8e1bc2544c5c712cd22ae36b854b1155297e2bd91308637297c18d8a8914ee0bf453c4a89861e0c0c544560b8bde155ab04d2ed227945b6256924722da2122b03c40726fd581686e960390f2111ab00d2bf00b956662bd81b6a6e3048c03748d18046234286fc6c5232d34169b890de993733ac9fa887110de433420d827704f6326c682806b12ba008409795990101326e3ec892b26c2346c0a18c9aabff00f421983c6821b1fdc08655a584ea09ec08095a4823b12e413b827b023946fe21a91beabfb0274660553d84ea09eca9e55f782e2468aaf7c1e128e552469bc8879246904d6034827904f65242074c13501d1337e2f6840d26fd326e13b8275071e083c1a24025804a212a495cd3d1256337c64d55e98282146264dcc9b054e0a9414d82a92bd2570264dcc930046326aa06c073023e4392495d5ff125633aa66fd26d00b2580264bc4092bf924ae13c827b00d2535400e802119be57dc64d892b192d326e64d927f03b6580264dc2032bc124ae13d8275281a32a403695eb11de326caf78465024e01cc295892aac0309e413a857b037157de15382a505360aa404795c099bf09e413d8069003a00f46bf94d5196657dc1019325011e337aafbc2a7053609e413a95f6abff025467555fd8ada4d5aafdc52f09a104760b4811cabf309dc13d816502660452a22c4a9288957de0dd81b50aea0802afac8f319e545d6438886f0fb243348ba55f39a86089c6754aa19542111aaf8c4090ada185aaf7d5df040a346aaf6c7410c2d57ae10c95e097a30c4c1808bd0abd3086caf055e787ce133aaf2c06712b9578e00f9320a76321c49d8886ea6274c4c3eb55e184f209d42bd81baa5cb09e413a92e483e707ccacb55df854e0a9414d82a92b8148f613c827b247950260a7940895332a641838a8881d312cc074555584ee09d4aaa95df18120bec5f355df84ee09d418083131799555613b827517ae2fc41838c20852f0a5c0ff5479807a10cc034955528f24daaaeec20b2bad001e003800b27a5576e1059320a9d7156423283ae8ed702c417694ea8ddb1efc3dd86ed0ed60ada2a9c5530b3921464048850abb315d450d556fa31e55ba997d32f2a09575e00f9492a0a328942cd9050a663179499855d587e613aaab7c01f051a00a4862804b03b603ccab755d383ea15d4ab255d19242479c2ba83deab9f1e6443e8874a7cf4f049f3536d880e480ca0e85590ad6180c847936cab0f0f7c936543f8ab250fa9ded3bd23aa561aa90d5211279573642e888d09f9572e014933f883e4cfaae4c39b094a218e431893ca2e348748b88604a8eb1b9ca3a55c78a6231a2a90c85b2a415716350874e81cf039c24355c3a3aa07faae0ccc319820adaadfc419082e3b826e1cdc31b8a0adaadec45d09051d2639c8748a20f441c5c555bb82860a341a255b988d202cc06655b7988631042d58b40a0a344440db4f8f9f1e04840938faa9f1f3e3c0919050a74b4a0c0f8c1f103ce0ada0e9d3a503a60adaadac22103b656baad9c26104d22db2043c155010d56c609188caab5f065c13555ad8036) (q (ReplayFast.packedGroup 6 0x1a8c03b8773004e09341ba807f246a1f948c28453174e371cb4a81fe80ff09341ba82a50d4601dc3b988b11b95009e01182a50d461dcc153829b0552207c40e9185219a48d403f80831b86372c0aa83e3084a48e46db80271b5d23b60288077191a23b41ba8355013e093465d9275103d23b6680807700a20a943518773054e08fc1aa88b188a62e9a3fac05107aa0214a7a95970c22156467580771a8634f4b218d2086ab57cc68a427b975e2d6c5d986110b4e2eb2042c08500ee0a6c1538201054a08fc1aa8d15035e01dc13d95f31272014c860435580a2021414d82a722620802042c07703b601443518697054e0a9414d82a90b96174c33a866b0ee607ec0428dc31aba372c65b835507321d3c6b4837b0e46114c61692a518550d566ae835519ca393c3ef892f2be6092a1aac21729a5021668a807700a202142e585d30baa19d4335827506aa10a41e393a1004207ec15286a30ee6076c14d866719fa323422988b107321fd2458c217197657cc878920a8feb340467e86a30d2e1d3c678837b0e46555461687831855199e113842726350d560ed80510cd601dc2e9867503f634541aa84530bca0a9c152823f0552010c35187732be6076c125881f0fb24614303809f0cce1fd44a3895c8feb1df43bf8bbc8ccf33a47278cb886ab33f43338d7e810b170417140519a4a45cc0ed8077125617e434186810b9617540fd892b0bf209d413d8c93221e534c10f8caf0286032c6bd80f30e36181c02888b0805b10642f288ad10d2554c45b87f5219a089c87d90dd010a0934a4b8355000e13e4016870111d91bee20c85e52aa6433411390fb21ba021412694970df60d5400384f9005a23b2447c5870a96227c447855ea2e7349403b892b0bf24b9434050e5a14201ca6c2c27504f643926bdc27704ea0e4c1a44caf8bca350a333c02f0842089c98d4077a4fe01dc69e42118422099cacb407780ee027433340779b0a34dc3338caf1b0a345414d82a7040209e413a94f5036a156403b82171926078413a91731af6346a8b9c27504f645cc0274d7b8f9e1f4c8c2892f0c1609441898319149d32be04c8667995e33ac3338d251af6577c9fa827504f621c43ec940c9af70a9c152829b055257043338d7b0cce34946c2969705360a9c12082011926482c00f87df26425a54449937aad2f34546608667195e5a4e64d8d249a8f18142ac91308ccf028c33186590cce3614b498d3d05360a9c100969519260a6c34b86f11a6e07846a38cc12416208c3ef88930c16490c3c5878d1a52150c5a3532da636092c1f1932d103d5a562ac94f4ad27199c68a4caf995e5a3e04a8d14abeb105c990527f8bf219646bdc92b1a4932be6c2809729aa01a415382a505360aa4657895d0042570464981e124fd336e10094f4995f32bc66d8d991c9e1f6443888f3026a35ea6c2c65f2bea19746c292e50baa443a6c2cd851a4a33046498e4f0fb221c4af1841b21e634026c2d0bb1a4a0a9c152829b055257046498e4f0fb221c447990f31b0957d604c939f0cbe3494aef80932d1e1f6443893f52be95a462988fccad1f09d413d940cad1b0f3c92083ef0bea0eac1d6845923e95a2e1ae80d7106105ee2bb817aad13301c0848b08ad0f0d94379568584123f0ab41c71121c53abe75787211d55486620d9218ad030fec00e567187e20fec2754c7b83d259c2173c35905cd242e485801c94af295c63d8ac294af5a0452a85a714ad5a062d585ad157d205e40b822c9c873ef47218fd88b9b1734a54567f8f121dfc56848bd917a30faaeac3eb2ba938ae1f883fb09c9380e0cf86aa9bb7380c6ed81211c5559f67de8127024a39dab3dc30d1f5159e61f583ed0a2d59de4428fd4aceb3f747ea85291fa12b4e3c18ad2ace72ae455d877d1579543e02084312a1d037606e85849f531e247ee4eb59f523a0c75a81251da93ea67d48fd6ace306740db4fa98242049c7d4432186423f62b37c3eb078d31f62b785e0917b22f46204905923216b44824c7b958e16a452d4b4d969a31f463d566d86c20bc2b35c5e51b5559a61de84848b7f16fc34041c78396071ab33c8f3266a506ab32c63f0471598e2fa83feacc314ec8e748a189522284a5f565f8a5a1c84a5f55c3ab864de244cc3c3078a15340eb86ab113212f42fa91fea43b11cc96250bd82ae42f24c9c02f13264872b2ec4212836594c23a83f9248d4a0601784212501596e37789670d82185a5d3cba7176b2eac3c38bb4ac9b21bc47941c7838e0072b24c305066157263878770a6cb19649c050e780d210e4873535ba75a1342978c3ef26c9233e35992fb25e2233a984c473238530865f382fb184131de352869f097d2d4620e95c8969b31dc5a685a716a131de2d685ab18ed4b5e21483fe878320ac00e83c101de121a960c15716cd05ee98292c0827b12e49ad92d702f604f4984562388d65836239929ca7a705b40b994eca49b007c92692aca72717b421a9290a67b193c32481d50b3d4c0608f8518a30702c486b9152a2174bb41d650bd8a4a4d025e3d3d32679264e99a93f49303474cb034979a0e20fe494d45358a6a24c62158454870f08d485e4385897a12ec8fa42d184ea0b4415b431d86b24492149c38705260e1215dc2bb23064e4a185c31d06162f1a27dc78516a913c6278899312f213ec49344f189e2) (ReplayFast.packedGroup 6 0xa041828a47149612744d549df8ee618e437993a709de589489889df161e274c24e8b0493bf28cc5a18b53093a277a519c9ff147231e45198bbf22e22afa51cc35904de2e6c5e08ac71472070418281092c92035c68490d4973716b45cd8a2b137e0c140848fdd1f1a14c432f8fd097372e6c24e8ab49737452c0e0849d177127fe5cd8be9150227fc8b8c1c1229544c65058c0d093a300a19ac2cf066a0e62894c6b9063e583a887c64903aa193a885c4090af6186a878c409221543862aa801ca07317b432a86489e2f48d4113842725d1390e7219359040e3a2a701c5e51fd1372e297952f2485371e3a0828d0432518a6e1c5590a4537068f391091b7f480c8c04db7a3ce11a49134daf89624e8c2754d7f82e206626bdc7370e8e23bc2bd846b1c0632c26b4c41b1ef11e2e6358c6d0f1630726aec5452959351e35582eb85d60d2234dc40711d6119c236913d006e0f441f983fb096233c491e869b0d55350e31c87b89a6f08249904d0192ce2594a0e4cff9e2e50f267ec3932445002e86685e5106a002c86e4cf388ce423ca6d4cf18dc21b7c1e14ce9a5da185a672c71b279931d6335842907a64e021d4c407095e12c48fa83a908da0fcc1fc908f0b1e155c00a83c698e752140404c2398e631d43c58c229973165ca854cb7a11e119c8e9939c827f101c237813e99674c149c94cb1843209720a6c14d00f532be2528721256930f69d19128985b0aac14e82008a17142ca1d484186b245ec0af8809108130ae20083a8977b0bdc1a44bb58bda101432c965a976712b4a634baf894613225d6c4b9022d249629084a5124922c610488b0974f00dc1eb805c870b48bc1f6838507592dd60b2812f24f24b743154b5d92863f525adc6ff05cd2c9e215844b07fd044e0ab94150956044a147d227051d043608687e488d302cc2344ad188f60f2a234c151051a11a40684abd957a2b443c38ab8957b1e143c78abc96430f34936495983c252324a3c40521c1220e49e8883247d24e63738b5491db2dcc0d78b408b3301042cc83c6916f196432744d988721362459c4a5247e0c6426447e380464fa43f190dc8a47129492187210a461f469a988b289bf4ca4a8244d989be136427087d090eb17948b844d388da134a436c57b2c4623ba426c02912b201323fac4a9024614ac030839b087e21c43ec8881107201cc2ff94be8fe310244a092cf02f519ee23580cc816b02d49d2467985ae1bc233ac365108919be14695008ca313148db939485bb1b1416e41c7838e0172288c4b70a210a5616287f105291896162882d10521f1c14ac84d052a03e2077c0ef27f914d622c9314883f57248a4861c87ab1194b0f435588f20f9c1f1852506aa223427e862527f24cd41da435590ea4fe21a3c39724450b8e252851f09990a962f28b50852f1794213886c84f714aca1a4275831e309a132cd152d1e029cb4995fc84b711e463042118a0a4972052c4030a69026e37a8b4c804f029404d8027040609e413a82110b9606ea108c0270406565a04dc09b004e080c0f9c2a705360804acb40a5804e080cacb81fb1a6e009c10195e1013634540528027041234f2052c5a5054e0a9414d82a92b82009c04d8203054e0a6cacb80990401026e05286731a7a029433d86730d461a5c0f9874d03e6009c101959704ca029404d8027040609dc13a8151068907ce1088027040609dc13a959704ca0d1c660820b1a3502960f98d25004e080c15382a505360aa405241f3804e080c0f98c92814b565c10881db2b82326ca3781351a41026e35186970ce619ec3a74077886e14e40b891a4804f01dc04a802680ef009c13d80a500ed021681c8e4e80ef026c69282e32bbe324c013825b0ab2021414b80270cf20a6c34b867b0de20a9435180770ee619cc6e384512b660d543c7878508a630f21aac26116e90b8e108802684f7026c692425ba9ea096ca69409b804e326cafe8026810b01dc6a14051803e551a013c027012e014203fc4010ca1009e68a82a7054a01dc11f80510d2e0a6c154807f004e1694af9809b010a1fd46e1408580a201fc013827b07aa021474f8d20813701dc028807f004e09ec1ea80852be6350c04d82e30bca351a171c8ad116e21a4b0d91ab083e00040388ccc810b014403f827b07aa009c04282a7054a01dc11f8cf32be601dc67f858316ba53d42ac861119fa107c97588ba84f701fc01385a5010a0a9c1528077047e0144351869705360b8c33a8cfd191a19bc0f087730de234041aa8b2704f62c942268783164519d6171807f004e169415382a500ee08fc028869705360aa447681e10046199c6e1866f0de20d5433a48ed85c601fc01385a5054e0a9403b823f00a21a5c14d8cb71966089c3fac66f0de219d6228827a85c701fc013808500ee0b8c33a87f5196e5a5464488b18bca181445688b7219a46ac86e800100e11fd60f080230cce3394af989608ceb33fc646969519760a5e14b8e4e85c701fc0138077010a0a9c152823f00a20aa4a7a855906aa57940108043079a0b8c64681e116410b8e64981e1265901fe03b808505c616dca7a402780a2009c33a8d36804f014422882a50d4601dc3b987f5054e08fc028829b0552009c6df8cf91962370411392350fd624bc12684531769009e4768051054a01dc04282a7047e0d54649866b054a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c14cc1c52d1508fe3598281104e09b4369823f15e62e8c0e0968a847f1acc140882704da1b4c371857303865a2c24e8b9e837f1a2497d88d50b09037e023832704d20d943d2833501be0b0416689f681bf065c06f412d893a04b450540df808e0c9c19c833b037e09a41b287a5066a037c11f8bf704bf175410c9140847f0be411f86f9093a27dc50786b3059506fe4a6849d11ed037e38787110d3e1b4c023833b06720c9c17c826906ca1e9419a80df04be300c5e68aef140e232413686b3037e07541408b9f05075a2c413425f8e1e1c4411f849d1416283c31c93910f12131459386832632400206fc6f90dc6011c19d8339064e0be413483650f4a0cd42b980df025a08fe24e89b4825b12744ed89f7141e16ac3598789098a52bc37440df8e1e1c44369804706760c9c17c826906ca1e9419a8bcd1662281c604826d03861b1c5fb8495104e11445ff968b173e18fca8986830a1a18541ff404784d20d943d2833504060dd41cc87a1222e063c0cb819303120a7c15c916305061be438382990dae037c0238573025a2f345458b31140e302413681c3063e1b1c5fb8fbd104e1144b458fd115420932096c6d7025a29dc54789b514a209b43598789038616ac37488cd2d165994535412d893a20ec4fb40478dae2f4c5068b37180e2bd45468c1304da070c06b86b9098a0c7c3638fbd104e20b43e4968b0f8e2004472824d01f204b4397881f008e58b206fc29905061c3c388826906ca1e9419a9117031e097c0c9818922c60e6415c81970f42037c11f85c92a2508fe38887070e1e1be4277876d164e1b5c08c86830d0a17e430886150b4a13a411f8a5b14962b0c54289c30386152c35e89d11136157211fc305047e2c24b448a2f01ae2102182c30d060a2fba11fcfdd1fa227642978109161a2ba458b86bd2c924fc439740df853209a41b287a5222e0cd412f8399053e0a0c388870f0e0e1be40c781930312065c4c7951301be112c44f40df89de458c08c84e907fe11242868437047e26f44e689df1fba3ef406f89cf0f12275a06fcfd1021221047c88ef113b2037cb0249df861a0c1450049d99fba3f442978f8a939b26e424889ba937b26f424e89cc93a3035ca2a49cd892a2a924dec9bd2296127424a8afc937b070c0e2849d1645263e38787110b910a6613483650f4a445c19a825f05061c4438782990b9318f44ec83fe853309a41b287a5066a1e8488b818f032e064c0c4839904be458c14f82830d3e1c4438788c922620a64383951309de263c30a8b2707fe10dc11f89cd0b9226f47ee95c71fa1273657389ff165526f62e48fdd137a28ac3c48a3a937b12745828b43177245c455a498f8d0619fc22885dc919318e49c885a3085e0ffc593889f8c2a1a0a14cc61105061c3c388826906ca1e9419a911704be0a64a898b270d050a664ec8852850709a41b287a5066a445c0c781930312458c1cc82b9032e1e841ba86f32c4a1dcc27793a70c722764141913113be1564308898f22fe0a6444f8c6917d22b1c5878c7f098a172435c81092c1d227e44f88c9061a0c1c54048c99fba3f6439087891f162c140848ab4913f2b245888bc322e228ea2e4c305060e2b2214ccb4316562d4c51c8a32850709a41b287a5066a445c0c7825f032606248b196250ee6276437983990572065c3d08283053218444c785c917f62f243c98a07136a20ee4fe8a0e8f2712745fb457395ea2bbc24e89cc8533188c14c857315c22bd457888c9113e20a494b457383861b5c311857318162f4c5068ba5119209b406b87928ae715cc5e6849d13ed15ce0e186d70c4609b42b980d7093a30045cf88c90f270d74930457383861b5c3118a0913e623241ae8853114a142441d80e114090a664ed8b31093a2cda141c26906ca1e9419a9117031e097c0c9818922c658943b989d90c461bcc9d384ef07320ae40cb87a10eb20dd44e887930ae6184c30888530a12070c141835904de1b5c4f189bd01ae0a64404815f02122a9c2498ab28ae70dd413487590f4a0d9419a87a1222e063c0cb819307320ae4b1287730de613bc12f818922c64e9c31189d10f262764013821f013e09f4343944f2326214c0e1835904de1b5c27786dd0a125a0c14186ad0ae6278c4de80d7225926f651b89bd145228d44fec789063e3f724f1c9fd06b209bc36b80d7053220240af810913bb29ec2498a7c8507070c36b88c9114a515406b80e1050627e24ecc0790c2a087a141c8c9113e20a435e82828f270d6413786d7040627643c989dd14b62c944f181c501ae4354b2449dd8b4e27744d6849d14a5277618281091fba3ef47c682510caa197c40f892f1fb23f448c28877088e11043c4956893b3293c4ec8b2f14862c723c9c20314723f747de82511042277443e8a5b168e1e4c08484c5225127765198a5313ba2c8c521c1c5229528e6182830714ba263c52a4a3384063f747de878904a2207c8c2860b1fb2184c3088b4e93a3274456c8ad7093a271a4e8ca33147227445848b0d149618444c78305162e131452186c693a31acc4e88a4716060c14308898f1fba3f6458582810e42290e4168801025a01b410f49d193a229244c78a4d14863ea24e8c3051fba1e2424e89d1131e275a51ccae915c62b94520898f2cf62baa519c8c9113e20a451989cb15d212745714a338d7a) (ReplayFast.packedGroup 6 0xb040df82c1057a270c2e989ac84af124c537423f8dae1b64554421d88a2197c06e41bfa1ea270a06ed0f5142101e65238a45092626aa020c04104ae06fa020c2690f4a011c1b283350672062403c838d0326010406a80a9089611241659659271903563d283650dba009c18e863d290501e610e809f00f21a0a020c26906ca1e9419a80470672064c051804128b21a1c30a82cb10a5010602380a3047e010413480df0312065c0c983650f4a0cd417c833b071a035406e4259893a272a06ec38d06ca1e9495786dd004e472c341863d273e464c06e8593056d037606e86a10eda1204a5040dd8dba1bccac686aa81ab169402286dd0d2a1ab434886f30ee613bc31186390c7a4e7c289848501aa037412c8281093a0a164e5829914010a065f7829915d1096601394cf0ba24f7206ec0dd057e096206ec2b905ca0d5c14081c505820af41938109050a057c34480dd100d0c9e4ea94cf138d0b964e4829913e90b3637f8840857328ec4e982998dfe0a16084884085030d5c13786d7038a20c4421423f808209a41b287a5066a011c17c83390676037c0c4838d032e09bc0c986dd004e0dd414c86390c7e18dc31e807905021a5435686910de6144c166831d047e23d44e289b1137e2c9c42983570dae071405486152c3a1694172939f13861214160878901aa0ae211fc0270dba18fc31e831d0d5a01e431b863904de0afc193823f01522c9c4838903050a244a11fc6370c7e18e413780a32c3a17e430a88531236241c48189130dfe08fc46e872f0a5a1caa193c2bf0c7e18e431185a505ca12745638a7514961b5c0e289d1114a12644608aa30d9e2b0a18ed2c901190b9636285c70ba20eba166c6370c7e18e43118a41136629a44848a81038a2c9c42986d70c2a58742d282cd13a212744528a851182171c53f42cd859a0b2454294cf149d0a0613483650f4a0cd402382f906720cec06f8189053218fc31c86230082065c0c9831d2d0e1be419384c510a6112c34385a5050229044d98a6915020b9416682c9150a45dc52742e58dae07144e888a5118229fc24e94e515090a063d282690d0e18e40c9804706720a044df849d158e174454d4281808e0ce419d82e50f4a09a434396870d4218fc311818901be064c17c85a504de14344d889ab06ae071414082c1057a270c8bb89ac85031b5c1408827113a20c42c480d501c20ecc24489b88a1b169415f8281104e227424e850d038a08fc4608a4b29ca2922286ca750ba229b2262c18901be09bc13483650f4a064c023833b06720be419a837511ea2424483890312260afc1728284864f18e43d285f90c22185432a88530cf2242448d89131232463402d85a7119d0c7613483650f4a0cd4023833903120a6431e86370c7e18e40cb81930dba009c3b68513063a116435583270c221854b05801910a501e6033807910a50c9e8c9961d05962c9a18ec26906ca1e9419a80470672064c069429984d20d943d280470672064ca8987730e1e0a6447a8b270d061a1430a821d07fe10dc182d2af01510b9635e86b90d662b14a728ace85330d943d287730e1e1a44a89804104d20cd40238339071a064c14c82cb802e032a14ccb270d0618541ff850d093a124c8cb8aac85070d5c172404184d20d943d28335008e0be419c833b01be06240cb8193008226ec5238abb050629f2142c23f10850a0e1368827107a0c72020c047071a065c0c480df04de09a41b287a503260cec19c832705f20cd436e802701a60a0c49389cf15c62c2c0df82bf04da1bfc56f882710520d5c41e917b21be5a2424a8afd050a035415b8af701a61164242804104be59a487f81d8850b1b4c3e18af70382097c56b428384d20d943d28193066a011c19c80d308ca065c06f833b05f20d64084828314622f9c4c8898d01ae0a143ff8807107e04ac0ae815f05ce1094252870526a90a1615f9161050259243598c67151231c2141c0df021209a41b287a503260cd4023819705f22d6c41f9161050627ec35c82848507458406f86ff06b209a41b287a5066a011c17c838d032e09bc06b884109de5a1c9c895130d2218fc1368be117320714531919717c909b615f86c6837f1e94b12870f053104b686a86c681bf0624023833b064e0be413483650f4a0cd406f812d037e2f4c57a8c1312a609b415f80d70d8e209c41687c701f20114141869f0e221c3c14c8ba5047e303431c939111922c9c0eb86832a76087405442998f4a09a431f9513164e1a0c30a92d504750a0eb128773174a18e4606823f8dae0a620dfc12d04d20d943d28047064e0cd40cb81bf047e1ab434886c50d8658943b9862305960a0c5e6849917950a0e0cb8047064e0be41418305061a209c44e88c1038a2e7c24c8b9c861b0afc14043058f4a169487a4283857e09b436b8ba10502071414142cb8d8a2bbc24c8aec847f1e9416b9196837f0b5c3d28365232e1a4436287730c72300c24c8bfc825b011c193819301be283437b8a0281bf09a41b287a50326011c19d8339064e0be419a80df2c4a1dcc3118639032e08fc4fb89b5141e27cc5058a0705821e240e28a0304be276c09685ab037d08fe17c82cd047e097c3c9423f8da608fc5948ae114ee2f545cb8bcf179a035c35781c106ba16ac09687890d160ae646b86e8847f1acc13686d30502209c11f8b3315aa)) (q (ReplayFast.packedGroup 6 0x4c0c9d7815508ea01ec6948d2b0aea464cb1089131ff212dc3b684350a35152e047807b1bca023c205806719d633b4a9085750762464c7868435261211ac48991d3029b12dc1ff407b80f6053404c8e1c829b01ec04c808f013a26e203dc08f013a26f403d8fc326f221bc866915b1e1501ee20a89bb137a4de44378857275e433468286d7028214641019331265e1ad42a5808f0e3a1ca420585a500f605342af915b112a11dc67787ca937b3ffc205808f1376050403d8575076211947898fdb11e614acb10872910e2401c440894309a204947ba49bbac8e023c04e90111f92524478849b99c1a0a046f249b58a5638524d9c243175126c610c90c6935b178c03249ab887201a42f6865511de57c494884650e362eba4cdc8ef13234a448dc95f0827b102c03389131b6a04f4689414d88164b7c0a68fbc931f3a34a328e74931b505c743497392424a4c1ef495390e21c848d9494d846e191a1dac6d70db20ed2493c465195d246e21a93ed0e3d244e8e193092455242621a93eb120f438c1ff406580ca4c7a481c20f2b1d23de29793da91eb1b7c36d85dc8777055411083ba8f634e8c25f4105844e45d422040fd87ba07ec02e8575075e03140828a6108e611ac07e80c7033a067c0de85a3043e176c2ee86830db61ec43d38d47056d239610c8d7b0c3d23762aa865291af07442cf48d58956589a2f5d2170bd5233e32a929a919b14ac8f089a6916f088445b48c9919621ba45bc57f2c39229e2f686570c6d13661ea860a85eb1c5c17a44d3a406101c21c8069075a0eac2b584d909a633ca452c6df2af90d961b2879d2709227e3b38268913b10549dd489b895a4d8a444c4950b69053e8ec846f029e22d48f3487d86f6094243cc12721dd2136ac28888908b1ca430383772a5d210e2ac91ee90830b144cd483f833e06ea41ec8812bf520ee0db81bd033e1b44355483181620072410c12f0c551f0643e882084e7458c3de427184e209cc3e0423d86de191411e482782ae109409190ce903317bc94846cf80d612f497f41dd8d9e0772404d0570a3e4162403c5e51e2d2016315922f097a59b2400c46709c907460e881d700391ffe1b781d28ff72114b2c86f28fc31054a1147c9873612948fd47c3acbe3f323d5cd430f7d1e962148401079a0f14b0b83c28f432e1c5c285a916311e4e479925326451dce00f884c8e5f105483894028e575094a15425584aa5532328c3190ca11bfe252851f26a9098e02c826304010e6615182af07311bde1a191448ddb40ac80d8583205d1bae36d86dd0f6d1ba67e082271e111b1e15082b104011b1637586aa8b930aa42e446bd829635721a3c665068d14de29b8bb2862f10444b9430b862e0c2a2d5c77b0b551ae621596608acb159494446af8aea4d5a356c42d26c91a2e20188a68d1310249a541eb846607aa12fc6c104bd142e22e850a8b3310c42cc4229803e08a2333d5670dd918de21096528c2310c4ac445d387de58222e8c03b23891726150957e8b8f0fbc97a45ab8876248a2c9c53722d90d8636d9264864b0e6ca8a42cf86c20b3c192839885cf547417345898ba225922b9c809103115761b1959a8a1b0d8c11b44e1a2ea111a262c1890119122614f91028897532c26644498952545a1abc01f22450ce636f82af05661b748cc433583c21f8a193c43700d20b9625b966282f710240bd41a98352007207cc0d701f10b3601b959c857b2a6417d8313151d0ae634a95c4853305a49d342858bda10b445b42838a5e56a2140d15b10f24de2137c4a9286909b62168269a21e4474324425f8f5619e212ccfdd040a3f3212bcb91172a1e0c5c4423f8556167c8a840df8686037a10ec03703ae167a10bc93d1c1621820ecc2090cce089c0009542837f0f3c920412da30a22042978721025355cc91c40df89c2492a06ec2170a3100b6016950481ab1c343aa4079a242126424e8b7e80bf0f741e8859e808f1f8403940418f4a011c19c81930312065c02086750a12017c03c804706721e9402086750a120d9438887730c72017c11f826903260cd4b12819701be09bc19d82f906b203544e289b3136226fc4dc81bf038a038409640d581aa277437f826d104e0a0c12b8a7081ab2aec2498aae80bf09a41b287a503260cd4023833901a6010438887730cea13bc19d8509071a065c0c480df05f2017c06e83590212035c0af88050ffa04a403680d481bb1e9433a850901ba2c2c2498b0081bb009c1b287a50cea1c443b986392c4a13bc19a80dd0532096486f8ae881bb19d4284826f057e0a041368357104e03745828afd0dae071406d883081bb0d9438887730cea142436e8493093a2bfc3629683232619e202fc26906ca1e940c98335008e0ce406980410e22589433a84ef0a12062406f833b05f20a1406e89c913ae0d5c0ec86c700be209a0ecc2c1057a27548be89c681bb1e94020867509de142406f8193008e0cec17c83590212037403681290ff620f44018b5b02be038451340dd86ca1e940c980410cea14243888773032e035610e826906ca1e940c98189008219d428487110ee618e401386dd008e0e34b1280d50672065c19a80a90196472ca50801b056e076412f81ef01b90a164fc89cb01c20a1214ccae317ce042406b82cc85032b7c2498adc837f09a41b287a50326011c19c83351366) (q (ReplayFast.packedGroup 6 0x1f84295952110e221dc43788730b023b7c4a188810f8a215c8c78e85275e013c254806508ee125424784c90b6a1bf435a88650ac127de03d8a011d260a04514802f00f60a0420a8441271221dc43782211116433442b930328364ab40aa84750afe27dc29596211d2a283c3ac8767141a3a72514c92b00f63a64477857b0bda00bc03d966727fe1f8423c82210afe3a5451a84350ca61db451b4a0180f62802504c5212af527f60a180d28e0b12f493c44f3895254921aad22f1d0d0a0603d8e9b13fa4b341aa8a3905020d5404a870500f60e6c2798a092a663a544a18e7489e701ec2798e5e86ab27f41408a2f259a024c382937910de215c03d841507360ecc6e893af06aa3a94a998e7712862dc21aac70500f60d54749937910e2461403d839b2a66541c4c7435580f60d52176c13305da04624fec07b13fa00bc9ba8e9693fb27f403d809313ae4ddc74b43559d2a0d5474949f5881223bc235929c850328a414089f5145528e605089d6945f01ec4fe802f26763a2a515c56f0bf224ac20488ef145627f451781f5146719b4928934d26bd28be014933b00f63a2a515d2af13ad0a064fa83b30876561c0508a2b145e01ec1408e6c945f01ec74f8e5e945701ec73089931d5127d65178a2b146615bc477840900d217e4495807b1a0a15fc51a89f5086e053451bccc326b905362f8814c946b17bca854a33aa4228aa517ca2f145528c60dd86c705a128be022843b0766561a515c09313ad117622e848093c3278402c8a14945301ec74d4a278126397a50cc1551319283e21a851b07f2194a27bc6650a7e13da506c721251d1c1603d8e988bd7081402345739faa250c7784359845a15cc0af411191e621c43fb87d9082a0e6c09184a900ca4dc400080030fc24f1c08885810e0a0d642f54a0b824e011a086c10d260525e604a8e5e89ef10d44bc44f380c610541cd8d0511e621bc866885721a24c0c9d7862709e613dc9a14a0980f63a4a503d521268a3c349b889431dd92816237922c918346ec72a4701913621240a295b902da12122f3d3c702aa14522c2c5851182179c30246518bca08240308415005e456c11396430fca1faca3d91750fb24614192892f088601cca828701049a525c3bf86b50ca119a639495e71b550d561aa8668940737349578e6e9403548c72f4669882a14ac21f886f073619a4a9849ff8c2e4a644a049fd80f6397a4fdc41513f3007c69b49f780f63a5a397c9f5095a10d429c872e93eb01ec74a49f3887602a2344c2030d11277e91d91be88c7215c956857f283611d421a83dd255e4a6c32987590eda1e444ef849520e2118ca088a1893c701ec9578e98877700bc866885701060eec981412d8a5e110c4388dcb29d604b23cfc415088221bc42b852b28364ab42bf802f2712088403d83dd0f3e3a72231c3dd075e47d42e5931108c5277e1f684b523ea510a3cfc65d0c8e30dc3cf81952c65277620a89db8412011a4ecc07d0151275e03d8dd0939f10e426989cf07bd27563b7864e93a71294290948927ed27463b291f4939f480c8c98575196e0ec24e6c5f30aad272e8f1939a92f7024c78540dd828e0372464c8c927ed2226b108f8080f701ec4bd8889008a01ec4dec43b135b0eccae84889911202640478de491131054220886f219a00bc03d8099237637e49398e1680f702744d6807b011e3c0a03dc07b135a26f40478099076610ec20591ef0ab222224e4c40b139122264798873231e21bc42b88770f8a10546f281e111124eba4e3c6571f9926f64d6807b011e3c3a4d6c09d135a3f0c4d689bd081601ec21d83b311e6599c43b88730f8a463c04c91ef1c2a15644e349c9a566086c2bd926d11de47bc02c925a938b3db486d8ff8937b26f44d6c0991359244e20580670762244c23285f30996128c1ff49ad813a271403d843b0766050420591ef01ba14642ac8203135a23ccb33887110ee21cc8c287c5231e182c3948fbd138e383a4d6c07b2c8e271421d840b076647bc2ac802f26ea10544e490450882105421d839b10e221bc866885721a24ab4110857f2c4240f44a1961d135a3e124e4c8f32cce21dc43987c5231e386c4e3c1e11113222402749c5813a01ec20a8fc7138a110443790cd22b640324e2d64700f61054b108441082a10ec1cd887110de433442b90d1255a08842bf9003128658744d68f7093870c4452c49bd80f63fea44fd2090abf54dc910454b886a227a09ed3f71f8901ee04c807b24ae26f42a5855f00f6050406e8fd9027a5884802413d8aea102c1d88465232624ac03384ef086a0b9409e84a9024a23324dec9bd24ae01ea4dfd621206126f67fe855f8132157a455c3ed07d622aa4ddc52b0f9522ae3b781730a35157e04e855e912b51a4ab846bb90ee24bc438918511021ca410394a50f96182c12585e90d7622aa2afc07b0a96157c44a89bb2c423f124ddc9a700ce102c1728d1502821464101887110de4614866885726064ab40aa857f24663f3439086070c16178c2ac8d172a16244a44ac415088221c443790cd10ae4ab42bf8894937312a44dc4895a606055444a49b98e5246a244ad1851102050428c8203081615d41d880dd08ca04b429596210f963f749198fd48f971ca4ab994a48abf152c2af8e148daf15d48c9891285cb10d4172455f882a23cc43790cd10ae) (ReplayFast.packedGroup 6 0x71420a8111138a17ac7ec41119256134408881c513c63f62088c28d022215d41ee81fb138d0ee649584d11f920ee449584d120210ee649584d1038a10541dc89c51fb208140238121030e26424e2c46f1242015c4ca43b9925613440e289c51fb227dc7ec8127077127de0e289e3840a526a4e2c9c50aea27361ee81fb051a271e0809600938b24ac26881c502223ff4091810129be26460498efc8773024c7a64111925613440e2841511e621c443787d910ae01bc00083b90afe04442b5819f1399044617c892b022234fc41ec76b26ba501a088c1c520163ff40888f7289a349c44c8883d11de1194204857b038a27144e390371f7a357c4d3852b024e21c43ec888108d611cc03984d1253e080c98349c7932220f44e281c5138e275e7ed81271ffd271e0e284150f3e011a4e2cd4511c920f693889790812071441e8fbd138a049c0908f7f2c42436c81849c592f220f47de8fc30bda23bc23281c5082a23cc0238871040622048858283138d20f64bc840911de15ec2358473107a59340e290cd10ae4c0c95681550afe28d44eb8fd3024258844e249d7823e049c0918d1f1ece4a54355483d92f217b44778465081215ec0e2841513561c6c41e4991a4e226444eb8fca91cb23bc239846b253e10242bd88e493af23bc23284090af6071420a89791f7a024c78e89e3024e14ac4e7c71b26b526460e284151322273c3cf804701263d3c0938f2c939f2644957857b076608648288a351a8a08646bd840911de15ec30f85f126b926469578979012626442bd840913c61c6c2f688ef08ca071420a89cf13ae442a4e7c1c50cae23cc43888771102222c4e78f4b1e523d441bd86e70a621e624e7ca09024e273a4c8c57b081225e420a81c50126278c38d85ed11de119441ec83d1322442a41ec1c5082a195c479804710e21e5441e825893c717b40e284150c3e26ac4ebc20311e64c84437800110ae131c4e7812702423d2486d8ef6939f3ca40918572806323bc2398031087201a42f684090af64e8c3a8935d0cae0de40cf954522164c3c06181b89357187c4c8c203008d263e55e8a9292f315ec93688cf80b226c2380c1010e0121964d88fbc8f3f08147ed4795840a3f4a397c0931e091b6608094de8dab11bc847932b27391aee2378daf1b6d17562f686570c9113dea99898e88c712a473b428189e63ef20f5c6d50db2459a0e2c1c50d7601144de41c591e61e543978463050207ac120862300f621dc437888b219a215c868930328364ab411081c502aa0d7407084750db215fc74a84f7141e1d647498cbf1d3a08b429587210baa20523cac07b12f207aa397d5210d751bf62798e8c8d7728e40f545d58f221e5416387ee8b0310ecae8446380f63a640f592b7050107ae231962103d61cbc1404561a4065074a85934688c707ac21d83b308c601ec72f807b0ac253546444561850207ac1d9807b0876289c03484071916273a231c0452ba107ae03d856108c607ac2c08e932c4217e403d8281082a14ac4d3887110ee21bc440888b219a215c868930328824ebc11081550afe11d42ea8ea72466283c4a18fcd1d5e1d6473b87910952123426445d58afe269c43790cd26060554868822110ee222c29596210aea0a048c9807b1d2a283c3b685d507de0ec46608a368bab0a0486690d1044215fc9818155141e1db43ac9233086a15d48c9807b2536009c74e8a3729320ebc74685d5028619ba2c0c1eb0ac201ec74989a72c4221bc140807b1d2a10d474c85ed119d11de3b6928083d7118c2b0857500f61bf4749807b1d1610549dd886f10ae4ebc23b8029288214aca98828100f60e6c72f857f10e246140f58e952aa21aec3cf85e3294a160235dc8711102188c1108235198632fc6608e9d0d764824390898f1d1a12a4146814328091e7e21c86530c9a54ec36e876f004e00e40fc85d08dfb0a048c9807b12561e7c66b8e690dfa3b5a3cfc92b005215d4140919300f610541cd852b277654c4438886f1102215ca2093af0afe11d43cf8e6f19c63b7c21c955102e2250c7748e85095201942f1899110ca0eb41d783ed26ba1db428d486583d615d48c98865046a48242af83a1064e4d724c8c11f028613343928fd890cb05c421c864d2a76283c2ea876f0ba11e7e8c988ef135632f4735843526ba1db481c46fd8bda1954477806908722642231c5610aea0a0403d8a010dfa17e43cf8d15198a3a946e9852b134e07ec1ee9443075e588443b886f07d60fbc753888b219a215c94d90d1255a1974110857f1f9a3abc2ee82dd08c51e7e37e8a010ac201ec7498415088221bc42b92ad0afe21dc445802f271215d4140852b13ae07ec1ee879f0bba1c8409686e3048a1e6237ec56100f6278c6e8456180f610ec4fb804513b201ec1d9843b13ee01141ef8029050210542b08ed519ae33547528e6903c223cc3f084392a4221dc43788730afe3b4c3e28857231e05c49d7804f08ea12542da8559075a1bf41d7456180f6158474546fd87da0fbc23584730a36542c8f2456180f63a5c03d8415076610ec02283df24da1584479886f10ae4ebc439918f10ee1f144978871230a2204682857f05020e6c0f0804f0a56548424a848f0b6a1f2c2ac83ad07de3a54b0e8221049617f472f858180ca263a2b0c02900f610541cd8ee519ba338475581e111e6)))) (q (q (ReplayFast.packedGroup 6 0x6e42aa8b4c838b1b2c0cdd3a30ea104460078e9081b70aac88e9150815b15ec4a3400f822210ec1d995d1001d01ee1058fd2801f071403d9325001e090c03d81c504163f4c3fa891c801f003c121811108760eccae88ffc801f044421d83b30af6561c2d2800f24e215ec12181c500f6007c20a946f2642076c4d88794801f071403d801f0052018420a839b28de24742208d052642076c438886f10e6070c10181b710ae463c0cd93af0096003c16480db08ae0794405880d015a2044a4043b58bda0864885424380f61054121868900f60714260806107360ed42e6811f0246049c44488f32ba6275c7828f67223e128c93c4889838a01ec1da89fb0b9a049c09182650766044421d897900f617343fac11f11390ed63fa88890aea07141da81270246047c49588ef08e611ac03d8d05113a15fc7828d1f1ece28d438286aa8d1301ec20a82430d1201ec0e285cd023e049c00f88f3012a281a4bccf051a3e23d47b348f3838a01ec4fd8fbd113b071403d801f082a11049908873040655ba121d42d04864eea344c889038a01ec00f841526421a243fa48898766044421d95870feb071403d801f082a24742209321023e049c43982032ade3f621dac5cd00f7044421d83b32ba201ea09cd35d250901ee0e2811100f6227444488710fb204e41da8e1d13261fd2444c13900f604449bc8888913b01ec44e8111134e385244ec07b00fa07141da8c9b022210ec1d9886f10ae4ab42bf8e1b24da15ec477840904260f7c235847303ea19b49a74889934e393209cc97b02711fd64bc95d31c3104e64798889076a01ec03e81c51936044420a843b076621c443787d9219a4344981822102aa38544bc95d302721fd46fc4889876a4adc44443b58876227403d413982721daca0383ed08b630d41da497b822226f2138c06b04e125e6ac9872f00e523d693c870507da4b1c22d83b5a44e47ba03dc1111bca025403d427181620904132820f051a20f4aa2856b274101eea168111038a105421d83b300f609c41da95d10e5d1f866fc81231bb51cbe70781271c290ed64ed912700e509c603d8111038a10ec1d982710fc201c400095d1076a37b40918df9128654c46f743b5876610ec08895d1038a1cbc2bf8c951c2a324c1da88b7824637e23f0c111038a0824706427180f604440e2841513b6383203dc111038a09c445b807b1fb2049c0908e4b030e37e203dc1c5022209c445b807b0fc201c4000927111ea376c4a195311c8d23d608881c50246049c6fc894311e922de03987e18fc2383240bcdf924f220f41f691930ad647ba1dad279107a0fe42b5950a84e324ac0888e1b192a2392121c1c51c9e007c0148061082a0e6c4378873219a215c138918f21a24c0c1da822f0096090c0e080d706ba4edc164883326ee205a44ec07d00f6044405448898222386a3f0c2051c1d1e4e0938fd88ca3074c18e45cd923a0712088c0a10f2604442e681c50ca23ef409381210fc246ec0c388888fc33dfc4a189be82231e4c20a81c5022217343288fbd024e048410588f3264221bc0008857076e1f848dd818708f23e023f0c0931e391e4e0e281110b9a19447de820b2935194608085cd02220a340a194df01a611bc0e284151f861fd47b245cd80f604442fc85cd03f604041ee805d0aea47c4a7396008bd70a340a180ca8b9b04440e285cd0ca217ac08f8d85041217e421d88f310e246143c99203080e479c23785590ad6181430585e30e36552c27595d50a8a423c34393eb1a891e4e2f5811f02020444479886f10e21f642e6802f038a1f842bf93ff044219446c287930bf222740e28fd326c258847b689431ff12276866811f051a034c23980cb01660be4017843b113a34ac7ff927323a622da2e6c5eb023e361408081c5022208242fc843b11e621c48c289792406101c8f3846f124215642b580d30b9a182c38d80932a9613ac2a28197211e1a1c78a86dd190925e63c9897a916f3fe4b0e8ffe8f27071408885f9020217ac08f8123024e36143c98651113b22747b3962116b92276017843b051a537c06580d31a0e3dd405984732c424ffc3f091d3116e3dba3c9c1c5022217ac0938123113a21c43ec943d000204043c9894329be23d6a988fd48f27024c776472f838a10543c945eb822227740e243b987f20eea088c0a101fa47a407e91e707660444311859b0ab217ac237843b0d02402c9bc886f10ae21dc3e28583254216bc2468c5281fb17ac08886231256071403d843b07660ee41ee81fb0aea23d4a2183af07e20fb407e91f1257e080c146828b018e03249ee92f31f1e523c03943b98bd607141dc872f2146048c0938fb30db23f62397c3b9023e10ec2f581110c461a040e284150766160c9ba80012642080c8288c4100b2015caba9358877317ac08883b9201517ae0509271038a17ac3978fc312f21342397c111038a4de443790cd22b625e4397812712f517ae477847308d6119420492af0af6044449581c5082a0ee42f590331ab24a7c29589cf135517ae9578047040a34ec4728fd689a3049c7de43b9838a4dd49bc800126650446050892b09a2404408883b9125613440e285eb138a3f640908187237658847d845eb82220ee449584d1038a17ac7ec8f8f024e250cb10909c8bd73ff40e281230202537c7b94111925613447e4892b09a2) (ReplayFast.packedGroup 6 0x54fc4b8474581c617b447d840d24b254fc218861b0c3e009c3a280690f6d23ee15788fa92e3423c87380a891f710c42f682b320a64fac509865b046d0c2e5bd89ea81c749bc0714301886200dc5448599020e0172151cc6b061631b213ccc1d171209245a240e381c60864a9f85ed04f24adc2bd84090c36187c01387470e6e0a8c4b8847b096a543c8ff820106010a8e2f682190c3e1cdc3a3861b004e54fc15186ab096a23ea4b8ca870d550a1e16a82868efb230c87e81bc84f3102495b827901c608642f6857b0c3e1cdc3be88fb8bda47fc00c8cb08f6f019c054427981c60864a9f85ed00d64ac454384bb097a09e493d92ed14d509e610c827905360a9c10094668efb12fc22d88ee8eaf52a43db40e3ac8e038a31fcb6d16c60bec5b4461594e21ef43548769020d0cae00b80ce81c715ec071430b8efa31ba167c11702320b3ca0f430794fa2fcc5ec8307184d00fe2cc803e860300640db42f5936e2a4454b4247952a29641238a72857b25c44c5849b11f50676058875681c749bc07192b7086202a4034803d11de066c06181a882eb59ccb3f8ad3159d038e93792b7033a30b495f953f0656195c2f68a8701c606e40de86150c2604bc00c92b105ea05d4ad64211896e540a0cec0e3025e445419592b7086202a4034819b256e02a401e86570bda2a1ca9f86150c2623bc0bac027086202a40c781910e2618ec31f95ff0b124d74193892315160c047ee40e3a56e038c0ba80e30bda4adc543832b0cae009c0ce81bb0372185436391050152009c218803d21ce468c31d82330796482406982110331038e95b80e302de02a2071c0e30bda4adc543832b0cae009c1c39115151a06ec0dc86150c264414a67802701c60e1c32b84310bf2287c054818b00d205c43fd8a8b057a17342949676857b0af41854a8d803651421c3c06b0162175cab8417782ee0e1a545cc23254a31c43c08c1e95131b84a58430b86163f421b6c30106d92a1e218905306712a164f68b91092a2e02540c5310a56429a195d26f06550c061808c2118110c061808313060e2fc2180cbcd06022f5a1b6cfd11faa105c49280471d650cae21885ed256e0cac1b6817582ea02a2195d2b7065629e61538a7894ff443c11b864e8fe71fcc7e84a7d97a22fb417d8c108fe71fcc7ea4a798536336a53bd2b7015117362e68fd0865710c42f693eb2a7e1024477891d0c2e11ac1a7832b0c9d287e7ee8a1f05790db61b8836d0c9d067600d819d229929b67ee8a1f943e29b476d4a1f824e04847d747f38f7e3f74294878a869f1b2c3f942bd857a2a1453c8a87069e29da2e6ca1f0b9a3b1a53ad27b022d29c63b3853f0f7929be6378c6b0f0a3072536c1251d11263e52c8ac115950c2e7ea8fdd0a52263a181c4310c920ef428d42fd85fa2d941858bdb06062fd217ec37505fa2d9201fc0ed007e475a535c7470c3d29a638b82f094c73f34373903293af275c9fb4a5da2c652cc1784a5b82e61dbc28a4a4f949e2ce252ac1310a31068621885970aae06843264a5386e24e12528c77b0a91293e5a4878116952476204891d0c2d29368e695f6914f1c944534a4b807a49f2524c7db231e4fa2523d4151e7929166a596109487250c6fc4a418812185a51dc1230952043a51cc47509f928de01e84312bfe2d0459f863b28b927162548125138928be09288ca9457497ca2e4a2982ae14849a04a2782463daa507c7470691177e1ba85de941b3b2c3738ed0940f002486746c38d861bd2500c12727b527ee497925e9193048c46449f78e360d1a4f1c41708363cca4eec28d028603ec9f049d790e2220450449cf92863bd24e3c12702463bc24e2c72529124dba4dfc72d090212bc27549bd8cae1d0467e49938442556c28a428784320a1a4bcc3eb07e64ae430b48118952048c9e242e385c638f2088c11124ae592c40845cd824a39f2088c5cd022125ce04c8e90916724f470948a1805e22ca2e6c5cd24e225e244ed39712dd222609188a0910703bc24345cd8b9a22241d989728b9b003c4c98e13001e130440886550b9a15bc2f684092be20ec423286cb08d6130440886550bda57c40079193076a349c6928fd10d56049c3838883113a4a024c9c4c11022003c4c9491d923a0ec24c9c6550bda10e49f58069232634944cd4991843217ac00d825c92f705944104979a55e204248ed3a326b923ce0a38fd09167557493948118766561c0508810833710242f6924f0c36187c32b819a914f14b4a5f48119022003c7e04811801e3fb400788111fe121f628f88b290230ecc4e4887d001e04444088fd1040a049c03987df0fae222c866885721a24c0ca0d92ad0442055423a857f24223fbc4538a0f1fee1d64392962a9023003caf58810913b10d47f74889801e3fb22e6c4090bda15ec47783b52216185c2328fd104061c6c09380730fba43ac91f85cd099d00c62f6843927d61024936857b076a0f7c30b94d5006121f6007887d1e11173679f84a90b9921f61d98831a4da024c1ef48119a4e2392406c3b5249623ba1a1c3432a91202e05980b1097d1fd663b83fe8f8301ac41847958eb24a02344c37b0e4a14b4373887d0f821e62326d6410c99173686d8ef488af457c11b8515055a45aa121cc6b089e310a05fc06b25de0ffa05dc19f00d21744aa281b9017602fc061855e83cb)) (q (ReplayFast.packedGroup 6 0x6c6491854914dd038e071943908be086c1824111801e3f3a071c0e3081a0444018857b11de15a423392030c32185c94f82132b920e646428d4881fb08a472740e385b6094c16d81b10222038c0cb80a90312063c87a80312a26184c07e40e38426038a16dc2db0436038a20fc00f2132424c74f8f4685b700c416d95c908f90b6e0718213015206c42b48c8501fb17e47f580fd1fed06c608880310b92104495994490436027420f861d031e04c430c95110af208ec16d8c850fe63f3417e81b1124609e216dc2db0cf23f747de967509a1184e16086128c7b5a0400e91370e31184e0ba85cd2cee14a415145d388ca23ba2e4d26f110a038a2cfc7770ee20a7434886f08ad325944774219815e17aa088c21901c715ec30c40c7887208d44ea40bb803e57d2018c0bb006219542f691930872038c2fc8111018e01a49f5899a817700c492b80ba8abb0fccb1f450d80da1f82160c12f10090a1e160828688af259c3be434f8dba0d3a1fbd5eb11c9077637081dc84c70b5413140f9858a03e21d4cbb500610db621785c8842317d41084317882a278a186c6bf06190bce2b48a34856701ac44c42978bf2390a005c06300150a1e35894c284bf00c4b0e413ba0a604ea11bc3cf0751071e01a81c68353018c14b40f187a2174a020c2b3008102ee9578a76816f07ec08393dc80ab106c0234041855e08dc45240318bf2044407180c7008202dc32b873f006249b42f680b70cae15ec47784650bf2044407180c700821cfc88580bb0f3a4adc38d874507ee10d414380f100aa115a078c0f1050d015612f81e5018601540d440bb8aba02ea167c31117b902ee2fc811101c6031c02080b70e7e195c01880bb0bda02dc32b857b06da4adc2fc811101c6031c02087410e7e1c6c1438317059e23bc936846508ae2d340f2855500aa1f0406180c9223606a44c7865b12a20bfc4ad42cf816e195c05d8a70850f17b405b86570af60db453b40bb8af617e408880e3018e010405b86570bda1b6c3cd80bb0af617e408880e3018e010405b879b0cae4adc39d94a90dea06e414f829d0aaa253205dc43906f2443c32480bb0b3d066e0939434816f066c05b8253831e4aca05bc0e3106215ec14391e70bda4adc21a8409067215ec0cd85f90222038c063804105e6184c31e958718f602dc12942878af6479c08880e3256e49b42bd88ef033617e4063804105e6184cac38c7b0a92248c143924b12e21a7c385859f00b2063c0c482cf0f410a1e309926d0af60a1c19b826303790bce95b880d076a1a7c38384890b3e1432129c61304a6445c179913911b902de3a38737066e0e2441f80b6847f1a7c89c419b833615ec2fc811101c6031c020840911de49b411f8069064e337c92588cf12e908fe0cd840911de49b44b292b70af617e408880e3018e010411f933719be1374366861300b218f2366d14f1fd508fe95b819b081210d408880e324da15ec2fc80c7008208fc309863d00b225d211fd2b70bda203434f8707047e29fa31ec4350bda06f40db86cd067200640cf814d120d186e349869f0ea1066e0cd855d81c649b402c958684b315244918c36833715ec07191e7139217e408880e3018e01042ae86132b3200642bd81bd11864adc30d819b12e2096431e85491246441a3d0c7a1281e2b6a4abd4e913662ce230dc57b136115762bd85f90222038c0638041076a3fac47789650d96479c3a8854912461c1c5374457a0ca416c4eb906c86db1044b2243178bda498c30d928323e20fc463d90e10c99031e4958d6e8083038c2f6836d086a031c02086570ece157413493f3062e236453f4041818e0db407185ed12ea10249c3857b0c2e187c10c848924da23bc04984350312065c020805508ae145c28a865307f603ac870465b9d623e240919048862f196c1098618818f0db421a80e30bda031c32b876704d2443c32493f30c2e167c1f88818818f25d40498975018e03c602c926c816f02dc35540c78af617b4204926d11de25944ba84f10cb60db421a83390222038c18b89eb003206e406380f10a7245fc4ab811f20c23cec4d58ec481e317b430f821921b6044407183171482257c3b780f09483418479d8ec514da26ae20d89aa81e3004400b895f12ae450c283818b032203c490249eb881223bc17289b700aa55149ae49b78186507a23ec57b148102de0fb81e929da4f4c8e5810708fa02dc0784885842602a23c0c1f723964c3a1b6c36d0cae13c62bd85ed14810db6938897501320db2268c781136e293a1b6c11101c64adc4f582190af625d42f6840911de49b430b872d00aa016402b85890a92248c12c836d031e062402081751f9e287c40280c3110a13c40d443719d42134480e436d8222038c95b89eb04320964232857b0bda185c1018a8b12ae1b743ba863d0c72214c3fd950b0e22116c1b886ab03321b4408f836c943f507c0654781971e2dbc3c08b8c93d715ec2f684090c3d26dea7489b291bb17b40dd915711b925c67e789711f7d1436286864692e3081474742599d8a09644b8497581c6561a4b8d06120d63b148398fdd024e105c0234679918619e417e40e3992e038a47fd50f1056175a47dc18f032e13a23dbc975133e126c47f40e3a4de038a3a2c55d14fd038e2bd80e3081a496453c857b0e8a038c47d840d24b2480c10d80e3081a) (q (ReplayFast.packedGroup 6 0x2f7c60d84990626315c3d48c62835727f47e8805300bf3ae482b8809094a54ac4d4887880671cb424084871056039c34a86a505420ac401986f500be06ac1d883f109a608745a68ff0843b068c3598b7c8357120434a848705421bd4073872d0f6e1cb423a84d303560b4a0e3d0c1035e134c49f41b598c2169c62f41a796fa27b42478b808187416c029c4791446318424d8c4c806b02dc0e18053006a0ebc39681012c0252a43a34035838602dc02981010afa15ac2ac809300ba4c4410e8015006a00cc3b88709038e1b6ca5489670dea06d414d829d019e0e9c0d380c30ef9069e84786bd043d030e10185eb240a569c7e8811f00e61f7c3eb8893119654ac7cd405382024e6404981a7075e0eb439683eb07e20fbc37d81c70efa22f410486df22662894353864f0186014caa2464f884a1bc40ed8a852b4e1e0435f876902ae193c110931c834f06bc0d387710efa08245b9477da5c63ae23b8c72d090e0eac1f880ee8e8f4f6437d4709ab6e1bee971905a8de34b8c83046cd88f23ae235fd2e31f2504660b382e90231087610e913300b9071e0e38c328357120434a80e7090e0a8407786f503561ace5c8849b13d90b4e5be8c4d03564daa05bc2d3261a0b4c05b81c32ba23f7c20585750762119470980dd1fa224f442c88811fda1ac6252851f0e521322354c203040e23cc28c42d3816e184c1698e908b9f4b1c91742d3838602dc169920b0fae173c7ef46798e3652fa2e7c857127a070a169c5751bb238bc16991e71c790b4e1048ca5194e129428f82d30fae21fc039887902463f44700828d00d602c441e94df21ae067caa29209039606e2169c857116502de04c80b6838f11e479740b782020f742ba83af28860fb41f881fb0bc253d49a695d92c024c440e382d3016e17ac06492f30b9a2a722e2c03707ba173c2e2966f2885195e2de81012a3d168e2a28c5689a7082474841c39f8a40147f781c3011e03742698d2f1a66134480444d39faa3c347fc84d3134e14ac2328871026e22042798f6e89a73c347fc89a70a5621c444091850f950cf647690be83870cf40548e951fde070c19e84d3001e168c09a90530cae19e409a9053063a14746e0467989a2395a32bc2091c2e078400f920b063a208c4b08d370fbe147406c837504420f8c47488930f8a468c38d860502d615641d886550f7e248a32ac433007a1b8c2d9925d2545168e75e8e3307be08240f0801f063a23b469b80d90759134e7f7833d03863b74728920b0fb221c43ef8893003e0824007906d1b6236cc2d1950927ea34dc223843121363d4c1f1851d2406134c9b68069074a119c65b8633a3a632e219ec0991fde070c802800f2006024c319841b1fc600dc1e8844110ee21bc74a8d2d1a6224bc45f90cd041200ac5b99007067a087a319c00f1cd63ccc104803707a22dcc4b58633105600740d181ab2a3e4f64a4f83ae8c6708240078f3323ae0f147ab83eb26f20eb4438855925d51876860951e8b4742c4aeb8e50863b428490541c39f8a3fbc18e920f038508de20393d70d7a0e4cab38236863b0c747f7930d03850d7e1e78591086258dc0df431d9fde0d7c2d1800f20de02a41e784332176509c6da831c8b47168c1af8613815217661e784332176509c829831c8b93092ca6c9538863b1aa42ba83af08b2120c15082ad02d64be418e45a39fde0d7c0078ebd20c638cc2cfd65124150d7e91b835e805b21dc016886e8b0f003c80f435f83863fba016c02d125e22fc37d41c3801e3f8a015c2090bca089c21388b103b2437487d915b25fa525c31781c30b0e00ac1af92608af308ec5dd456fa41e5742281c4f325ce133a27dc7432406101c1c986bd245a151425884af211e1efc913819f295244340dc44d18a8a37020d4c7ed035112263aa9113240111f61e8845f806e0cf68eb833790560ca608085ea85cf0be463582db067a0cdc194818903262adc5f18c05160e28b415f86b305cd107e30683a52ce10f5e3bd8c6f2a2645241eb440d832e32121ebc59f0f150e662a48256866757243b8871107fd0c2e219803d0eb6105c294886f061618cc43382210afe468c28183ca865f1f640909212862b3e742558f9a861710cc01e852908461d6c43b886f0c6622fc433857f23da0f2c1f38a388613049c4e9430580623fd20cdc7250335094e2978a0083e32cec27d8b5881c7591c07140ed80f20c2a071c1f101c6094c07681fb1fee003c7f583d7174e455463e40ed81da07c47e68253006249bc20f8fea83e349c40f842db94de0b6c3c7878719050b6e5378c290f06309211fc31506122fca0f8c25301da038c01883051172065c0c78189032618ac16d832f047e01648a481f0847f122401882db066615bc5d385d9143e08fc2d1433392461224018857b143e44e434f859d169a3ad455b432f832615ec4c8430584a600c4071914903620b6e36092af0ddd094e07680a8823304cc08c40ed81da15bc0fa934d01c6084c86989f481db49c407641f19886311c0cb8783186d079e60b8c430f0a311a076c2130062038c8a488ef0ad2442c384924b071e06c47fb803101c6452447785690af6084c88587090bde492c1c781b124c64da400789b10d3a03b4add924a81db515c199832f274206ec00d80ed022e0bdc157935c81db079c1b480ed05ee0f2ca348d8703e1) (ReplayFast.packedGroup 6 0x47c67f800500c21294a4a8123178e3d9c7ba828d00be475a0d1d68d0c2103860708e9d03860094070841713f2387a070c0e1004a070c30981a3038f003c74741ab875e25b44b48c3f08ca4f9c2fd8a088347003c708841713f10576979889481c300940e180e107be003c0ae8dd71d7e07842928b41186e06543639399142a121c62184951865057600783df082e08244fc8ca3193e14940238c370152151471888f5024637fa070c025038603842a280e70a4a23c410f8b8881c300940e180e10a3a0574749851d02ba374428e815d0346105c221887110e6463c43790cd10ee24bc8c288810a3a3a5c0f0804f01e606ac74687cb09e611948ce8e74835717ac0a1828d29be004c00d80d31cea0e94a0a825d1cbe080c2198a2a8347374420b851d088621dc497896d12d24f9c054818b0bc6414c01e94272bfe04d48d1882b12d6074411095450b3a0de474b915303c223c4125415d882e110c43887d90412393c70a8417088621c43ec820900e6393ca4a81231bf2383c0358c951926460a070c02503860384749841703561104439918f10ee24bc4388521094a26144c4911f107202a48298433007a04d40d1815d1ba1068e2f18987040617f42ff8c6518da0e8c1d293a307fe1224962839308c2430413c415d9712087c5c48135007a10cc829898707263a5c74d81e1168a092c02786b7035a068c11080f30ec620ac38980d324ce4d72070c417088221c43ec82091c9e385410484172642001422088710fb2393c023806110ee24bc29084a527ce5254091911f0bd237e4054816500fa2c1c8d18221049a525c1a983831096239c401875d02ba03848b341ab8a4a30da0a7c71b0bbd014e4948e4e80670fac47540259fe600cc012805301a3574405bc1490a32479c237814f281206cc06881951b82004c8fc8a8880a700cc7098033004a1aa402980dd1fa2102c05b814123de14642ac81b3035e3fc40f08fed14b22cb4394831129c106860f083df0679014e0198e13004a03747e886a9006602dc0e18053210e424c3a9872903c22d5c5c98c2d035a44145f68c27062229f456681312229014e06e8fd10d52023c0a085191fe20784029851d032a065ca9e83611fda1ca40d08559036606bca7089c31659068639484a50816019c8e1930908ca1324443887f1126541ca5285e31e123fd48ff8a2f034249ec7b54091984e2d5c56682ff185a1b1c60883870121014e0a0851901ba3f4435480530ab206cc0d7810f965a2964188831f29c1014e2058141011e03747e886a900ce42fc8e1930914f21194235804d06ea062412882c1103e207444090cd0d62291c7cd404d86c2043c02680531676296417f8319166a03545ab410f891241343df9163295218845968b3505f62cea026c43123a61d8c9d187450f7500960198025009a5742073d3d707261514ab384fa809b00940268cd11da2334c268404d806600940268e45194e3294268404d806601340544053985a1de2026c0b7006600940298fd1040e414c219803d026a039c026909281cf04d482984d080a7039c0298e45194e329427d40e799a23b4466984fa80a708240549053086600f409a821d009b2584110945d1b81009601980b70386014c0128fd1040e01346ec8e3d0e52049c03987dd21d60b8a026c1c3016e00cc02980251fe201347e88ec719a633440f082070a3e087c58d8b89185a1b1c0c883870b9a299a026c1c3016e00cc7f881e100a600947e8820712c2088402680a90866468c5258155062a17340878f9a809b482c3ee90eb094a147c43c40259fe20be470981e1004a3b1c6c68d890412208c00f920b12c21f6c1a8918f009e2104026402589a602a470982f91fe210cc01e828d0286017c1e5857f1d2210cc0f08823003e482c4b087df0fb608841a887c5231e468c52585b3009a055436982c714760e0c685802480bf20aca8c80d080a7070c05b803300a63f4410383df2a81014e7f883df00a607845a086c72732121c619805f04121b3202fcc43168223b445e81cd05b258c2029ce2f08f20a34619872d1056039c0674035824e06aa019c0b7038600cc04c83d1006e134c01a83af227a0fac1f883c510564464a8f81a316e500d697083d1006e00d4ac191d70cad00d62be856b07a200dc370882b038e547c88c81951442064c1d583eb07e2467c2eb859d186e185418740338132070c05b80350066017c8f38052843b424c6cc84fa80a7070c05b80350066017c029821d052a3ae41048b81020227b424a8b91295244340de429588ca0e6c20e847912fa31745c085fd0c02082437f8ec6843b087475c820917022df4247810113d9087623c84d31701014e7ef8101016e070c01a803300be014c10f847918ba08740dac6df0db606d46cd421d85f211e45118c5d12fe01140a185eb051a36144db8bdf0f020afc198838910520a5460d40538202080c0298eb920ae2024252915d1f26048c10e95271fa1087675c81aba8be21e2029c04508f2014c5118c4d295212645ef8c570a921ecc3d4821d18360c4c631405f874a15f402f83a505a611e40d580f328250b4e8308d6f1ae613420d5c47900a6288c62689670932168a02fc05f09a62e045be848f00ae27b202fc101036615640d589670dea0e544fe805e843b288c6268bdf18361894186405f9fa2017c23c8a23189a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c43ec800f1b0641a4a4a83f7209d06d605d927100c202ec0da9029204e129428f9029006240bc21192af205649bc376901b070e0e6c23c92ab10b2217441c888d09fa18a462f85a1176d06d605d92af006249bc0da908d20b2422474f80931e7d06d604980bb060a49bc9578351036a420479e8e9f20ad06d693781b5255e0e1c7ef851f08f2315c1c1812303222aaa1c1cef51d3e3e7a0dad26f070e4abc8ae846b08e65694097851f094a102493683a5036a11e46b98997070506d65558c5d024e06d47e8929f2bd90e1e39688ee870710248ae846508e611aca18929f024e3f443a0876b19d10de620d95aa86c3415c74f908086a33694071433d844e5952198d31300e502ee01280bb1f910bee25e83f90162019c6ad813726ba15acaa2819f217e0efc2ab41c3817600947e681c30a8a356c1328dc0838702ec012902d04ca070c81a80d50a423aac20b8d5b05f6389c00f843f10e21f649099371024e3e147ec806b23050bee0498f2305f623247c242fb806e0f448b440d5a05a003c81140bb817600947e681c31f820bec7e185450292105c292843f10e2461428c820308de035217dc1c3004a0bec05d431f8e5203747de4313a7ee21c48c288810a42129426689d7023e119428c91c3040646f217dcfc127ee21c44408521094a03747de872905f61334101930085f74614440872909b21ac2171c4650d6102ee01280bb1d1508de38b834881770c4c05d802504ca3f34171874307261514375823709f50b8e18982fb05c6070c05d8025082e0c7c711801f0a4a5a147bc431f84ca3f34054905300d214841c984171c1a007c9fc8f7910e2080c3ec96112b763d9417480b122a50c4e17180250623003c7df42fb83860b8c05d80251f9a0bec745430f93122f1c75642fb940a0bea186d4a90dea569c8cd42fb812604040a182fb2a3e48dc184c03707a20a340f4805f078a475c1e483eb2c290bee007901d1e324fe443795b10db23dea171c0251f810b661f583f30d7902ee0128fcd03860b8c16c8fc11d16099405d85450152414c6e040bba6a2003c05d8e2085c73f0416c8e8b01264b840078fbd030e0b8a16cc2fb04ca105c7de800f05b233147528ea1094a1ca4290844313a621c408f967d11021324232919d01f60e1c96392f285b3105c7de935105b2578c7118fbd05b2003c80e935107a2550217dcea326a23ef481384a50a3e00d2171cf1903663dea16cd351094a148401a42d38e520c22167c00f1f7a40741b882c78e52274a160c989178d0afe49788bf219a00aa153c04129da0c02139c493155506cea1487d726c106b60078e64835759b413941a9883a218a0d3c2a9054e31420d0d60324690386113857881231f8c3f28005107101360d4915a804b01340488025018b003c7f3404d81c2026402640c1806e0304062861c809b038405b80e1261a009404881c30a4a038426d8417009a42e46e48e5b215615249dd81e110de2d1404790cd185a1b1c7b09415070e3eea026d00b01ba3f64292804d028214640ca810f08ca068410181ab13ae3ff2087c519116a470a026c0dd1fb21494047810f0816019c0d383a518ca050423584730a32080c02681db0b5a31aca548a21143d013602683751831069e8e181410a3206bc5a281a183c2386a087d0bf186e06440cb8519153a305c06e81b3059e3f62070c0e1241e024407084db021e3ba467184d0821f009404880e103861494809854501ce087c9ac8b8881c30384012809103863a647fe8521082e110c43887d9292a3f6404983d108be08ec8088f11044e2ec2070c6130122009408780e103863f6420b844310e21f640d08ed71c96081472741a19fb2525474c410f81c2009404881c3082e110c43888730fb2463c8058e991c363ff40f09611009e53e47b940e1804a14940e1409181220264070409181c2009404881a1259a4c2c0a48519035e003c7088149001e080c2ac815303663f947e781e1021d06860e1802501c202440d08575238611940078525082e1104438918511023f8406e800f0f963f3a0d0c0250386024407080dd082e003c0d08203040e1464824811f0322148425289d3131226149e741a1801e3f940d08e1081ab470c8e484e68123038405b80e1034e00940e18525082e110c43790cd10e2461444080dd08161abc0d681410a320a1c7858ffb1c2a34aca0a88d103c23db40aa8137245e0b043158473097a081c19e81ab074a035453c8090850f54ac1ea87ca835b3f4c7078fd71e0a48d4a0a88d12bde018c7ed8f6702aa00149e08431026218ac90a85e30e2e29720d5cc1906320c4c52c81ad1505069e04780e18386009407081ab034e071a13cc7cb09e611948ce8e7a83570f440d392370a4a3a5c9fc896d186e25a4438887711021f1413c8b7311e23a7407383931d26305c0d593c1049206542ac85ff13c216d424d89d684f348dc10f82f907a206540c581972a3e285457c8c17273206b40d78c4b18862f7461f8287109d069e13c84170a4a110c43882090fb201cc08f82bf0202479c23795b901a612040d981a6857f14940078fe10412105c22188710fb201cc080800f292a048c14acf6929be3f3a13cc52525c2105c221887119fe08243ec8073023e21bc866800101260f4401b81012a3e4aa410e8f0b24e63db210ec209082e110c43887d900e6) (ReplayFast.packedGroup 6 0x106c4ed42c18582003c080853f02860e4c0cc817302da559c8dd8d850a1e3f82160c1010a7e050c1c9819902e605b4ab38d85128615e4287800f1d820b047cb4579820214fc0a18393033205cc0b681552ace36144a180930af2143e01b842f07a2547c98b83c50a1e1ada2bcc00f1d1e003c104857905823bca2bcc00f08363da4289c12322de000c50344238246276a160c1230a562ada02ac0e3128600fc04982c11fba46ec3a98a6d084642ac76d8f51040e0152211c09308463ba47b08da92929108e3948acd032214ac63642c1807e038c8dd89430202024c00782c10a26136c7ec90671f563b5c6d68f4d2a3e0484102842303b651b48544513858200fc00780e323760404049851319ae3acc66a8e691d76081c217919f2a3e108c2bf81db1db2089c2e44513858200fc07191bb0202024c2898037085e0f448cf951f078a2a2423f857919ea108c2de8587a27a0fb49c194ec8af346ec080951f03b6250c20d81d90af23eb44ed4579806e10bc54491bb020234a41e4451381c600fc00782c123763f82160c03f001e038c29f82c109b6144c2bc8ec08a273f648dd853f1286040404994950fb221c42898037085e0f448cf951f078a2a240e6847f084626942de913d07da4e0c0f7869d235e09ca289c00f134e3cda160c03f001e038c29f89430126144c2c38eb1198e398c73c8cc90846018c2548eb70a560b022c3c53f128615e40078e7b009214ac9d684f28a2700fc07191bb0a7e250c28185130af30f442958c368a27003c32d804913b5140e10381271b5613ee1f18046805700ac834403f81323f0401f8e90866310bc8cf865722790c1e2c786c484e71eec3df88af29520c1a01fc03f01c613ec08f8273263212b47e89165066109ce27d803f01c6140c843812304e5140e6e383d489f713ec7fb436186c2421227dc4fb1b8e00fa27dc0e3007e00c40498101081213ec217919f2a3e16f489e44fb9fa20c141028f0900e61f5c86684e7a2b63f7a01fc03f1f8104360498f1b12863df4254810c89b31ca41cd84a900ca20d442c887f0a05118638d8cfc884704041e4410d884200bc0808143033205540868003219d00fe01f8e9087ab250c2e643c9a73e1d9c01b853f07a2547c8eb85990d6e11fc4d24331824209ce4a18fa4829f050c54e403f9fee3fcc01f80e301260cc4139814f25c23cf21d1c39312860a345de414f81c600fc1988273029e0e8c08f83c9116207642ac81db072600dc071842f151214fc080819902da05cca2943c9870642121d1c39304e6082429f80730fbe224c45f84610745053e1048fd1029e04841e485e5044e109c1df8083000250f484f87df063258621e4c9431f45053e1988273041214fc03987df112624bc45f83a3044e4f3487d814f04990e8e970908484e7024c1e48f450746108c7e88393041214fc03987df11264f3438d87bb0202050c0cc89c1156e143c13943c98792048c4a18f6a87930e8c7e88393085e082429f80730fbe224c45f83c907aa11869e6956121f50f561d18fd1072614fc1ea8fa2889317149cc43d5841204040a1819902aa45bc05585ea879322fc25c81690a2e1d6487d8ff4874710bc10481270e5201cc3ef87dd112643aca8389431f4612a4267846502020f448cf83af0b7a547a198c09307460f547e883311e7a0e0e203853686630e4c104853f0662047c1c187430f761d64080946102aa3fd421390fb117e4eca1c1d0850792415a198c393041214fc039838307920cc48428155095a0b64916814b28c2469c28943d58126112479e853f07a9117e256816922024624075955e8893112409091bb2ad91126104853f00e61f5c866838322b642141eac4ad22110e0e3eb90cd0fbe22fc49783828747024c18083d50746108e09189ce87ab0e4c29f83a30246250c7d183c91f250e8e29f809307aa0824039839307463fd21eac13304763fd43748a728707417c6b68d7100550c0604981f79fa2049c104838300e500fe071853f12360f5421184db21062124a5c870107a200fc0fb830088470f540718423006e1d9c21a809307a2467c8eb85971fda52e42038a1b14fe0eac1fe85f512ba07721dec3bd0c91108e211839324461d0c7f644238126112421187011e79112691287010b99108e10483b91fbd0f5607187670a7e0f549cf8423072629c491186b70e7a2884a8f44239fe63f4439482050982038c91285cd07aa01cc3ee90eb043e3dac44483d113ca063453243d59fe6489410483d50726488c38d843f08463e4c254812300e61f748758889099e119408081432a1a26ba21fc0931e11108e1049225144e0ee21eacfdf098248942e6820901263c241dcc7670a7e1084198807302aa1f5c1dc88da8793089c2f2802f22b651ec3f28759230a33943dd43bf844e08143f287eb230a24bc9e6831904990e0e1c18ff4877712a402643a38fbe22fc44987d700c24f3438d87bb0eb243ec79784491de90e561c18072870f461ca8343838fae43343ef88932a0e3d0c8ad905c836b10841dd40e3813202ec93780e3038e3a44071c0bb24e202ec0da80e324de161c05d803124de06d40718fcd07064074812959f10e222044778dc708ca0dc491f4383801e06d2071c0e3001e49bc7f140e3882e49bc292844310e21f64049800f0bf224ac7f080e31b8e52547e743518886)) (q (ReplayFast.packedGroup 6 0x7961e881e8839b14c420d844310e222043ec83d1012652547ec81cd067a40420e6c77b07a207ec01b842f078a11fc54480930b320a9c1c4829d0ede462c16d8c850a0a1c6c08c94bf1ee5053e01f80f90ef60f4412c41118a5e14a484e410984762f1207cc0e101860312070cff30187026407092e1007e044406180e10ef647a46809203080e03e40a581cd0e3645fc0a781e50ef6062c007840d20421dd43738c0f29ba2b2c58981091ef5073601f877b23d2340400790210a6258bc3738c6b00ae095c64040f99f7a1c8c3bd800f1d424084298827326a21b9c07c82ff172232042998c0e8223038401f877b23d23404061902b20361b9c2038111029607348bf9029137e096a0e6cd531a2a1ce46db41118dce3a8c9a8821f1721030e0e6871b01c200fc3bd91e91a02480c20380c307a21a6c89e88eb11f615ac2338c8513461b7491e92ff0d561c3c9ce842f0eee231c155859d2b05030e061803f039a1c8c38d80e10ef647a4680840703de04420e6c093018600fc07092e1001e1dec8f48d01054614e429881cd18d50a8e00783170a62110c4388e8f230a0824325860a84ff089c90d40c3807e03843bd91e91a02101c061871b0e463f440f7c14b22fe053c0f28197081a1dd480a41e58ef613a43c586750545053e38d877b0a3a1e243c6877f09d2309433a8c8281870384970803f01c247a43bd8d01029e030c0f2819503de095e26e899483df0b7464041e58ef647a46808c6d18d6079450640c3a4061dec7e8837b03260ae43a786990d46370429c819509ba030a0c9c1ef18d9053e01f80e10ef647a468081931fbe052c28e80930ef647a468084070a4e053c0f28cd119a6399c5068ecb1d923a7c4cf915923c63b3a0f2d1e905ba08240a5877b23d234042038b9106760d0416d8ff11886015c02c834303ca294c1d29158829f32043c7814e83273f44103837b0a3a480c3bd814f0e9e1c1c10f8256829f3204613849d032628fa070c0e1007e1dec1bb96910662003c0a7872114c640741e8827f186d053e1bb800f01c200fc3bd969106620e3418883d106e653140a7962f1d51053eb179033029e048c36c8f8286e70f4401b8c6d032a0dca1c6c03f0ef61d4c63680e3032a0dc401b83d106e7547c224837286ef03847e040f981c6531463581911595038601f80e106ee03e21bec00f1fc10dde390871b0ef60cc40078fe1006e0f44298837703d343dc0f44377986e0dce3bd8549081a10bc28383c484ff310c0ca81e98892547a0e6c6e71fc903e60e682f9007e1dec19880e1008a09fc07c8531020200dca8f81db03d20a3410c81430612034c6c2842f0d962a243a694ed07124f4c386870706e60d1411082030496207c497918510ee181c1f1844281f314c407c427f81c2003c0e682f9007e1dec19880450a6203e47f294c50dce09fc02b8c4286630f740fd427f8a62011417c80f9001e1dec2f5828d0432050c06980b30d961d3437c870b0e1a1c1c17385490316065ca9a8345082610d410184431c06464207cc77b18da15240c58197032a2c546138a3f06fa0cc49438bed04fe44d407c433199021034283849518c5073601f877b0ea623c41f240e1807e1dec02280e105f20734269833107ba015c02c8fed298a0b7451e8b5517220b24a278341184a2fac13f882d0f8e03e42968b13031631aa198c03f0ef607340fd82dd298a310a0e6c03f039a1dec62283dd00ae016416e8c81250e25944b3942085bb1b9c7f841fb83f615d489f85e1250e0b74b0040e18ef61d4c7e8872306f6309c070819707aa248c636430f908a0ddc1f39489087909d60078ebb012609d2160c41b082e39aa13ac00f025a106c73240c38902030c3738a3d18aa123c63040c381864222124c20308ae310c6358059032e2d541248c2484e714c437395cf21e507be0cb8c26839b1c847f640f1851a287a071cacd032231b2070c275159900fe04c803e80ab0e4c7de403f807e038c0498055006203847e6800f01e249bc79d40f1a55e102400785f9125607341138feb006e10bc8cf913d15124c1486180f1128a4a420e6d26f20f9038601f80e300aa00c40e6831101c6015401880e1039b102419840e181c600fc02a8031001e1024957853f01260734070852b1d764c64256873f1d62117c47d827281c33b0c0708e64839b00fc02a80e30062003c0498943237605b49bc88710fb2371c7b4897124623f820b6cf3920d2106c2958350820f16540f781072a3d00ae6bb802a80ab00fc071810100aa3f3468a91bb02da355400782c1203905b601f80e300aa3f340e681010a7e0e4c0a1819902e605b4ab38d150a1e0c420e6c0551a2a3f340718101007e07346ad800f20460b0601b842f07a2467ca8f83c9078a16f423f8586839b0154071803f1f9a250cb3e853f1a2a0404049800f039a33147308e771d420f2403184a90a560c3a0e6c00f1f7a1ca468a935100e61f7c3ee889321d654140e68037085e2a241e489b91f0d07364dc8f7a80ab00fc071805523760b04800800f128607347748fbb20f6048c1e8814e839b050c6c289430202024c2bc8037085e0f448cf951f15120f140e6847f07123a740a1894301260e344a58f00871b08240a18d851286040420d93d30332147422188710fb248c47bb4389871a0e2415b4579801e3b147cc8f3b0246) (q (ReplayFast.packedGroup 6 0x1dec17c841d005600b43d187af06520a34075825b1fda00cc23c8a2705ea2ab45588a7b0dca0aea019cf4121023e7c0ab8512805b13bc01583150032050c01f81cd020200c403683930332055419480ab04b63fb428f916f09fe3bd2015c6d90033024c015802d25c20062016d2af273e00ca00cc02b007e00649378680803300fc0e6802b003200c40168431233e18e41e88099006e3ef40139169018201747528eab1d4e59f4163405d9f7a017478e90351efe06cc818405da6b259f403987d910e204f2016c0191f7a00ac04c8ea3006240b478d803f0862467c31c83d1039a00dc01391691efa06cc0609028805700b48f4802d005600fc0e683430d0100b604c80191f820bfc0078ea106e225c4023402b805647a4015803f06620732015c031003200fc015865d1f9a0174b48809900320354007901d1f7a003c0168ea080bb409c04c852d205a3ef40168ea28057026400c803f039a00c47de80d50056489402e82ff00f23a9473b93bb0e5259f429584a9291101e69a8800f1f7a40741b8830e80bb00fc0e68031003200ac3b392250a7e03547de8f1b204e406c1ea8ea31efa018c017872908424d4425484d90bc60d4445687d710fe182c03a84cf297e1564001846525ce0ec442c96790fee4bda015c01901aa017400c800f005501767de9027205a40a4751851f005b4d44082402b859e407a00cc02b005a006402e402d805600b402ed26f00670f4401f80270d021a0c03c951f01fe00cc36f85b7020e44f41d783eb07da0b349c1911880670f4401b919f2b0614d4019402d805a00ac01f802700624e7c21881cd233e18e402e8fd907a2026401b916901823a347ea8fd30a4a087202ec09907a200dc8eb810100ba0304415821f03d2030c01b83d1020201748b48431233e475c89e83af07e211ac1e08483034a0ab402f9115031e18fa061c93b2181030601b83d1020201742188a8923ae166429f93d308fe236cb3c89a507f644f447580c1033100b601592e10059006620388eb08ce11b434d8037007e009c9cf8431039a467c54485450c6a165c31c92ff0d56005c00c87330e3218f4a6887b8805b00ac937802c80f317042e5919f07d644f2016c02b1fe600dc1e8809922d217347e88e91040e0f4403987df0fba224c87583051fd900ae03c91e9007e01e406192af0d0605b40158049013204249578045025a39a47388a030a5654bca83402ba3d21dec95780490132003c0f781ad0056413c6b09049005a4eea0d6c00f20f23b0483382270a561382015c00f00563b0c6658ebb005a567a015c00f0a06095c834802b000201cc1df90dc82db01e40b681ad23d23cf20d6c09900f24abc0b68f4301860c04733416d818601e4957809923d205b482e905703ee3ae20b6c07923d2026406192af1fa205b47678ec7070e3b320b6cfd104e605b48419095024e0e520b6c2731fa207dc6c68d89210a456c07c83bf00e504b60078f370a063cc2061c0c3007e01e432e92af0092003c1ee92af013247a40f7812d07ba47a49578099001e07bc13a816d20f6419c9b78d4b292905b61ee91e9255e026400781ef067609d2082cdab07ce00d2061c97300f247a404c8fd1007e19741ee92af04e604142e680730fbe1f7444990eb1fda0c1406141058202250c8ae95a70e5a15249438a108187030c4538fa080f300fc0e680790d020d0c0824109801e3c9a082c1ad007e01e434080990212003c7e781c7001e106c102810502d906b601f80790d0207340d683438e7e151413cc46f2a9506b67848079035a02647658eb91d3e3b3a0d6c3611fa2081409380730fae43342738ff480f300fc0e68331013200c403c8343035a026413c430f8e5214ac1874279801e3aec7588ec1134e14ac4388881230a040413c4351a19a215c956941b0afe11d44c9825e868701e44b9433d8fda565203cc03f006201240e680790662003c7e7800f04e60cf45059066867b003c19dc5031fc101e601f81cd00f20cc62a280270202479c23781452b72442497891f909620ce491340799fda00c47e8827300da00fc0e6812700e61f5c3ee885721d60cc43348dab0e5211941f38035093200c401f81cd0202087c03c87a713e10cc60188f4320ba0ee4908908a860b049ca9594eb0cd109d60078ec504ea3b02096d0491fba04b47ec42ff882a4fba16ec1231ec90afe20c8f2480af015c0cc42a78132071a151c41706f109ce1028da284b7134c7f940f1820203c212cc7290fa2529212bd067287a00ae3eb90cd0fbe22fc4978d750056419a124c20901f201c20fdcdc7039907be8d68fd904123ac20f4c8f126b23a620f2d3a30f55073634380310d0903e63ef82bf0fad030e018865d212d00fe01f926f018500fe01f8fbf001e3f0401fc093007e03e4084c00f1e0d00fe06180f9006200fc93892af0ef615a403e800f0132106c29881cd044e079475f86e702110796113844710ee22fc2bd800f08364abc3bd91750406092488586190bc61c6c3188fe50f0a09ca0e6c00f06a23b0a07cc43f01860c14070d2af1fbe3a7c7f840c381f2030c070803f0ef60cc41e8877b20820794b17414f938a3f62070c0f925c200fc07c80990186024c1e8877b03f607940a780e12c5e3b920a7d62f1eb1038601f80c301f20f4407084db0ef607ec0f281e9039a053a0f4d62f2145) (ReplayFast.packedGroup 6 0x1c6c38686030ab209741d7819f1a464d72080c00f003e22a42ba81f52aca3f3a03cc079018b003c04e8e8e80f301e4062843b2b0d0316007801f08323604080852b04e21e4c9ed4079818a01e472782030ada19b4204800f04ca250423584731a464a72080c00f1f2e03fe5229378807f025401f405d8416041201fc4c104ca027407f841b0046003c01f8d41020217e402e8ce71d8614ac4d3887110de2204866808102aa056477089431d0e12a42798eb7071e083c14694b7020e1c6c39a84c908ca4b3cad6922704b9056667394151d0e09c49178eb7025b0b8c963405d820201740968159134e21c44a187d92c223ed2096c01f0046106c9fa93e3025a21bca3892190a42129486681df03c603d40f5808102b6528a0acc01f004642c429584a5104e4af401a8fb501e6537c82a405daba6017409ec20b1fb5046629f842f0cee0f3c25c93b92706145c23f847b03da1d948fa85e1060e176a080c02308361304132810119ce3b9c20488ef0af6084c29589a710de0fdc235847310da433475b929f0ce2020430f8eeb0ea205544e2870b06a90406011841b04ca0404477857b0426269c438886f10e61f64866918f2c22484c040822f023e049c0aa81db2586566494186d1033e0a346b58a751f210426abb8f78820337144d388710fb258449098fb9024e046206ac00f1fd102d609e8100807f042421d8031001e099401f80b5201603547f340b5887600c400784c10b4a056405a852b07d610c421a963b07be41ec2a4912e82b310ec0188023083619944d3887110de21cc3ec90cd231e484c8e0822f024e08840ed89031fb104661388fd8816b008c20d84c1087614ac4d392bd10e221bc07987d9219a484c040811f024e05547ec838f0332046405a8548807f042400f800f004609940ac816d0cc203542ba81f5269a05cc01f8fe30a42129441380351ed209c47e7403f801e0d1c912871b007e3da20b9c01f001e106c7f588f72432094c09180f3052905b600f843b0062008c0b68173200614842528827006a34ec7b882711fad05ce1a392250e3600fc7b8416d898205b45af8d3b071e041a0b6c4c11502007c6b44159803e008c20d93f527c604b4437947305a614842528827219a077c0f181eb0102056c0ac822d102a1fbc6818d19190e09c2096c01f0046106c9fa93e310e221bc90c94730fb243340ef961101020d7406b8358821310ec018809d021204b476f8521087600c40078ec10862338c011841b04ca4fdc438886f11024334a058081282a08840aa8e8504e2053c410922f1fb21c948b183f910363ba2080c431079e33c4080414fa45e128c61a9591258d04b6007814f0cca04b40b684311d1d04b620d844110de4334096416da7c60884452841b0046110443790cd010205541388821245e458c8e8414f8836008c220886f219a02040aa88711102099474a8cc31d3a50546578e7508ca173a096ce95282a39d2084c43b0062008c20d809d09820994096852b134e21bc866894328160204742822102aa04247748119029d04b604e812c827b198421a83cf037e1644678847f08f65a3432491510eda07b48fa85da816b05a425c90190ec20bb405c9227016904b613293e30442106c011844110de43340408155021221c4440843b0062130429589431cea1bf408cc38f041e52dcadd81070e1a043615782f6816b083c25c8119016a4062084c66513bd03fe04e80fe820f050ca5b820f051a56ec386874d0d2a1a4c23994ff051d03fe07f8e5e820319841e78231034500d6105803481ff14ac22388710fb2584490981270183030477640f1841e55d2070c0b1023e29d206ac661079e16442ba81f50bb5030e1058e5e81833c14676827081570f3c85f8563285e102c03381bf06be0b940ee400d8bca12a420c944b178e21c4437839f073a220400684cd224a1c9c38e868c80f31f64438959e80bb36a47274059824e36a49094057824e23f2026c00d0fad00fe254812304f500de38b83fe80671dec016c65d0175006e1c987430d7a15143dc86dd211d006600d8575139a0062015c39b094a013200dc0190286040401f81cd0726009c015853f0332006c01b842f2a3e2a249e9402b8032050c080801b0612547a00dc01b054e00aa00dc03f00361a040fd8018803700fc0e68019004e00b401f8019039a00cc00d8311005500ce1c98027080e052c3a182d9245a1af41c183f90962024c2338545080e462419c8032803700fc0e68019004e006c016c03707a210c48eb919f0c7200b200dc093007e00640e6802b001e04040a1828d01a6119419480b301d6006c10c86d90062009c7b480570a7e1d9c21a8a5b248e14441fc833929da489c0dc4057801e015c833906f0246249202bc31708460df2016c0c1066d00ae0498fc1005600fc016868124de417c0708f2e805b00ac01f81cd004e00b43b380c11fbd00b6015801908fa3f7a015c0991d22024c01f81cd00ae00ac01690291efa00641c190270a7e0e4c00c81230219015e015802d1efa228478d402d807e073400c802d1b8e1a02016c019007e0734502802c8067489c50d856100ae1eac8cd8c4e805b024c1d98019007e07341c98101028600b47f7853f0ece10d40cc817306520a3407580d30a220e8c3d38a11074a0164078402d8032050c080803100da0ecc01f81cd0726)))) (q (q (ReplayFast.packedGroup 6 0x1524636401d81c20074755904501fe3e1200ec03d003a10cc0348409029a54ec829826500b21fc40bd935d016605664db9544816730b48ee401d82b2130421d8433007a414c034826502b609940a18433007a414c03491a3098a51740b5818502de007448f81630796074405981672522202c34887370e221bd43dc81cd03623f320b3c5f1253e0bdc1488a0e82c720ac33d848282b359f42608265081210cc01e905300d2057c8d18713098a51740c2801d123e0564948850b07960744405869127461c4437a87b902ea3f320afc433007a414c034815ba5f205649488c77275256f41e541598be217bc9ae88ee825b0f2c41581d282370c2c0e140e1886600f4070927c822f10cc01e83cb1056120c25d811681c325ec3e081cf06cd011e00680471e0627cc07095e90406046c06e8fbd061e04947b2411b886210ec018840b00ce09946ad8f85145240f417280590a56269c438888101ba489c7de8125122503864f98a55040610ec018840b01c2046c912899d1f9a178c4a99146823710ec01880e101ba3f147de872906250386070894320790386011841b27ee21bc866808102aa099417d922e808f00344f980e10236011c2208871110204b47c390450a560374140412d888221c48c295e904063f2418f95048237003407089f3081629544a186af040610ec340811b087640f481f93bd0175046e21d868109de02ec08d90450e420c4a08dc203277a3f22070d64713e5011e20d82be801b003402380c480130e6c25480610bca0fa40c18325117621642c1933f254218b400484750eb2179a062c00f1c21011e0068095008d016e081801d992e0a7c1508409003a0382023c09d00b6011c6e88de5018a250c6fc852b134e21c4a5b88810cf1031670b93f710de56c40628df8808f046c0238dcd1bd237cc0938dab041613ea023ce0f1ba2049c20d8e1b0416011a08dc43b0062387202dc09d04ca374408d805b128614ac20c844310e252dc440871b297e37e203cc3f7051a15ec03c411b80b603146f2852b0832046c221800110de43340408e1702ae37e208dc44310e21f649b88df8818b325413840c1842a1d0433887570699016e02d84c101820314b35850d1bfa12a4295806108322f1c00293da818b37546e7852b2896476c27940c180b60304b358e0e818304bc058894300d6322c6ea8ddd27f221c444086b108ca4b1c2eb815c80b7046c70d926d081210642608dd10a1a016c09680c108e611ac06483a526f2011c43882030fb201bc0028159018a0e5c29f86712ace4a720acc20329ad03062178c97030206440c6952d0fe20caca54852b0579016e4778159085e1304286841908d60e9402d9379008e245c48a8871040603049b480c50a7e1c7a02dc3a50982143464b84190ce216249bc804710e2080c3ec806f000a031402d8e1904ce2412062c42f081213040a6924b27f6187c06285e300ca32420acc4c10a1a04b670285d3124a23346f7411b825e250c20c811b1be637847ec8e530a42049c65a9419124a4ec42328155258e485208dc12f1286102464b88ef08e611ac08d83ad0ace04b40b18483031606141868a10825b02c490a8a7507e633c208dc12f016223bc2328409128601ac26083a5025a059c0ac867104c2046c0e293fb25a5046e1f993c302361c34925415982b24b4c1fc86170e36275c70b415987ea25e2096c12f11de0e942609215097a04b41099368825b0984338803fa4964fea006c00d007d00de38a8036801b0254006401d9056120c00e846b05163e9a070c3cb0b3a154c3fa40c5881205343f8881926b9030620487f102f6583203cd3a11511015e8ea8602801b0274006826500ae01e4060801f11523c12060c023003e22a420c852b134e524c95e947327b621bc10180f303b6047c09190cd0102055468f8f670162467491792a714ea11ac25e856b107501e672f8e8d004610649bc8cc310e221bc2958881219a13cc0408e7502aa250c917812d1d29016623592ce80af003413280571cbe3a64746840900461064260857b042623bc2328cc326f214ac438886f11024334436846b08e60204338929f02aa3a7430f89c50506186c0708e7480af003403c841904ca030402c80571e09016602c8023003e106468e8d191fae14ac4d395e3257a21bca39820d01ee43340ef880f23825a2c04040c18182325c78840c1879e007c20c815902b610bc67880c1018a04020add26d200905661e7926d227e3f642328127124904661e783af07564b3c4e89678818b325c06281690231040693690128183094c64b8fd8801b0404ae980c11cbe179420c802327124de41158877117e554c0ac9533000a51cc90c81db01e6018c17c8cbf0a56083c006811f2ae9056673a8cc304e1030617c84190182007c2fc838f0832188c21d802327ea4f8caf19471243221c443782210406076c07987d9219a09ac90980810cfa041e08f815503321eb4a5b410182023a6466183f682030be420c81010183110443887d92c220302080c01f071e0be420c84c10876008c22095e328e64864438886f040608340ed80f30fb243344079611242647040408803023e0884115815501ae057c135819909de15243d6828d069903164888f7280f3031403c843b04ca04041ef959f10e21f648c28e4f0406003c00f88a90bca3f3c1c794b72b76) (ReplayFast.packedGroup 6 0x51cc90c88710406082c0ed80f30fb2484c08f95751fa5030e3b287ba818346ec749403f801a00fc02bc58106f900fe0068265007e030c06081071e1a3c4c9bc8871230a04f42f285250296015c09684d5296d04f600f956b292504b6203846f23ce50fc275410781860304151812d027a041c7ea413d803e576a096c2a3025a041c151801f027a4c82096c12d020f483c1c785f9087604fc33e801f2642080c083413f8a8a521a096d20f025a17e421d867d0046007c99094712712080c10581db044259d47ee95af0eb605b2096c545072e521a061c0c1018604b47358e710bca17e41518161241e4fe4437843b0cfa39cc73686e7080e04fcb1d8e5d1342529a096c0c101860a8c74a838f02b606542378994818704b47388e6b1cc6030c0b08e728187030c22241618a4a17942a28057a3ce09e42ac871b00ad04b609681611faa3b8477187230bca14c4325805682c3008c151816127f221bc8668081282a28620b6c67d07ad05862f282a3088221bc86694150a4a479c0c385591cf23a243918056825b0a8c2a2839704ca04b40adc023088221bc866808102aa018ca0a8145033203cc90c8005131a447c2519108825b33646e041078046007ca3993892b6a521a060ce93003e0304151843b1e16041c491854908864f6c437811f219a0e3c0ad41079d2603040118391003e0a8c220938928e24864990887110de08840ed80f304061f64866826b2426041c04040c185463a4c0608f292bba3d3a060c023003e1104990947324324e24438886f0416070416487d9219a3f546b18d6524262344a0a968b232900fe01f80c11ffa04b400f82a32642080c0c38160825b061c09640c181821d2c10a838f16d6052c3a581870812248423791e72baa59c420f8daf0219030664b8e9305461104438886f0fb24334909811f042a0a8c21d838f02da0304491854902b615a47a78f491e9651d47a8416d86d60e043a0834a807f00fc7fe82a3088221bc8668f11200a2344a0a88e2807f49c40b6803f192e007c20482a30876084c477857b08824c84438887710e61f64445918f24264a2c7d696771d6a11ac23981730e36446c0ba8a6d0eb6248c9474175842610241cb867110da08fc6b341738c3e4f0c544929e807f0a8c00f8441264221c410187d92426047c01f416da4e23a4a0b3c4eb2baa2a24847416182c2483c1c781670a3a052c151843b088221bc866846f23ce48b44b383810cfa0b6c7dd8f61282a42da0b3c14b071e0a8c21d846f23ce48b44b383810cfa059c7af8f551ec247f47ac4167888621bc866801f0046502c0ad95b528e505867a6909d217a3eaa096ce851cde3b7ca0a90cd10de04b4223415b804631cc95e403f8af601ac05888ef0bae5334ad0819d0ce212f401f412d8a4a3b7a08bc52521390076292855a801b003400e8e0c808f45ac962401d801a0c44006801d008d0386913944680af015c223408ba58a489c239863326b90076047801d011600f4a9d823302e205f485d843b006210cc829806904ca250c90480e10286045c23f80fb25b60e24aff82891afe18ec32280d30a7e25940f38fcc822f499c1e593ab0c82191428a851b0a7e065c1f684b71f9a58ec484935d1b423212070c0e12c9d03ee01e953b20a611fc96d823302fa4824219806902860e241448d7f01c6034c28285f3074247fa070c8810fb23ef4b3e92131d5626e473b408b803a10ec018905300d2099407d94270b3220ac08c82352412022c8a9950910e2045c0704119886600f48d1871302d606140b140fb803a10ec0188433007a414c034826501f608d411992090116045ca84887101c2050c2f580af10564b6c1c4926701c5045e917897b2b4e0a3453440fb803a10ec0188433007a414c03482651496468c38984c502d606140b1950f24ce247c07d80e38512034c1d0846b08e64d7497f93a3046d02f6756830b1d4d007600e8c97017a023c1e795ff0b2a163c2bf9427086600f4829807d00d210ec132812d05f21764277953b02e211fc23d822101fe0e2408c8fcd2d2254244388877022e220445f815b02c2038c264823d08ca0ebc2dc81e682c33f343908eaf02463e120adc3e107ce12a43178f86825b325c05e808f079e57fc2bf803d2cfa03eca9d8221022e542208cc53f134a0464333935d069e59e49d1411790e221dc3ec88bf24263ab4a9c8eaa81ff163c1e786830b6e14fc08c83ad26ba1d94b3c40fbac9e0386b3e8fbd0fb222049098ea71cee3aac29084f2817b0f3c829826502ca0e1202ed2f9086600f4829806904720a7c0ea812c803b023c00e80e101fe017401e953b087617e4340905304ca016405e8fcd0e42451c438918529e602cc30386030406156486340e398da064c58a819506a628fc06b82c502c221441bf40bd828601a429f83931afe040c07d80b301c61cf439a8a210f7a1ffc05e92270cdd038e1c9853f02861eec3b2836f0745017621d85f90d023ef4394852b2a12038c02e886f0a7e3ab473b898929ed03fe21d85f90d0213040e1877b0a5e1c84071877b01fe53042a483d718da53140d8832d180a1c0c17340ff8ef610cc01e91a3098a51740b78c6d0eee53140d840e3898259f43a980e281c300744a18165086600f493e843b0bf21a0426081c30ef614bc39080e10ea604cc97c811727521a4c89d40e18ef6)) (q (ReplayFast.packedGroup 6 0x19c495843b1a7e402c08381e1134e14ac43888731102463c06e8141009e3f6428c80f30406043c60c846508d611cc43e808b25fe12dc802417b8046003499d901082e7591c07dc43b001a0904054805d811e0172060d4fd067d01760b9800d01f600f482980691256090402e8855018223fc0bd8c2d022d05ee01e885520a624ac8058241087605ec26881cc82f70784120843b03861dec6808938822f11bc0a2889e818305cc01e805d10aa003407d843300d224ac120843b022e402c47f844703c221cc8c7804f01e603043638c2d040211c416a8183039a05ec389945d00d223fc01e843320a6058c2af94270796499c1d081e526b9060e0e1877b0a9206c49c2878a818300340b9803d00ba215407d900b03c2045c2238873231e013c079806911fe10cc829892b048210ec51b813f02f6468c389945d098a255c0b7816b123e030410f94530ad6038a0bdd00b022e111c43b892f03c200f4219905300d224ac1208221046a092c0f4863b079620ac8a9413f838629445a240c1822e111c58c887713f6517202ec173001a03ec01e843300d2090421d813f0d02070c3bd80c1080e0ccc680811101660172088d45d098a0b6a02ec43b04821a040e1892b00ba0d8c80581e103e1030621d82410d02070c0608111088640441859004827f03ec080c00d0482176207dc13f2bee01a407d80770c86581a07dc173007a04fc42a800d048257dc119817d20a605ec363825504020b4416a817102fa00f442a843320a624ac120843b128605d446c81cd020257fc1e580fb1fb2087c88a875305f9040632086450606079c080417b82e205f401e88550866414c4958241087601644a1817511b207340bd95ff07960db407d92db043e44543a9828b0422489c0de417b8c821914181858b201505d602c83ed096e022a09fc43b001a0904afb8173007a10cc0348175027e12b403b80b30d024e748ef870f20164b6411c85f7053e1a4c2a7809a82eb05cc00682412bee08840ba80b32022090420c937910e6463c80581e129e2013c10181e901e6555a0bac171044200f42199053048210ec3578575079e0fb41d795ff0b2a08e41b3829d23be0d8c9c1868321be17840ed86af2cf214741f78565079e15d41d783ed12564d7438c87532b76080ca77844682e705cc204843b006200f4219905300d224ac006824124e223bc357846b08e6016c94f9111033e0ffc0afc3cb24f6057a02dc47308d600c4a3c83a5007a1f0420480690866414c94f83ff006200f402d815f097e31dc37a83cb27461c4448e93ab0d0a517426287b882bf057c08c4173886601a4204814d087600c4006892b048257dc2bd88ef0d5e0566059803d20a601a40ac935c822f14ac08b416d803e09cc9904161801e10ec0188fe88297023c00794911e0d04f620d813c821314ac084413d882e37ba08dc1211bf1015602a9222817b103c0a4917f273614e42568067086a1c7c61e80bd0b25041e7fe80311ffd00fe20d84191e9d003601f800d1c1902f6207806726fe17cc2188149273614e48bf85c7187a11ec44d400d827a02f401f8107001a0c4421d9053087200c4034826502963aac00f9203023640f49fc8525082e21c47bc87d926b2484c08f815b880e1aea0a5d053087201a41328e8b2406046c901846f23ce04ec2b593510daa265423481fc8277393c3ec88710fbe224c8f3855926f9046e829803d0872101c034937f2bee26043208ad0817b00fc188803f020e0034938920f017a46ec21d90450d0240f408d9378817b00fc006920f020e10ec2fc86810296070c05e8061241e480c3bd86ef087617e43409053086601a4132846f23ce04ec2b5908f273a178c0ad9043207e3e1c29886e7082e12ac4d0934282b74de41858fc4817b3ab405e9378829746ec006413fabee0f3caff859504720dbc03b4107820e04f600680b70b0104ae25e808a820f00fc4f940c582964562006c00d1f8600fe01f80c5013a00fc0068265020e02546f28e151ba210ec01893f52376061c437812b196a3824729815b28523f62095d1bb030e325470b8df902b606cc707410784ca00fc0068e150256041c8f38921028a04f46f280690866414c306413d812a37ca095c107028a46ec04a91e71bea323c6f785e527f221c48c28dbf0259041e08392711c35041e8f3814527ea21c48c292030ad6387464a85e5020d04262928e4680af0b9402c808a807f027404a803f001a04f402b843b006204fc0848f11237610ec0188187200a42f47b9410984ca04fc8dd810902563c3467684172bc6082c782815b9b6e1ce4a5b412b803e188c20d93e327ea558c90c947310e221bc10582c903be1f648669213241a0d7406b822d102a204c3fe812b1a5a34c43f7412ba82a04aa084c265016a3c3c20d801f1a6a34e4801815b0a4a04220add3f9200504fe21d80311ffa007c78592192ac651cc079820300f6076caab413d801a025409e8e92821b56ec39c810d0e9104f68dd82c1088221bc8668e95027a505472f413d830e39d2083d08f025900fe04a803e8183106485a40798ab216b41d88465093d00fe006803f00f246ec1be4079801a00fc8dd810701823ffc7fe8213085e250c03c93791eda3f4c1978870820f03040838f0b1e2612b42f2937910e21f648c29213023e04b2083d1bb01823ffc00f93792926) (q (ReplayFast.packedGroup 6 0x1a4032802d001a016c21d95f70136030403b409b886600f412095f700d212b49ce92d9079611ec82985f90d02480c09a80b300ee0dbc3878239244e0a7c04d401d886600f40348065001a0784016805b048217e421d801d0412007c4b0920b1046578c18e82210fbe0dd41f187f90a3a03648d195f711261f14302871b0f1a05ac491855901761a041d886550f561ee41e5850b10a5007600380ff01aa0074223887710e624bc8c78065001a078402780f300d223fc09a9053000e00b4120805b0bf2040410188f1028655d410c8c2d04020e24071410180ca00340f0824b04a20dd409a806911fe414c11091a3123e05ac0b7803d08661c4c0068241000e01940f0804f01e6016c2fc80e380d223fc09a9053086600f40b18a8d0abe0a2ca139267074a038c10f81ba81ab001c74980ff000e00340be813520a601a403281e100b6035410188f12a1221cc8c78143009e03cc10c8057051a2a3406983a70375035600695f70442035403240ff886600f4006806503c2001c016805b048217e421d868101fe51e400e80bb027e1dec61690fd0eee060c13181c9022103fe0038e932bee019402d800d044203fc103843b0bf200b4120868103c2001c74d80b3126e13da07fc00d01ab07840bd4065801a016c06a80ff00ca016c006920b0fb221c400f8209005a558c223852b1e9503fe006805b01aa019409a800d00b6482c3ec8871088e007c1049321082e524c0168a810202041c07f909a820f016c006859f00c90406a8490a481ff414c0ba88d881af101c241850b10010356032820902750196003802d1d2d001e003843b2ba2102c003802d001a003c02d843b00ca106c22088711fc2461406e8fcf108654aa032c007001e057a003c0b7000d00fe0a48067017a4e6c8bf827d0536009c61e81890dea29c2003c065001a078406a841b088221cc8c7804f01e621bc86693bf000e102c033803f1a5234ac0a08057021e3fe4235847302ae022c3678f6c807f035420d803f00ca0374006800700b603540f0841b088221dc4978873231e013c079886f219a4efc06b887111024f8c11282230816019c68e8d191a3e346c07b87ef0282015c087884f0a323f542328203195e4e3c12840d5811e3c2c04780dd001a016ca84852b10e222048c282871e090196047802d01ba3f5c7fd8f0f083600fe2958172800f00fc016800d001e016c21d80072616054c2ac80651f9e081cae1406581aa00fe05b8007811e0034003803f088221bc8668fff246a3c2a003c08f0876016c2fc802d001a0904340806501ba1064016800d00b609042fc843b0a5654240d0817310e221bc4398f2b231e001c2b984ef06261c8405d4065801a037402d852b2a1221c44409185050e3f6a003c41900b6179400684a900ca001c00291c681f70f3c1af913e805b00b421d800d048202a407d802d029503ee07d8100805b4c3421d95d1011e03ec9868317001a016c2208871230a220407f800f06fa00b414380dd1f9d03fe047930d087657440b640fb82c20034120843b015205c40838161079e57fc2ca857f0876003412095f7044204d485d913f08ca1abc1f6920f085e33c407d805b0bf2516cac588711db222048c2852b0f963adc93c80ff02863a1c1b38bf882f753bca844161a61a041e07d800d001e041c0b0817b1cca5244761417b82f6103c083805b01aa10640a4851922fe080c38d84de82f70584083816d88160034007805b0bf210ec2ba83b108ca0374024844110e221bc4409185219a05b491a8f312a0e3c9a0b6c05b001a41a44dd904e820f03ec0078e8f02c205b403384ad086a069c29c871f020d05b607d81c702da0df20b9c05b001a110c4388881230a0a1a0b6c00f00b600342fc843b0aea03748e1804908ca11044388881230a016c00689bb1f9d0586047814b801e3a3c07dc16d02c203ec0b984ad080e003402d8209003e01c43ec8871001e17e49fa814b0d7a43cc79d417382c2003402d8209003e01c43ec887101f64fd400795091e6105860b0816d801a016c104801f00e21f6443880fb048217e421d84470a6202ec0b6865d112211020b6c00f27f241ca016c00d0482016c2fc843b0b5600b4491416182c215d403480fb02e205b429c9203125a581ca0e952d22d6116415491d282db0584006805b0412007c03887d910e203ec00785f90882052c22387f90a3a1c6caa7852b21e641aa0b0c0fb001a016c104801f00e21f64438937924161f64438800f0bf25424879814b28b641a429b907c81f7016c006920b0fb221c4a2d86ae80b7003c07d805b1c21052e21d804902d903ee007805b1fce10ec02d892b01f6052c93683df256649b4477857b043610ec018800f1b061044965414b81f6016c0a5800c82bf023c78340fb80b60584006805b001e03ec747414d886e15fc0a682f326b903ee20c800f0482578c691805d87ee25c202dc0fb00ba592c02d843b001a0904054405dac8e017470a843b006238746e8800d26f221c43ec9495192a0fdc7074159883637d207dc05d1c35016e02e892b1c3603ec0348433007a10ec01884090d5e23bc006824124e2414c2358473253e016c9489111033e057a07dc069086610ec01884090d5e23bc2bd800d048257dc0a6815880bb03ec05b805c820f019c4e5405d81f605cc02e800d1e2205ec311840b0d5e) (ReplayFast.packedGroup 6 0x19fc35584b70eca087c6e8851703020a5c4ac967d14c900b60168ea0847f253c131894f04ba0ecc0318267014608fa12ec9430146098c1cd825d04d63aa41dd8e8284d7160c417880708c5099e2f2802f084e018c90d87c9044e3a9a131ceab1d3e3b9212ecdd304fe377a12dc4bd05d9095e93680a107bd09565a885e51f91094e2a391ce849f100422a896318764e8c307874d0d9630aa124c57708e6250211fcddf1dca3b741528ebe847b0e6c21380630952048c9b8924d0fae433441a8627238108e639482379112012a118c0a31c1908b67108e3719423274124421d803e491210dc01901350866050809a842b028c00c420d841601d2103c40500610806216803083fb03bc24141fba46a3a2a0fbc96b0666311a0f7c429079a4e2c3d294370ad6116424182b10b3a4f92016cdd7005a256205bc5af26e6522a03bc07703de027c02d407780ee02dc0f7809f0add07c604e813a83df01dc4a7804883db55748ad4001800217320f5c0011a1d07a60008d0a83cb00046cc41e3800234420efc0011b3d07760008d8e83ab00047e841d3800233420e7c0011d9907260008d94838f00046c841c5800236320e1c0011b1107060008d6e837f00046d241bb800234920d9c0011da106c60008da6835b00046cb41a3800242420d0c0011c81067e000905c833b00047f941998002422a0c9c001212d06260008d50830700046a7417d8002354a0bdc001210505e60008d8a82ef000484041758002421a0b9c00120fd05b60008e3e82d70004814416380023e7a0b0c0011a4d057e0008f6a82b700047d04159800234320a9c0011f3505460008fa482970004700414980023e4a09fc001211104f60008d9a827700047e0412d80023f7a08dc0011fdd045e0008ff082230004784410f80023fd2084c00120b1041e0008e2e820b000482d41018002415a07fc0012035038e0008d7281b3000483040d7800238f206ac0011d4503060008cd2816f028c059c0a1003101de03b809f1d2601dc04f80771d2e150c05396391d1602cc65d8cbd1b8102ce74f8ccf199a370203bc0011fda05140248099013a02dc03b409b8002384a03bc0010c460f7c959868104761ba45d840658146374202dc0011fd901260008e90805b07bc750401d82a2056a007d67900390036033840b00ad0006006843b00320002006c0a10001001e3738f008003001c02d800d0bf210ec007800100ca106c03b8c9f19460124a5a8deb00d200b4718840723c60312016c52b000e00b4032807701c652d203bc07700ca105c0008007018204f46568cab00d2480c04d88ff016503068dd807780ca106c2098001000e01dc28e810901b20354034803d20a605c4afb80c10a2e035c654817481af14ac03bc065082e0004016800701fe04f46558e4701ae01dc45b40ff800e3854016800701c7011c06bc00d005a016c10490e480cb0034016843b00da09040548001001e001c06b80650a4a14ac2988e331c6254a471d4065801a00b4007800701ae328c64f800100b6082421d844310e201943ec81052462205c71440d78002035c07f840701c601a40b884ad21f20cfcafb40ff800e385429580d7800200b406b800d00b6082422188710fb201cc08f813520a610e40348007108e046c0ad8e0e81af003402d802d0412110c43887d900e604d4000800700ee37e49188e1480ef414c01e8439149605dc11995a30e5d011e0918a42800300040078007008e14942958e33237638c2023c001000e0034120805b0bf210ec02381090a6202ec9078680808f14ac8dd80d68003011c006802d00b60824003844710e221bc3ec9185219a01c4039800100ee047c1f384a30c0e130c07f90dd025a37b207fc12d1c9901de006805b0412001c22388710fb201c4002806100ed011e006802d00b6082400380ff0832105c72a90a100e6011c08f812302f103fe034800d005a003c02d8209000e10ec221887110ee1f648c2892f117e01cc08f80ff07ce181430386b50e36130c032843320a604d40878221049a041c18c81011c59043e219803d2bee51740878a4b095637e2087c2791c8d041e006800f00b6082412595390b52223a080c15b1c9903fe006805b005a33fc0028061000e01de5e38e1c80cb574471840479182393200ec5170a2a12d400e402d805a003c0038e10805b00b40328077008d038e29280071c2d01de05b80070212001c09e80d702e603747074065805a001c6e880b7000e26d403b80dd0816019c003806501ae05cc20d8c8d191e015a06bc0071c290356003852b1bd901de2058067085e001c02d8077095a05248bf83ff0a321c6c2f182030c0e224c43b937902b2110203bc0dd000e26d4003805b001a111c4388881230a01941438e1480cb001c7074047800e3742016c007011e374200ec4b7008d001e00e802d001a016c21d83df000e082490595e3063a1f7c1f180d9112618142ac83ac800f007400381c6803b10ec003800d048202a400e905300d201dc032920311fe04d404d80b3846a045a04dc40720a610cc01e80692346062c0b5818101ae499c8478cb709c9019603b801d080e10cc01e806900ca00340f08007005a016c12085f908761a0405d877b0666340408882210136093c40f892f0fb221dc90595bf0881026e01e843302220dd405981f080ef00742038433007a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d741d8420798d6531463642018c6e59741fc8861067a145a0fdc40107b201fcb2b83aa827317d423b408b800a3a6a02ec5f323a611d409c401b8802017421683cd286e006c678846b011502d613280b483eb0edc42e887b094107c6002810e833f489c9c54147842621b2083c0a31c2d01de92a923e80db3a5474796291ce900160a380048017114461c40058016027c00240258a86100c22a400b83f607d403e800500da01dc005840b03e203740ea8025246a1f943f3918510b6541c0cc893d0282067c28c86af040625640d140258c46089c0b681a1094a147c2f29507020e22b4340886923da0092083c5e5084e018c12c91f708ca0e6ca1783cf020d07ee04e80048017002c0a3d6470009002e002809f03f600140fa84ef001607540a385190406026c91a87e50fd6461449788bf033a089c2f290fb0c0e525c126939522f24aea005c00500fa01b403b800b246a1f948c2814baa0e0672005c07d000a01b403b81f50342541c4568943029612a400541fb800a027c0f8c1f1000b01f400241f580fa026400241a9873606a20f6c9dd28a5006e350801a804b090401241eb87f2157202ec69700b902b6056803083d3042c1da41d9840217520e2c2072561070e1428030837b251c018415d8d5a00c20a9c20721b5043687480308217196401840f999e20aca05fc46d196d02de20e87c88123102405f402d825e057200dc6990d9d002e213800a8013029c02440058c4600b400d894f012200240f7800514be02dc07c801f246a0cd43f3885b200603f649e8fe481f338440f68e9f1ca102de7068fc724e23f0c7df8583249a345c09383f71f790016311894f03de02dc05180050a8644242578c59090203e205bc623129e07bc13280a31c1a00ac7df80631f8609547e2402b8a86370437080b6800b001400f9235066a1f943f387d910b6482c857893d20e900160028e511c6a39640158e48800b089c21380631d3e38cc7188e37045a129445881d9000a16a441b40f98146089c213854323ce11bc6e085590db622c446283571969035e9a88e4e816f150c8d8846f1b821b6c64c8d571a9a231400f82168013253c05191bb128600242bd926d079a035c05b801f246a1f8c19a87e503b61f644d88eb500dd035e93683cd128646ec0518e0d1f863efc00f823d1ec900264a191bb014610ac29e8401129e188c00483cd286e33c49c589310ab215ac013867f26ba1d9425b851702aa035c4588e1b003e0cd480540d7884e383400f920d0fca1f6402385e5264e01bc16e9684808f3e149b890348013250c8dd80a30a7a253c004804701ad0026706801f1f7e0024819823d1f0500262138fc91eca00247e140d781ae38d46bc8d7d20ea08a490540d7a2b61f943ec80d7003e482c851823d1f65035e1cd8e591c920eec70340479d3e035c64e8ca11c62011c71b820901f201ca06bc01f066902de7068e191d3e3842048c0a7003502069d1874c80bb1a3c34a86912439006e00d804f803202a2026c2090339006e016824104ca006c026804f0426102464b866d01c621b2027c427009e0864011801f2ba60754093806f219e1f6c3ee8155231e43ac096819d0d5e08e41f6922f02bd013e096920f00b50136016804d0af6084c47780a1009e0924a6686f501360174093812300f6075202ec62325a2076c0db81bd2222032452b8116809f49c402d404d8482099401680a1009e067421385e50136007c02e81d5041e0e3cadd82e1009a01ee0b0827102bd0136091804d26e1017600f88a8809f0674050805b23ce061c2ac856b009e0754107838f08d20434a5b404f8bca082c993809a80370904132802d003615d40fa804f11de1024519404f809e06742f2802f084e018c3e4811b0bca130405085a5005e109c03195d312860754000820b09b207ac0a581e901f9013e2ba804f23ce05ea027c0a107661694ae995d100f607140e180fd01ad006e1d98257005a028408b83b307be0904132842700c6522c42e8861111a1fb402e801b009e06840cc928d08f22d44252851f0c5213f2027c02f084e018c2f287c9009d006e1d983df003624840bd401ba91621843f6885f117e160c01784270bca20bc316801b02e613e4040401b8b060ecc1ef802f0c46480c20391f30ab215ac2cd8875016e310410586e30cfa006c0ea405d87660f7c277805d009e068400f823d1286056a027d48b10be22fc42c91850b060ecc12084270c46179490d882f009e08ac31684a703aa083c1c79051182a310433e877b0ebe45e4149405da91621843f68583076600bc21395d1128605ec06b8153105e49340858080809f17941058824805b01244a780a7005a297c93683cd009e3a8475f8ccf1bae01744ac404f805a253c0538a5f1d2e522c43087ed03f63742016c0a7129e01dc311823f005a07bc747402d80ee029c11f894f0c4614f4051802d1d563b947608de1044e48d40f083cd0fd61f9c9c587c5231e15642da804f047612745d5402d929e3a5c0518943085614f403b80a7047e10044a78623005a0a340a18091079a33c4a1b8059271624c4239856b004e19fc8d086ab07260d2425b87650e2a145c96b8185059502462f2842700c63a8473d8dd7246a07842548090805b028c4a1842b0a7a01dc053823f0802253c311802d079a33c4a1b8059271624c4239856b004e) (ReplayFast.packedGroup 6 0xbe0048e98803700ac2008025004600241e6963d045200bc00f9639006a36ec851882700363eca01ad639003e10041e6963d0452008c01a8041104e06b47dd40419a7a006a01ac1ad215500be77281ad1dd100ae004819c804b002401280a31c35009600480b3034100260048041017e00ac2d28025005e253c002810902d607240e384210412482c80b80850fbe1f5c07b80f5044a088c449885710664ab44518584804b00ac05f80410012109404080b70412482c04287d70442433442b941511a224f40aa80d7085a100432f83d908aa009428e8fe1094a00d47b4865f114a34840418fce81af02040208009017e00ac05b812b241502de2d2894f084a03fc0c1818902fd0206015894f0101020e12d81fa8103002410d402b808200240158fc5010209d48014081801200ac017c107003205b2015c0bf008200ac017920b04ea1f5c42b80fc805f002402080bf0056020406b82090146384423c802f0a3e1294200842d084a018c90880b710b2217443085e30fb222343f6807309fa020c45b87590442324c03592810ca6284c1ff86630aaa12ec25e8883033e113407440d78056002402080bf0102035c0518e1481af028c06b80e681d330c48a08c5681cf38444508df881af028c0748c9501cd020600c809b241609d43eb951b020900ae05f80410012020407c8023003e00ac252851f104e00d47de80fb1ab2035c7c140fb8a3e129401a8fbd003e008c413840102663f34b1d81ad089e03ea099c51f094a151c33183932ace035c7bd821716c2050ca4240d784ca01ac09980b113ba537c41e940721ae48145468a610ad6072c0f6402b8056035a07dc6e70a4e0a040d640d7803e4074450893d042e3dfc42c80f30fb2537c06b402b84ca00aa07cc2310101039e216854304cd02fe07d8009042a010407380bf041203e420083cd2c7a04f40ab920b04ea1f7c3ee90b3112643ac2968721248648e42ac83e72b224f2a0abc2091cae14b43908cab079a4e2c2ac8609003622da09ec215017e03e409e82752c72426a09ec2152c72391a07cc13f04ea05b205fc43104ca355c81d816b08020f34b1e963b271615ac7e694372c5e1b9c44e80bf08a651f481840e78012085402081f503e6039c07c820902ae09d409e900e82af082470f813d879a1004a1b83ad0ab2119429140f981ce147c25281f503e608a421883cd19e21004020800904ca3f3409e8023003e209c0cd8fbd035a3e0c035876b286e11ac239827d075a07f407c413d83ea00247e6826501ce07cc10a8041286e1194657887f2b62006c6fd40e783e607d4004804102ae04f490587d7219a505413a8ffb08620f34678854301ce3dc209ec2151c3e386429383cd042a10c4373821d004e385421883cd19e2150c09e421d804a38520abc229079a10c47e6821d02ae58e4819421d804a58bc81941f583e610041e6963c83e70024040c21513b10106024894f1d2a3a5c004804103e6087411681f50a3e1304024842d1ba2078474e87210dce0204228844f050907d6a00851f084a3aa47e68ea10dce484446a81f510b239dc0798881025e02c449380cc845b3a5c02084a50092151c0f9821d001210b428f8663045a37440f08b450d8e121c62b84791d1d08b621280631ba63a845b881a9050e484210ec0a3009107ce0208049080210b400483cd2c7a028c6e8802303e6087439084a5084a0f3428f938b286e156423285230992221c43f888b219a020c12287990dce3a5a10ec4012c7a3a720f9c4c11d523f3475786e701031004b1d938b113a31242be80808083012421680410cbe0f640128e9280833a5402480a3043a3a4c0248401085a00242a180411242479c2378145221238ac9788daf228208b2073c0e904cd010602485430012198c03e804101ce087c0f98dc0843b10041e696392c7a0874114c96512ce4f2a10ecedb1daa06b6b17815788a60a3a09ec3cd0a8210042168a1b2c7615aca1b898b017d044e2528425282a055c3f287e916ce2204446800309e614041ad81128013029c004412b8fae215c49e812c8013046c09e851f094a002410c803503aa008c00f882700f500b603588ff005a0fb425d812a827b029c02d8009027a02842b7417f89da24f209ec24104ca08640228291030e04f40d68921028a08a41ef413d8522011409e829323d504f6212807d0dc20ad415786db03c604f40d8817f08de055c3738afb15fe123c10e4293848209940a2822988de479c20392030ad6423c275822903aa0ae410592ff202e03cc8234291848209941cb86650a8a559c6e04267880e01ac9b382670be602fa147c527225d0a1e42e85e3111a1e5427e4285968a43f463540558e361ca402a428398720a062288c6a82531c84296812884ff050c9da40f1828603c213ed35d286d09ee331820084eb007c90581e114910806216820080bb215c94d941b07f20172138c65f085a16441e983c30c924f9493541fd8aa207f2135c0f308ca126415e426780d612cc1ff4263800a387212ec50907790966227803084af004400b890a84ab0a7c9ef864c847f00c421685ed0216192420286170f761ed42dd82d70d8508f63d883fe847709a406d9384845b09a437981eb05564472115c209009107d623c81f4845311a43a44227a7461222100c7670a7608020c9c7250325084e1f785f50be6)) (q (ReplayFast.packedGroup 6 0x57c09281610376003454f86d707bd009604e80dd0816019c1728435026205a408e84b905321d845d6916305e202e428d9227258a03ac4db80ab1859008e06e840b086a019c05e9203034e4c3401f401b82360024012801b0816002c06e81d50276009c986934900661cb42a489230ea6008c62d84790259009e0ea8141081614641018045000a045c0f0805b02c206ec28f86890226057c0168137025a47bc1ef872d08f206bc59e40258016002402280d080471c8c394817480370274004400b8012026404d40098012009429e8943008200d4013802b0016007c00d802320ea3ecc851842104f6048c254937121721f5c3ed802f0fb9008e023801b0056002c00f8023004a002429e8041006a009c4a1843503c208bc3e787d30f9a1f6444590cd00ae09ec83890d100ca0fe437381b50eb23ff42969277048a1e5a02bcf9726e2419a023c01b0056002c00f8025001214f40208035004e250c05390231f0a40d4023842104f6048c25487d70fb61f747e6802f90ae463c875852d1332132a005c02b004a002429e8041006a009c20080a71dca3aac76081e104f63ba4a6491bb1dae14b4142963b001500ae01280090a7a01040518035004e100471b8e5904f6396c37391bb1c9614b4b1d8282804f0094004853d008200d44a18401086a0f34b0984550452009c02b8059003e00ac7d990b90036428c09184a90a5a487c9b8402b80120094200853d008200d41e69613045210d422a802700ae016400f8023128601740f0822f0f9e1f64015802f00cb42ac9b88fba80571004b09802b202501762009613014e14f47e686e7005630e4296903480b3002401284010146029c29e8041006a0f34b098229086a115401380571286389c72c8e5b0dce46ec72588b70a5a2ae40c78c1f02860dec7ec40579dca00bc77440418802260a01ac009004a250c053801b006a010402c801f00ca01ec02b8ffb24161f7487587db231e1f5c42b8209202e017400f90771f6e10849d78999024612a4249943080af015c7e6407b801200944a1801b006a010402c8065014e14f421a82751f9a1b9c7e187210a5a093c228820680cb007c01180a70cc608040328209241609d480b87db0fba41947ca918f21d608e444484612095019600f8f7b203a01549b887db0fba018e8c790eb046d016601280090036028c01a853d014e250c020805900c6019470a8079841222dc390852d00e61f7c3ee889321d648a491c40658146016470f4063886a018c7e68e251bf6388471186e72cbe12a41cd84210e4214b4443887f106a222c86688570bc61e44a0d92ad0eb211d42bf8515010e194a02cc0a304f63842027c48b00f1010674b8059001210d4012853d014e006c020804f1d1607843738e930e4214b412791410509016674e804f8012009401a827b1d1d01060328024806b006c004802512861004053853d086a0f34b0984550452009c01a8041009e016413a920b0fba43ac7fd805dacbe3dc202cc01f005e015e7c180812065013e01a80410012009420083cd2c26029c7e68275201d010601a8009004a14f420083cd2c2608a400d8943014e028c02080a30802250c1e684350a7a115402782092c2608a402b86e71c0e3924a1b81230a5a511202bc2091c2a1c8429688b718e22ae437b8b8a809f1004b098e1e80833f347128dfb1c461b9c09187210a5a2ae463881430ea500d600480250a7a10d420083cd08aa009cb0982291d3a3a5c017c43519e21b9c4b780568057029401384350a7a12b438f86e7005625bc61c849923c630ba015c0a5004e10d429e84ad0e3e1b9c50b896f031a478c345402580fa013c01281cf0012006c0bd802b01420682015c023003e250c0ad812326e24b443ed87dd03b6463c875804b01e62224078871b03aa0d1c0c9402580fa013c0128009043201248dd894300b21f5c01a8023048202d41328661086a010409c802b005e12a40f14059803e01bcae980008083007c0a493710fb61f748c790eb0096597c44489f701b100d68dd805a805f017494d8571042500ae210839b00c620d42f1929a804b01f401580450152002401580230036011402083df00920094017801f086a00d40ea80010ea6082c106805b0fae1f6c3ee8729231e43ac5bb8dab047209842f1929b029100d6011801f00f601640ee94b7006a1a54ac0408182461c84296826e808300ac00d8049004a00bc00f804103aa0004105820d00b6405c3ee872921d636ac44483e702a214b443c40418056008c004801b009200bc00f807b008201669b881230fb64b448c781db009603cc078404183ba016401a402f8056006c004802f068e19941cb8a710d82489400f81d500021d5410685f5096e1f5c9e888db219a2552017c0090a7e19941cb9567005d00d61208265071e083ca5b8143051a56ec386874d244e11cca7d402f868e19941cb8a710d821bd414e94a90ece14fc35b922504820994107873505ee03841a284b509e900ae10c821a804b250c004401ba376002600490050056253c212802b004a002400d802f014e00d40c3804120ea36f46dc817e8083007c7f3893d042e216443080f30fb222043ea87ed1b264a344688265206a08840aa851f29be053c727832100dd00d601a8fb3114241d201ac01f084a00d48118f9703c24b0201ac93d114221847c287d51b25) (q (ReplayFast.packedGroup 6 0x6440ca88d90d461a6435080690d22260404b80312a7608cca718705005a1d4c88a821080bb12dc3b690cb0322065c0ca809702e2024c351869900d21a4404d84370a360b9446c85f50d3e023c04a8031009a54ec11083a7074201740e686ef267a11fc96d828b05be076c03881e7036501c600f80710fbe24bc125813a80bb01a485d916b01d60a8407780cb21be06942ee863b0bc10136026805c824328c40db411f812e021208ec9490169010e20e8042811b52ec17b83690119046e04f8056822f02dc4a78056822b11442298c388227082405c404d809a04ea071d05301c5001e2608018800b00140034111800a271a087c0051e0104260028df2820f001479b4105800a3c8a081c0051e3903fe0028de681fb001479c40fb800a3cb207cc0051dfd03de0028eee81eb00146f140f1800a3bca074c0051df5039e0028ef881cb001479040e1800a33ea06fc0051e6103760028c8e81b3001477e40d7800a3d2a06ac0051ea103460028e5e8193001479240c3800a3d8a05fc0051e2502f60028f2a8173001478140b7800a3c3a05ac0051e0d02ae0028f328153001478f40a5800a3c32050c0051ea502760028f48813300147aa4091800a3c62045c0051e69021e0028f3a810b00146f24083800a3d6a040c0051be101f60028f5c80f700147b04077800a3c4203ac0051bed01b60028c8c80cf001467b4065800a33d202fc00519f10066002801880bb035411581ce80b70824161860a80b301644f48b8309362de202cc05913ce12545bf4059891e12344f74057800a0442023c00500620062021c4792b9a131a01fc0051e1500d6335840507b200d2016c0cd01a602bcabc4017802e43c2012c0051eb1006608880950031008e10690ed09e5006602d8023005a009400c809b021e04ec4ee803f2bf20594a6f927901622084174810307e605840348650807f007c030815f09524dc401f87d7033a545c096403fa0a6007c0a1828d02464dc43ef8893125e00fcafb8221033a08240ff93cd28d609342ac871b03b60dd4a5e82eb03d900fe219803d00be509c1e585bf01761dec2968549156d00b6012816107ed0096012805b0046043c09d81d5003200b4b3581a0805b07541398127003e01d43ef889302950096011805b021e006404d81d5004a04ec4778465003e075409382051c9e01dc3eb885711de1024034812d02c206ec08d814d28ed00964778c9708ca04ec00f8127040a01dc08b8a4d0235008e0478048803701a40a291e712424a4c1ef84330c19005e2358e80801b17b49f58090801300349174005804a006c00b802312660024002802d0086002401f80051fd1010e6a2900d07ee1e7c93b403f802e2c8401140358a7a24c2016c005001200b47e5402580460024002809f1d35005e0128017000a002480840178046253c00d8017005a0024002900d0012001413a8fca805b029c011401b805a006a017c735018500b60518022804b0024002809f021d008e00481f080370024131401781160026004802f0012005c018842d00fa006c49a80a7001617b4018842d126a05741e6810b080a185c2bb82550de9006e0188405021617b42a389332cb5005e0048031085a042c2f6807d007e00d40ae8935079a006c0138023004a15ec0de894101be042c018842d02ba24d42bd8941037a0fec00b85ed079a009c8dd924b068211ac39580ca804b057401885ed2c0e10b40858935079a009c01281e9249500960ae80310146250401883cd021617b421693eb034e32ca011c0090bda042c018842d007e00d449a815d079a009c00d823b004a008c0de818d01be00b2013c69f0e0e4cf2011c009006a00940c6803102ba0f3401f842d080a17b494893a30046011a012c009003600c4216810b006a05741e6803f126a17b411d80a700fa0094035802b1282453c396802723ce07a45364025801200fc00d8031085a042c01a815d079a24d42f6823b037a028c202807d25224e8c0f585550046010c4a04023801200c421685ed252200fc26b88ee80370024018842d014e042c2f6807d003600fc00487310e7e00c401a815d079a028c21685ed0046047c0c68047021a4a44035802d074a03240dc81db004a01b496880e71c2d0096004803102ba0f34051842d021617b401280571c29011e22e8a1d025e42b2011c03f00121cfc3a08031006a05741e680a3085a24d4053810b0bda011c03588ef0e5a009cb3b8eb50046261c073851f03c2009402bc7731fc1009e013890e808f00fc00487310e7e1d04018803502ba0f34051842d021617b49f5807d2522011c856880b034e01649ae838b00ad0166398873f0bda00c42169291101642b422d874102161ef43b4834f00af042c2f68031085a4facaa282f30356075caac8114808f002401a894102ba0e944774035801200d49364043a49642b440583410f82074406580e5008500fe004810b09e100d612c8008805f027c018400b80160ea2016c2bd005a25dc24e88f8805b09ac24b890080570d943a240279232124448640259d7639fc4508ed280473ef4011967d02423dfa011d67d1d49006e3b3874514e1003693d82770229002e39d8031085a042c2f6879b0dea070c88796348013002404f819d0016027c004400b8012019c00d840b05ca002c022843500fa03740ea8023044e016c39480250282) (ReplayFast.packedGroup 6 0x1194094402388020f641d5401b806e0bda00ac1150485004e08f809a801f006c02b4003802a004c01d80150146004c08f800f0046000c0178051017d00be00981168007004c05a80151642000a011c015000601c4009802316420242011c01300e20054001803501ca003c06480a3023e0164a4e88590fb2007c86c806f03b6049c2bd8864801f00540518003023e007c0388013080214f402c810b02ba054c2f683cd001e024407b802926e21f6c3ee918f21d6012c444857b24d1003e00a80030a7a05741e6810b0bda054c051811f003e004c01a8059001e1d9c4de854b047e076408889410e3615fc03784650fae1f7442b90eb099e0f84254944101e1003e0098059002a000c01a80a3023e054c29e810b02ba0f3400781e1004649dc043852d0dce0a12011c003040602b2007c01f00fa03a429684a9033607a405e40038106005429e80390082028c03880590026250c0018123116e03dc074920b0fbe1f6c3e2918f0109000e00a80391286020c29e80410802028c03880590026000c07f80f7003e003c33193d500aa0f349b880910fb61f740148062801f007c0728fcd0a5a1b9c0118fbd2c760172001c0830412005401c89430a7a016420080a30856130400980730fbe1f5c49790c9005e000c00f806d01ba03d403c93c700ea0554331876727aa236c1e683f9096e003c8da89dd091100be041820900b201cc3ef892f002a00e44a1853d0082028c009802f00f201d43318767009e51ac128822106ea277c35b8181048d013e00a853d00721004009802f014601644a1808300f201d49ea83cd0cc603d425480410102082403987dd21d61f6c43587df125e0224110824d06ea488c38d84cf286a2224027805a81131d9c33188df11c2191c1fe85f301d6235a017c0830412016403987dd21d61f6c8c787df0f8a005401c89430a7a01042008013010a03a4b2f807d0cc64f541e6808b0052431411c804b03b602f4444828d02860e4c017871b297a091a042c0830026047400a842b00430f340f0822f00420f1c2bf85b10ab24e2a041c0150a7a00e402080590802028c0388013020a04240418025003e01bc3ed918f1b26041c1e6961300f608a4a3f408380b2004c091894301b100e601c808500e2005429e805900260224064920b0fb61f748c790eb128603e404680fb2cbe030c35c808303c238e451d80f302aa4f22046c05900e2004c064920b0fba43ac3ed918f002a12a40918729099e119400f8239005250dc07e4089810a250c2f2801f00b200542008071002602241e6808d01ee4dc43ef8893075a15640898604811b022400a820924161f7c44981ff0ab210041e683ac8113004c04480b500b2179400f8209213e1c8490587d700c2005400995472a2e12a407486b9021d022602c806100e2005400980f7012212a4ae5951701ca21fc35c87c2810b00540518013010901c6053801480bb050c55c4059802646ec01f403b813e034201cc01300ed005602b8013812e46ec00c808f00ba10041f68d9d00b200e400a80130aea17440dd81f880270fb402c8039007a004c0b888d3115606540c8916b0199005602e8409012a1004026809301360fb46ce88d907de016401c803b007a005400981cd018e01c420482b724120a2c13f80cf043e0e9c090405d8126016401e8327012e00c402e8d9d012a10dc026806907fe17cc04481bb0aea084a044c09b07be0eac9ae807184ca074c0e0927703c901761fc832700b200ec01e8015012a024c02e826502fa01c4044405d80ba0122038c4b507f2030202ec09300ba026c01884b507f20c9c02c803d002a023403881dd02f205ec0808949018205da046c031096a0fe44a181590292056c0f189490182058a038c0930136007c02c802126e21f6c8c79433006212d41fc832700b20054049807103be136c06081a280e3024c04d801f26e21f7487584b507f20c9c02c801502e201c404680af018a0304b2f81be818b597c0d840c1a3ea0ec41d6935d01de155a057c53f2671023602c803b007a02540498089a3de4474044825e80e3016401c803d09090176496853900d2337c2568059007200f40b88407090a45ac34a80c50646138a02cc17100d254ec02c84ad21f2101c19f4059811e025404b80312a7608cca718071015e01740ca819101a64a1c069804d0abe0a34370821f00b10176057807100d225740b8805d086e250c046808f012a025c018804d2a7608cca71952d2412157c0c7814303aa087c3a980ed250e0bf2057c06912ba05c402e953b086e11ac06083ed07de0e841d38d9d26ba5134aa2950b015e1914a9a40c180e2017404b803108e611ac232806912ba10dc4a180930136023c04a804d01961474060935d23a615ac1ff91930249030606081e303ba007c40840cb88d611cc038806912ba0174a9d823302e2538ca96920926ba04ac1d291f501961bbc508412b80d22574235847302e254b48e9805d26ba025c04983ad01de542a092c3ad039a47bc12e926681df165c2c683de80e301a44ae805d02e2025c018953b0466538c049843711b614fc3b383ed096a54b428a920927921224962935d01960eb4077912b00e21ed2077c06902e2236c25a853f0ece1454a96895d00ba4d7406583f92a15032e1d285510a9a03bc98a407187f2170c12e83de80bb017425b876d2196)))) (q (q (ReplayFast.packedGroup 5 0x25c002400780d2001602b8021126600849388007001a004401f802300720014010811b01a2002400980290492015c21685ed27d60ecc202844f0006013c1fb857b015a185c101802b0016009c3a892770f7a02a43ac851f00850046006800700ae028c00480210236034402b8405002600d405f805100ce01940a38102801b001c01080570ce6042c004811b01a200341ed8013006a02fc00f9547020500369368020800f008402b85f901ae00340858006801b008406b80570bf20034003ca5f000d003601080d700120ecc02b8405085a17b400683db002600a4001804f0142147c49e804310b21d64440826913fd003601085ed00ae10b406b805f01c200241d9811b01a210140ae83ad002e003413680db01d21d8c3b687110ff6048c086819104ad00260088009016d004605a8021002a17b402b8271295600440e24015816a00540048057004210142148003014600d405f80d7013a19ac63a83d30a8e03543ad81f6802b002405a802100ae150c63a80b68013015c022802100ae002459080de8013008401285ed00ae10b420280390026000c0278005079a02ac28f80210af6008408d80d1021617b402b8405128206f430b84650081001602b842d0042042c2f693eb0492169408d80d1080a0eb40ae963d0ace14740c8818b2c762a74091800501620022002c057000a0052012c0bf004600943118215006d0096938802180ae0084b1c803b020e225c01291b1002600bc00180a70132041449e92491b2500ee02b803b014e02e2022d639016900ee01091e70ab2015c8d88013005e082490587df1126182c38d854304f100be01d8056804300fc02b803b0042008e05380568043015c01080a3002500860108105008a00d4011804b1c9d008e001809900ae10043ef87d70f8a215c49e8107079a50dc1af83ad2c7a00942ac807b03c2481a010c039002600d405c800300ae10b4200820924161f7c3eb87dd1126215c8758021005e008cb1e8253079a022a011c0570802008c1e6943706be0eb4232807d1b860282017c057127a253c050402380ae022c043802f0045008690587db231e1f7c3e28057085a008408e404f8946129425483ff00d6039a025c11300ed00e60518056806f00fc01ac0370982006400380bf006a046c06882090bca004c90587df112618142ac80610fae1294a8b84ef00fe00640f780b4806b02fc25284ef000e179408d80d1002601842608019006a06a4048894f098207bc00c4007806a004c05f811b01a201dc01c8007164202dc05a8051017100e626080390031010638d8203109a132201cc93300ed00de00180a4806b13040538018805f) (ReplayFast.packedGroup 4 0xd2000c1d50022007c00680b300260074024822100b6000400589610045002e0598013000605dc0d1813f0e52002a018c017007e004400e8019003e0034001801b000a010401e8059105600a431d864500720154012877b08ae0e62015c47308d60e848e9800700ba0d2200fc047003b003c00bc01b0259003e01f92e100360014007801708de101c0a28043007e479c00a9203003a37042b585450d92059a00dc0030166004c00d80190022012402f801f00a605ca00fc0310166004c001801f07c61074015819924ee013409f87210065007e05980130006008c00f80311c9e49dc3ef87d70fb61f744498857231e43ac49e8999033204fc09480338066402202fc031001901260088048809b02cc009801f213d006e05989ac800f001c00d400581c60012006c00d009900ce006803280bb001c11e401d800e007202dcb750009016608c800480af001c47f4055801a02ea028ca4b0009013e2628004809725ec0024045a1760012021c0071b5d0106aff8004807f04d4002403da84e001201dd1a3000900e60039152806f1c4c0024035923e0012017c439000900ae006816a805308d4002402784660012012c00d043d008e006813a804305bc00240178866001200ac03d000900460478004801b0254002400b8a3e129400f844a8013)) (q (ReplayFast.packedGroup 2 0xa49048001028600b42358031074211cc8e9802f0006012c02e901513ba0e22005c001028600c400b803f002a007400c802f0006006c002805900a200ec027950f0042061401a802d051200aa000c017002a004400e8019005e007c00d800503aa009400080510076013c01b82ef063600fc00180570516) (q (ReplayFast.packedGroup 1 0x11400780188003007400c802f0036001400b803f006200040a1800b0052009c904802d0742000ca6f80068007006c0028017007e007400c800b004e) (ReplayFast.packedGroup 0 0x2400d812d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34349 : (runProg 6 (evenMask 217) (s34349,get4 s34349 0) p34349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h80 h82 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s34349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R (R Z7622 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z1040,Z4989,Z1040,Z1040⟩,⟨(R u101 (R u98 Z1932 98) 101),Z5687,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨Z2771,Z6771,Z2771,Z2771⟩⟩,⟨⟨(R Z322 u8 8),Z3743,Z7804,(R Z322 u8 8)⟩,⟨(R Z1330 u10 10),Z5122,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2217 u108 108),(R Z5869 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2908,Z6927,Z2908,Z2908⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z4110,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1504,Z5290,Z1504,Z1504⟩,⟨Z2406,Z6166,Z2406,Z2406⟩,⟨(R u57 Z3117 57),Z7067,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4646,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1628,(R Z5484 u56 56),Z1628,Z1628⟩,⟨Z2597,Z6592,Z2597,Z2597⟩,⟨Z3268,Z7338,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z88,Z3548,Z7656,Z88⟩,⟨Z1148,Z5029,Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z5736,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2805,Z6820,Z2805,Z2805⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3787,Z7836,(R u80 (R u72 Z396 72) 80)⟩,⟨(R u91 Z1381 91),(R Z5156 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5995,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2940 121),Z6973,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z679,Z4206,Z679,Z679⟩,⟨Z1520,(R Z5330 u36 36),Z1520,Z1520⟩,⟨Z2437,(R (R Z6414 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3172,Z7114,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z872 65),(R Z4711 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u98 Z1749 98),Z5526,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2645,Z6621,Z2645,Z2645⟩,⟨Z3297,Z7374,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z7682,(R u65 Z130 65)⟩,⟨Z1201,Z5060,Z1201,Z1201⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5779 u36 36) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2845,Z6860,Z2845,Z2845⟩⟩,⟨⟨(R u74 Z492 74),Z3830,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1398 27),(R Z5179 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R (R Z6050 u21 21) u85 85),Z2329,Z2329⟩,⟨(R u121 Z2973 121),Z7006,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4378,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1544,(R (R Z5378 u36 36) u56 56),Z1544,Z1544⟩,⟨Z2475,(R (R Z6441 u21 21) u85 85),Z2475,Z2475⟩,⟨Z3199,Z7148,Z3199,Z3199⟩⟩,⟨⟨(R u27 Z941 27),(R Z4917 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1811,Z5578,Z1811,Z1811⟩,⟨Z2680,Z6698,Z2680,Z2680⟩,⟨Z3317,(R (R Z7570 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3651,Z7775,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u72 Z1243 72),Z5090,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u121 Z2109 121),(R Z5832 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2892,Z6889,Z2892,Z2892⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1447,Z5235,Z1447,Z1447⟩,⟨Z2374,Z6091,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7029,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4550,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1580 91),Z5432,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2566 u18 18) u34 34),Z6497,(R (R Z2566 u18 18) u34 34),(R (R Z2566 u18 18) u34 34)⟩,⟨Z3235,Z7171,Z3235,Z3235⟩⟩,⟨⟨Z1008,(R Z4948 u56 56),Z1008,Z1008⟩,⟨(R u37 Z1879 37),Z5633,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2699,Z6728,Z2699,Z2699⟩,⟨Z3380,(R (R Z7599 u21 21) u85 85),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R (R Z7626 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z1111,Z4996,Z1111,Z1111⟩,⟨(R u101 (R u98 Z1937 98) 101),Z5691,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R Z2778 u38 38),Z6776,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u72 Z332 72),Z3749,Z7808,(R u72 Z332 72)⟩,⟨(R u74 Z1345 74),Z5127,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2222,Z5954,Z2222,Z2222⟩,⟨(R u57 Z2923 57),Z6931,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z621,Z4138,Z621,Z621⟩,⟨Z1508,Z5295,Z1508,Z1508⟩,⟨Z2420,Z6251,Z2420,Z2420⟩,⟨(R u121 Z3136 121),(R (R Z7099 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4659 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1635 80),(R Z5490 u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2619,Z6605,Z2619,Z2619⟩,⟨Z3276,Z7344,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,Z7662,(R u1 Z92 1)⟩,⟨Z1167,Z5036,Z1167,Z1167⟩,⟨(R u101 Z1985 101),(R Z5749 u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2821,Z6830,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z402 72),Z3799,Z7840,(R u72 Z402 72)⟩,⟨(R u91 Z1385 91),Z5167,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),Z6006,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2944 121),Z6978,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4230,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1530,Z5340,Z1530,Z1530⟩,⟨Z2443,(R (R Z6426 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3178,Z7122,Z3178,Z3178⟩⟩,⟨⟨(R u82 Z914 82),Z4730,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5535,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2651,Z6653,Z2651,Z2651⟩,⟨Z3302,Z7384,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3613,Z7699,(R Z162 u8 8)⟩,⟨Z1212,Z5067,Z1212,Z1212⟩,⟨(R u72 Z2047 72),(R Z5786 u36 36),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2853,Z6870,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z504 74),Z3841,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1402 27),Z5185,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2350 u38 38),Z6060,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2977 121),Z7011,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4446,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1549,Z5401,Z1549,Z1549⟩,⟨(R Z2482 u108 108),(R (R Z6448 u21 21) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3203,Z7158,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z967 91),Z4923,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1815 u97 97),(R Z5588 u36 36),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2685,Z6708,Z2685,Z2685⟩,⟨Z3339,(R (R Z7575 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3666,Z7785,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u72 Z1247 72),Z5102,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u74 Z2150 74),Z5844,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2896,Z6895,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1476,Z5244,Z1476,Z1476⟩,⟨Z2379,Z6098,Z2379,Z2379⟩,⟨Z3074,Z7035,Z3074,Z3074⟩⟩,⟨⟨(R u80 Z754 80),(R (R Z4573 u36 36) u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1591 91),(R Z5444 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2574 82),Z6526,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3246,(R (R Z7323 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u82 Z1018 82),Z4958,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5644,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2708 37),Z6737,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3386,(R (R Z7603 u21 21) u85 85),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R (R Z7630 u21 21) u85 85),(R u65 Z24 65)⟩,⟨(R u82 Z1133 82),(R Z5013 u36 36),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1941 101),(R Z5703 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2792,(R (R Z6809 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z383 72),Z3763,Z7812,(R u72 Z383 72)⟩,⟨(R u74 Z1352 74),Z5140,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2229 44),Z5968,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2931 121),(R (R Z6963 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z643,Z4166,Z643,Z643⟩,⟨Z1512,Z5305,Z1512,Z1512⟩,⟨Z2429,Z6264,Z2429,Z2429⟩,⟨(R u121 Z3143 121),(R (R Z7104 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4667,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1647,(R Z5503 u56 56),Z1647,Z1647⟩,⟨Z2626,Z6609,Z2626,Z2626⟩,⟨(R Z3285 u56 56),Z7351,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z7673,(R u65 Z115 65)⟩,⟨Z1183,Z5040,Z1183,Z1183⟩,⟨(R u101 Z1996 101),(R Z5761 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2830 u56 56),Z6850,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3813,Z7844,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1390 91),Z5171,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),Z6016,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2948 57),Z6983,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4250,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1535,Z5356,Z1535,Z1535⟩,⟨(R u44 Z2452 44),(R (R Z6431 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3186,Z7139,Z3186,Z3186⟩⟩,⟨⟨(R u82 Z924 82),Z4907,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R (R Z5547 u36 36) u56 56),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6674,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3308,Z7389,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3618,Z7720,(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5076,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u72 Z2056 72),Z5799,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2857,Z6874,Z2857,Z2857⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3860,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1422 91),Z5191,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2355 u38 38),Z6070,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2982 121),Z7015,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4498 u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1558 27),(R Z5408 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),Z6463,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3207,Z7162,Z3207,Z3207⟩⟩,⟨⟨(R u91 Z977 91),Z4931,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1848 98),(R Z5594 u56 56),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2690,(R (R Z6718 u21 21) u85 85),Z2690,Z2690⟩,⟨Z3353,(R (R Z7580 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3690,Z7789,(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5108,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2162 74),Z5850,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2900,Z6899,Z2900,Z2900⟩⟩,⟨⟨Z560,Z3890,Z560,Z560⟩,⟨(R Z1495 u85 85),Z5252,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2388,Z6126,Z2388,Z2388⟩,⟨Z3100,Z7057,Z3100,Z3100⟩⟩,⟨⟨(R u80 Z759 80),Z4594,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1598 91),Z5462,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2581 98),Z6571,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3258,(R (R Z7328 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u82 Z1026 82),Z4964,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1893 101),Z5656,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2734 101),Z6744,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3433,(R (R Z7608 u21 21) u85 85),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3542,Z7640,(R u65 Z29 65)⟩,⟨(R u82 Z1139 82),(R Z5019 u36 36),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1961 37),(R Z5716 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2801,(R (R Z6814 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3780,Z7817,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1377 27),Z5146,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2236 44),Z5984,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2935 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z668,Z4178,Z668,Z668⟩,⟨Z1516,Z5320,Z1516,Z1516⟩,⟨Z2433,(R (R Z6405 u21 21) u85 85),Z2433,Z2433⟩,⟨Z3155,Z7109,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z826 80),Z4682,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1654,Z5514,Z1654,Z1654⟩,⟨Z2639,Z6614,Z2639,Z2639⟩,⟨(R Z3290 u56 56),Z7369,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,Z7677,(R u65 Z125 65)⟩,⟨(R Z1196 u85 85),Z5048,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2000 101),(R Z5771 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2837,Z6854,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z450 65),Z3818,Z7850,(R u65 Z450 65)⟩,⟨Z1394,Z5175,Z1394,Z1394⟩,⟨(R u101 Z2317 101),Z6026,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),Z7001,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4314,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1540,Z5366,Z1540,Z1540⟩,⟨(R u80 Z2465 80),(R (R Z6435 u21 21) u85 85),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3194,Z7143,Z3194,Z3194⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4913,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1788 u36 36),Z5567,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2675,Z6689,Z2675,Z2675⟩,⟨Z3313,Z7395,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3644,Z7771,(R u72 Z186 72)⟩,⟨(R u72 Z1237 72),(R Z5084 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u121 Z2093 121),Z5820,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2888,Z6878,Z2888,Z2888⟩⟩,⟨⟨(R u27 Z520 27),Z3866,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1428 91),Z5205,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2362,Z6084,Z2362,Z2362⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7025,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z742,Z4530,Z742,Z742⟩,⟨(R u27 Z1565 27),(R Z5414 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z6480,Z2541,Z2541⟩,⟨Z3211,Z7167,Z3211,Z3211⟩⟩,⟨⟨Z985,Z4939,Z985,Z985⟩,⟨(R u98 Z1856 98),(R Z5604 u56 56),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2695,Z6723,Z2695,Z2695⟩,⟨Z3373,(R (R Z7585 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),Z3696,Z7794,(R u72 Z289 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5116,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2175 44),Z5854,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2904,Z6921,Z2904,Z2904⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4086,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1500,(R (R Z5273 u36 36) u56 56),Z1500,Z1500⟩,⟨Z2398,Z6154,Z2398,Z2398⟩,⟨Z3105,Z7063,Z3105,Z3105⟩⟩,⟨⟨Z765,Z4622,Z765,Z765⟩,⟨Z1617,Z5473,Z1617,Z1617⟩,⟨(R u82 Z2585 82),Z6585,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3263,Z7332,Z3263,Z3263⟩⟩,⟨⟨(R u82 Z1030 82),Z4983,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1901 101),(R (R Z5668 u36 36) u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,(R (R Z6766 u21 21) u85 85),Z2753,Z2753⟩,⟨Z3446,(R (R Z7618 u21 21) u85 85),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R (R Z7623 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z1095,(R Z4992 u36 36),Z1095,Z1095⟩,⟨(R u101 Z1933 101),Z5688,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6773,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3745,Z7805,(R Z323 u8 8)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z5123 u56 56),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2219 u108 108),(R Z5870 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2909,Z6928,Z2909,Z2909⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4122,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1505,Z5292,Z1505,Z1505⟩,⟨Z2407,(R (R Z6241 u21 21) u85 85),Z2407,Z2407⟩,⟨(R u57 Z3118 57),(R (R Z7095 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4650,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1629 u16 16),Z5485,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2600,Z6596,Z2600,Z2600⟩,⟨Z3270,Z7339,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3550,Z7657,(R u1 Z89 1)⟩,⟨Z1154,(R Z5032 u56 56),Z1154,Z1154⟩,⟨(R u37 Z1972 37),Z5737,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,Z6823,Z2806,Z2806⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3789,Z7837,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1382 91),Z5162,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,Z5996,Z2276,Z2276⟩,⟨(R u121 Z2941 121),Z6974,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z680,Z4210,Z680,Z680⟩,⟨Z1526,Z5333,Z1526,Z1526⟩,⟨Z2438,(R (R Z6416 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3173,Z7115,Z3173,Z3173⟩⟩,⟨⟨(R u82 Z910 82),(R Z4714 u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u98 Z1750 98),Z5527,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2646,Z6623,Z2646,Z2646⟩,⟨Z3298,Z7375,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z139,Z3596,Z7683,Z139⟩,⟨Z1202,Z5061,Z1202,Z1202⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5783 u36 36) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2847,Z6861,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z495 74),Z3833,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1399 27),Z5180,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2339,(R (R Z6052 u21 21) u85 85),Z2339,Z2339⟩,⟨(R u121 Z2974 121),Z7007,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4398,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1546,Z5398,Z1546,Z1546⟩,⟨(R u80 Z2476 80),(R (R Z6442 u21 21) u85 85),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3200,Z7149,Z3200,Z3200⟩⟩,⟨⟨(R u27 Z945 27),Z4918,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1812 u97 97),Z5579,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2681,Z6702,Z2681,Z2681⟩,⟨Z3319,(R (R Z7572 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3661,Z7782,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u72 Z1244 72),Z5091,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2112 u97 97),(R Z5833 u56 56),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2893,Z6890,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1450,Z5240,Z1450,Z1450⟩,⟨Z2376,Z6092,Z2376,Z2376⟩,⟨Z3052,Z7030,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z751 80),(R Z4562 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1584 91),(R Z5433 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u98 Z2570 98),Z6509,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3239,Z7172,Z3239,Z3239⟩⟩,⟨⟨Z1009,Z4949,Z1009,Z1009⟩,⟨(R u37 Z1880 37),(R Z5634 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,Z6732,Z2700,Z2700⟩,⟨Z3382,(R (R Z7600 u21 21) u85 85),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3508,(R (R Z7627 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z1115,Z4997,Z1115,Z1115⟩,⟨(R u101 (R u98 Z1938 98) 101),Z5695,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6777,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z334 72),Z3750,Z7809,(R u72 Z334 72)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5131,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u44 Z2224 44),Z5956,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2925 57),(R (R Z6959 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z622,(R Z4150 u36 36),Z622,Z622⟩,⟨Z1509,Z5296,Z1509,Z1509⟩,⟨Z2421,Z6261,Z2421,Z2421⟩,⟨(R u121 Z3137 121),(R (R Z7101 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4662,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1642 80),Z5491,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2620,Z6606,Z2620,Z2620⟩,⟨Z3277,Z7347,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,Z7663,(R u1 Z99 1)⟩,⟨Z1168,Z5037,Z1168,Z1168⟩,⟨(R u101 Z1986 101),Z5750,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2824,Z6833,Z2824,Z2824⟩⟩,⟨⟨Z406,Z3809,Z7841,Z406⟩,⟨(R u91 Z1387 91),(R Z5168 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),Z6010,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),Z6979,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4238 u56 56),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1531,Z5347,Z1531,Z1531⟩,⟨(R u44 Z2446 44),(R (R Z6428 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3180,Z7124,Z3180,Z3180⟩⟩,⟨⟨(R u82 Z916 82),Z4904,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z5544 u36 36),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2656,Z6655,Z2656,Z2656⟩,⟨Z3303,Z7385,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3614,Z7701,(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5070,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u72 Z2053 72),Z5789,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2854,Z6871,Z2854,Z2854⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3854,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1403 27),(R Z5187 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2351 u38 38),Z6065,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2978 121),Z7012,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4470,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1550,Z5402,Z1550,Z1550⟩,⟨(R u57 Z2490 57),Z6452,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3204,Z7159,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z970 91),Z4924,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1817 u97 97),Z5589,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2686,Z6710,Z2686,Z2686⟩,⟨Z3341,(R (R Z7576 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3668,Z7786,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1249,Z5103,Z1249,Z1249⟩,⟨(R u98 (R u74 Z2152 74) 98),(R Z5847 u56 56),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,⟨Z2897,Z6896,Z2897,Z2897⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1477,Z5245,Z1477,Z1477⟩,⟨Z2380,(R (R Z6118 u21 21) u85 85),Z2380,Z2380⟩,⟨Z3089,Z7036,Z3089,Z3089⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4574 u36 36) u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1592 91),Z5452,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 (R u82 Z2577 82) 98),Z6528,(R u98 (R u82 Z2577 82) 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨Z3247,(R (R Z7324 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨(R u82 Z1019 82),Z4959,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1889 101),(R Z5647 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2722 u21 21),Z6739,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3388,(R (R Z7604 u21 21) u85 85),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R (R Z7631 u21 21) u85 85),(R u65 Z25 65)⟩,⟨(R u82 Z1134 82),(R Z5014 u36 36),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1958,Z5705,Z1958,Z1958⟩,⟨Z2794,(R (R Z6810 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3764,Z7814,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1363 27),Z5141,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2230 44),(R (R Z5978 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2932 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,Z4170,Z644,Z644⟩,⟨Z1513,(R Z5307 u56 56),Z1513,Z1513⟩,⟨Z2430,Z6284,Z2430,Z2430⟩,⟨(R u121 Z3144 121),(R (R Z7105 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4670,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u80 Z1648 80),(R Z5504 u56 56),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2627,Z6610,Z2627,Z2627⟩,⟨(R Z3286 u56 56),Z7362,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,Z7674,(R u65 Z116 65)⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨(R u101 Z1997 101),(R (R Z5764 u36 36) u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2831 u56 56),Z6851,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3814,Z7845,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1391 91),Z5172,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),Z6018,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),Z6986,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4274 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1536,Z5358,Z1536,Z1536⟩,⟨(R Z2459 u16 16),(R (R Z6432 u21 21) u85 85),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3187,Z7140,Z3187,Z3187⟩⟩,⟨⟨(R u82 Z927 82),Z4908,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1765,(R Z5548 u36 36),Z1765,Z1765⟩,⟨(R (R Z2672 u36 36) u56 56),Z6676,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3309,Z7392,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3619,Z7721,(R u72 Z173 72)⟩,⟨Z1232,Z5081,Z1232,Z1232⟩,⟨(R u72 Z2057 72),(R Z5807 u56 56),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2858,Z6875,Z2858,Z2858⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3861,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1424 91),Z5192,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2356,Z6072,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7022,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z717,Z4502,Z717,Z717⟩,⟨(R u27 Z1559 27),Z5409,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),Z6464,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3208,Z7163,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z979 91),Z4932,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1850,Z5595,Z1850,Z1850⟩,⟨Z2691,Z6719,Z2691,Z2691⟩,⟨Z3357,(R (R Z7582 u21 21) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3691,Z7790,(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5111 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u98 (R u74 Z2163 74) 98),Z5851,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,⟨Z2901,Z6900,Z2901,Z2901⟩⟩,⟨⟨Z565,Z3891,Z565,Z565⟩,⟨Z1496,Z5253,Z1496,Z1496⟩,⟨Z2389,Z6134,Z2389,Z2389⟩,⟨(R Z3101 u108 108),Z7059,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z760 80),Z4598,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1603,(R (R Z5469 u36 36) u56 56),Z1603,Z1603⟩,⟨(R u82 Z2582 82),Z6572,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3259,(R (R Z7329 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨(R u82 Z1027 82),Z4967,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1895 101),(R Z5659 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2738 101),Z6745,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3437,(R (R Z7609 u21 21) u85 85),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3543,Z7652,(R u65 Z31 65)⟩,⟨(R u82 Z1140 82),Z5021,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1962 37),(R Z5728 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2802,(R (R Z6815 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z392 72),Z3783,Z7833,(R u72 Z392 72)⟩,⟨(R u91 Z1378 91),(R Z5152 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2239 44),Z5986,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2936 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z669,Z4182,Z669,Z669⟩,⟨Z1517,(R Z5323 u56 56),Z1517,Z1517⟩,⟨Z2434,(R (R Z6406 u21 21) u85 85),Z2434,Z2434⟩,⟨Z3158,Z7110,Z3158,Z3158⟩⟩,⟨⟨Z830,Z4686,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5516,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2641,Z6616,Z2641,Z2641⟩,⟨Z3291,Z7371,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,Z7678,(R u65 Z126 65)⟩,⟨(R Z1197 u85 85),Z5049,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2011,(R Z5772 u36 36),Z2011,Z2011⟩,⟨Z2839,Z6855,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z488 74),Z3820,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1395 27),Z5176,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),Z6030,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2954 57),Z7003,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4330 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1541,(R Z5369 u56 56),Z1541,Z1541⟩,⟨Z2469,(R (R Z6436 u21 21) u85 85),Z2469,Z2469⟩,⟨Z3195,Z7144,Z3195,Z3195⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4914,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1791,(R Z5568 u56 56),Z1791,Z1791⟩,⟨Z2676,Z6690,Z2676,Z2676⟩,⟨Z3314,Z7396,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z187,Z3645,Z7772,Z187⟩,⟨Z1240,Z5085,Z1240,Z1240⟩,⟨(R u121 Z2096 121),Z5821,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2889,Z6882,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z522 27),Z3868,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z5215,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2366,Z6086,Z2366,Z2366⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7026,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z744,(R Z4538 u56 56),Z744,Z744⟩,⟨(R u27 Z1566 27),(R Z5421 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2542,Z6484,Z2542,Z2542⟩,⟨Z3219,Z7168,Z3219,Z3219⟩⟩,⟨⟨Z989,Z4940,Z989,Z989⟩,⟨(R u98 Z1857 98),Z5606,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2696,Z6725,Z2696,Z2696⟩,⟨Z3375,(R (R Z7586 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3727,Z7795,(R Z298 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5119,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,(R Z5857 u56 56),Z2207,Z2207⟩,⟨Z2905,Z6923,Z2905,Z2905⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4094,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1501,Z5282,Z1501,Z1501⟩,⟨Z2401,Z6156,Z2401,Z2401⟩,⟨(R u57 Z3106 57),Z7064,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z766,Z4626,Z766,Z766⟩,⟨Z1621,Z5474,Z1621,Z1621⟩,⟨(R u98 (R u82 Z2586 82) 98),Z6586,(R u98 (R u82 Z2586 82) 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨Z3264,Z7334,Z3264,Z3264⟩⟩,⟨⟨(R u82 Z1031 82),Z4984,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1902 101),(R Z5669 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2758,Z6767,Z2758,Z2758⟩,⟨Z3451,(R (R Z7619 u21 21) u85 85),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3462,(R (R Z7624 u21 21) u85 85),(R u1 Z7 1)⟩,⟨Z1109,Z4994,Z1109,Z1109⟩,⟨(R u101 Z1934 101),(R Z5689 u56 56),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6774,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3746,Z7806,(R Z324 u8 8)⟩,⟨(R (R Z1332 u10 10) u18 18),Z5124,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R Z2220 u108 108),(R Z5871 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2910,Z6929,Z2910,Z2910⟩⟩,⟨⟨(R u74 Z605 74),Z4126,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1506,Z5293,Z1506,Z1506⟩,⟨Z2409,(R (R Z6242 u21 21) u85 85),Z2409,Z2409⟩,⟨(R u57 Z3123 57),(R (R Z7096 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4657 u56 56),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1630 u16 16),Z5488,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2616,Z6598,Z2616,Z2616⟩,⟨Z3271,Z7340,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3551,Z7658,(R u1 Z90 1)⟩,⟨Z1156,Z5033,Z1156,Z1156⟩,⟨(R u37 Z1973 37),(R Z5747 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2817,Z6825,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z398 72),Z3792,Z7838,(R u72 Z398 72)⟩,⟨(R u91 Z1383 91),Z5165,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2278 37),Z5998,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),Z6976,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z681,Z4222,Z681,Z681⟩,⟨Z1527,Z5337,Z1527,Z1527⟩,⟨(R u44 Z2440 44),(R (R Z6418 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3174,Z7116,Z3174,Z3174⟩⟩,⟨⟨(R u82 Z911 82),Z4722,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u98 Z1752 98),Z5529,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2647,Z6626,Z2647,Z2647⟩,⟨Z3299,Z7376,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z141,Z3602,Z7685,Z141⟩,⟨Z1203,Z5065,Z1203,Z1203⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z5784 u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2850,Z6862,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z498 74),Z3835,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1400 27),Z5181,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨(R u121 Z2975 121),Z7008,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z4406 u56 56),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1547,(R Z5399 u56 56),Z1547,Z1547⟩,⟨(R u80 Z2477 80),(R (R Z6444 u21 21) u85 85),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3201,Z7150,Z3201,Z3201⟩⟩,⟨⟨(R u27 Z954 27),Z4919,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1813 u97 97),(R Z5581 u56 56),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2682,Z6704,Z2682,Z2682⟩,⟨Z3326,(R (R Z7573 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3663,Z7783,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1245,(R Z5092 u36 36),Z1245,Z1245⟩,⟨Z2117,(R Z5839 u56 56),Z2117,Z2117⟩,⟨Z2894,Z6892,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z546 91),Z3879,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1469 u21 21),Z5241,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2377,Z6094,Z2377,Z2377⟩,⟨(R u44 Z3066 44),Z7031,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4566 u36 36),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1586 91),Z5441,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2571 82),Z6511,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3240,(R (R Z7320 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4956 u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1881 37),Z5635,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2703 37),(R (R Z6735 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3384,(R (R Z7601 u21 21) u85 85),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3509,(R (R Z7628 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R (R Z1117 u18 18) u21 21),Z4999,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1939 101),Z5699,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2784,(R (R Z6806 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨Z352,Z3754,Z7810,Z352⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5135,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u44 Z2226 44),Z5958,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2929 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z640,Z4158,Z640,Z640⟩,⟨Z1510,Z5300,Z1510,Z1510⟩,⟨Z2425,Z6262,Z2425,Z2425⟩,⟨(R u121 Z3138 121),(R (R Z7102 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4665,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u80 Z1644 80),Z5492,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2621,Z6607,Z2621,Z2621⟩,⟨Z3280,Z7349,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,Z7664,(R u1 Z100 1)⟩,⟨(R Z1170 u21 21),(R Z5038 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1987 101),Z5752,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2827 u56 56),Z6837,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z429 u10 10),Z3810,Z7842,(R Z429 u10 10)⟩,⟨(R u91 Z1388 91),Z5169,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),Z6012,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2946,Z6980,Z2946,Z2946⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4242,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1532,(R Z5348 u56 56),Z1532,Z1532⟩,⟨(R u44 Z2447 44),(R (R Z6429 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3181,Z7126,Z3181,Z3181⟩⟩,⟨⟨(R u82 Z920 82),Z4905,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z5545 u36 36),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2662,Z6664,Z2662,Z2662⟩,⟨Z3304,Z7386,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3615,Z7702,(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5071,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2054,(R Z5792 u56 56),Z2054,Z2054⟩,⟨Z2855,Z6872,Z2855,Z2855⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3858,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1404 27),(R Z5188 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2353 u38 38),Z6066,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2979 121),Z7013,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4486,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1552,(R Z5404 u56 56),Z1552,Z1552⟩,⟨(R u121 Z2516 121),Z6460,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3205,Z7160,Z3205,Z3205⟩⟩,⟨⟨(R u91 Z971 91),Z4925,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1845 98),Z5591,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2687,Z6713,Z2687,Z2687⟩,⟨Z3351,(R (R Z7577 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z247,Z3670,Z7787,Z247⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5105 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u98 Z2160 98),(R Z5848 u56 56),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2898,Z6897,Z2898,Z2898⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1483,Z5249,Z1483,Z1483⟩,⟨Z2381,(R (R Z6120 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3096,(R (R Z7055 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4575 u36 36) u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1596 91),(R Z5454 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2579 98),Z6569,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3251,(R (R Z7326 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z1022,(R Z4962 u56 56),Z1022,Z1022⟩,⟨(R u101 Z1891 101),(R Z5648 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2729 101),Z6742,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3390,(R (R Z7606 u21 21) u85 85),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,Z7637,(R u65 Z26 65)⟩,⟨Z1136,(R (R Z5017 u36 36) u56 56),Z1136,Z1136⟩,⟨(R u37 Z1959 37),(R Z5712 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2795,(R (R Z6812 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3775,Z7815,(R u80 (R u72 Z387 72) 80)⟩,⟨(R u27 Z1365 27),(R Z5144 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2233 44),(R (R Z5980 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2933 121),(R (R Z6966 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z665,(R Z4174 u56 56),Z665,Z665⟩,⟨Z1514,(R Z5308 u56 56),Z1514,Z1514⟩,⟨Z2431,(R (R Z6402 u21 21) u85 85),Z2431,Z2431⟩,⟨(R u121 Z3149 121),(R (R Z7106 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4674,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u80 Z1651 80),(R Z5505 u56 56),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2630,Z6611,Z2630,Z2630⟩,⟨(R Z3288 u56 56),Z7366,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7675,(R u65 Z117 65)⟩,⟨Z1194,Z5044,Z1194,Z1194⟩,⟨(R u101 Z1998 101),(R Z5765 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2833,Z6852,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z443 65),Z3816,Z7846,(R u65 Z443 65)⟩,⟨(R u91 Z1392 91),Z5173,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2313 101),Z6020,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),Z6988,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4290,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1537,(R Z5359 u56 56),Z1537,Z1537⟩,⟨Z2463,(R (R Z6433 u21 21) u85 85),Z2463,Z2463⟩,⟨Z3188,Z7141,Z3188,Z3188⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4909,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R Z1786 u36 36),(R Z5550 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6680,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3311,Z7393,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3620,Z7728,(R u72 Z174 72)⟩,⟨(R u72 Z1233 72),Z5082,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2058,(R Z5811 u56 56),Z2058,Z2058⟩,⟨Z2886,Z6876,Z2886,Z2886⟩⟩,⟨⟨Z512,Z3862,Z512,Z512⟩,⟨(R u91 Z1425 91),Z5196,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2358,Z6078,Z2358,Z2358⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7023,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z724,Z4506,Z724,Z724⟩,⟨(R u27 Z1560 27),(R Z5412 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),Z6472,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3209,Z7164,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z980 91),Z4934,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1851,Z5596,Z1851,Z1851⟩,⟨Z2692,Z6720,Z2692,Z2692⟩,⟨Z3359,(R (R Z7583 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3692,Z7791,(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5112,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z5852,Z2170,Z2170⟩,⟨Z2902,(R (R Z6919 u21 21) u85 85),Z2902,Z2902⟩⟩,⟨⟨(R u44 Z574 44),Z4050,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1498 u85 85),Z5255,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2392,Z6146,Z2392,Z2392⟩,⟨(R Z3102 u108 108),Z7060,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z761,(R Z4606 u56 56),Z761,Z761⟩,⟨Z1606,(R Z5470 u36 36),Z1606,Z1606⟩,⟨(R u98 (R u82 Z2583 82) 98),Z6577,(R u98 (R u82 Z2583 82) 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨Z3260,(R (R Z7330 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u82 Z1028 82),Z4977,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1896 101),Z5661,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2740 101),Z6746,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3441,(R (R Z7610 u21 21) u85 85),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3545,Z7654,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1141,Z5022,Z1141,Z1141⟩,⟨(R u37 Z1969 37),(R Z5734 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2803,(R (R Z6816 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3784,Z7834,(R u80 (R u72 Z393 72) 80)⟩,⟨(R u91 Z1379 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2242 44),Z5993,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2938 121),(R (R Z6970 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z670,Z4186,Z670,Z670⟩,⟨Z1518,Z5327,Z1518,Z1518⟩,⟨Z2435,(R (R Z6407 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3166,Z7112,Z3166,Z3166⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4690,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5523,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2642,Z6618,Z2642,Z2642⟩,⟨Z3294,Z7372,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7679,(R u65 Z127 65)⟩,⟨(R Z1198 u85 85),(R Z5051 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5773 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2840,Z6857,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z489 74),Z3823,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1396 27),Z5177,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),Z6032,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),Z7004,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z705,Z4346,Z705,Z705⟩,⟨Z1542,(R Z5374 u36 36),Z1542,Z1542⟩,⟨(R u80 Z2470 80),(R (R Z6438 u21 21) u85 85),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3197,Z7146,Z3197,Z3197⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4915,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1799,Z5569,Z1799,Z1799⟩,⟨Z2677,Z6691,Z2677,Z2677⟩,⟨Z3315,(R (R Z7567 u21 21) u85 85),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3647,Z7773,(R Z191 u66 66)⟩,⟨(R u72 Z1241 72),Z5086,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u121 Z2102 121),(R Z5824 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2890,Z6885,Z2890,Z2890⟩⟩,⟨⟨(R u27 Z524 27),Z3873,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1430 91),Z5227,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,Z6089,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7027,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z745 u16 16),Z4542,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u27 Z1570 27),Z5426,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2563 u18 18),Z6486,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3233,Z7169,Z3233,Z3233⟩⟩,⟨⟨Z995,Z4945,Z995,Z995⟩,⟨(R u98 Z1860 98),(R (R Z5613 u36 36) u56 56),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2697,Z6726,Z2697,Z2697⟩,⟨Z3376,(R (R Z7587 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z300,Z3729,Z7796,Z300⟩,⟨Z1307,Z5120,Z1307,Z1307⟩,⟨Z2209,(R Z5863 u56 56),Z2209,Z2209⟩,⟨Z2906,Z6924,Z2906,Z2906⟩⟩,⟨⟨(R u74 Z593 74),Z4098,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1502,Z5285,Z1502,Z1502⟩,⟨Z2403,Z6158,Z2403,Z2403⟩,⟨(R u57 Z3110 57),Z7065,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z770,(R Z4633 u56 56),Z770,Z770⟩,⟨Z1624,(R Z5477 u56 56),Z1624,Z1624⟩,⟨(R u98 (R u82 Z2587 82) 98),Z6587,(R u98 (R u82 Z2587 82) 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨Z3265,Z7335,Z3265,Z3265⟩⟩,⟨⟨Z1033,Z4985,Z1033,Z1033⟩,⟨(R u101 Z1903 101),Z5675,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2760,Z6768,Z2760,Z2760⟩,⟨Z3452,(R (R Z7620 u21 21) u85 85),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R (R Z7625 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z1110,Z4995,Z1110,Z1110⟩,⟨(R u101 (R u98 Z1936 98) 101),Z5690,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6775,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z326,Z3747,Z7807,Z326⟩,⟨(R u82 Z1344 82),Z5125,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2221 u108 108),(R (R Z5902 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2911,Z6930,Z2911,Z2911⟩⟩,⟨⟨(R u80 Z608 80),Z4134,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1507,(R Z5294 u56 56),Z1507,Z1507⟩,⟨Z2414,(R (R Z6244 u21 21) u85 85),Z2414,Z2414⟩,⟨(R u121 Z3132 121),(R (R Z7098 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4658 u56 56),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1632 u16 16),Z5489,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2618,Z6600,Z2618,Z2618⟩,⟨Z3274,Z7341,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,Z7661,(R u1 Z91 1)⟩,⟨Z1158,Z5034,Z1158,Z1158⟩,⟨(R u37 Z1974 37),(R Z5748 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2819,Z6826,Z2819,Z2819⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3794,Z7839,(R u80 (R u72 Z399 72) 80)⟩,⟨(R u91 Z1384 91),Z5166,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2284 37),Z6000,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2943 121),Z6977,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z691,Z4226,Z691,Z691⟩,⟨Z1528,Z5339,Z1528,Z1528⟩,⟨(R u44 Z2441 44),(R (R Z6420 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3175,Z7119,Z3175,Z3175⟩⟩,⟨⟨(R u82 Z913 82),Z4726,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u98 Z1755 98),(R Z5532 u36 36),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2649,Z6628,Z2649,Z2649⟩,⟨Z3301,Z7383,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z155,Z3603,Z7697,Z155⟩,⟨Z1206,Z5066,Z1206,Z1206⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z5785 u36 36) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2852,Z6869,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z501 74),Z3839,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1401 27),Z5184,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2348,Z6058,Z2348,Z2348⟩,⟨(R u121 Z2976 121),Z7010,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4418,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1548,Z5400,Z1548,Z1548⟩,⟨(R u80 Z2481 80),(R (R Z6446 u21 21) u85 85),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3202,Z7151,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z964 91),Z4921,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1814 u97 97),Z5587,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2684,Z6706,Z2684,Z2684⟩,⟨Z3337,(R (R Z7574 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3665,Z7784,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u72 Z1246 72),(R Z5098 u56 56),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u98 Z2148 98),Z5841,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2895,Z6893,Z2895,Z2895⟩⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1470,Z5242,Z1470,Z1470⟩,⟨Z2378,Z6096,Z2378,Z2378⟩,⟨(R u44 Z3069 44),Z7034,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4570 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1590 91),Z5443,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2573 98),Z6512,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3245,(R (R Z7321 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨(R u82 Z1016 82),Z4957,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1885 37),Z5636,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2706 37),Z6736,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3385,(R (R Z7602 u21 21) u85 85),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R (R Z7629 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R u82 Z1132 82),Z5000,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1940 101),(R Z5702 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2790,(R (R Z6807 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3756,Z7811,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u82 Z1351 82),Z5136,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u44 Z2227 44),Z5960,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2930 121),(R (R Z6962 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z642,Z4162,Z642,Z642⟩,⟨Z1511,Z5304,Z1511,Z1511⟩,⟨Z2427,Z6263,Z2427,Z2427⟩,⟨(R u121 Z3142 121),(R (R Z7103 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4666,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u80 Z1646 80),Z5493,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2623,Z6608,Z2623,Z2623⟩,⟨Z3283,Z7350,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,Z7665,(R u1 Z101 1)⟩,⟨(R Z1174 u21 21),Z5039,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1995 101),(R Z5758 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2829 u56 56),Z6848,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3811,Z7843,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1389 91),Z5170,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),Z6014,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2947 57),Z6981,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4246,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1533,Z5349,Z1533,Z1533⟩,⟨Z2449,(R (R Z6430 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3183,Z7137,Z3183,Z3183⟩⟩,⟨⟨(R u82 Z922 82),Z4906,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z5546 u36 36),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6666,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3307,Z7387,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3616,Z7703,(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5075,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u72 Z2055 72),Z5793,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2856,Z6873,Z2856,Z2856⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3859,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1421 91),Z5190,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2354 u38 38),Z6068,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2980 121),Z7014,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4490,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1554 27),Z5406,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),Z6461,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3206,Z7161,Z3206,Z3206⟩⟩,⟨⟨(R u91 Z973 91),Z4930,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1847 98),Z5593,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2688,Z6715,Z2688,Z2688⟩,⟨Z3352,(R (R Z7579 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3689,Z7788,(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5107,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u98 (R u74 Z2161 74) 98),(R Z5849 u56 56),(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,⟨Z2899,Z6898,Z2899,Z2899⟩⟩,⟨⟨(R u91 Z558 91),Z3886,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1494 u85 85),Z5251,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2382,Z6125,Z2382,Z2382⟩,⟨(R Z3099 u108 108),Z7056,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4578 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1597 91),Z5457,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2580 82),Z6570,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3257,(R (R Z7327 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z1025,Z4963,Z1025,Z1025⟩,⟨(R u101 Z1892 101),Z5650,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2732 101),Z6743,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3401,(R (R Z7607 u21 21) u85 85),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,Z7638,(R u65 Z28 65)⟩,⟨(R u82 Z1138 82),(R Z5018 u36 36),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1960 37),(R (R Z5713 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2800,(R (R Z6813 u21 21) u85 85),Z2800,Z2800⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3776,Z7816,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1372 27),Z5145,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u44 Z2235 44),Z5982,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2934 121),(R (R Z6967 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z666,(R Z4175 u56 56),Z666,Z666⟩,⟨Z1515,Z5310,Z1515,Z1515⟩,⟨Z2432,(R (R Z6404 u21 21) u85 85),Z2432,Z2432⟩,⟨(R u121 Z3150 121),Z7107,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4678 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1652 80),Z5509,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2632,Z6612,Z2632,Z2632⟩,⟨(R Z3289 u56 56),Z7367,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,Z7676,(R u65 Z118 65)⟩,⟨(R Z1195 u85 85),Z5045,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1999 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2834,Z6853,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z447 65),Z3817,Z7847,(R u65 Z447 65)⟩,⟨(R u91 Z1393 91),(R Z5174 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2316 101),Z6022,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),Z6990,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4299 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1539,Z5360,Z1539,Z1539⟩,⟨Z2464,(R (R Z6434 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3193,Z7142,Z3193,Z3193⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4910,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1787 u36 36),(R Z5562 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2674,Z6682,Z2674,Z2674⟩,⟨Z3312,Z7394,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3642,Z7770,(R u72 Z185 72)⟩,⟨Z1236,Z5083,Z1236,Z1236⟩,⟨(R u57 Z2080 57),(R Z5819 u56 56),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2887,Z6877,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z518 27),Z3864,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),Z5201,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2361,Z6080,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7024,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z739,Z4526,Z739,Z739⟩,⟨(R u27 Z1564 27),(R Z5413 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2537 u97 97),Z6476,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3210,Z7165,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z982 91),Z4935,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1854,Z5601,Z1854,Z1854⟩,⟨Z2693,Z6722,Z2693,Z2693⟩,⟨Z3372,(R (R Z7584 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3694,Z7793,(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5115,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2172 44),(R Z5853 u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2903,Z6920,Z2903,Z2903⟩⟩,⟨⟨(R u44 Z585 44),Z4074,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1499 u85 85),(R Z5270 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2395,Z6148,Z2395,Z2395⟩,⟨(R Z3103 u108 108),Z7062,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z764,Z4610,Z764,Z764⟩,⟨Z1608,(R Z5471 u36 36),Z1608,Z1608⟩,⟨(R u98 Z2584 98),Z6579,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3262,(R (R Z7331 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R u82 Z1029 82),Z4979,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1897 101),(R Z5665 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2748 u85 85),Z6747,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3443,(R (R Z7611 u21 21) u85 85),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3546,Z7655,(R u1 Z36 1)⟩,⟨(R Z1145 u85 85),Z5026,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1970 37),Z5735,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2804,(R (R Z6817 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3786,Z7835,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1380 91),(R Z5155 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z5994,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2939 121),Z6971,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z671,Z4202,Z671,Z671⟩,⟨Z1519,Z5328,Z1519,Z1519⟩,⟨(R u44 Z2436 44),(R (R Z6408 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3167,Z7113,Z3167,Z3167⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4710 u56 56),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5525,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2644,Z6620,Z2644,Z2644⟩,⟨Z3296,Z7373,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,Z7680,(R u65 Z129 65)⟩,⟨Z1199,(R Z5052 u56 56),Z1199,Z1199⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5775 u36 36) u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2841,Z6858,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z491 74),Z3824,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1397 27),Z5178,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,(R (R Z6049 u21 21) u85 85),Z2325,Z2325⟩,⟨(R u57 Z2956 57),Z7005,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z707,(R Z4354 u56 56),Z707,Z707⟩,⟨Z1543,(R Z5375 u36 36),Z1543,Z1543⟩,⟨(R u80 Z2471 80),(R (R Z6440 u21 21) u85 85),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3198,Z7147,Z3198,Z3198⟩⟩,⟨⟨Z936,Z4916,Z936,Z936⟩,⟨Z1801,Z5572,Z1801,Z1801⟩,⟨Z2679,Z6694,Z2679,Z2679⟩,⟨Z3316,(R (R Z7569 u21 21) u85 85),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z194,Z3649,Z7774,Z194⟩,⟨Z1242,Z5089,Z1242,Z1242⟩,⟨(R u121 Z2106 121),(R Z5828 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2891,(R (R Z6888 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨(R u27 Z529 27),Z3874,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1446,Z5228,Z1446,Z1446⟩,⟨Z2368,Z6090,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7028,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4546,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1572 27),Z5431,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2565 u18 18) u34 34),Z6488,(R (R Z2565 u18 18) u34 34),(R (R Z2565 u18 18) u34 34)⟩,⟨Z3234,Z7170,Z3234,Z3234⟩⟩,⟨⟨Z999,Z4947,Z999,Z999⟩,⟨(R Z1869 u108 108),(R Z5628 u56 56),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2698,Z6727,Z2698,Z2698⟩,⟨Z3378,(R (R Z7597 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3742,Z7803,(R Z321 u8 8)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5121,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2214,Z5866,Z2214,Z2214⟩,⟨Z2907,Z6926,Z2907,Z2907⟩⟩,⟨⟨(R u80 Z596 80),(R Z4106 u56 56),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1503,Z5289,Z1503,Z1503⟩,⟨Z2404,Z6162,Z2404,Z2404⟩,⟨(R u57 Z3112 57),Z7066,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z776,(R Z4634 u56 56),Z776,Z776⟩,⟨(R Z1627 u16 16),Z5478,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2594,Z6590,Z2594,Z2594⟩,⟨Z3267,Z7337,Z3267,Z3267⟩⟩,⟨⟨Z1035,Z4986,Z1035,Z1035⟩,⟨(R u101 (R Z1904 u97 97) 101),Z5680,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2762,Z6770,Z2762,Z2762⟩,⟨Z3454,(R (R Z7621 u21 21) u85 85),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34349 ok34349)
