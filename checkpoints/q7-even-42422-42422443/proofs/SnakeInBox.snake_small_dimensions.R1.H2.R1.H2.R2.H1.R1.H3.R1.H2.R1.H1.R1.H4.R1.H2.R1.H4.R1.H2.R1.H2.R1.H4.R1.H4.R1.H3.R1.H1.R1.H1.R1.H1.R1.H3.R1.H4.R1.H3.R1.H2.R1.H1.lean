import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s29339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 882802290296651824) (lf 57349)) (node (lf 57728185999369) (lf 9372080982320913285148) (lf 57728185999369) (lf 57728185999369)) (node (lf 1459221259480481796) (lf 1112518859460280328) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121131093) (lf 84671790792716) (lf 8121131093) (lf 8121131093))) (node (node (lf 147337511018500) (lf 126455112319016) (lf 15570157672) (lf 147337511018500)) (node (lf 8707709976289488437388) (lf 9150611973642008690728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12839366271999406669852) (lf 1044933530578911264) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345000124) (lf 792718200033984526) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10404224882845128286226) (lf 16913072252) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564851) (lf 9150611976940543574062) (lf 1564851) (lf 1564851)) (node (lf 9003074085041039229124) (lf 14764925020) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227913) (lf 1062977062656868366) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225560) (lf 9297915703657241051164) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103916399665325) (lf 8486511196778003169364) (lf 103916399665325) (lf 103916399665325)) (node (lf 132507057823917) (lf 6493974564656153624584) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440961) (lf 96767761055776) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 138551887888451) (lf 1062946276331208752) (lf 1335443)) (node (lf 128104984289417) (lf 900814494748737576) (lf 128104984289417) (lf 128104984289417)) (node (lf 181426532859970) (lf 12013633548) (lf 181426532859970) (lf 181426532859970)) (node (lf 16443416757) (lf 720652913575460876) (lf 16443416757) (lf 16443416757))) (node (node (lf 1728659) (lf 138550008840236) (lf 1153051255569743966) (lf 1728659)) (node (lf 35737416622121) (lf 7822257251347178405932) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825364418591) (lf 1044925281490239524) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841377) (lf 87967238717454) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 51131384569883) (lf 138553498501216) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825541145) (lf 1035937877941076026) (lf 3825541145) (lf 3825541145)) (node (lf 66527500755045) (lf 140749501890654) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162395) (lf 90170288537626) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 7822203199355556839452) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 9298185957018279116896) (lf 8523358271) (lf 8523358271)) (node (lf 1974385) (lf 738665113061720072) (lf 1974385) (lf 1974385)) (node (lf 3178845) (lf 120957017227296) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1351813) (lf 92369446043676) (lf 1062952873400975420) (lf 1351813)) (node (lf 3288702989) (lf 7084387486198430908456) (lf 3288702989) (lf 3288702989)) (node (lf 14295916741) (lf 103366105989134) (lf 14295916741) (lf 14295916741)) (node (lf 1121531563521933496) (lf 103363488743436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 954848893111255172) (lf 125356405981236) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132504104607917) (lf 9298113870836938735660) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101304993) (lf 1044933531652653104) (lf 15101304993) (lf 15101304993)) (node (lf 70926620958785) (lf 11811553294) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 14832378013) (lf 139654889193596) (lf 14832378013) (lf 14832378013)) (node (lf 94905178124558541550665754) (lf 9150593972437638709312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904835915945) (lf 6936606350433440595976) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375401) (lf 882790195668746266) (lf 3375401) (lf 3375401))) (node (node (lf 99517413531813) (lf 954873082634993692) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 9298276032309361573990) (lf 17114325151) (lf 17114325151)) (node (lf 16175177961) (lf 107761266884616) (lf 16175177961) (lf 16175177961)) (node (lf 3211625) (lf 8707655926492527198244) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1188972293469052932) (lf 105563719991326) (lf 107759522267204) (lf 1188972293469052932)) (node (lf 59926403915789) (lf 7896161319033439420456) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120885273) (lf 846775146571595802) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658419804) (lf 140746884644876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7895918115861830975622) (lf 13423345728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 9150422825756193669166) (lf 1466515) (lf 1466515)) (node (lf 107598678076773038304280612) (lf 103366106398780) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141303956250817) (lf 1062957271447273486) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 52231030431759) (lf 6862900449926877265948) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860085) (lf 1117010368754810966) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150666052578913616040) (lf 74773099036680) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391797) (lf 1062934181703303194) (lf 3391797) (lf 3391797))) (node (node (lf 6912598055) (lf 8855446047466539712540) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 846751500763291656) (lf 141300197728433) (lf 141300197728433)) (node (lf 2007251) (lf 9445723832432693313544) (lf 2007251) (lf 2007251)) (node (lf 3482023) (lf 129753378816036) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 9445615768031868780592) (lf 155655)) (node (lf 97318121824421) (lf 9371720695450234617886) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561655931012) (lf 806229005090111500) (lf 116561655931012) (lf 116561655931012)) (node (lf 8389566517) (lf 8707556834106585333772) (lf 8389566517) (lf 8389566517))) (node (node (lf 10470137988) (lf 139649252048936) (lf 17180917870) (lf 10470137988)) (node (lf 61026184060943) (lf 9371981909726180720680) (lf 61026184060943) (lf 61026184060943)) (node (lf 139103322218709) (lf 806241101328810020) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 990876586591076366) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426501148690) (lf 126458065109076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564823) (lf 9298276001523035996206) (lf 1564823) (lf 1564823)) (node (lf 9003074083391570215076) (lf 15570231400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 1153051255569743886) (lf 3195149) (lf 3195149))) (node (node (lf 106113677893785) (lf 900814493943431196) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138589) (lf 9150621005030519259220) (lf 106115557138589) (lf 106115557138589)) (node (lf 131957302001836) (lf 8117288043145546956808) (lf 131957302001836) (lf 131957302001836)) (node (lf 3195205) (lf 7231970441589584003104) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 1144046255204073539) (lf 8560172059089269456956) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 6641611585233067819048) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16175079625) (lf 98415686696972) (lf 16175079625) (lf 16175079625)) (node (lf 2040055) (lf 90169349013516) (lf 2040055) (lf 2040055))) (node (node (lf 14295441555) (lf 105564793733166) (lf 14295441555) (lf 14295441555)) (node (lf 62126769446953) (lf 8412580083304722071596) (lf 62126769446953) (lf 62126769446953)) (node (lf 1843297) (lf 1112518861339328548) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 1153009474127265806) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 51131384569869) (lf 136354743648356) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622761) (lf 8855392020763685584954) (lf 12416622761) (lf 12416622761)) (node (lf 66527500754985) (lf 135805256188008) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293467) (lf 96767358402586) (lf 3293467) (lf 3293467))) (node (node (lf 55528357404707) (lf 9150368772665060474908) (lf 55528357404707) (lf 55528357404707)) (node (lf 4228243487) (lf 9298276029010826690656) (lf 4228243487) (lf 4228243487)) (node (lf 70926084202601) (lf 8117360100739585015816) (lf 70926084202601) (lf 70926084202601)) (node (lf 3293533) (lf 990879885260718112) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1006706695) (lf 116558702215196) (lf 120959433146436) (lf 1006706695)) (node (lf 7315234853) (lf 8265006128515753967656) (lf 7315234853) (lf 7315234853)) (node (lf 16443416773) (lf 974862) (lf 16443416773) (lf 16443416773)) (node (lf 8389615675) (lf 107761535320076) (lf 8389615675) (lf 8389615675))) (node (node (lf 954862087519273092) (lf 138550545711156) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1080961229026328744) (lf 9298167914032467279916) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6913040483) (lf 1112496872717058108) (lf 6913040483) (lf 6913040483)) (node (lf 116061638501487749844697152) (lf 1062946276330831886) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 14832345229) (lf 900814493674995736) (lf 14832345229) (lf 14832345229)) (node (lf 138001528610971) (lf 9150666030031676768320) (lf 138001528610971) (lf 138001528610971)) (node (lf 132506789388457) (lf 8559919828922833928200) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 120956614574106) (lf 3162411) (lf 3162411))) (node (node (lf 99517413499013) (lf 1035937875927810076) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567457) (lf 9372081032898448162936) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175177905) (lf 8707745983091911983112) (lf 16175177905) (lf 16175177905)) (node (lf 3195245) (lf 8117414159328276348964) (lf 3195245) (lf 3195245)))) (node (node (node (lf 92919001325701) (lf 123155906297886) (lf 9445795923012080205892) (lf 92919001325701)) (node (lf 130304007577765) (lf 9150539916047970631720) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120967193) (lf 135800021565466) (lf 8120967193) (lf 8120967193)) (node (lf 141304224768221) (lf 990868891218182156) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 3825475609) (lf 125357211287616) (lf 3825475609) (lf 3825475609)) (node (lf 11363716799950966136882) (lf 8486367060699206123566) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 130307497681093) (lf 107758448312371) (lf 130307497681093) (lf 130307497681093)) (node (lf 9482770506746634698944) (lf 770062) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 87971601793174) (lf 8855148809891132719132) (lf 87971601793174) (lf 87971601793174)) (node (lf 35738221977645) (lf 1080989268317175908) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255299691) (lf 1152996279987585032) (lf 8255299691) (lf 8255299691)) (node (lf 3408183) (lf 1062934181837635610) (lf 3408183) (lf 3408183))) (node (node (lf 15503532199) (lf 8486529180390187106332) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 9127223304) (lf 141300197695649) (lf 141300197695649)) (node (lf 2023635) (lf 1152996279988240392) (lf 2023635) (lf 2023635)) (node (lf 3252619) (lf 8707854084876131860516) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 129754184122416) (lf 548883)) (node (lf 128104447402121) (lf 8855392005370522796062) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012101) (lf 806234502648332300) (lf 15638012101) (lf 15638012101)) (node (lf 16712114405) (lf 6493974566855176880140) (lf 16712114405) (lf 16712114405))) (node (node (lf 148436083138566) (lf 13423181868) (lf 8707908158857985982556) (lf 148436083138566)) (node (lf 104465417232550) (lf 9372062974519473537064) (lf 104465417232550) (lf 104465417232550)) (node (lf 138553499295956) (lf 846766897885577252) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304358985919) (lf 84669777526798) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 102265051635858) (lf 123159664394326) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023575) (lf 9150449850652492824628) (lf 2023575) (lf 2023575)) (node (lf 13208400238713586335782) (lf 901171) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3326221) (lf 6936696432321592819738) (lf 3326221) (lf 3326221))) (node (node (lf 1008894837821505688) (lf 8486276978811053899804) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401697964) (lf 9372026969911710318676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69826572574823) (lf 6493992579054663139336) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342661) (lf 8560136014899087638560) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 95667712540696) (lf 12617236540) (lf 4630814725)) (node (lf 3959808045) (lf 8264925063722461151272) (lf 3959808045) (lf 3959808045)) (node (lf 14430134419) (lf 1062947927746248716) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8707601870102859120652) (lf 2039929) (lf 2039929))) (node (node (lf 12147990681) (lf 125356003328046) (lf 12147990681) (lf 12147990681)) (node (lf 11216124835161333678120) (lf 963880282963492908) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8657838175) (lf 1153011673151234084) (lf 8657838175) (lf 8657838175)) (node (lf 70926889590897) (lf 11006148622) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 121506840682651) (lf 136354877866086) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526425) (lf 9298185936127558189114) (lf 12953526425) (lf 12953526425)) (node (lf 66528037642281) (lf 1153057309863182440) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178785) (lf 7231970438291049119770) (lf 3178785) (lf 3178785))) (node (node (lf 88253503491431971867082756) (lf 7822257242551085383708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 9150621013826612281444) (lf 12953575599) (lf 12953575599)) (node (lf 62129722695729) (lf 792708308590264328) (lf 62129722695729) (lf 62129722695729)) (node (lf 3318163) (lf 87968312967200) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 13154238532) (lf 10134560903)) (node (lf 33538393350181) (lf 954873083440300072) (lf 33538393350181) (lf 33538393350181)) (node (lf 135254360342678) (lf 135805256138766) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980598971) (lf 8707745985290935238668) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838725143) (lf 116560715481146) (lf 5838725143) (lf 5838725143)) (node (lf 1466419) (lf 9371972904725949218860) (lf 1466419) (lf 1466419)) (node (lf 126459139874978) (lf 990895278289027123) (lf 126459139874978) (lf 126459139874978)) (node (lf 141304358969569) (lf 990895278289027086) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 18144022454295) (lf 1117002668952191000) (lf 18144022454295) (lf 18144022454295)) (node (lf 1126003273486450842) (lf 9372062987713613070400) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136905372803273) (lf 693629111150690312) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309867) (lf 10335666202) (lf 3309867) (lf 3309867))) (node (node (lf 8412526040113757855906) (lf 8412670146501176623132) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421873) (lf 98415417606152) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248952497) (lf 127552476479496) (lf 17248952497) (lf 17248952497)) (node (lf 3342701) (lf 107763145932836) (lf 3342701) (lf 3342701)))) (node (node (node (lf 756688309476966532) (lf 139648580960286) (lf 129757136912476) (lf 756688309476966532)) (node (lf 103915460010125) (lf 9150548923247225389096) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376087579) (lf 846764694902824992) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653533) (lf 76973196689420) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805780617) (lf 138551351017536) (lf 10805780617) (lf 10805780617)) (node (lf 12685058213) (lf 1080973873409556526) (lf 12685058213) (lf 12685058213)) (node (lf 130307766132901) (lf 1044942873676283972) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195139) (lf 17180917774) (lf 3195139) (lf 3195139))) (node (node (lf 104464276209814) (lf 6862945485923151052828) (lf 104464276209814) (lf 104464276209814)) (node (lf 68723570810925) (lf 1117024662405972080) (lf 68723570810925) (lf 68723570810925)) (node (lf 68727060930605) (lf 7231817306008113594376) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 6936714450018637217824) (lf 3359035) (lf 3359035))) (node (node (lf 15503581351) (lf 8855473069064303984668) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 990890333439754248) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2056371) (lf 1062924286232985608) (lf 2056371) (lf 2056371)) (node (lf 3449251) (lf 8707908128071660404772) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 11677491246) (lf 8560280138883256778800) (lf 1204357)) (node (lf 101716168319113) (lf 9298194927933650157598) (lf 101716168319113) (lf 101716168319113)) (node (lf 127556839309448) (lf 846775145632071692) (lf 127556839309448) (lf 127556839309448)) (node (lf 16980549845) (lf 8117288045344570212364) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812127763) (lf 125355869110316) (lf 1153042459476738140) (lf 1812127763)) (node (lf 12752117926) (lf 6862999537914772619308) (lf 12752117926) (lf 12752117926)) (node (lf 1135030266232471708) (lf 1112496871106445348) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140204511772862) (lf 846764694902669326) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 33537319477275) (lf 125359358771296) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639465) (lf 9298023806540972556346) (lf 3825639465) (lf 3825639465)) (node (lf 135255501365414) (lf 17181892736) (lf 135255501365414) (lf 135255501365414)) (node (lf 3260687) (lf 8707583863400931000346) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 9371720694350722990108) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 9150593984532266614870) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69826438291503) (lf 8117306057544056471560) (lf 69826438291503) (lf 69826438291503)) (node (lf 3260747) (lf 8117450185926272122912) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 140750105870396) (lf 13221568645)) (node (lf 1342130966965354530) (lf 9371729708147047514152) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241820741) (lf 98417296834574) (lf 6241820741) (lf 6241820741)) (node (lf 113643749955258445950943288) (lf 792710506539778060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295670937) (lf 138550143057966) (lf 14295670937) (lf 14295670937)) (node (lf 132503030849709) (lf 1117002670294368300) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510321697) (lf 12013928496) (lf 6510321697) (lf 6510321697)) (node (lf 70926889525313) (lf 1062939679260966926) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 103914386186381) (lf 138554572243056) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 9372080998813587701818) (lf 16711622809) (lf 16711622809)) (node (lf 128108608659625) (lf 140749501890670) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195173) (lf 8707709964190497603610) (lf 3195173) (lf 3195173))) (node (node (lf 95119098552483) (lf 9150422815860589019164) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 9298276031209849946212) (lf 12819325087) (lf 12819325087)) (node (lf 111225898279995991999184944) (lf 846751503045066760) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3359079) (lf 7231916400593078714404) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740061028098481635332) (lf 139648446742556) (lf 8707854102468317904964) (lf 9740061028098481635332)) (node (lf 59927477755949) (lf 1080973873006903336) (lf 59927477755949) (lf 59927477755949)) (node (lf 8120885333) (lf 135805524606990) (lf 8120885333) (lf 8120885333)) (node (lf 70926889492573) (lf 9396011020) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642899) (lf 131953878499386) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 7084360467899201519662) (lf 417811) (lf 417811)) (node (lf 59930430971941) (lf 1044938479656304700) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751841) (lf 13153894414) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 52229017165839) (lf 8265105198911463276568) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026797) (lf 1117009269243183188) (lf 35738222026797) (lf 35738222026797)) (node (lf 9150666052579048063144) (lf 846751500762988552) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211569) (lf 8707854079378573721626) (lf 3211569) (lf 3211569))) (node (node (lf 8412526040113757855876) (lf 9371900838335818137628) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744817) (lf 738665109102297096) (lf 141300197744817) (lf 141300197744817)) (node (lf 111830139851395718072385586) (lf 990866691121184776) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3342703) (lf 9445615761434799013924) (lf 3342703) (lf 3342703)))) (node (node (node (lf 900812294652502150) (lf 102265856147496) (lf 15838576734) (lf 900812294652502150)) (node (lf 1062952877965025444) (lf 9150593959243499175976) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 53332555767837) (lf 10737836064) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 1062926485256241164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 828750302635278472) (lf 15302459492) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515699) (lf 9150593962542034059310) (lf 1515699) (lf 1515699)) (node (lf 134706081079493) (lf 1153029268759904324) (lf 134706081079493) (lf 134706081079493)) (node (lf 3547567) (lf 127550328913934) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732825) (lf 8412471988117571960860) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714816837451367415836) (lf 1144050658216755320) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13429788193594314407980) (lf 8559982879317617229832) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309885) (lf 8560027928508030550048) (lf 3309885) (lf 3309885))) (node (node (lf 26940786647049) (lf 9298239962830412316700) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 1044933528968298504) (lf 565315) (lf 565315)) (node (lf 9224480056518695862450) (lf 5903651734897633214476) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3219847) (lf 103365904662576) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 8560172052492199690288) (lf 155653)) (node (lf 89464347826477860678582308) (lf 7822176178857304195102) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 11953940565910645915652) (lf 98415418392584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121131061) (lf 8117261023746805940236) (lf 8121131061) (lf 8121131061))) (node (node (lf 147337511141389) (lf 131952670539816) (lf 140753058660456) (lf 147337511141389)) (node (lf 1433647) (lf 8855473075661373751336) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441861148) (lf 1044923082466983968) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513899808129212) (lf 846761396367736846) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10404368998033204142098) (lf 17047289982) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466535) (lf 9371972905825460846638) (lf 1466535) (lf 1466535)) (node (lf 9003074085041039229092) (lf 1466462) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260681) (lf 127550731649038) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516209176) (lf 9371702679952213475356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021045) (lf 9150593983432754987092) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104396091565) (lf 6936696422425988169736) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 8117360113933724549152) (lf 3522881) (lf 3522881)))) (node (node (node (lf 89070240841860) (lf 1080987063388209219) (lf 96764405989424) (lf 89070240841860)) (node (lf 128105521160329) (lf 7822194198753371848744) (lf 128105521160329) (lf 128105521160329)) (node (lf 1843401) (lf 16577036300) (lf 1843401) (lf 1843401)) (node (lf 991351) (lf 6493992581253686394892) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 139649520484396) (lf 140746079191134) (lf 10403111059)) (node (lf 62125695688745) (lf 9150422824656682041388) (lf 62125695688745) (lf 62125695688745)) (node (lf 12913288357932669026390) (lf 1062939679261089828) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 70927023841345) (lf 1044923081459761166) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 33537319477261) (lf 139653010145376) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 1135017069743407162) (lf 8120639529) (lf 8120639529)) (node (lf 57731273498665) (lf 140754065293406) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195163) (lf 8117306067439661121562) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 8264925057125391384604) (lf 15235080355) (lf 15235080355)) (node (lf 4228341807) (lf 9150666047623862812768) (lf 4228341807) (lf 4228341807)) (node (lf 62129856946281) (lf 9445471630853560107016) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195229) (lf 127554087092256) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1613957) (lf 94568469331996) (lf 8707908141265799938108) (lf 1613957)) (node (lf 7315267629) (lf 900822191330246696) (lf 7315267629) (lf 7315267629)) (node (lf 134705007206597) (lf 107764152565774) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315186360) (lf 8117414146134136815628) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954862087519273106) (lf 126455917625396) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132504104607913) (lf 9371900847131911159852) (lf 132504104607913) (lf 132504104607913)) (node (lf 141302345474209) (lf 1062947930162167856) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926084087873) (lf 990888681219162126) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 103914654638221) (lf 6862900447727854010392) (lf 103914654638221) (lf 103914654638221)) (node (lf 105016045559963) (lf 9298167925027583557696) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108608430249) (lf 7231754255613330292744) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424553) (lf 8560172040397571784730) (lf 3424553) (lf 3424553))) (node (node (lf 95119098552453) (lf 963880281889751068) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 9298276037806919712880) (lf 1581121) (lf 1581121)) (node (lf 132507057856689) (lf 8117450172732132589576) (lf 132507057856689) (lf 132507057856689)) (node (lf 3228009) (lf 792723701753053220) (lf 3228009) (lf 3228009)))) (node (node (node (lf 92919001325703) (lf 13423067166) (lf 1153029265337073732) (lf 92919001325703)) (node (lf 59927477723149) (lf 8265096200508301541416) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120967253) (lf 1112492472388780058) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658419772) (lf 990868890144440332) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 9297996778346138517550) (lf 1482805) (lf 1482805)) (node (lf 130307766132963) (lf 13154803780) (lf 130307766132963) (lf 130307766132963)) (node (lf 141303956119745) (lf 107759522054158) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88521357615255) (lf 7895918118056491204636) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064438813) (lf 1117015866312949856) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449976939) (lf 1044909887320080392) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 84669778083866) (lf 3424565) (lf 3424565))) (node (node (lf 11342766243) (lf 9150593952646429409308) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728417) (lf 846775145363636232) (lf 141300197728417) (lf 141300197728417)) (node (lf 2007219) (lf 1044909887320735752) (lf 2007219) (lf 2007219)) (node (lf 3391859) (lf 11006754852) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286727) (lf 3408255) (lf 120958090969136) (lf 286727)) (node (lf 92919941079177) (lf 9297942726354516951070) (lf 92919941079177) (lf 92919941079177)) (node (lf 125357748953220) (lf 1112473779751305228) (lf 125357748953220) (lf 125357748953220)) (node (lf 7852564565) (lf 693631315811188748) (lf 7852564565) (lf 7852564565))) (node (node (lf 11543879812) (lf 95669054717996) (lf 1044956066809102428) (lf 11543879812)) (node (lf 7449468943) (lf 9150666016837537234984) (lf 7449468943) (lf 7449468943)) (node (lf 123709890928797) (lf 1112485875990003748) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023726687) (lf 84668703784974) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 9372080992216517935150) (lf 2023615) (lf 2023615)) (node (lf 9003074085041038983332) (lf 16577790056) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 140746079191054) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454621) (lf 7822194192156302082076) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472885) (lf 9298194957620464107604) (lf 139101174472885) (lf 139101174472885)) (node (lf 138554573168812) (lf 8560009900915381501960) (lf 138554573168812) (lf 138554573168812)) (node (lf 3227973) (lf 103364830920736) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 1135043453861691459) (lf 882808888440160316) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 7084333443002902364200) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16107962568) (lf 135799082041356) (lf 16107962568) (lf 16107962568)) (node (lf 2089207) (lf 8117306059743079727116) (lf 2089207) (lf 2089207))) (node (node (lf 12147990675) (lf 13423198254) (lf 12147990675) (lf 12147990675)) (node (lf 91882494649641645491191848) (lf 9150449846254446313516) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510338141) (lf 98417297440804) (lf 6510338141) (lf 6510338141)) (node (lf 70927023743073) (lf 792723697592205326) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10478164998020239958042) (lf 138553766936676) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416622745) (lf 9150539925943575281722) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642341) (lf 1153049056546455603) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326235) (lf 8117360110635189665818) (lf 3326235) (lf 3326235))) (node (node (lf 55528357437477) (lf 9297942725255005323292) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341871) (lf 9372063005305799114848) (lf 8523341871) (lf 8523341871)) (node (lf 62129856913457) (lf 792708307516522504) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342685) (lf 8560280130087163756576) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1543577607) (lf 117658213859356) (lf 13154107460) (lf 1543577607)) (node (lf 4094009357) (lf 9150449844055423057960) (lf 4094009357) (lf 4094009357)) (node (lf 1098999269653364932) (lf 2023438) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523833435) (lf 8117450174931155845132) (lf 8523833435) (lf 8523833435))) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880044) (lf 9371954890327439704108) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15504023779) (lf 12616958003) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002361) (lf 96764405612558) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 14832607389) (lf 963880281621315608) (lf 14832607389) (lf 14832607389)) (node (lf 855787295844221082) (lf 9298239982621621616704) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904835899593) (lf 8707493781512778776584) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195179) (lf 10335535130) (lf 3195179) (lf 3195179))) (node (node (lf 125906229502117) (lf 1080973872201596956) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862469153) (lf 2023475) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248952553) (lf 9445615746041636225032) (lf 17248952553) (lf 17248952553)) (node (lf 3244397) (lf 8560136017098110894116) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110511187370117) (lf 131951999451166) (lf 1153029265337204804) (lf 110511187370117)) (node (lf 103915728511117) (lf 9298113868637915480104) (lf 103915728511117) (lf 103915728511117)) (node (lf 1549304248956256280) (lf 1112516661644951578) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139105067180253) (lf 9445723834631716569100) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805780631) (lf 126456722931776) (lf 10805780631) (lf 10805780631)) (node (lf 11363716797751741530148) (lf 9298023799943902789678) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 130307497681061) (lf 107760126246980) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770504547611443392) (lf 15570108430) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 855771900802187414) (lf 9371657643955939688476) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723839311925) (lf 1117018065336205412) (lf 68723839311925) (lf 68723839311925)) (node (lf 909419) (lf 5903651732698609958920) (lf 909419) (lf 909419)) (node (lf 3424567) (lf 9445795899922336022554) (lf 3424567) (lf 3424567))) (node (node (lf 11745419427) (lf 9150611967044938924060) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 9127780360) (lf 141300197630113) (lf 141300197630113)) (node (lf 2023603) (lf 8707908112678497615880) (lf 2023603) (lf 2023603)) (node (lf 3375481) (lf 990882085357715492) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 3211649) (lf 11812061232) (lf 548899)) (node (lf 101716705222821) (lf 9150539910550412492830) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490495625) (lf 1112479277309526028) (lf 13490495625) (lf 13490495625)) (node (lf 16712114389) (lf 6936696424625011425292) (lf 16712114389) (lf 16712114389))) (node (node (lf 148437156880390) (lf 116559775957036) (lf 1044956067211837532) (lf 148437156880390)) (node (lf 11812593830) (lf 9372080988917983051816) (lf 11812593830) (lf 11812593830)) (node (lf 123160135106716) (lf 882795691481915428) (lf 123160135106716) (lf 123160135106716)) (node (lf 140754603163894) (lf 1153006175592333326) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 102265185853586) (lf 126458199326806) (lf 102265185853586) (lf 102265185853586)) (node (lf 9076653869361316282518) (lf 9298023803242437673012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 135255501365474) (lf 1466478) (lf 135255501365474) (lf 135255501365474)) (node (lf 3162383) (lf 87971265249306) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453079196) (lf 8855211860285916020764) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401697948) (lf 9298276022413756923988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129856897071) (lf 6936714436824497684488) (lf 62129856897071) (lf 62129856897071)) (node (lf 3162443) (lf 8707709967489032486944) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 13423018008) (lf 127555966140476) (lf 9463472261)) (node (lf 1342104577880981538) (lf 8412499016312405999656) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 117661972979858) (lf 1112518859728715788) (lf 117661972979858) (lf 117661972979858)) (node (lf 8121131113) (lf 7231916387398939181068) (lf 8121131113) (lf 8121131113))) (node (node (lf 14295474329) (lf 126455514972206) (lf 14295474329) (lf 14295474329)) (node (lf 11216124835161333661736) (lf 1026930677746794540) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510338081) (lf 846775148047990832) (lf 6510338081) (lf 6510338081)) (node (lf 70926889590881) (lf 990882084149297166) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10537361549) (lf 138553901154406) (lf 10537361549) (lf 10537361549)) (node (lf 16711688377) (lf 9298194943326812946490) (lf 16711688377) (lf 16711688377)) (node (lf 13282160193960349040680) (lf 129754385465452) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211553) (lf 103364428267546) (lf 3211553) (lf 3211553))) (node (node (lf 88255274378863047984037892) (lf 8264979100320919928860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 9298194966416557129828) (lf 12953575583) (lf 12953575583)) (node (lf 70926084186161) (lf 7231970428395444469768) (lf 70926084186161) (lf 70926084186161)) (node (lf 3342687) (lf 8707908125872637149216) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11208302727) (lf 131951865233436) (lf 140750642741316) (lf 11208302727)) (node (lf 26941055082509) (lf 1008916278968844328) (lf 26941055082509) (lf 26941055082509)) (node (lf 135254360342678) (lf 129749620252686) (lf 135254360342678) (lf 135254360342678)) (node (lf 17114816699) (lf 882782500161093644) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671562903) (lf 123157785346106) (lf 10671562903) (lf 10671562903)) (node (lf 434227) (lf 9298276000423524368428) (lf 434227) (lf 434227)) (node (lf 1876069) (lf 990895284127760444) (lf 1876069) (lf 1876069)) (node (lf 141304358969537) (lf 1044938474622779406) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 18144022454287) (lf 7896161310237346398232) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126004372998078618) (lf 9372081002112122585152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 132506789159081) (lf 720650709317566472) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326251) (lf 140747824168986) (lf 3326251) (lf 3326251))) (node (node (lf 8412490009117514285188) (lf 8486457122796149047324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421857) (lf 693629112828510216) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153054011597586608) (lf 129751499767816) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3211631) (lf 8117450188125295378468) (lf 3211631) (lf 3211631)))) (node (node (node (lf 900803497552822404) (lf 94569274638376) (lf 14764851292) (lf 900803497552822404)) (node (lf 130304812884133) (lf 8412724196293774934056) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810525) (lf 846775146974248992) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 1152998479011495948) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416458905) (lf 139650862661696) (lf 12416458905) (lf 12416458905)) (node (lf 16443154597) (lf 1117002670428586030) (lf 16443154597) (lf 16443154597)) (node (lf 134705812644037) (lf 1062957276212330564) (lf 134705812644037) (lf 134705812644037)) (node (lf 3252619) (lf 1044956066809085966) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 900812294920142876) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 1135039060915486832) (lf 68723570745373) (lf 68723570745373)) (node (lf 68726792429613) (lf 84671522357256) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391803) (lf 7231862355198526914592) (lf 3391803) (lf 3391803))) (node (node (lf 15503515783) (lf 9150620974244193681436) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 990866692798906376) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859795) (lf 882782497342078988) (lf 1859795) (lf 1859795)) (node (lf 3473785) (lf 1044925280886259748) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 16107044931) (lf 8707854091473201627184) (lf 1335429)) (node (lf 128104447385737) (lf 9298239963929923944478) (lf 128104447385737) (lf 128104447385737)) (node (lf 745539) (lf 1112492471449255948) (lf 745539) (lf 745539)) (node (lf 16980549813) (lf 720652912501719052) (lf 16980549813) (lf 16980549813))) (node (node (lf 10109185075051814371347) (lf 126455380754476) (lf 1062977062656868446) (lf 10109185075051814371347)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 12013830180) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105473) (lf 882793492458504206) (lf 2105473) (lf 2105473))) (node (node (lf 51129505521691) (lf 126458870415456) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 9371810782835944980538) (lf 8120639541) (lf 8120639541)) (node (lf 135255434215590) (lf 135804450750556) (lf 135255434215590) (lf 135255434215590)) (node (lf 3293455) (lf 6493992588950267789338) (lf 3293455) (lf 3293455))) (node (node (lf 303139) (lf 6862972507520915324956) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 9372081014206750490710) (lf 1564735) (lf 1564735)) (node (lf 13503521126143666995246) (lf 738665111987978248) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3293515) (lf 882793494203629600) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155205) (lf 138548666662936) (lf 8560280145480326545468) (lf 1155205)) (node (lf 1417261) (lf 6862999535715749363752) (lf 1417261) (lf 1417261)) (node (lf 7852433477) (lf 96760446189582) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284712) (lf 8707655913298387664908) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295474309) (lf 139649654702126) (lf 14295474309) (lf 14295474309)) (node (lf 132504104607919) (lf 8265096202707324796972) (lf 132504104607919) (lf 132504104607919)) (node (lf 70925010313249) (lf 16577331248) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889394241) (lf 90167335747598) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 121508719730843) (lf 139654083887216) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 1080973874617516096) (lf 1531963) (lf 1531963)) (node (lf 136905372803303) (lf 5682227753418909384712) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 846761399723458586) (lf 3227941) (lf 3227941))) (node (node (lf 99517145063587) (lf 9297996768450533867548) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 9372063007504822370404) (lf 17114325179) (lf 17114325179)) (node (lf 13577312605488510992432) (lf 8560136001704948105224) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408231) (lf 96768029491236) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1188963496369373188) (lf 92369580261406) (lf 990899677543759940) (lf 1188963496369373188)) (node (lf 59926672416781) (lf 1117002670025932840) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167513) (lf 12013387790) (lf 5839167513) (lf 5839167513)) (node (lf 70926889492541) (lf 127552744914956) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671546503) (lf 136351925076026) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 9150395804158429397038) (lf 1482931) (lf 1482931)) (node (lf 57731139018789) (lf 1112516663926652988) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224751809) (lf 990899676335603726) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 52228882915351) (lf 9150548914451132366872) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311931) (lf 1135023667752697940) (lf 68723839311931) (lf 68723839311931)) (node (lf 8855486620552901755048) (lf 882780298318823432) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244337) (lf 990876587799576602) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 8265105201110486532124) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 806234502379896840) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023669) (lf 8560280116893024223240) (lf 2023669) (lf 2023669)) (node (lf 3375473) (lf 120957285662756) (lf 3375473) (lf 3375473)))) (node (node (node (lf 900812294652502148) (lf 105564391079976) (lf 901214) (lf 900812294652502148)) (node (lf 1062946280693858444) (lf 9298167911833444024360) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 68725987057693) (lf 12013797408) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 9445795892225754628108) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269787) (lf 15436677222) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 9298167915131978907694) (lf 1564857) (lf 1564857)) (node (lf 134706081079461) (lf 1153057307447263300) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 129749620604942) (lf 3383707) (lf 3383707))) (node (node (lf 10625612834976808796184) (lf 8486258964412544385052) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899516968988) (lf 8265105231896812109908) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13429788191944845590572) (lf 8707556831907562078216) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3350935) (lf 8707601881097975398432) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128485) (lf 9372026939125384740892) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 1044909888327450632) (lf 1613893) (lf 1613893)) (node (lf 2007157) (lf 6051225687487578062860) (lf 2007157) (lf 2007157)) (node (lf 3375485) (lf 8707709976285125509168) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 8707746005082144538672) (lf 286725)) (node (lf 89464347826474012186542088) (lf 7895981169550786134046) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 125908377215173) (lf 1153019920025387016) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389566565) (lf 693631314737446924) (lf 8389566565) (lf 8389566565))) (node (node (lf 1206988891270258692) (lf 136350717116456) (lf 15838593132) (lf 1206988891270258692)) (node (lf 3288719375) (lf 9150620980841263448104) (lf 3288719375) (lf 3288719375)) (node (lf 12839492372788973043740) (lf 1112516662047604768) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9335178535360133824700) (lf 882790193923571726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10404369013426501156891) (lf 123159530176596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466519) (lf 9150620984139798331438) (lf 1466519) (lf 1466519)) (node (lf 8707908163813707907236) (lf 15570108467) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 1153049056546455566) (lf 3326217) (lf 3326217))) (node (node (lf 106113677910169) (lf 6420241642551826022428) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021037) (lf 9298185950421209350228) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104127590573) (lf 7231844327605877866504) (lf 139104127590573) (lf 139104127590573)) (node (lf 3547567) (lf 8560081971703559094304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 1135030259721961539) (lf 107764756545596) (lf 1089541)) (node (lf 6789194545579406164104) (lf 8412490009113151242280) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1974473) (lf 990890333708189708) (lf 1974473) (lf 1974473)) (node (lf 1040503) (lf 6936714439023520940044) (lf 1040503) (lf 1040503))) (node (node (lf 10537345171) (lf 98967723868206) (lf 1153049056546504808) (lf 10537345171)) (node (lf 35737416605737) (lf 9297996777246626889772) (lf 35737416605737) (lf 35737416605737)) (node (lf 12913153249393756520478) (lf 1062947929356861476) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 70927023808625) (lf 1062937480237678606) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 51129505521677) (lf 126459138850916) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639513) (lf 8412670162993851039802) (lf 8120639513) (lf 8120639513)) (node (lf 66528037642343) (lf 1062977067421630568) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244315) (lf 8707601877799440515098) (lf 3244315) (lf 3244315))) (node (node (lf 1017911383462019235) (lf 8412499009715336232988) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341791) (lf 9298240000213807661152) (lf 4228341791) (lf 4228341791)) (node (lf 70926084202605) (lf 7231916385199915925512) (lf 70926084202605) (lf 70926084202605)) (node (lf 3244381) (lf 129753110380576) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13221798021) (lf 95667980976156) (lf 1044938475025793084) (lf 13221798021)) (node (lf 4094009381) (lf 7822257249148155150376) (lf 4094009381) (lf 4094009381)) (node (lf 14832804037) (lf 417806) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 8560136003903971360780) (lf 2056315) (lf 2056315))) (node (node (lf 954862087250788484) (lf 131953475846196) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 864788446912544936) (lf 8265105209906579554348) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 17248821409) (lf 98418102747184) (lf 17248821409) (lf 17248821409)) (node (lf 116061638510497148659695712) (lf 96763331870734) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 121508719763613) (lf 8264898033328603856920) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001528627387) (lf 9371954901322555981888) (lf 138001528627387) (lf 138001528627387)) (node (lf 136905372803301) (lf 76974940848136) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457321) (lf 8707745992987516633114) (lf 3457321) (lf 3457321))) (node (node (lf 125905692598437) (lf 1008916278163537948) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221944865) (lf 9372063014101892137072) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248952557) (lf 882780300064096264) (lf 17248952557) (lf 17248952557)) (node (lf 3309929) (lf 7231970443788607258660) (lf 3309929) (lf 3309929)))) (node (node (node (lf 110511187370119) (lf 116558836432926) (lf 8707908145663846449220) (lf 110511187370119)) (node (lf 103915728511141) (lf 8486457129393218813992) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510256153) (lf 10335182874) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658288700) (lf 8560280119092047478796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143619768329) (lf 117660629778496) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363464596172608782372) (lf 900825490267832366) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 128108474425541) (lf 16577495108) (lf 128108474425541) (lf 128108474425541)) (node (lf 141303419248833) (lf 1153029265336860686) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 105014166282395) (lf 8264852999531353325596) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860077) (lf 1135030264822464608) (lf 68723570860077) (lf 68723570860077)) (node (lf 893035) (lf 1062924286097997832) (lf 893035) (lf 893035)) (node (lf 3473717) (lf 8707908122574102265882) (lf 3473717) (lf 3473717))) (node (node (lf 11745435815) (lf 9298167905236374257692) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 846751504722788360) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056439) (lf 1062924286098653192) (lf 2056439) (lf 2056439)) (node (lf 3424627) (lf 140748495257636) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 11811930160) (lf 548871)) (node (lf 97318121824393) (lf 1008916278297755678) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276696404100) (lf 806232303625043980) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852564533) (lf 9445426597056309575692) (lf 7852564533) (lf 7852564533))) (node (node (lf 11544002701) (lf 102266124582956) (lf 1062970465587019868) (lf 11544002701)) (node (lf 61026049777679) (lf 9298239969427482083368) (lf 61026049777679) (lf 61026049777679)) (node (lf 139103322218653) (lf 846766893926080548) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634747966) (lf 1044919782924828686) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 837756402579759250) (lf 138552693194836) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1368215) (lf 7084387492795500675124) (lf 1368215) (lf 1368215)) (node (lf 61029942616103) (lf 15839158380) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260685) (lf 6051252716781923729434) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454617) (lf 8264916049926136627228) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 9150666041026793046100) (lf 106115557073053) (lf 106115557073053)) (node (lf 138554371768492) (lf 8707583853505326350344) (lf 138554371768492) (lf 138554371768492)) (node (lf 3260741) (lf 8117414157129253093408) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 1144050653250650179) (lf 9445615774628938547260) (lf 2483134469)) (node (lf 8560118009301034123400) (lf 900815594260381736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5704933395) (lf 1044933529236733964) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 738667311011233804) (lf 2023655) (lf 2023655))) (node (node (lf 14295474323) (lf 116559910174766) (lf 14295474323) (lf 14295474323)) (node (lf 11216124826914795126824) (lf 9298023798844391161900) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 70925010329693) (lf 1153011673150677028) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023743041) (lf 846766893925957646) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10805813403) (lf 139653278580836) (lf 10805813403) (lf 10805813403)) (node (lf 16711622837) (lf 9298113878533520130106) (lf 16711622837) (lf 16711622837)) (node (lf 62129454227497) (lf 1153049059969204328) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375389) (lf 792718203121172506) (lf 3375389) (lf 3375389))) (node (node (lf 55528894308389) (lf 9371729701549977747484) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341855) (lf 9372081019704308629600) (lf 8523341855) (lf 8523341855)) (node (lf 70926084202545) (lf 8560081958509419560968) (lf 70926084202545) (lf 70926084202545)) (node (lf 3162463) (lf 8707854082677108604960) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2617319431) (lf 123155772080156) (lf 127556503011396) (lf 2617319431)) (node (lf 7315365933) (lf 9298023796645367906344) (lf 7315365933) (lf 7315365933)) (node (lf 6376054867) (lf 120958292295694) (lf 6376054867) (lf 6376054867)) (node (lf 8523833403) (lf 882782499087351820) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080579607) (lf 105565599039546) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564880040) (lf 8486529189186280128556) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15369789603) (lf 12617932860) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002337) (lf 882808885621522446) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 121508719730829) (lf 1008916277895102488) (lf 121508719730829) (lf 121508719730829)) (node (lf 1126004373065261234) (lf 9372026958916594040896) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 136904835899561) (lf 630578722004631560) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244331) (lf 127553684439066) (lf 3244331) (lf 3244331))) (node (node (lf 125906229436549) (lf 1117002669220626460) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241712) (lf 806221308240166920) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141303419314353) (lf 120955406614536) (lf 141303419314353) (lf 141303419314353)) (node (lf 3260781) (lf 8707709969688055742500) (lf 3260781) (lf 3260781)))) (node (node (node (lf 110512261111941) (lf 136350046027806) (lf 14764720220) (lf 110512261111941)) (node (lf 130304812916909) (lf 9371900844932887904296) (lf 130304812916909) (lf 130304812916909)) (node (lf 6376104027) (lf 806234503990509600) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180221) (lf 1044912086343991308) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893321) (lf 131954281152576) (lf 10268893321) (lf 10268893321)) (node (lf 12685090997) (lf 1026930677881012270) (lf 12685090997) (lf 12685090997)) (node (lf 125909316706469) (lf 1044942872669356083) (lf 125909316706469) (lf 125909316706469)) (node (lf 9482761497348356702400) (lf 15838576654) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 104464343359642) (lf 6346436651858344083484) (lf 104464343359642) (lf 104464343359642)) (node (lf 35738221912093) (lf 1080990367828803686) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941613) (lf 6493947543058389352456) (lf 1941613) (lf 1941613)) (node (lf 3473719) (lf 1153006175593021466) (lf 3473719) (lf 3473719))) (node (node (lf 15503515811) (lf 9298185919634883772444) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 16577003528) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056419) (lf 1044909887723470856) (lf 2056419) (lf 2056419)) (node (lf 3408249) (lf 1062939679261442084) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 9518817198302440767492) (lf 3277185) (lf 140749300564016) (lf 9518817198302440767492)) (node (lf 97318121808009) (lf 9298113863140357341214) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 806241099718197260) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712114357) (lf 7231844329804901122060) (lf 16712114357) (lf 16712114357))) (node (node (lf 148437157003279) (lf 117659287601196) (lf 9445777921807710224476) (lf 148437157003279)) (node (lf 12752126127) (lf 900815594528817196) (lf 12752126127) (lf 12752126127)) (node (lf 138553499295900) (lf 882803944261713956) (lf 138553499295900) (lf 138553499295900)) (node (lf 1153061709118619838) (lf 738678302235164686) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 9371810779537410097204) (lf 1515577) (lf 1515577)) (node (lf 1108013067185963174) (lf 2023534) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211535) (lf 8117288053041151606810) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079192) (lf 9150359765465805717532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401632412) (lf 9372062998708729348180) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69826572574767) (lf 7231862342004387381256) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195211) (lf 846764698258341920) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122437) (lf 123155503644696) (lf 129754989428796) (lf 1122437)) (node (lf 1342130966160048162) (lf 9150368779262130241576) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1744981) (lf 98415686828044) (lf 1744981) (lf 1744981)) (node (lf 8658034793) (lf 96766418878476) (lf 8658034793) (lf 8658034793))) (node (node (lf 12147957893) (lf 131953073193006) (lf 12147957893) (lf 12147957893)) (node (lf 97318524526761) (lf 1035937877001551916) (lf 97318524526761) (lf 97318524526761)) (node (lf 70925010329633) (lf 1112496871911751728) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590849) (lf 90166262005774) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12684861595) (lf 139653412798566) (lf 12684861595) (lf 12684861595)) (node (lf 12416524441) (lf 9298239979323086733370) (lf 12416524441) (lf 12416524441)) (node (lf 13282196226605860028456) (lf 135805524623468) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3244321) (lf 8117414153830718210074) (lf 3244321) (lf 3244321))) (node (node (lf 88255274414891845003001860) (lf 8412553052910864777244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 9371981942711529554020) (lf 17114341567) (lf 17114341567)) (node (lf 70926084153393) (lf 103363220307976) (lf 70926084153393) (lf 70926084153393)) (node (lf 3391845) (lf 1044923081863004192) (lf 3391845) (lf 3391845)))) (node (node (node (lf 91269532549255) (lf 136349911810076) (lf 990899676470018116) (lf 91269532549255)) (node (lf 59926672416805) (lf 1026930677478359080) (lf 59926672416805) (lf 59926672416805)) (node (lf 16510541974) (lf 129754385448974) (lf 16510541974) (lf 16510541974)) (node (lf 139654890217658) (lf 9445615748240659480588) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 14429659287) (lf 125356808634426) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 9372080991117006307372) (lf 483379) (lf 483379)) (node (lf 59930162520133) (lf 990895280101228604) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358904001) (lf 1062952873400696846) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 52229017165851) (lf 8265096191712208519192) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 1008922878186094676) (lf 1548349) (lf 1548349)) (node (lf 136904835670185) (lf 738665108095483912) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440943) (lf 990876586725834778) (lf 3440943) (lf 3440943))) (node (node (lf 8412526037914533249156) (lf 9150539909450900865052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744829) (lf 693629117391912968) (lf 141300197744829) (lf 141300197744829)) (node (lf 1007733) (lf 9127706632) (lf 1007733) (lf 1007733)) (node (lf 3285391) (lf 882795693226885156) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900812293645844612) (lf 95668786282536) (lf 140752253354076) (lf 900812293645844612)) (node (lf 130303739076749) (lf 8486511172588747358248) (lf 130303739076749) (lf 130303739076749)) (node (lf 68725718605853) (lf 846764698862321696) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 8707908114877520871436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12416393353) (lf 14362935382) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759972) (lf 9150539919346505515054) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705812644005) (lf 1112518863486812228) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293443) (lf 1062970465587003406) (lf 3293443) (lf 3293443))) (node (node (lf 35736342749213) (lf 7822176177757792567324) (lf 35736342749213) (lf 35736342749213)) (node (lf 95507501207548606221221916) (lf 1144046260170244208) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13429788193594314408036) (lf 8117261021547782684680) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522875) (lf 90170691190816) (lf 3522875) (lf 3522875))) (node (node (lf 8486285992611741450374) (lf 9298194926834138529820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 98415418261512) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859763) (lf 9395355660) (lf 1859763) (lf 1859763)) (node (lf 3539321) (lf 9445777891021384646692) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204359) (lf 16643981379) (lf 990888682427482160) (lf 1204359)) (node (lf 101716705222793) (lf 9372080983420424912926) (lf 101716705222793) (lf 101716705222793)) (node (lf 876611) (lf 882803942651101196) (lf 876611) (lf 876611)) (node (lf 16443547861) (lf 8560009903114404757516) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237139) (lf 131952938975276) (lf 127550731649118) (lf 1237139)) (node (lf 26941189365801) (lf 9297969755648862617644) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332690001951) (lf 16577232932) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 10737680398) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 33537051025421) (lf 131956428636256) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543145) (lf 954873084648259642) (lf 4362543145) (lf 4362543145)) (node (lf 1908841) (lf 135805256138846) (lf 1908841) (lf 1908841)) (node (lf 3326223) (lf 6936714446720102334490) (lf 3326223) (lf 3326223))) (node (node (lf 319523) (lf 7084333436405832597532) (lf 319523) (lf 319523)) (node (lf 4362592315) (lf 8855464099248444571744) (lf 4362592315) (lf 4362592315)) (node (lf 13503584177088541573166) (lf 8560027915313891016712) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3342667) (lf 8560172043696106668064) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 8707854098070271393852) (lf 11074117765)) (node (lf 3288703013) (lf 7084360464600666636328) (lf 3288703013) (lf 3288703013)) (node (lf 121510330785989) (lf 98418102239246) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812360888) (lf 792710507613519884) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14295670941) (lf 102266661453876) (lf 14295670941) (lf 14295670941)) (node (lf 106114751766697) (lf 8486457131592242069548) (lf 106114751766697) (lf 106114751766697)) (node (lf 8657838113) (lf 1112510066051481648) (lf 8657838113) (lf 8657838113)) (node (lf 70926621089889) (lf 1153011673150554126) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 10805813389) (lf 138555109113976) (lf 10805813389) (lf 10805813389)) (node (lf 4094124059) (lf 1144024269400817728) (lf 4094124059) (lf 4094124059)) (node (lf 132506789404841) (lf 6051162634893771505672) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309861) (lf 107762474844186) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499043) (lf 9371783744745506291740) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819226783) (lf 9150666050922397696102) (lf 12819226783) (lf 12819226783)) (node (lf 13577380161132323209264) (lf 8707709954294892953608) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3424615) (lf 8117360116132747804708) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1188972292462395396) (lf 94568603549726) (lf 9445723865418042146884) (lf 1188972292462395396)) (node (lf 33538124849165) (lf 1135017068535447592) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120967255) (lf 140749501890574) (lf 8120967255) (lf 8120967255)) (node (lf 70926889361469) (lf 129751768203276) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14429708439) (lf 138550948364346) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 9297969756748374245422) (lf 1532083) (lf 1532083)) (node (lf 64328745918533) (lf 1062952878165819452) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304224686273) (lf 107758448312334) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 52228882915343) (lf 9150593950447406153752) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 1008923977697722454) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150634525732254580904) (lf 9126920200) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309873) (lf 9445723842328297963546) (lf 3309873) (lf 3309873))) (node (node (lf 3154452519) (lf 9371909845535072895004) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 738665113665699848) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056437) (lf 8707854069482969071624) (lf 2056437) (lf 2056437)) (node (lf 3441009) (lf 11006623780) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1155085) (lf 13423149096) (lf 17180917854) (lf 1155085)) (node (lf 1062952877965025420) (lf 8486529186987256873000) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 68725718556701) (lf 1112510064977739808) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 1152998479011627020) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 17044376608787) (lf 16107765872) (lf 17044376608787) (lf 17044376608787)) (node (lf 1515687) (lf 9371954891426951331886) (lf 1515687) (lf 1515687)) (node (lf 130307497435301) (lf 14764703795) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 7382745102) (lf 3178761) (lf 3178761))) (node (node (lf 10625756950164884652056) (lf 8855193845887406506012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187765) (lf 9150548947436481200212) (lf 106115557187765) (lf 106115557187765)) (node (lf 13429788193594314358828) (lf 693629116787933192) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375425) (lf 738678307201253408) (lf 3375425) (lf 3375425))) (node (node (lf 57727112224777) (lf 9298275991627431346204) (lf 57727112224777) (lf 57727112224777)) (node (lf 1459221260487139394) (lf 1112516660436992008) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8389599349) (lf 6936669403027247153164) (lf 8389599349) (lf 8389599349)) (node (lf 3391869) (lf 107763951239216) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 882802291370393648) (lf 548869)) (node (lf 89464347826477860678582280) (lf 8264916051025648255006) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125358554284229) (lf 98415686041612) (lf 125358554284229) (lf 125358554284229)) (node (lf 8389566549) (lf 8559982881516640485388) (lf 8389566549) (lf 8389566549))) (node (node (lf 94568470126724) (lf 138549740404776) (lf 140753327095916) (lf 94568470126724)) (node (lf 7449485359) (lf 9298194933431208296488) (lf 7449485359) (lf 7449485359)) (node (lf 12839492374438441811996) (lf 1153019921635999776) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872510601273245884) (lf 10334978062) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10404369013426366930962) (lf 125358553464916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564839) (lf 9298194936729743179822) (lf 1564839) (lf 1564839)) (node (lf 9003056068993060733092) (lf 15570722920) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178765) (lf 129749754937358) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454623) (lf 6862963500321660567580) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138605) (lf 8855473099850629562452) (lf 106115557138605) (lf 106115557138605)) (node (lf 138554573168868) (lf 87970057289736) (lf 138554573168868) (lf 138554573168868)) (node (lf 3178821) (lf 8707655924293503942688) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 1135039055815114819) (lf 8117450201319434911804) (lf 872488965)) (node (lf 8560118009301034123428) (lf 8486276985408123666472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1974497) (lf 1112510063635562508) (lf 1974497) (lf 1974497)) (node (lf 974951) (lf 7231862344203410636812) (lf 974951) (lf 974951))) (node (node (lf 12147957907) (lf 102266258800686) (lf 12147957907) (lf 12147957907)) (node (lf 62125695672361) (lf 7896071249239915102252) (lf 62125695672361) (lf 62125695672361)) (node (lf 12913288357932669026334) (lf 1062939679999754276) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70927023808609) (lf 87968312459278) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 51131384602653) (lf 131956697071716) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 8486457139288823463994) (lf 12953526453) (lf 12953526453)) (node (lf 62129454243881) (lf 127555362209896) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277083) (lf 7231916395095520575514) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 8855220867485170778140) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 9372026976508780085344) (lf 8523341883) (lf 8523341883)) (node (lf 62129856946225) (lf 96766150443016) (lf 62129856946225) (lf 62129856946225)) (node (lf 3277149) (lf 10738319392) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 13423050780) (lf 1062952873535307836) (lf 1105927)) (node (lf 3020201997) (lf 9297996775047603634216) (lf 3020201997) (lf 3020201997)) (node (lf 16443482325) (lf 1466382) (lf 16443482325) (lf 16443482325)) (node (lf 8523849851) (lf 846753703142064140) (lf 8523849851) (lf 8523849851))) (node (node (lf 954862087519223940) (lf 136351522422836) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8855301943827497320616) (lf 9371909854331165917228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 140752589652128) (lf 135801498091568) (lf 140752589652128) (lf 140752589652128)) (node (lf 116061638510494949099438144) (lf 1044931877552914446) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 12684861581) (lf 6420241640352802766872) (lf 12684861581) (lf 12684861581)) (node (lf 138001394393243) (lf 9371981922920320254016) (lf 138001394393243) (lf 138001394393243)) (node (lf 132506789388489) (lf 630578720930889736) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522857) (lf 882790196742488090) (lf 3522857) (lf 3522857))) (node (node (lf 125906229469349) (lf 1026930676673052700) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 9372081028500401651824) (lf 70922862567473) (lf 70922862567473)) (node (lf 141303419347121) (lf 8560172030501967134728) (lf 141303419347121) (lf 141303419347121)) (node (lf 3178861) (lf 103365099356196) (lf 3178861) (lf 3178861)))) (node (node (node (lf 110512261111943) (lf 117658348077086) (lf 9445777908613570691140) (lf 110512261111943)) (node (lf 97318390243469) (lf 8855392010868080934952) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120868889) (lf 1112510064575086618) (lf 8120868889) (lf 8120868889)) (node (lf 141304224768237) (lf 8707854071681992327180) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2214797321) (lf 123158187999296) (lf 2214797321) (lf 2214797321)) (node (lf 93091568025198314593337380) (lf 8412580084404233699374) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 128108474425509) (lf 1112510067393658948) (lf 128108474425509) (lf 128108474425509)) (node (lf 9482770506747171700960) (lf 14764703758) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 855771900802187414) (lf 8412426952121298173980) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860061) (lf 1035953272043389028) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449960547) (lf 74774172778504) (lf 7449960547) (lf 7449960547)) (node (lf 3359031) (lf 1044919783328120858) (lf 3359031) (lf 3359031))) (node (node (lf 11342766215) (lf 9371954881531346681884) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 882803942382665736) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023651) (lf 74774173433864) (lf 2023651) (lf 2023651)) (node (lf 3473779) (lf 8560280132286187012132) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 127555160834096) (lf 286739)) (node (lf 128104984289447) (lf 8412670147600688250910) (lf 128104984289447) (lf 128104984289447)) (node (lf 125358554259588) (lf 1112477078286237708) (lf 125358554259588) (lf 125358554259588)) (node (lf 16980582645) (lf 6051252709085342334988) (lf 16980582645) (lf 16980582645))) (node (node (lf 1215997190170861574) (lf 105564659515436) (lf 120953661800540) (lf 1215997190170861574)) (node (lf 91277957943850287122137102) (lf 9298275998224501112872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 139103053717661) (lf 846775147242684452) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138711704186634616894) (lf 1062934181702746126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86871888846994) (lf 139652204838996) (lf 86871888846994) (lf 86871888846994)) (node (lf 2023591) (lf 9297996781644673400884) (lf 2023591) (lf 2023591)) (node (lf 108203214782563847118798886) (lf 16577822828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293453) (lf 6493974574551758274586) (lf 3293453) (lf 3293453))) (node (node (lf 864779649745649816) (lf 8412490002516081475612) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084401006900703232156) (lf 9298239993616737894484) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1135039063399366828) (lf 720650714552205320) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3293509) (lf 846764697184600096) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 86871619387416) (lf 120958896275516) (lf 4630618117)) (node (lf 8560118009301034107016) (lf 7822203205952626606120) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14430150867) (lf 1112516660705427468) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 8560027917512914272268) (lf 2023639) (lf 2023639))) (node (node (lf 10537345157) (lf 123156980039726) (lf 10537345157) (lf 10537345157)) (node (lf 11216124835161333678124) (lf 954873083708735532) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332690051105) (lf 1153019921904435236) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023611969) (lf 882795691481792526) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 103914654638235) (lf 131956831289446) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526441) (lf 8486529196882861523002) (lf 12953526441) (lf 12953526441)) (node (lf 66527500738601) (lf 1153049056546578536) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522845) (lf 8707655920994969059354) (lf 3522845) (lf 3522845))) (node (node (lf 55528894341157) (lf 900822190524940316) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575611) (lf 8855473108646722584676) (lf 12953575611) (lf 12953575611)) (node (lf 70926084186217) (lf 8707655911099364409352) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277151) (lf 990879886334459936) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1543626759) (lf 125354795368476) (lf 129755526299716) (lf 1543626759)) (node (lf 7315234829) (lf 9371810772940340330536) (lf 7315234829) (lf 7315234829)) (node (lf 16510542034) (lf 127555362160654) (lf 16510542034) (lf 16510542034)) (node (lf 17114833147) (lf 8560172032700990390284) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080563219) (lf 13423296570) (lf 2080563219) (lf 2080563219)) (node (lf 1080969475564863656) (lf 9150611975841031946284) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15504007331) (lf 16577429564) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002305) (lf 12616957966) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302559) (lf 1080973871933161496) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 9298276011418640646208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474212521) (lf 9445363544462503018504) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260715) (lf 129752707727386) (lf 3260715) (lf 3260715))) (node (node (lf 6641602578041397330052) (lf 1135017067730141212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268019740704) (lf 1112466082901360648) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175145137) (lf 9127575560) (lf 16175145137) (lf 16175145137)) (node (lf 3309933) (lf 846766897281597476) (lf 3309933) (lf 3309933)))) (node (node (node (lf 110512261243017) (lf 138549069316126) (lf 127558113624156) (lf 110512261243017)) (node (lf 130304007577741) (lf 8265105207707556298792) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241869851) (lf 738678307805233184) (lf 6241869851) (lf 6241869851)) (node (lf 139105067049149) (lf 1062926485121908748) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88520954929289) (lf 136352327729216) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622757) (lf 1035937877135769646) (lf 12416622757) (lf 12416622757)) (node (lf 130307766132933) (lf 1044942877702815812) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162371) (lf 901134) (lf 3162371) (lf 3162371))) (node (node (lf 104464343359638) (lf 6420223628153316507676) (lf 104464343359638) (lf 104464343359638)) (node (lf 68723839311917) (lf 1117019164847833190) (lf 68723839311917) (lf 68723839311917)) (node (lf 68727060930661) (lf 6936669400828223897608) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 6493992592248802672672) (lf 3522871) (lf 3522871))) (node (node (lf 11745419399) (lf 9371972895929856196636) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 990866690986631176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056403) (lf 9445777875628221857800) (lf 2056403) (lf 2056403)) (node (lf 3424633) (lf 90167336222756) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 3309953) (lf 990888681353740336) (lf 1106053)) (node (lf 128104984289445) (lf 8855446048566051340318) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638012041) (lf 1112485874379390988) (lf 15638012041) (lf 15638012041)) (node (lf 16980549861) (lf 87970325725196) (lf 16980549861) (lf 16980549861))) (node (node (lf 1215997190170861574) (lf 123156845821996) (lf 1062970465721352284) (lf 1215997190170861574)) (node (lf 104465417232550) (lf 8412499018511429255212) (lf 104465417232550) (lf 104465417232550)) (node (lf 138553297895580) (lf 882795694904606756) (lf 138553297895580) (lf 138553297895580)) (node (lf 140754603131070) (lf 792721498568917006) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 18143888236557) (lf 139652339056726) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 9150449853951027707962) (lf 4362543157) (lf 4362543157)) (node (lf 1108013067185963174) (lf 17181335680) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244303) (lf 8560009910810986151962) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453062808) (lf 9297933718055750565916) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298010295745849426076) (lf 9372081013107238862932) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69826438324327) (lf 90169080578056) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244363) (lf 107762877497376) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 12617367612) (lf 11074084997)) (node (lf 1342130966965370924) (lf 9297942731852075089960) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5704933445) (lf 1153019920293822476) (lf 5704933445) (lf 5704933445)) (node (lf 8121032761) (lf 8117360102938608271372) (lf 8121032761) (lf 8121032761))) (node (node (lf 14295441541) (lf 136351119769646) (lf 14295441541) (lf 14295441541)) (node (lf 106114751783085) (lf 1080973873275338796) (lf 106114751783085) (lf 106114751783085)) (node (lf 8657838173) (lf 11811577904) (lf 8657838173) (lf 8657838173)) (node (lf 70926889525345) (lf 1044925280483049486) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 14832345243) (lf 136355548954736) (lf 14832345243) (lf 14832345243)) (node (lf 16711622825) (lf 9298276008120105762874) (lf 16711622825) (lf 16711622825)) (node (lf 136904835916005) (lf 1153051258992459884) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277089) (lf 8560136011600552755226) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414894044026257412) (lf 8855274910680699322396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 9150666049822886068324) (lf 12819325103) (lf 12819325103)) (node (lf 13577380161132323242088) (lf 8117414143935113560072) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457381) (lf 6936768495413189017636) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 8560280149878373056580) (lf 1122313)) (node (lf 33538393350157) (lf 1035937876733116456) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510272597) (lf 129750358917134) (lf 6510272597) (lf 6510272597)) (node (lf 2072701) (lf 120955675049996) (lf 2072701) (lf 2072701))) (node (node (lf 10671546515) (lf 126456320278586) (lf 10671546515) (lf 10671546515)) (node (lf 417827) (lf 6862999539014284247086) (lf 417827) (lf 417827)) (node (lf 59930430971973) (lf 1112510066856788028) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358772929) (lf 103361475477518) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 52229017165847) (lf 9150539907251877609496) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026805) (lf 1080980472224153684) (lf 35738222026805) (lf 35738222026805)) (node (lf 9150666052579048063176) (lf 792708304429236232) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178801) (lf 8560280126788628873242) (lf 3178801) (lf 3178801))) (node (node (lf 8412526040113556504708) (lf 9298113862040845713436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 1112473779482869768) (lf 106115691323553) (lf 106115691323553)) (node (lf 958563) (lf 140746616209416) (lf 958563) (lf 958563)) (node (lf 3309935) (lf 8707745998485074772004) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7379454317793297612932) (lf 98967321215016) (lf 15570108510) (lf 7379454317793297612932)) (node (lf 130304812884109) (lf 8855446054063609479208) (lf 130304812884109) (lf 130304812884109)) (node (lf 68725987057749) (lf 1112492472791433248) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527037) (lf 9445777877827245113356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715631349897) (lf 15034024032) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730989123072213014) (lf 8855446057362144362542) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 128108474179749) (lf 107764152909892) (lf 128108474179749) (lf 128108474179749)) (node (lf 3318163) (lf 1153042459476590606) (lf 3318163) (lf 3318163))) (node (node (lf 35736342749209) (lf 8264898035527627112476) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 1135043458961997944) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429734148749317144620) (lf 693629115714191368) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277117) (lf 8117306070738196004896) (lf 3277117) (lf 3277117))) (node (node (lf 1384489) (lf 9150666010240467468316) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 1044909887320383496) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1728691) (lf 1044912086343335948) (lf 1728691) (lf 1728691)) (node (lf 3187075) (lf 1153011673151160356) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1044931877553291312) (lf 1335431)) (node (lf 128105521225897) (lf 6420241649148895789096) (lf 128105521225897) (lf 128105521225897)) (node (lf 876635) (lf 1112496869495832588) (lf 876635) (lf 876635)) (node (lf 16443547829) (lf 8707583855704349605900) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269907) (lf 136350985551916) (lf 129749754937438) (lf 1269907)) (node (lf 62125695688749) (lf 7084387488397454164012) (lf 62125695688749) (lf 62125695688749)) (node (lf 69825498701855) (lf 990890335318802468) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841393) (lf 990879885126008846) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 51129237069837) (lf 136354475212896) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 963880283903017018) (lf 8120705081) (lf 8120705081)) (node (lf 62129454243941) (lf 129749620604979) (lf 62129454243941) (lf 62129454243941)) (node (lf 3358995) (lf 7231862351899992031258) (lf 3358995) (lf 3358995))) (node (node (lf 11208532131) (lf 900815593455075356) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 9150612004428334268512) (lf 4362592303) (lf 4362592303)) (node (lf 13503584177088541540398) (lf 8707601867903835865096) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3211609) (lf 8707745996286051516448) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221601413) (lf 86871887822876) (lf 990895279497248828) (lf 13221601413)) (node (lf 4094042157) (lf 9297969753449839362088) (lf 4094042157) (lf 4094042157)) (node (lf 14832804051) (lf 96765009592334) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315284664) (lf 7231970430594467725324) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 810733705035399300) (lf 105565196386356) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132503030833321) (lf 9150539918246993887276) (lf 132503030833321) (lf 132503030833321)) (node (lf 17248821469) (lf 135801497960496) (lf 17248821469) (lf 17248821469)) (node (lf 70926621089857) (lf 882802288551657486) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 12684894365) (lf 139654620758136) (lf 12684894365) (lf 12684894365)) (node (lf 8254873627) (lf 8855446067257749012544) (lf 8254873627) (lf 8254873627)) (node (lf 136904835915977) (lf 6493884492663606050824) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 8117450182627737239578) (lf 3326245) (lf 3326245))) (node (node (lf 125906229436579) (lf 900825489059872796) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 9298240003512342544486) (lf 17114325167) (lf 17114325167)) (node (lf 141303419347177) (lf 846751504118808584) (lf 141303419347177) (lf 141303419347177)) (node (lf 3457383) (lf 792723700679311396) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1188972293469052934) (lf 95668115193886) (lf 1044942872669569092) (lf 1188972293469052934)) (node (lf 59927477723173) (lf 1144024267790204968) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510272537) (lf 1112485875318915098) (lf 6510272537) (lf 6510272537)) (node (lf 68726792364093) (lf 9396142092) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 139650460008506) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 7084387489496965791790) (lf 1466531) (lf 1466531)) (node (lf 59930162274341) (lf 1112518862949941308) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224555201) (lf 1044942872669356046) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 52228882882575) (lf 6420178592157042720796) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504349) (lf 1080981571735781462) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150666052579047833768) (lf 990866690986328072) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326257) (lf 1044919782925385754) (lf 3326257) (lf 3326257))) (node (node (lf 6912548903) (lf 8412724189696705167388) (lf 6912548903) (lf 6912548903)) (node (lf 106115557105825) (lf 1112485874110955528) (lf 106115557105825) (lf 106115557105825)) (node (lf 2007267) (lf 990866692194926600) (lf 2007267) (lf 2007267)) (node (lf 3457393) (lf 127554355527716) (lf 3457393) (lf 3457393)))) (node (node (node (lf 147336437276676) (lf 125355600674856) (lf 129757942218856) (lf 147336437276676)) (node (lf 1062952877763625100) (lf 8855464068462118993960) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12839492374438441861204) (lf 1044923081459916832) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 738675003700232206) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 32437673631771) (lf 16644636792) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 8486529190285791756334) (lf 1515671) (lf 1515671)) (node (lf 134705543946405) (lf 14765416540) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211529) (lf 140746079059982) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516225564) (lf 9150341751067296202780) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472891) (lf 8412724220483030745172) (lf 139101174472891) (lf 139101174472891)) (node (lf 139104396091621) (lf 6051252706886319079432) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 7231916398394055458848) (lf 3408193) (lf 3408193))) (node (node (lf 57727649128457) (lf 9372062967922403770396) (lf 57727649128457) (lf 57727649128457)) (node (lf 1459212463387459588) (lf 1062947927477813256) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8121131109) (lf 7231817308207136849932) (lf 8121131109) (lf 8121131109)) (node (lf 3416479) (lf 8117450194722365145136) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p29339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c428fbc1ff00bd47d637f87098ff21c228f9c045081540b68138659205947c68f6807e8f4f1e9c3ea878ca38b471473181211c09471608e81291ea92a4e32f8578951f2a3c53d86a715251d268e28748a1db43b415751c98662472407c51ef806a01c28f6c7090ff21bfc8f5c0e700b5380e8f581230232049c70151eba3d604a40908df8a3d7386408e8f14a3d323cc47386a711dd479e25d8482869f0b741a751e5a34a05ea8f1c137092947861e282ae8f7b1fc43de475f8ef61d7a8efc2ef039d475e8eb8106a3bb007c0e951db803e073a8ecc6e51325475e0078238a3ab134c2bb47038faa1c0a8e9c02f09ae1bca8e8c4b90901473e0ff91cd81ce017a030c0e702f9017e030800100bd472e21c9154a3930c241f6510381a6440a8e3c043081d47163fb8786a3871e24399434d85ba0d32390c7210fee1cc28e0c03300e9447e317911ea37f0f140bf51bd848615e28ddc141092546e607180c0a36f00dc07b821900f546d63078684a36719441a6434b888e0d2a51fca4706ae28fa8bcd1790e9146c62568482a35f43a43e351ad81e201ca8d5c41323051dde3ea8776a353096412b8e5c8e231dec38851a7823a020a8d2c7d50e6d468e3ac82aea3431d243fb8756a33f1fe43d144538c5e114a8cec1270905466e04f810ea333009c0405197860617d428a5195828a065a8c9c02700b91c9e3ea8726a32300e403b50f383f643ca8c7d18501010b1613282c4a31b197c13181290af242cc041518b8af2462622887a887d30f6c1f48312a30f0b8416f8022a30b42cc2bc50f1804e07fc878475d8f621d728c1c043088a10223e7d0b30aed11463d887ce81b3036422847678c560eec3b346958c561a521a5c6510cfd0bd616e838105ea0d2c02081bd2303027c011517f8c8e189434f85950d1945be16e916ea2fb02448bdc05b0e271c4c8bcc7f70df945de17f82fb02e145d6024917381021c243fc86ff00b51e763ce8420a2e3130424a516f87720d2a8b6c3b507dd18fe314863ea2d70124040870b0e030174321c7e90e01154631483330aa2190a89fc6290c85201e89f8806a2d31c543e4c7f90f91433e31490cea2cf1dfc17451658672433a8b1c3b50daa0fd21a0c2d501fe0d028b0c2d50681457e17f82fb02cd45763be915b9012201a19bc629066e18f28acc47102ba040a8abd14f01011e263fc8788a2ab0fe48a8c02f22a201fa8a9c3f9010245461ff914f8e221dec3c8514d861a059a8a5d0bd01291d8e3f887628ee320243b8451783d2145a8a4c16d05d1451e1d983f4a28b079414c51398c2e44e2862c20305ee43143a0514389ea0752174c2d305d14506315864f0d2544fe40487eaa27744ec10347458fc21d123f7c7f10fdd44f630b8680a2771d143f087f2a27315fc33f416d8ec21fb20b4c169061205b289bc17d226b1c243c1c7f90e651be637c87829f573d5c73281171f551efe3f087bea26718a430a832d0c791dfe3bf87618ffe1d823b3c6530d291bee37d876705ed1d0e3f887428f7320243dc513183e214623efc7e10fbd44be2f88312a25b18ac1df8696a257194433e512985b60bd2893c247049238ea892cfc1049e388a14ac24f0aca15e2149c293060e0a52891c16502c60444343c2dd069a179418946838d0e1774341512185ba19441a8511f885e114288ec6290c22255a88dc6170d0a44662f68502a22f0b741a551158c524452530c6190d09142e3148a608a0b18b40f684cf0a290fde28285df0a150fce1fb82fb07e529265278a490d4e292a88ac3370c261902889cb45174e1afc5d5511185f60c1c115510f96922f0c3518bc4a21b05042228492a21718742805109866a08b209ec13d2209441e059910580760222881c331030a03e23e2c3e707b20c4a299c78f0a661bde37b87c4a20309d401e808aa1ff439487390fd8f961e2e3f4878aa1f700ec0a48088928b0ccc321479f94f218a44a2446b88d61e243fc879e928b25145318a788eab00fc205428f851e0bdc3aa87f10ed529be3148a6e94e300fc0454a6f866e190a3e0c5350f921fe43e0495d8bba17bc225495b84ce022a117c1e90a3108a611482fd045d255e19b864092ab25544ab895b08ae2572531c3390c85298619c864092b325645388a7908ae29a24acc95914de1164531495988ba118c530495592a6256422c895492a711742318952a1f307c487bc4cb0a2943d6308863aa1e700b412990f1810243be15690ed8e121fe43ac50eb8b624392874c7f70e91439e1fc84d700561002379c0810e161bcc3c58400a1cb135c2bb50e38e1a43863ea87a6a1bf0fe426f8400a1bb0fe426f80310801436e01481fd00b91d4637b8750a1b303c405f41b780620fe420081b721af1e3c39ec7b10e791d2e3fc874aa1ab0a2404950d3812642d685a874aa1a315ac1438234a19f183c31f50cd803e006c865c22100e91f8e3ff87e2a193169c2bb50c78aca15da862c8090ecd430e10a8074a1831d243fb8706a17f086c03a50bd8e0e42ee3fb8712a17303bc18950b78fee1c8285ac7f90e2942ce3e787b10e1d1cee3f4873aa16311dc3038664814b02940578022a15f18b40f48312977b07c428d4a85a15e2ef42968a84a15f147c2918a8aa15b147c5b850ab81aa1142854c21f041e0c4a853c31706ae0f320e1c4c90a1d06e60dc81c30045) (ReplayFast.packedGroup 6 0x8a980c15508e2040a97fc56b04694bf613481d28e4311bc0a981030e4205f28f6c04923d949ae237815324d6040a97dc0f5241148ee91d8714a16b42d404a52f9829e024297bc15909664bbc97ac17d25e7469438c52f18dfa42ec977c15901214bb62e18588a17b024485e807ea5d70ee43bd52e9865603e2973c0e724694b96963807ea5c7093c3f252e1895a11fa37ac7510de94b7e13a803d010d4b761298080a5b719c486752b18c2a4ac296cc10f02224b5e24a81650ef54b56277917ea5a700d4039432f865e089a968c15d01294b3e04f80bf037706ec0114621817e188406052cd89861252965c02f04a6136c964c081258f453c200521b8c6a486a962c0bf01824b0e3109128a58303c491952bf8b8e4af6338858aa5771bdc29a52b9848e49262b5819b24914ade120856b23321c443ce52b589a61002959d2510e260162958c32d0c7d4abe01081d2a55b13f48f940c9804e094c0fc91990e1e1c2c39e86430f16464c02f83ff0016038c21a81b105c6030e064801901854aae12981f9233247d48c952a984820202953c24701014a9611d8080a43f009c0fe927b243e464a951c24723314a7602e86ff0f631c2494e44e18f761ec427052a18082074c01080c0a53f0edc3bd529d8482466294dd1f523314a661239297a3321c1c94ad0bb23654a4e27e922ea5231ff4038528f8ce2161a3f8c70f0e0e1d4485d87f0a51b4304868528b84de29c2944c70701091efe02284fd081d1ede37686eb0ca7193c34c43bb8776194c34c479589c21edc3ca42f78f7e0bda943d0c104694a162e18506a50748dc3d0528188de041a85cc46d090103de07b90b8a4bf11b492f527f8f2249f6388807ea4f7136c20052798b8613c42c4527780561e2c92252758016023a133c03d04ce021a939c78b07fd49c6189926f81ae036c011526da1760242935c7270e320242934c493086a0ffa933c097216a08d2932c6590b6615f2931c01d00e549860cd8234a4bf12ac240525d8812496e30e8502a4530a149148715012548a63a58565050a48a43b650a7850a434c8535259800a0ffa92ad2550469495e9048070a4ab1d4c3ce5253807e0222928c04921a9493e1f58194a49b14b402e524b825a466a924c28b0469491e017924588720ffa921c46f0209204622085f88eeb1dd44085241883e120a856c12d215948fe27684ff0bf114de29b84cb0a0503be07787fca47b1f5c2cd5237a16e11bc91b8102a47711b43b65239a16e11bc083923780221c7a919c037246548d6024805aa4670854038520f87ae483a918c02700fd47be07891eea45f010c222840ea45b00bc1ff522b8aca1c7a914c0130469489e0248090a44b096c8cc51d381d603cc18951b38092465e1458092a2b3012404950ad813e0302853c565050a08da4a9c65307760d3240bc15d22b2205600480909013008405f47ff8ac60a242ce47fd841a087418947f980921c1c3fbd0bb01251fc6049800b04691fa63dd87b50cc91f9e14280928643009c19047e587f2474a379c3f90de51f8611e91268fab11a44a941c38c4e070a288c6270a21143e313850e87ff0fe41ff440387f2100a1fec3f907f910061fc84008c73188c31c468f8c4a1a3a346c6250d191f0e29090ac85cb0b4c17242e785a60b9a175c2d305d51e161ce90a68ef70b748d947758f0a1dd23a3c7850e8d1cbe3c2872e8bb31fc42ec46f18fe21bc23a9c77b0ea51cfe3bd873e8e571dec395471d8ef61c723b6c7f90ed900563fc80148e731fe439c47b78fc21eda3dac7ff0ff91ec63ff87b48ee71ffc3b9409b9012026a3d6c7b1102d1de63d887788f371f5440a47998fd21f0a38fc7f70e3d1bbe3fb86ee8f2f1fdc3d645d98fca17623cac7e70bb110863cc84208f271e5c210476d8f2a10823b5c79b08411c7e3c9842085ef1db417b46f18ed60bda04dc71f0135005637880148deb1bd400a46ef8dde00528bfc0390815459631491648aa31b842a84517875645fa218c62d0a2d036621880d8a26318b489850f78c5a43da531c62914c543d631490f4928b18a44a249578c52255a87cc62d21f108be316822e8d2718ac349435385ba0d4a1a8c2dd06a11a6631586988c8318a4320463d8c5218f231dc6290c751a5e3158696977b18b45de451b8c5a146a289c62d0a25145631685148a3318b428c41a585be0692855c62f2155113e317844e88ab18bc22a511d8bd6465a2a6c54d2239488e21a84928f5f1f543d752218c6a14d290fc7890dfd110e0228443243b13fc207521b8d162f1290cc635126d1f5e3d887d6a42f139427985f8a42b1a2c2ce5211822a4842909c141242303c40cb50c581e24312907c3e52411483602081d28de700bc13084df0de5482e37f871500b60244071814f0321482602880530625431690380c08643464c02d83212189481e00e8070a40b1004901d0fd0aed480601980888e0b1dec382407b844201e603c801700f547fe30b867e8fc7197c241476981ce12e40c141d985ee17643f1876883a3076400d81d0a3fb003c08351fb805e1bca8fcd1890af5088e1118312a36b1d44394476f85ee1e143b747378dd246d437547238ff21c8a381c7030e6d1e8e01080c48f071e0c3d14e438ac2157c265851a9c2709f40ec4dfd9f1a384c6fe811b1c853e367c68117024a3cd27c6cf8d023e)) (q (ReplayFast.packedGroup 6 0x19ec2c5543f801a024aa1ec78b0f2545b619986d322d950ee31a84b7123d50e6309850aa86f298c53780788f671c743d9410788de0cf408391b527010e361c683f2a6ab02549aa82aea86b04940415433855a0c7415754318336434296ec02d25b919e633c85f8a7b3012c9ec542f8266021aa15d251051250aaa16c7e728574d541565421807a50820a6c14d220950a60a39104a84f04cc8825425807a09c40455423878a049c3b4542184e2021a9c0c56b2701507e2908884a837506c0495239867a15ac91c541d81e201e28eec01723b9506e38d87d70b3950663a987d8a82f10a448f45138996144aa0ac03b0115504e237815302095046019808aa81f1bf48cbd0bb232d503609f8196a32b0f7c8ca540b82ca063a20dc41b00221074083833d0e5250263a88238820f0cf40908106a80f054c0bf873121760252a02c0a302c6043aa01c127237d500617881cea7ff04fc1f18398a7fb082c0cf81cea7f7438c04153f9842a0b3a175c31b05d54fde32f8563230914460ef84c90a214fd60ac8a9ea69b15949a653f38ac615a43ca44218aca093419e84210ed61c9c3a88107001e4e3a86fc03121be1e3c3a8845109be066c1248565036e4e3c2bd82e30676195c1cb408d84ee0232081c46f0236040a9f8c127095e11b43f1521f8092487a9f7c1f900b94fb612d8080a7d7054c93a5223822a488a9f4c3ff0f4e11fa9f3c48324fb49f43d553afa75e02129f2c11f23954f8e3d293e18f160ff29efd3af01054f7608e8816a7b700fc20753d9809a1bea3d1c0410f46075a9ebc02b25cd4f56101876505d54f4e1a68110a7a306ac7bd53cf822e4e32198c33107e14f3618482fb01f1212e42a884908b2212a8b9c049004e45ca9e5c85508c621329e4c02103a94f1e22987d4a78b0a2415653c382ba489a4e1c459138549b60fb805ea47f09740424b6f8912186433e4ab787821a5a378c6f11d5e3adc26b8eb88de31bc426d84df1e011bc677084d91dbd0c963118325019a1bc2556d23f14b701142074a5796de296c2928a56953f0124936805c953b2adc559852b15712a6e127824b20852a6654c8aad153a0d5c5524a9995322a7c1b08a9a95330d6c1b58a98a783034c0b853bf805e02028bdc04922f6024a9dec87f0a62249a9ddcc3900922f6a972c6750931205e85b90bb102d3ede0248d449c5f00bc9724b618a5223fa5aec26304c23eda4a8c9511ff609747e0495184ae094c7e6445d912e225422e889e929b38bc26f8e749297191c9bd86650f6a202a22fc94b08be253422e895088bf118422f8b6292972d744a5846916c14ee617c8640a663180c99853b78fde1f724f8c52913e14ed63b887fa96df14c42938b6ea2a700bc8a94b99809201725c1c041017d2df604e80be96f701548c3495589ae136464a47d592aa1f545bd845f08b62e0a5bdcb7d08ca2e623eac4670faa11845bd4a5594aa4ed45b4852f16e14ed6296853116d5295652c8a5b0a5629529d9c25b0b4e15e29d8c81502054ebe8718480a75b10e423f527584860a1415787590eae1d2c85d927526714eae15787590eae1c2485d80810002023a9d4c11f10994e9e06d80d300e54e960179368a747438424353a1806609ba8c2d18501094e7e1ef82caa73b1e9c24240f381e60f940cb539b88724e661ff87a709014e5e078803507ae0f7c1f292c5241202749485395804e01248ac80912326016c1d480cd053a0774190539381ea0bb617680bea7231c3c38d8081000202429c7c56504714e36017807ea7171a5c34982fb0bba18fa9c4c55512ad4e1e011918703d60c4a9c2c3ab0d194e0e00b801f03ad4e061438236a6ff1bac374860f12ad4d6601684d926b147ee1fc91faa6fb19348b0537b8c8e1a329bcd37914b6295c2908a54a6f34de4297852916cd4de65b7852316d546c623691b0a6ef00b41308080a6eb0f0434c53738cae162a4adc03d12b51d963a28764a6574cac8cd53718262124a9b7c03b0292021a408c44910214db6099919aa6d7009c9b4c12500fd49b693686fca6cf10849b2d0e108fd4d8e3148558a647497c2369322a59b19c4966443d887a17e29b0c3eb059d4d7e0a980908e7f1cfc3e8535d833606ca9adc02726b315dc9abd0b3010105d60ba82aea6ab42ec3ab5353850a42ec87490d500164ce286bd0d7080148161fc84d70b6248129a8c01d00ed4d3e0159244a14f090c853533f8c3e4cfa91ed23d0ed54d362d890fea6871c7c9a1534ba1ae06ca9a4c02b087247443d383fea68f07dc164476f8ede1fd29a2c03109be100a9a1c7a123a146e621a91b8a6830c340b7533f839644a297bc0e725ed4b5620a92d4a67b0a2404a533b850a08ca99cc565048608d299bc56504694cd608892eb021d4cce1ff87a7217112ee32c84bb090d4cc618d8638a65f053c913532d87860b32995c3b902214ca68699248a64f1ed4331426f84de022a992c28b24cd13a627484f90bf14c8e8708420a6431c543e490c8a63f42e4977931d8e3a1eaa98dc7d70e354bde02492f6a63313dc0ea51d188724742267c1ed099e069298bc4df21914c5621a9272a62700d4222922f0182031c30f80f522514c460a7919aa193158c86442238422088a987c4710e3d4c369638084a617116c0be50b9895e42e2984c137260f027c08853058dfe1c249185303837e) (ReplayFast.packedGroup 6 0x137caa0555f8f8e00148749336aabb1d2c99b40a38146008aaadc03109be0954901555985b60b7c0ea55578006040aaaac147010d554e16d82df0bc617d428081d4aaa300d4076809d0181553e10c820b0625553622385f8aa9704d4088554981a60c4aaa3c2ef1705478612c91e087270ee41c940e181da0274070466582aa54f22ecc5d90af220043325545a1ba1e3c3a895438aca092493055418ac6480aa9fc46f02421082a93c23f2a4d477e01b821923bd54f608c91beaa6f095422885652a6e54e2a9dc259152554e612190c6aa6f1d4439e935d05464982a99c46f2a6554d60c18783090d54ce08d8480aa63034c051810eaa5f0f2c25a817ea35f0a1c12191aeaa5b08fc08c833d270246d4a7e552b88a215ea252c15508e212928c5d3f10cbe462aa94c7c90eb1549e1e28119067a0abc8fe8756aa4b027c09a8b82a35f4bfc8d79316aa47137c12a8576aa430ecc1f642b387960acaa8fc127095e4fc43c191beaa3b048c0bf551b839a4c0a957c019255d546616d82df03ad545e10982ef03a1545603e8f8d9c063e32a89c925124e14944945511805e047ca8890e301095446237811f0905543e178813f2a1b0f7c1cc550baa1604740948f5aaa173cec08f903e9f5f3e540948faea29f02148a783fe9a2300bc08e833d1a2202127e7c24704963f3aa84c3e5043e0b3aa83c26d2a0b19ec2c7550384da510297fc19b25fd540609290b8a4db091c7bc47a385e21e8c0e880e324d953fe236856b0e3d53f62388155020953ee16d82dd072d53e617082dd022153de06b80d317053c367bb811f1e1953d621c9152a9e7134c2c64777810a1ddc1ba54f1826a4c42a76c09f026a53b2a77c09f29db010417880c6a9d707c48678558a9d3187c89453638bba17b428350d79186164446542d78722042c1cc42d38c5a4d8a0dac2d705a606d2377c6ef0df906d686b81b4a8db16a4345893a85a30b44622534b80624d2a91cc12124714fde13193f6a4d7046c93552cf80824b3a390c11b0e413e3e8a08f8ea16b0a2c85a4107847e041a9acc26126b151a601591ea8fff169c3ff50cb882e432a0b6c31b02d9504e08d9412a7271ac4a36441b8026106a9a6c2432699469e13191a696bb096c5ae527b806a4e4a93cc03124f50b66134927881370b6404d50cd882e433294fc3b3253d070e28f81c2a7fb00dc9fe5453874e514a288c5230a210bae30182eaa6fb0e9c9be5203a40610028b2c38b28d1332e36c9164996f00fc20440d98c5e0362168ccb705a2332c33d826d29cf17242c542d185a233f2a72c2f103a1538e2b58238a9c319ec2c654dd84da4bb2a04c93f11e61ad44a050c187be0b3a65bd0c1196d3446387856b2811332e665802f04960204387875129ba15ac68854df89a61622a6ec2d505ae092c11c54db87620cc436f858aa9af034c0b7533b82621252860c02f26764304954528187960aba63cc24122a5319633d94be9797169c2cd42d1a48e1e1c85b928118ca491c3c787512676027ca6b8035248e1e44388938d025204549d283f9005e0b6416b87870dde011c1688c79196e2f2c66580f107be04bc94894d982c6063aa6bd24707f200bc16c82d70f0e1bbc0248be8a9ab086c03c54d38f8e15eaa68c46d09494a0608f9280a81700d48d680f1025a03bc907940aa99f00d407890aca5030b6416a9280a8c300dca305457882e01ec2e7822128ae10aaa66c16507ae064aa00c04128014cee120933aa44748b4911938ca99717142c554c9807e021aa63c13723355316209917ea9871d4438d87e6a98316c42bb533b85aa0b5c99d531784aa4c5aa5fc13b092d04be097834302ca0432077d4bf00e603bc03a54bf80a6014407b87fd00f152f613b808aa35b00d48d654bb829e0a0c04b50c3806e430aa5cc63f296f177c308851b0ab50ce619c863ea96b00bc95454b382a605a443154b18e761d32a57c28322b152b621c925ea9571e1c3c890bb0e0a4e52a54c78924d1529e024920aa94b10e41279152a947029c01154a1a1520b3aa4fd2770e15527621a9152a9370124977549984761622a4bc1252395525612d87e4a5e3012497891eaa927184c31d405980b2002c0d9548f8822523a9a3c283268d524613f8890a91f13dc8f9548d89a6101aa45c4fd0b9209a42c45489882213bc205534ba696100295ad2b50b11521e2089182a90b10bc227548388da1c7aa40c5630b4615daa3fc043081151f60cd9324a8d70a4c455529f830a0cc21c2c385253d05b6a35816d266151ee04f810c9f1f1a5c3b383b507293c46788815d1f1d51e63248664a8ef1814324856f0cc50ba630682e89bfb380c6fe41c383c2164c0e15475864618e2a27c3a7289d1dbe066876ea8e7430499b547185e2075aa37c5c90b115166332945910014e263099388a8db17f42988638a8d7180c1735469864e519e30d9128a8cb1b6c19990cea8c71dc48b05461842a074aa2fc60f0c7551768ad937aa8b71654356864d270951663b182e8a8af0634167468f8c8e1a3aa03c11b280d47f687490b7046e08cc20f91fca16b42d492454558cea1252a29c64d0d1d4c160138049260a0172a28c4d31c5d513e326849f0d1d0cb630a832d0c815136196861522511dde3bb870ca8970a0c16654498ce209f2a23c5ed0a0151162e386730b15510e136858aa883))) (q (q (ReplayFast.packedGroup 6 0x37b2863c02f0ac655d42d287d1230a1c448cc9143098249a277bc24f05de00bc9ba939509ae10043c7879108a21c440428115218e40e409485651dee5634ae6c65722e1431e2d790c6a72b32347755375849e36e4939c02f07be099409f82f12a1a0e3c32b833b00821594ac684d303ae00840cc80c7047210d4939874ca593483c91951db808203c410a91db2465481e1db8298a2fb158c2d28574a29f158c2d185749feb01248be4db985de32341278db91fea47ea84ecdef213a42528a1cdbb0252376a84ec4c124253fd601784df09ae3fd47e580810cb61c3c22895751fe536e61278db923f511fe6f680f1032e12a42609093213a196421c846d08fd36e609f824f005e137c26b8ff522a6020421a870f08a23fcc2d285630af236e432c8fe69b73130424943e581e200d40cb83e5057a481c9624da385e257326afc0210036031a658c6ff0e2a4e52646c24f191932b62d286591271324616d82dd071d32366af851d05de0a6c0178db9191a4cb43798da3196232b49088ff6991b173c14d932d228632341ef86f3005e32442d28563229e3664aec865907fe43f42bc514fa3321c249ba4c91a9ea3faa646c51d0ada00bc341914f2592575c26f8d931922323490855d98872366285fc5e30c7e488a6dcc2ef1b72450c8a9843920e936e610b85cf08ea357c177856d217e450c341914f2bae4a5c6dc55d78b4a575a8a7d14f29ea40fa8a7d14f23321c2c3c5934f20e5453e017914f1bbd450ea4e91baa17f173c10b8417219a00dc85f842b236e01e4029818d059a0a641858e432562450c31f5269805e16942b18579230a1f2c08a878b24d1575e32d89389b7300bc6db8659087212dc1ff878d21c211fc2368db8abab4d3c81755d3882e5072ae6d587280152ee2d293f686ef04741bb4d5f849e357c177802f1de23ac426f92c91ddd357e12785cf05de52ec6af84c10856105cadc8d612282359c6b484b10d1616945d34d5f8b9e085c23a94bb265a357c6ac532d882e01ee078807a9abf00bc8a78d5e86ef0214387877923fa0cf4141932d06ed448e89194c6aaeb1694aba5541852a0cf43618376a977173c10b84751d9e173c10b847505de15b401794bb0f221c440428115023a04a477384c12376111c24a867f0ca253969848e86a97700bc1ff934f086a3b9c8ddc4c123754b262d29540a42302448cc447587be52ea1c2c4d325910bbeae68385049e0fac262802f24220bbc01784750101493e314862b0dd511d6385878b21ba3f7a177c4c50ba20fac017821527f20b3413294e52422564466d82ef01e20ef492742ef842a00dc01783f92b2233640788565248e48cc92b8475003e0bbaa72c3eb098a00bca72921189ae4842a72c4c5242641ba908c4010f221c449088084851b0994a72409180921c1c38590bb0c860244049828d00b54d5e0179356aba3065c0698192ab9f1744ae155cd870a0fecae5c5d10832570aae4c2652a1d1bc6378824f23f5571e21c8ef2870b0e142e684172b8519a634486e8870b0e1433495c688eb1e3c3c3879108a21c7c388857b08ea0212ae3c6f31b2d571614587f18fe20202ae1c4c508555686040870f0e0e1d4485d95a0870b093cae184c30b9a0e12ad0d5a10125570e12782170cd217341f584c508560b3c20b8265005e373421c83ff0f221c4404281291b6957060a78192ab2300bc8a7c4390252453aa5dc265059d4fde09493f6a783488c30b8560a44715842af84cb0a110a3606683a9051a0c828fec33d023a47f494446698b9a0fac26294bb0cd24dd4384878924454dd602486ff0e2a464c8ac81f7289519a6a5d85cd098a10ac1f586690476098413182cf042e1554ac88eac8cd31734a5d84c5070b10acadc81410cd217341f58193032e124c9ba86eb0aaa0b3416780a9077a0e1408893c0a9771734262842b07d652ec11d82cb059e1554adfc6eb2b771bb4329c3bf0ca552ee2e684c507d600bc04095bb0e0e1c2c02490bb0c86464c02d81f701c60b34a5d8194ab773b9cadd934eab7b07bc9c355bb87f21e1c7738eef0ac6520c774552f822e0554a9751e78cb2479aadcc02f0922125421a8115229d56de09d8494aa4b0bc4a92530b826e125a22bc457261556d69f9930eab67047408b8f92a5cb052c97250e58ac6168c87255b182821262ad7c1a100454a062d99280a1df43bc9f655ad828a12629f9c56727e50c9e1938312ab571e2c93c55a989a647eaad3c241112142fe01b90beab4b1e1c9a755a38f4e52b2ad0c00b266d567e050844aab3b0cf49c0559b801e495291ec56324790bbe26982eeab330a1c2b5819b24a9565e11180f700f156563b687d2ab27197c0908482ab2319d4376558f87620a42ac6c40121fa15eaac5c563290556260a794c6885f10bc85580beab0f00845c1558582364d262379348ab071b941f9558191da24ecabfc3b50d2d4e8e9d1878caafb055423884a6aaf70464a7ec33d29f955e63c4934e89a3068426851bd8aca46f2a93c2872a4d55de9a7903caaeb158c2bc557383aa00840635571878a0a1c11f82aeaadf031c01081d6aadb10e46ee530782664c1a270c4c909c2143a177c2ef03a955aea9b878eaa8f03d4aa35259a4aa1e1c92c4103800642dc08155698f1e11442be5567a1d24ce29a5c4df2695559626f84d71ef1558e1b5816caac3) (ReplayFast.packedGroup 6 0xef414c44218b9e08ec04790c11b1a0c8497d42c5811e0b149eb813f0842085c21653d7811e0b14210808f058a173c11d8217041e10b49e0c3df05960a6418483bd076e01540c7838f016a029c2c484e3034a008a210c5cf04763164860842c858b08ec75282c508413f9e1238fe6a72b08ec1fd910b153d4dfe04f840107fe134c21a858f02220e0e1c180c69e47091c7915375848e3fa29aec2471fc14d2e1238f249f9708547e552fb848e3dea62cc4f10519139e62c8c55022a045c0928e8f1dea108427394eea5c701c490782cea5430bc408b81251d1a3bcc16bd525298e19ec88182d6a4230ea40a852078f221c148f551fd848e36628fdc125048e170ca818eb29f97091c7e551e9848e3dc2396c7870f2242ec382872ca2d7091c6c94fcd811e3bde1238fcc9b43091c7564d9d805e0c840fb8b98858b0bc40208217039e067c09f82c507be329e903838e9947091c6ce4c49811e2a7e1238ff08fcb091c75b472d97324d1c8ac46ef848e367a216c2471d2903f62f4844a8137329c6518cb11b3d00561fc80490136017437f8789002a10b41ff40cf811e108204dc04900ba1bfc00a8a9f01fa033c095809b0e5910861238eb881fb012454f805d01fa1bba0a8c5c32a09023e12787e5049e023c0a885651ad242020a8c02f049e36840a8808f2066048c042870b0f160ffc21a870f08a2564477983f9189212fc2498ef9026e10847464da1852a023c7d14c45806a01d497d80788dd3354c16482cf07621f14198408f849e023c37480370442173c20b842b2196362403c80531c86332c6224d8fa56218fc30881d49a5f10041ff84d3086a4a82378c03521950546378808f042a0542378c6e9049e1bc48fd85651ad234ba378c56d07f61bc4374c08f049e15b41fd85cf082e088421580790dd231126c4c62d0c52157a622d1fb188a23f26bec135233535a601795c49aa70b6c16f81ce8ef30f8477b46f381da495a374cccb27810deea7b80f8836f10041ff84d3086a0dd20a8c24f2421023e9718151049e023c6b19153036e0de621c8dda836f00bc14a81511b16020438390b70e1e1d448a9843523f6134c0db83751b76048c1bd91b91af10dd6020826505e2052cab7408f849e354c047815124d2454a047c1b7042e173c0a8802f0de6021438787070e161d443bc90bb216e1e2c20084d3051a0dd404795a105160de49848d7d06f7054c8b5437986764e3c00592ef1bcd023e047828b1b7d0dd60208d5906ea4c246a894fd1ac10dd66ac833b12a64e3c0cc81d505c60dec1ba83791ad20f0c32b84bf0dd135ae19d93091aa1023e6ac8565046e4cdc19d800b2612023c0a98d6e8de706dc10b81510246045c90886f31add354e1278151052a00bc6a98da1010a1c2c3c583ff1b120a540a8802f010a1c2c3c5840109a61c3c3a88565036e085c6b5828b1b1d35ae11b833b1ad5362621c8d889ad70a349848d8323fa35aa6d0c29502a206dc10b8da11b1204a49088d829b430a540a881b7042e48446c1811d1ad61bce98494c707721deca4e930a836f4b8c0a8829b005e093c8f485650de6137c86e819b2a8a56343c78791269606dc3a8871103ba0c649c78085040e0e8c1b38649022e518c3a046f382a21594127802f0de63554145935c8de71bcc6d0535d8fe235528f4d1e902a34b8c0a8531583fa4d72975d0cf0c7e184c24b51b9a98e4c24975930a98933c0c7698db91e0931162b7890082a300bc12780810e16190c8a98435237247ec2699289262a0a6c01780810e16190c38390b70e1e1d448a986f301ce10e48f59175001631246228ee71d9e4cdc9c7815126af0ceca725315805e020438390bb052a3a7497fd1b31f4d46e6017824f010246e4385864327ae1bcc75851b98e0e42ec37982951d2a46cc7be432785b60c9a1d4c4d308021e443829468864300bc14682f12802134c010840117061e440718705246906760738ff482a346e419e83a902a24e3c005819d06414a2613287a2a2170104178828d280200840d0910b018d139e1469309087e111c2739273868e17e2934c4391b994846ad4828ca3d30a543798d7ea37304748b5c33d271e003c080416d8d3a05b21bdc65b07920dea8a1c68923d21aa4357891e891f123c34250c789be550ca58935ca18b1edc9bf89570bba1a62856c56309ae168c90150a5a9fe04a4944509da90656927b3d4ff2b491d263a492fe9def085c2e682ce9bdf0fac2e882ca9bdb195cadc442188e204742104db98cb655d2162c3df058934c69ab85769a5f137c26b8ff2991b46642b18c8c9a571964aba4c8d89be1f3a5fec01f003601ca242d0e109092fe6ab484008f4f024403f42ef97fa2fe418942959b723234177824f1dee1f9414a447f842a47749604295a3f649cc0d3829b005e0a5481c90a51a6234b46958d2f242237bc960920f2b22427214ac4d3052a195c32d865920760dde0a09170852b00bc14a8115028204b4042870f08a21de4aba904521263d9caa09510852b00bc02091b92286431c8228d291a4e0a546f68215218a4b0421a920f07fe1e9c23f4295808200bc8cc917522a61c3c071843508a242b406182951ece07042d08376a18f01040179575218e45ac3e551b9808200bc010801f2582431c6f691752372454a8b5c215262a43128a1c02f03a651840fb90c722d6)) (q (ReplayFast.packedGroup 6 0xea621a91bb2b8d0d0e09f83df032d0c8632e91b0858f4c24a6383b92a0e1dec2c34199802a454c21c8ee7033a170c017801501021c2c3c5840109a61c3c3a89507058e0c846ac81990686359a0ccc19903363554020821725f90d0e6888d6b29c50c8601780810e161e2c20084d32a0e190c387875123d6002c7678eef1a224d5ca7142c7802a454c21a91bb1d39067600a819d011e0b1c83f42d781e24b249cb42c7844200d42e78417219601e402980f5041a53d40479070851b0ebc166420d8856362425f94b91c8506c62b58d68833b00540a8819d011e374a0cec08f005e45d48cc870b22a61e2c0ce80e71f49067621a808f23764d3c8384151811e3bb204dc19b21820f7c0fb82cb03620a0c171823306760e3a02ec03501e24b8a00ac24b00ba40cc04d85c900ba00540b9823b02a2088420b82c9059e01e4a6d842a82a3026c02e80151d9e0b648b5802f1f9e039c145917a8137017400a823b011e337c76a8cdd2086173c04d8dbd04421e9a04dc02f009247c408b81251e7240f4a63814f0339017611d80150136172402e815129be38ba0a8c23b051a17240928151042a0bc416482cf27fa0832146c5c9006a088486582c9059e014c106c3d10531026e02e823b011e0fec04d82471fe20854885828d019f0454a28409b8442173c20b90cd059e3624a0083d107ba0f8485f8c4480bb005401783f90536017404d85c905a2033c10691511c5e01fc21a84d30e16541c32182c725120de2163cca3005e4c140d58ca101223fca106c23b005e045408b812502a20104178820d0f221c146ce8d7905ae376a106c40126fe134ca838f5682a3540c7f340cf8136017400a823b005e0fe46b180cf22a238bc03f843509a61c2c32182470f463ada067c23b25421f9204dc05d002a023c0178deb1e02026c0fb93f52135026e047809b260a38bc0d584d3051a3fc204dc23b011e04541908a9e80bb005411d83f90b9e01740fb8217019e026c0a8823b005e31245cc93050dfa045408b812521763c8c997919a8137085c04d40cf80ba085c04786ef002a01740fb8217019e023c98284e70e5901762e7801504760fe402e8c5909ea08340a8c2c722a238bc2698151048e5762163c1252a0647f2106c015005e01248f8802f047631242e78125022e012462c823b005e3c8c1d4809f0b1e552c339834306fe0b1c14c82fd04193126024921089eb316404dd1fb047638bc2698151048e472c759405d802a08ec047805d013601041788d5328020a3401084cd09a613d47178115022e049419080c71af63774600843f24e64c2204dc08f0dde023c00a805d005e139c3968e2f00fe4c1438481ab01351cb6047812526e9139e024802f0e5a139c08b91f08e5b531c0a7802f0339139e02491eb0dfa42ec9778f6080bb023c0178d6509ce38bc03f84d30e160a343218eb90356473200ac23b011e005402e872d1f2231dc63982210b9e1e9e20b82c9059e0ec4622472d806a08ec07894572086336c66c85c91f964b8a1bac09f035304b405f405d802a0dd402e8f91042e47a202ec1f70476023c017872d1b763b4c82180490b9201740d486ff2af240ea396c23b005e173c10b8ecf22d606a439695d486eb0054017829b06ea360c74c8c7118ea1e9c08a8e2f260a01fc0d580911f291e9e00a8e9918ea31c411d802f23d2069c7ca828b22f632c4071842d8f1234ba1bac23b011e00bc1ba8dbb1da6410c2e4872d25690dd611d85cf2a120b2416783d707d60dd421684f1041910b62e7808f005e3b546de81a90e5a55da1bac23b0b9e0b3c1f583d705920a0ca84802f1f9a368410684d308021e1c85d91591b6908362c794eb053106a601791bb086a1cb41ff4015811e00540d48375042a08343d3813f08591e9e1ba8215035249b2216c23b01e20f7c0c78c490b9210b4165437584761e9c09f83748f4f00d40d4823b190232147d985c905920b3c1e883dd24ae03b4936831303d650021bac0f107be430403c82c58852065a0d4c03504760884a2b85cf082e433486582cf1b1250041e883dd2412091c6364015858a005408a813f1b163a8c9828e2f03ee134c0d5828d1ef10056162801503520b1411d802f06ea07dc3d38d8b17321bf485d91b31f691e9e2e483df059607943d382f1194d1e9e2e483df08430b2c0f2911105310dd62e4823b2182362c190926c8353172411d8ea3189e31441ef90c1059607943f282f12a1e0e3c33683b706a6474ca924015858a08ec04783fb1bd63c0400a93051c5e07dc0d5910b1fe10056047802f084207dc5cc86ff0f1210041ff934f09a610d484883751fe206a400a4421811e4e52162c2c5084232a408a813f18de085c3d34c6f8b9e08ec62c90c10f4f0b4414d8247005e35fc63787a71ef932a621082c50b9e08ec97d82171952083c10b85cf27814bee21082c50b9e08ec62c90c11953091c168802f1afe31bca4c84d329561002210c2c5011e108408a813f1b1a4c1471781f709a606ac1468f7a88430b142e7808f08424f440fb8217260a1bba210d3d70476023c21082172696027c97d83df025e3244a3182471951518e10790a923a653629a5c08f2696047c9ba4f199f5a047c78c442188420b129e8c23b011e43046c68321260a4f4471753d7858a173c0478421042e083c11d92fb07be13041658193085b) (ReplayFast.packedGroup 6 0x30c27bec2871ef93e4e34c86e69f1b01a4031802299a7341c0fd8c9a98c30b74092811719a64c246304f7d850a316a75bc04504e63ada7bcc2dd05b63ce645f88cd06c223c2791c4df11f13c3601f91868e5b09843964da18296368277bc24b03613b5613489749d6f0b7c16d84fd03ad36f616f82db263136ee90f801492eb08544ba4db985be0b8402180229b4319eca7d4c8f848e092c6474d9d86ae459c3c24d6b827653e26b4c24b2149004608b80109acf1cc40be4d658f8e1e842bb848109a610d42064011a16e4c3c0089300868f027c1a3954a98b3049c62c4d638b46463269ac2631b7134be38690e10972121a688c22f0a26337e28281d299bb045c79f48099012500252bc03b14ad32c6321946899530f9c1664ca7849a4cda651c79b0f99205640a870a994319ec37e4c918cae121a3bcc2650ef132168a08b749903027caa54c7588de046c8f34c73a9061f1a638c65922f931be191820298b3197c2434c499aa609a4aa94c0b8266494a39fc73f0aed3026929803500e602cc65b4c01805a48fa5f6c7c70aed20de230883696db09241278e26953f13643d340d581aa115252cc26304c23f1252bc26b2aa904068da8100944b00c412490c693a7302c604831292eb00dc6a948e1848a390240ac78b08051f9672281191c391e9e5668a250a522b3a3d1c1251e191dee08b8f5a8e93122c062473d9a6634d4189472d848e329237ec02f0f1253cc200467996ae253c2338b708cdf1d2493c466b8cf656da2f4c6752b6d13d6337867889cf179489741b7849e06da271c13f05e20e3a223c43f014203020a8c2f102a10b1652b8b7116da14a452c415180820b1202ec05d088e054223fc101020a003c20f8238888f023c0d89084885b10b408e81291eb110b679c811f20790deea4f8084836f092c77b409b92ea274c29489d480bb017427180410476005428e808f013608540db8e2f09a651848ee81d10342067c03885150162084e420852310a106de020823b042a354c1fd8115088e56cc216824b19be3ce498494c707720d342ee85ed0a02545ca3091dd033e0c4c0769232813701742718151002a084c28e823b036e023c04d802f00fe1c2c321808f049601248f58f928427005428e823b02a2138c02e81b7011e0dec109842d885a048c0948fac885b3e4c092903c86f736340918dbc8427023c02e95b3022a138c0a8823b005e092c0248f931e724c24a6383b9208205bc9fa92ef01a607dc2168714836f023c01783f9036e084c717807f22a2134c38584350c864a24ab6421385e20104047802f022a084c6ce86ff0f120b1620083ff09a610d4ab742139b1a04946ee41b785e2023c01783fb029606dc885879103ee084c3888705173201fc6c681171af6531c1bd952480bb138c020823b002a14741fd84e701e2085423f91db1aa601e426982f31c5e140408a85e700ba0b5c16244e7802a08ec0a884e309ea139c2f4823b09ea023c12591cb207917a604785e91bba04a46de45e9811e092c024903d2aee047c3c38f3921764be492544e7802a0544271823b09ea023c04d8141047613d4047802f07f6012427384d308021e24260920a89cf08ec28e95170982139c2e8913f0496168482390390ad618d414588b728360aec8a144f58a3a0fec09f83df2a1e0bc4223910b19220e3c104865109ea01041fd85e9004202840eb86170a0219f422585e7098a37bc33580c28bd302fc0638619089619f42f484c51bde19ae8e983bd032513d609f83df05e20e3c648808f005e06dc3c887051b3a30042608193232a0ee48e944e3811e4d72223c21522150f962e182c925da162c2718ccb177a157a1d4d38703de0c4a1c2c24b1b410b1e125916a833b0bf43d340cf8b1e033c24a419991220b04470409b849636f200ac02f002a067404d8199070a0f941d485c92a0e0b1c01780810e0e42dc7a6903320ee3e8c08b94fc87530ea41f2d153087241ba1d4c5c92a0e0504260858904d20f921bcc0090201066600a802f070a026c0cc80150752454c39683788753026c0cc819d002a0fec2e484e7058e541c01780810e0e42ec3f283a88137067400a802f00fa170c04d803509e9026e0ce8199002a00bc3bd809b070a170c017808122a61c3c2c4875104d210e437e409b802a00bc1c28015033a06643bd809b0b86541c16383a9805e020438390bb216e1e8c6da8d730752361a04dc5c3005e111c54f84010f1e1e4439e87510e22021440a84f1022a00bc3358d9704da026a40ac44710292a7e22384d3102b5374335c02f24d236d46e78dcd07fe04a4ad144478b8600bc8dd8141086a111c21f950307fe45c43c8866b0e2202143d182c729f2138c5f685f88f4736d408e8d728ef7066400a802f22ea4664383877b0f451f9602492ff25de46cc83d47a785f60a623d1d0bb01ce4bfa3bdd153086a46ec396d1990e161e2c38390bb269e46cc83946fd9bbe4ae46cc46ef813e04b408843a9867a054c40a8100833300540ce8199075200d4017807d0b8613d61108417219601ec03c842b1b1200740298e4301ea332c10685870b16131c269826d0dc61004166879105321c441db83bd010a044c7c644e789820f7620c842a8333066400a83a9a2a6067401780810e0e42dc385878b0802134c1d48ea32b8e1724a8382c71da63a3409194fd1df1)))) (q (q (q (ReplayFast.packedGroup 6 0x16f43fa86f90e8a1fac311808b14ae05dc49985930b2222e44a082b512a6221c46e81df05aa1e141ce86fb040e23241e780e5276d05de14d80990a3a173c49c803b0112116c49e81e10fe61f7c2de87f50df2509c0458a5712b6083c45c82b5015623743c2839d11920f3c058883b02ee0f32107c3c312720a6c1418595059a2504107821f12a6146c46e85df0f0a458204cc45b127a00ec045829b1202109449c8099110e0ad415e88b911e20c7c35f850f0a5614944958933099610c2287c939014a08bc49941e18c724cc430088c9017a2432052c1e10b26143a04cc901084a24e422d893d00760224a13808b21f6295c4ad829b027a0c8c29880a51266077c04c82b71172164c28785378d361af426389208a1f16f43ee87bd0fde143c2eb86388133295c01d9427120210940fb80ab11ba04f44ad826f0116022422d893d014a24cc49c85311fbe0c8c40f823b21f60a6c47882cd0d7e0a0c04c43cda76a21ba04cc19b01323c5c7ab8f371eca3d7c99b93f1051b43843a74099873a0b5419e9035079a15943c0877d0e860262055d117076e0a32052c537099e0c8c0fb86231272146418682fd060e07cc0f89117014a008c45c82cd11ba20ec05583a307e2059c16a88c90d3621bc3b7917c8a6f076c28c445b9202256c52b944d11920a6c22d854b27aa1834495445b92b6295ca2688c90076022c137829b027a116c44382bf056a0af49c48939117223c418b85371266164c2a6892b27b6147c0e187bb0f721d843ed82e90b7a16ec1e495651f3914de21885df12ad116e22d8537125614b429189391266174429d453787ee184429b92fb12661744293893888b751344648fdf035a24ac1fb8611080a142c48680c51076036422d8914a7ab14742aa854b0a7e221c4958933063206b40ef93d4a7af17442e7913ea76f02c441d53b5a84e04f40b45161a2522322395c30705f60892390c7cb21911c0e39587aa8007046c3908153000605f438192e6a29307f49825137822e205c38393cea24f055408b9137279d449622291ba961f0ecc1f748158492492237ac2611029080e9db85bc8133189c0ef8203040e1bec014926103364f6404c86f4961b19243318acba76a4582563c5ed0bde114c186851a958b0ca4a334a0985b60ca4189437186e20d945864a078c0645249984a05a24e44921b4c369158a281c2508aca86d30da4502849b14110da624e849f158d0d661ac836f06d22c3a0dbd035036e092471253d185fa0c3407c53c183f207fc7ef53b389be3f7a7fdc24b1ff52d2e3448b4aa34308f4a18433386664682995c09f265531860918c609b7b01146de40e180a203829c9c3232725447e06e911ea453090c914524d8c861e2c9268400a3a312e49ef410382a612e421c846f23a24e6408187a0a74b027c995916aa72b04549cc51eda3da4daa5e5c563179549ae08f8153246e1c1c9b48001000649aa7fdc24f04823fea9bfc0010fcd4d7601493eea6af17cc281534b84aa06ca7e5c5ab1f954c7e01f9488a6334944abc8714a6270f2c81c50f38ac64eca2dac5ab051243ca159c5b5056534be21c81251a5e4e92980c70f25ff1d4495c52fd84c216942b190bea5f743d4a4991c6a5f31c4c8fb520b80920ffc3c4920aa5df172402e51e5a3ca1c6296bc24f2b894b2631a9038a4c704c426094c725ae4c22834c4170b96570a804c01924c52cf65a58b4f16792abe5578ab908b22ac2801c89d114215bc44c418f81e204fc0c745af8b5e419483485b5200916be96490030b5e4022971c63516e14b262d985b120cd4ad60948c00a54300b4040528984ae5642936c43918f12d7600c801d00e925465ae89508037007c00d8074a21f094c12d8fe8969f49b45a7910ea4ff2d2ca044b4fa4da49fa5a5cb4f221e49b45a54b4f8d4a1ab434f8b4ea4ff1ae45e4526d8d7e1aa49364b4b8d4a1a745a5526d8d6a2f1a40ac02f10292536936894c902b20540425273805e49fc201526d89ae136c718408d828e0232658ccb10e2d49a609b8492a4835404092931f0f56000491fc71126d148ce01c809f026e11149898383870652fa908c4d327b5481e12d82852b4147f685d90d4886717e4220843281231c1c85d9251012147ee395879ca3e3158c2d3953aa3d3169c8f051e7a69e00ac0249206a3b700cca5e4139827250828ebc0830e1e1c3422890e10af749042bd43838296027c1c19308a36308f4acc51a18dc2151431e517d8a624cc23b2c6b52ac50b9e1738765040914ee29d863b227e177c17e8514a2d7027caa380fd22d600dc904917d01da0c4c0cf8022a2fb027c4ae952527a503f62ed80fca2d717dc2f1844a98c7047c6314b4589fa53124f0c9fb13ee1a9c4f046c3968a1b0c5a086ad17551b0e35586c316a12d1635f86bd0d4a2d128b3c04128e1454661284ab185144be34e88f0a1b3557438a50c7849e06c285fc659231d42de31a8e44a14b047c03f509b8092054c93580031fe91d4e309863e8e571cac3a991d6835300d416d82e101e206a2823c5e30bee0b6c170844b018d410e00290d0a08300d486c503d827e0b7416d83df04da0e3a7f9c67b2b59075616f82db008207527f8c2df05b600f413a81ce8287050c0464fe7848206c27e7c24119813f36292853111013f2e86882871f6b46841564fad91f616444814f958482) (ReplayFast.packedGroup 6 0x46d49c742eb843e0264172865f21f6509c7a442e5827a00ec13790fb284e022c11d8089022a026410f810512b60b92174c56b26490b9611d82e503363f82172c2e905d60b940a98efa85d73d840ac8e8e85d33d3c19e82e5211a3fb484f8efb248646d492442e5867a55ec394875129c64212082cfa512b6197c7bb8f150aca066c19e8fa9047211c43a78727020a057474f421f94ae04f47c590fb14ae40bc52b803b011204541379035284e026410f8f330cb240e4818815520660b946da92f71d9d0b9652b895b1f8e00ec0cd826f206a15946678ccd0ba2022c11d82212196105c6228ecf008e0f64a259266843f295ca138f33043e00ec52b90fb205e09bc81a8089022a022c11d903102aa159491b85650f8e15dc2d19036843f00ec1378a5712b6087c01d826f14ae40d44ad82e509be3f1a172ca57204a295c2698755082240ca15acf9109b23dc210fd03509b23f1a107c33d1e85080e2ee9118838713340d241ada33e1f242bd417780524c52072c4850f99034621c93e3090d033650d8a0b0b2a2872055c5271501029605280ab14fe148454140ab8a5e14a45d740a58a6214942958a7c8133509c01d808b21f6295c137895b053604f404c868322421a6c2e880ab014a0344342864f019a24dc49d86d9123a23640b4886b093e513481883571189033614d86830d36034434285d1047605dc15a80cc81a3185c30782e911b624a418b82e4819b1a0c2f6864f01a206b432786450bda03341ce839f114d033634d80e5019a24fc45d88df0db2164c1ab842b0aaa4112072c20301ca22dc0e188b2840724fc49a81c38a8210c20d6c6830d36147488d84310386147c46b88b3035a24d20e1c8d5116224b40d6c78522ba516a068c64f0c8a2b14341869b114a080c465839f270a0344406851d0f7a08bc88d88c3038623020bbc3c30d06174434d829b059a083c17486850bda06b41ce8177289a21dc10f8bbd0a4e230a0bbc177118d0ba6307861b118d083e341869b062e083c34286170c1e236c49482e58f0a0d5c3bf82e8841f0c5c14186830d3606b43c283570f0240d43b182e905ca066c99b856521d2534a0d6c64f0c8a17b434d887911be0e845de88d70a4e03362c880d0814b02ac1e190fb14ae00ec13786830ba21a6ca13912112b60a6c31880a5059a083c18480cd10f245f43f6876105d606b446a911b0c2e1a142f68509177a10442af4309a242083c18f8309073a0e8445e88df0c36193c34243098d061a6c0bb88770a62087c34285fb0bbe18e43f987df0b7a194c5de90d6843f17b4322864f119603445de85911185083e341869b11b203344628177833a519a066c31f01990296055831f21f6295c01d826f0d06174434d94272242256c14d8ac5014a236406688c4814b256c52b8ac501560c7c87d803b04de1a0c34d942722420a6c052851d0a56446c46a88c1019b180c6ce40a592b6295c562803b01160ad4055831f21f609bc34185d10d36509c890829b019a05dc366864f08561a142a185fb0c721fd437c820f0f0a229405288c2841f229c05288d682ef0c7c0bb8203140e0d5c46f8595114d080e4528595119505de2de87dd0fb61fbc8ad8639266217544529385119503364ad8a57158a02ac1e190fb007609bc34185d10c620c7c34d829b2236033437581770b7a1f743f78639266217fc4604177845e108c7d640cd8c620f0c34186cd0c9e10ac53086850bc21edc184911108a601bc3ea40aba1f6295c01d826f0d06174434d94272242022c4ad829b01560ad415e8ac5115223b446688bf019a23bc18d8177266202943f988eb0fbe16f42ca88f30d9a10ac2a1822e82ef1474295911b11d103361d188ed0d061a6c36586d911e610ac32685950aaa034488d822f11d2147c47540aba1f6295c01d826f0d061744a1391210116256c06680ab062a0c8c18c9467118e1b6c45f40cd8d061a6c14d887b110621e436782b70db6222443a8885074e19342ca80d10a3a14ac88d887e815743ec52b803b04de1a0c2e8869b284e4484044895b053604f405588ed119a0b3406688ef0a6205dc3f5915b04061b34add420391da1a6c47983a70c9a03442c888eb099e514c0f088e5094205a443041e181b2008c06f845482ef14c48be8639117e180405e88e2819b23b4341869b0d961b6447988e70e6e17b40b48bbd10c223aca2785270b220332055d0fb14ae00ec13786830ba21a6ca1391210116256c09e86cf056e1b7c8b286db07ce05a4055893710da24fc45b891f0b2a127c77e8f6302a63ec2055d427027a05a405588a7116a217c45788a51176513c403917c81570a6c05588df11b222f42ca8531040645f2055c1dd284e04f40b4829b05aa0e8c055891d10d624eca27880d064a118c41c9107121502ae1d182d503ba14c4055864d01cb1654068c68d019b16f4065c7df101d02ae298862310e2232c8be87eb0fe61bec3a280cb019a081c41e805701f1026601d808b21f604f422d893d0132173c49c80d10a6e02aa068c31f064623c415e8886815702642e789390a3a116c49e862300760224a13808b14ae0a6c09e81e10fd61fcc3ef85bd01ca23c415b82bd1172221c05580a50b2a077446e893312820b541d183b50df6032c0b5886f01a21a64563891481cb0a6c04c851d0b9e24e401d808908b624f40f087f30fbe)) (q (ReplayFast.packedGroup 6 0x196c82c46d993f227f43528a008dab278436a86b70d3e279a36ac9fd0d7a2792329c9c1139e11dc4e24519867a1462308c32b2252184410a80f88c23026c3088d891a15184616d83d9188a4ba22e3c33d0a4f054c4b045198496261a04dc51d065a026a1d5c9cf135e0d944c4421384260e144bd852512f90e1629889f0842725fc4fb852713e5059e1d9816681371844212809a839b150c818409b813602c405585c70c220b0428c83850172194c3448213039a1a6c36e83aa8d97460c24c86dd227215fca2342b587ae4f32109c2b50a3a084c26586cb014e546a329c2b5042602c405380ab0c220b0428c83850a3a194c265951b0d9707cc28a465392061b540e6c6530d960734366c9730a522722365cb210a52290a329ca210a522ad20e6c3632591026e15a82130c3e02c419581cd0156184428c83850172194c04d868780ca155204dc6e5031a0cc4183851d21ee026c22985f30b921024280409b8dca0b0404d8687121214a4528468788b22c7c31a903906c62aba04dc9c30135194e0c6832b056a03e421490c2842702ac15a8611058214641c2821301720b6c8ee80b50162074c133819f0c8a24b4329818d0dca0cc421490c32799194e48c88d50d4e194c23189d08ca70b04329903906c62262329c3eb0f8a1b7424c85ba8c8b18ac1da83268c23171c15a83850592084c0e593bd0a31171e28c8385057607c42e385310a5224ba2e3cfcd110514661c28519057607c42e380a483e30ec431681f1064d171e28c82bb070a147487c8885126e149c49845198156236c28c85c7113d059e08881668c1f0ecc1eb947b1bf9171e11888b68aab063407c4519870a0ad428e81cb058202941a68518870b0ad410a92e9056a071c161821306560b6c1eb90af2a25084e15a851d01720cac16d84d304260b0c10a838507ae42bc2aa8a5b08310e1610982b5042a4ba2109c4d3056a02e452d865309a60ad410981bd05820294218834d00ca0152109c2b50082134c15a86530c1e084c21481d3033e029431686e884270ad426981d3033e183c0558385253e02c426992af03a602e4133810d042614742824213892637f410943858c1e134c15a80ab01720b6c3e2862d014a02c42e386dd04ce12642dd83850c22306c664808f2069183e26986450c1d0dce1b9897113020d944b64373a38a0da41b98363148d194e47f852f10f9191615a82c123ba02e452d83d70a3a03c42188419033e0c9c31693788c1f0f5c26980a50bf718b4163c34d064d0ad619591290bbe176c0589165289a53a428e80ab05b60b1c19387c5076a0ad42fd85150c8a183c59789e917622ecc5da83630d3a40e2307c60f1251191630890390c8a148ca0f4645926214bc543869d151117ee19591290bbe5134a74851d058608ac28a806f0baf15545b58b670a4a2da22aac7c311f50ad6195944d29d2147415a82c3057a08ac0378a9c856b02c405383b3021a0cac89485df016a4594a2694e90a3a14541eb851d014a0b0404387a70bae0e142e4903509b20ad471281171e390e164ca852113210b1e05a80b1065653a4a2680a705b602e405591652252176c172834d014a0b0404383070bba155416383850baf17ec290852f0bad17ee569899506ce2a8a1c2c0e3070a4e5c2fd85c9206917ee26c8e251b2645cc75643858582147419886e50b8e126481a84d9056a3f2471281250a1d0b1e30881b7058e171c19842c781c606349cb95b107d640e434a82c7070a2a3c297852317810e1681c851d070a18d43cf86a115210e1629181ab0bf63f22163c2c713e6148c4bf42c78a3a42dc2978385260a0b1a308c61106ca0dcc4b8852f137118463088363130214bc4fe46119666148c5234555814a0b042aa818d07d61e9c30885410c730dcc1b18b308c2340e434a86110c1e2492308cbbb17721a845cf460f8a5221fa2aac0a505820cc437285c7093204442aa81b711311556701854193da26d41b2898e869b07b426740ab86560ebc1a68541225102960528a85176e02ac5d844cf83e610c21a6c3af06560b6c0588555069a179426792092205183623e847b120917ee23e847b17011386302856f0b3213822ebc97b144e0dcc54343ab8bf623ec29489cd15e62de45ac8b6315722ddc23d83ab0b32181c2eb45fb910a22045168a5312e6297452f8a2114a20eac2cc84790bfa175e1b9894a899f0cac1d784cf086117560f784308b7b098c32f91d68b7716ec6078c27024e306a2ddc5bb19ae048c63e45bb824a04a463b457b8d162eb22aac3af2336445a2a1c5430aaa276c25089e68aab127c24e89dc8a8725944b1849b12d515062ee834c8a7714dc4268477109114de42b890d08f22482287c98d132e11dc4c544cf833e1a1a242d51b29d1116e19582db0626079e0f381e3086302d4a5142e583ce0b921f3c649074e4dec4058243264d0f3e326915b050e4e121e6c153102e359a1d0c02723d90e7e91f87aa873b1124556432582b23fd218fc159063715aca3e4317802a391218ac02b258e4662184c63b21ea183c2c342eb82b24cf2172c1e3004509be2668022843f137c37a410587f253fa06bc767078205a40b780d70221026626f84d920ad022609e803b04de43ec0459427011208ec08a8099043e0414172865f05d60c54045823b061241b218ac95b1fb50c2619e957b0336) (ReplayFast.packedGroup 6 0x454a3d8373027a0c5a1b9c1ed215617842f7868106e6234c4828869124203fc23e83671e690dce1b9849f127e118c487437390ca0cc6231886c83db12840f688710936219a18bd1c52061083e08a80b9092507b624e849f122d059e195809b07da0c9c07880ab030a0624a3d818d0c5218bc1f786450172059c10781ed21f612643388c1b04fa3fec22e420f8bb644a4314862f041e31a45eb8c5f047e0da499f81c112b207fc63585cb05a5083e08e8121041e07b431790fb093219c46198c1704fa09641b4420f985643ec68d41678c5218bc0b341ed827a10b20e9c09b2b1d07360c281b7876605aa0ccc3b103de0c9a0b3c3d90a86073419e8c68813707b419581d3017253a48e380a7016244142ae81b7013602ac0cc83eb02ce083a0ccc1ed0656074c05c94e9238e02c4882855d036e026c055929f033203c4107419983da0cac0e980b929d2471c20c8198856b0d944c641ed8b9e0cac0e991290bb602e4a7491c7289a029c05891050aba06dc0cc809b01560b6c15a83eb0f8a03e4037806502ce083c2ac81ed0861083e107801506e60c5a15ac32b03a602e4a7491c722ca51340589105036e066404d82b50c22121419883d7279a105c83380151ced0cc60db80b103a651348b282b50c22121494f832b2252178405c94e9238e441404d8331031a42ac2a18e73002a418a308c32b03a644a42ee860f876a1a52242c6d90d621a744fd42b583a6513405881b710a9074e0db80b103a64ac424282b510a9121605881b70172212215bc0a7016a0adc1d8845a856b118c15a81b7016221321ecc9b11372118c4d942b583a64ac419581b7016206640c685550d0e01bc218842907b1074e19581b70162029c05a819907d603e4037806503a60ad4372802307b302d405c81bd033e1ba4317884a856b0cac0db80b103320fac07c80650156029c0b3806f07b2441404d82db086212140de819f0c8a1f143178543056a173430841d385b618a4196854b0f8a14fc0cf860f03a50ad632282b503990dce1b98e1c8c230b4c68e460f856e07d22aec0ab014e02c4a3d8267830a059a0dbc55d036e045427b8267036e026c37c83d7016a029c307845b19b631ac08e8c2e88b70cac193845b2b7a0b22307c4250331099e2e7826689ef02d404341d3833e074a216c76f085a318c66b442d8252047463342678c1e04540cc80ab06561b2c30f94e9037e152c27884f70e860c2c2f2862b0ec6184434286e7253e0cc4a3d82670ede1df414a842c8efb33240948ce68edf0c3c1858c2713a6048460d46118656183c36594e9037e187c3a187630bca029c2788115033202e424c867f07d61844a8d476383320cac34384308e870cac30786cb29d206fc3a1476182363a0a3a1c1b705920ec42ea83268c1f06dc08a80ab01720cac16d8217158a08848948555016a176c24c80870c1e42a2365c1b705b60b4c3658559289a4834958819f0f891b2e3b081b7822a02e40db818d220a124c195933f0156026c16081b707ae06141f586cb057a4ac43a1877d0ec60484613876f1cc91d8e1958e070ec6274a3bec09b183639143b7c3270ec70d342ac4743836e02ac0c286cb01e208ec07187430252047c6b7802722ea3a0a3a1c1b70156061436580f10476038c3a1811d1aea009c8ba8e888e8736dc01391751da11b2e08a947a8c23019407c41b7822a02e40db855d220a171e24b8dfc8abb045405580a7022106de08a80ab014e044408a832b28ce099c0e481b70172149e2498dfc836f04540cc809b01560cac2aa86870dbe4a7ca3d90cb0df106660558527016206dc1e1884703320d8c46743739bee171c70342b58c8a0c9c3178d1d185e092c1b441b7836e02c4293832b2252026c05580b9056a0dcc0c6818507d651ec81c82670b9e39143658f37207612dc9d44373865606dc0558527225202c4133809b0582173c2e485d11c8a4a7c54d947b0df2210a179c56325ad0ad619581b70a4e0b0489482c3013648340cf801b05e60ad419342f38c5218b42ae8cda836f149c30880b5058202c4043809b015606dc1798e4520760dcc2e8929e86e751ec79b811f108d0bce2e78526836f149c05880a7015604442e785270c36187c30882f301363f7c05580b1016a0b0416180870756183c2e485dd0bc237f40c6818507d61a5422991c506e606dc0d583688c23187c05c86150c36177c29382c30582026c05580b105e64c2487d858d093206343728331060e1d0c37c851b0ab9149e04d80ab01720cac308861b0c2a187c0588527261243ec3b188468ecf262c4d8836513ad1d8e24c818d0df2158411080f88c73253472741b7956618e40db45278a4e10aa37ac73701f1149e308861f016a02c430a85db01560b6c2938561057a42a404386f48e870eac0db89888a4f022404d818d0162029c055816728f6149a39bc7fd18891846308818d08551846195861101f112864918911094221a2308c32b0c2202ac98480b12252026c05c82670e6e149e37c8846841f3d0c8148f9d1dbe083c293473786561d0c10a87370abe1d860f882c88e8718fca3286e309311cde10a8d8905b6072c622856107b218fa37cc6f90fca381a37cc6f91e6e048c78b46f9823a045c7c846118c221be2394c4f10ac11be605580b106620cac89482670deb183c423465d8cba40b481a465d8cba))) (q (q (ReplayFast.packedGroup 6 0x67c0c4818d0172126418780ab1ff20d9c218819906e6237c46c88a70b2a4072095c32b013601a418383ed015606140c4818d0172126405888dd025614dc0b3412b8656026c0348307019651340cf83ef0dc204ac443416783a603fc437412b814e02d4034830f1272008c15181991171032e065812b0156236c195809b00d20c1c1f6818d0156118c469412b81960cac04d8069060e0fb40c680b107de1a6c0c281f308fa181c1b38167100a1cbc095420f874a0d02095c173025603fc198886883e70cac04d8069060e0fb40c68921085a032a0e9d47b1e55032e05c890d0656026c034830707da06240c680b909322414058832b013601a418383ed0312061405580b908f6032c5098b2b01fe0d9ca3d8f34819702c423d832b013601a418383ef0d360fb40c280ab017217f406581d30a5207cc1b38ff903fe03c46db41f381720d3459341d38d3611ec2fe94750fda1ed4468816786ce51e2065ca03148a0e9407f83670c922b2ca3c40b18162026c034832b060e0fb40c4818d0172150c42640b181620cac04d8069060e0fbc1f6818903b60c3c055944d22da1b8436d81a7033e0cb406584310332059c2a5885710a6211442c884f09c221420b3c55b267e059a065c19f099d02c628e832d01620cac04d8069060e0fb40c484a081631474195809b00d20c1c1f6818929d206fc19680b1086207cc212852681631474196834d042501a6065851d065a032c053809b00d202c20b3c9730756267c4c4829d1ff101a628e832b044e44240348063037502c606580b1041e12840b3842501961474058820f21ee149a0b3c0cb0a3a02c4107821321ee083c05880cb0426147419581672252177c28a4167841e02c40658a55042602e452d816701961474322809b0656074c34385050861074e37383f301e20f720b3c09b02cd032e19580cb0c36074c36d863e83a7026c065816783a6059c058820f01722134231884883a706340e0c6df07e5059e10780b113c6083c05880b90a85032e058820f02ce0ecc1cd81d30c8a026c05580b90656032c99f81c1056a0ccc2b7855d093a3fe41ec89d5137227f44ff89e308ee171c1e787fb28f10f6604d80b9015619140b383b3041e1214058832b01964cfc0e083330ade12742ae81d307360ad418582db07b226cc4f289e70d3a40e41f483db0a3201bc4e243d98172083c0588333015607041ec809b017202ac32281670766083c058832b01964cfc0e08333093a3fe40e9839b056a127c32486b30b6e0f3c23189d88b6f1acc3fd90b1109115be4e889eb08c6277a2aec5ff0c1627522a1c5ef10911276199864502ce083c2ae80cb0382026c24e83da8a3325944f1897702ae279a24fc9d713ca118c4fe449d81e212741f943db816202e41078167065603e41ed860c893b1b9c05880b909320cac99f83b306ca12742df827c893b422c736901f2512471c82f436581aa150a199c32b019602c4107816706160b6c30a944d037a18fc1f480f90862019442342b59342257c4cd89ad135626944d1860b0c92127c35084770d1e118c40589a90f6a19842b789a70dc24ac20e0c0cb090a02c410781670766074c322809b0156063424e83f30d361b8c422832b01720e6c99f82b5066626d44b389ef13a227ac365815712f20704395806f138d0cce199885282af0b5431181dd064651d43f5915b0df61a3c9bd815702b60a1c7874333865602e41cd933f056a21642b785950a2e203c3ef85b6856b26ec50089ab13ae27b44fc89fd0c9a182c2ca868d101a1fbca3a898101f201bc4e740cb890a1574058820f03a6191404d80ab0666134c1b286cd0db20ad40c6849d07e6163c34d86e9019615cc7fd8e3a819726644c985950a2e15bc06585b8856b02e43b386cd09320ad437484771c6e146479546e9937608c44cb46d98156074c107855d0162026c322833306ca08fc10780b110850d9626980b91ff20d943748997131626644c38985132a192434e9039079e1fec85894770db11ba67fc87630b1e1ba43a147639ff2090c81a46e98b7e1ba23a1d03910ae216434e88548df30a7442043659ff2134c19586151086090c81a858f0dc218fa199c55d0162083c0e98645013602ac1b28ff90e861854a268763038e0ccc37c898512da0a8c4c947439ff202e419587430ec726d44d28231131d1d0ea7481c70a821be6121903509e21ba61208e448a83265c4c58999130e26144ca896d0c0e1a741e787eb28e90d96058820f02ce02ac05c85410ece1ba40c683db056a4ac423183648dd30caca7481bf0dd1152e2a5832c8dd302ac10780b1065603e4218806507550d964dc89fd06ca265236cd1d913191b364cd89ab06ca2612365c6010c0e27f2102c32303ba0812308c53128e9183642492b1279517be23188548b8f1acc35089fe8abb02c488242b593660ad44f245278d9a2732250c84f10aa14bc42044858162121224ec18d2b0512160558167076651ea107c167076602ac08a947b0172026c107818d07e61b7c242811502ce48049e64485822a171a107c11502ce0ecc05580b9041e51ec24285268937126c23c847d16c9126e5aa847b16b5124e249847908f62e12249cb7f08fa2e820d0c1a10bf1121608a820f0656480407c4373822a183429b420f815619140b383b307b6083c95880b906e510b6231893c86e7) (ReplayFast.packedGroup 6 0x26e42b886470d96198c40087ef272625c415b89ae86c708c44b7434d854e14c419183330fe61d143ef834d15c607c459981df040e015c2aa434d8a620a9c2ca81dd0b720924637434184622c2a066c06907160d541d3864d041e4df434680fb039a033450d81f10b222862199c0690716180430894750a5217ec5df429d8c9a1dc4107937d053a285215bc06f0aa906660cc806907c206341c38389065603e41788331030a04aa14ec0fb0399066603480a7016a1b5c37280b9021a0e1c1be838b06aa0cac0cc41d38812141a0ccc341113e224c05584590c5e2252086c06b0a960432095c12b0482091c7de4167811a532428440ff8c1e0da2055c3b103324e1a035c0b900d5026e24d865280d702d403483870712021c14e806b081a0bc40b381d30716026c05580ff031a067a07fce1f1c2a137c70740ab83a6059c03482f100d602d420683870712021c04d80ff053a0e2c19582db02e6067c15b83e107aa1b8c37280ab064e03e431c8c4503d2175a15bc32b00d20e2c1be8389070e074c035816705e202d4206829d010e026c07f817305b6320415b83d10de90ade15b8e271bfe394472a8e330236095432c8996856f211c08d8e0909be37ea07fcc331826137c60f409b80d20e2c1c4829d0136063405a8387010e01ac20680a702ce0df4133947b056e38546fc843913a2283c07f8b24856f241c21c8dff1be6046c0a98966853b01ac47c806b016a103403482f102ce0cc40e983870712021c7338e4b09be38aa0f7c24314090616019808682cf01ac034838b07120e1c0c281ef02ce063419881d306fa029c178826728f6211c09287a304c23c620f7c8a1108611f444940ab81560d320c2c06b11f201a41c5838700d6224414e806b00d20e1c0c2889082cf059c0348387058e01a41c4838b033e07ba14ec573120107be0b3806b00d20e2c47b8901030a15cc1b98928830b0cc40e9806905e24dd20b3c06b021b1854314806906560b6c196863f07c60f5407c832701330844622406b8662074c034838707120df41c58355065601ac30a85510c7e0cb434d83e307c21b8c369853f01f202d41788415010e026415a82d31132228444688a31136227430283a70b22252a04cc087033e38ac73390df1c9501ae0348387065606140358555058d01ae0c2816700d20e1c1c4837d071601bc03582d3031a105c2148099059207c40528d0b056d026619583f507360ecc1da83b128f60d8a035c185021a0cc40e98069070e0e2c035901b058e10a4801406b830a01ac14e833103a601a41c3838906fa0f7c05382f102220174a62841703de3f4c82c8099131d0a7603483870712021c19881d31cce0bc471590df298a392a0c2c10d02ce0cc40e98069070e0e241c58333053a0e94037806b030a021c1d58e6b1c6e399c1ef85731c320bc425e8e2b035629ea1d5c33103a601a417883ab04c24dd21d5c24f1fd10e9619881d300d20e1c1c4832b01f202d417883df010e3ef480d82611c6d0616034838903a60434199806f014e0bc41be826702220e2c0c2891906e7118c48341ef80ba07ba199c1d300d20e1c195855500de01aca0884170852029c1788a0507a20b240f880a51a16116a14ec06907120e2c0cf409b8926026a086c33103a601a41c38389071604340c680b505e2021c14e42d38a1e0ccc1698ac8866711f423d8aba853b0b1c0cf8372821b0a6c0b3833103a601a41c3838906fa0e2c1aa832b01f20fd405a80a705e201bc1cd83b3076a0ec4043810d066606141b9819f053a105c21483a50df221121d2c47d03ce242c2958906853b221c14e88b886e7443c1b943338666067c14d842906c7227444f88730a62055a199c2c708520cca0b3c33103a601a41c3838907160cac1f183e101f202d4178806f02ce0d8c1638087056a067c1b9ce6704aa38aa1b1c3870712021c1788a05058d0b4e23c8ac0858f225c44f84631125059e03483e307aa1b940348387058e0bc42fd80a51fbe0e2405a808706620df46408166858f156416982c6869b1584857855682af222c450888d113e217445188730bfa1a740ab4185927a221449481850ae606ac79243418666222c1d1888c8667222c44e88a1113e228c2ca85fd0d3e252a198c06907160e2405c8496856b090450241a385b60c9c90481a300450a8e0c692e883e7407c120854083db0bc40d2843082cf059c0f3cfab03ce381c0928f1683cf079c7d541898c5218bc0f68c691a4606240c241ef99ba3e620f3c11b023e38720e9c06907160e1c2c6419f86e614ea0c4c189033e03fc42686b310ad067e46e86b311a5062643486b310dd061642a88db01fe21b20b3c841109e06ac421412b9c6e08f471540cb9f52398c08b8f54816312dc2558e728157063437283f4813727b44e8847713bd01a603481e70656026c034830707da06240c2818d07de02ac05880cb28ce1b3c05a80a728f604ac7fc81671e5a048408e901721f638e2095c30707da06140c4819f07de1b7436d86cf031a04ac0b381d328f603548188363027a0c5ca24845c82cf03540f6412b83de008a065c0b10656026c034830707da06240c2818d07de02ac05c8499019651348b686e128f604ac0b382a306e607ca151c19f0ba907ce0e983671e6a03fc42f885b054621aa0e9c87911b20a8c45341678656026c034830707da)) (q (ReplayFast.packedGroup 6 0x5562065c8851102148443f40b5a7820c0c18082f9060a0bbc0fd8bda815700f4aac40a7988636f461c409b91920d5c46e406f878e3de2034c06f065603e4031c069070e0e2427b806907be0cc4031810d070e0e241c580b905e2026a037c0f100d20bc405c806300d20194972806f07c204341c383890716026e0cf812b058d01be034838707120612032c06905e20192035c02f22ae100a032c06b0c3e02e405a809b00ca141c20981d280cb01a41be838700d60cac0ad80ab01360e2406680a7016a02e40378063021a0e2c2f385f30bda132c2668c81036e03fc1da83d10046019485580cb0a4e0d940f98e6c819712640b380ca81ff0b6c193920903e9026e16d832b00d20df41c4806b014e056c05a838b070e0434031806f0172151c055811107ea32041d9839b22c6021c28e838b070e0df40ab854707120e2c24c809b0255032e24c82d301fe032a0b3c19f025504461e886f504ce0444315818882b701ac05a80b900de043430f8069070e0e2c0b3840902b5059e20b806906fa0e24195806b014e0e2c1c3861f021a018c03780b9016a059c1c3861f071606642c5850283330f442f381a282cf12641fa830707660ed4a3d8167019a066403290f7058a079c36a819f2129066618381c282cf0c1c0b380650385059e2af84cb0b16059a037c06b0656071c037819900c610aa0c6c58b07ed018e03483890716063405c80630399070e0e18022839b125c2634199858615241fa8307044d059e204850882b7162c91183f681f74a1428440cda99202341fb40ab87620aec1fa4063831a02e40868069070e0df434d83e10dae06640ad80fb00c611f405580cd0c5a059c5118ac3157e2a8455e9393074e1644a2e87ea82cf11f41be83550ae207340f68c8118bd0336055819902b6018c23e80fb0dae01a41ea83e10d36063405c810d070e0df41aa832703b60a8c02b81670ae207340f680cd148a2cac9c983230a6244ea066c2070bfa2e54066937d17121dcc0f8880b0a2e2bd2103c6490cc62c3440083a70fde2e549c98a6c83db046c08f8e11011a3e1a0e6c2a7053e29a45368a45145e17f40f883e70b2229920b3ca2315862afc5509393064614c432385fd074e1fac3f987ed22b61d143da868d040e169c33140ab831a0cac07c832b00d20f5416d90af0332056c031847d017224240348389070e029c05a832b056e0f540cc815b00c603ec36b869b031a02e41be835501560b9419340ab830a11f4055890f163a03361d3859126fa1dd49bd40ab8236047c607406380d20f541f080b900d60e2c19580ab019a29ac0e380b5014e0b9419382250bce018c0f640cd80d20d541c5818d0172056c055837d165a1b5c5cb829d0e8204345c98387158203ec1ea832b054e0c8c29880f900ae081c0ed81df064e18b45c540ab81f61b5c372806907aa1a6c086838706fa0e2c19580ab154a2cdc59c80cd069a291a066c06907160df4055832b056e2c8a055c6d700d20f54086838b019a2f2405583270c5e11645cd40ab861e01a41c5838715aa0cac05a80a701560d02066c0fb02b6066436b86e500d20f5434d818d00d60e1c1c48355074e193406687eb039a1a34405877326fa046c08f8167041e0c9a0b3c61f0bce303c1788166841f0634195830f01f201a417880a7016a0f540c6806b0c3e0e1c1c4832b0346059c71041cd821a01a41c585950b2207341998b0903e22f020e6c06907160cac49982db03e242bc51b40cd8ee2456c06640fb82b6066436b86e50d3602e4086806906fa0e2c1aa823104261fac3b8915b01f611f45e380cd166903ee5c88b290c9a4df410780fb039a2842118cbc308fa2e32109c15b03321b9403480b907160cac109823108fa299c15b8b5684631b9454682b716e5084e034838b01721b94109815b03320f5434d94750a5208c423e85fb170d08c6372806907aa1a6c05c838b06662e3a109c6010bfa2e3a0adc6d70dca01a434d80b9021a0e1c1c4837d07160d5419583690426264c0ad8231134d056e034835507121a6c1f083d50dca0cac1c5837d070e043405c86d706d2084c4fb899313f627e40ad87eb0bfa07c416a897d056e272a16ac38528e9056e1d3862305aa1dc48ad823126fa514c4d380fb039a0a444b481db03ca056c4be83230df5084e195806906aa0e2c1be8389070e043405c869b0dca1b5c1b48213132a265c4cc85fd0c920e9c1b187eb22b61a3428b8591130a07c44c84363932a18444b682b71311084e109832b00d20d541c5837d07120e1c08680b90d361b9436b836906c628041b987eb0756260415b89ce86e719341d3915b04621a344d5859103e227d21b1c6490ae2198c36585fd13a9084e195806906aa0e2c1be8389070e043405c869b0dca1b5c1b4880110061fbc3ef836303ee0dcc1d59393046226a40f8821307490eae372806907aa1a6c05c810d07120e2c4fe833313ad0e9615393930ae227cc4ff85910b710dce4ca9393132d0d8e3fd915b05b60cac034835507160df41c48387021a02e434d83d50dca1b5c1b4837306c626644b683a726f642bc2c8899086e7260450090af074e1934346859113e90d8e3fd915b065601a41aa838b06fa0e241c3810d01721a6c37286d706d20dcc4c18363074e4dec0f8859112f50dce195806907120adc4234369930e26dc4dd89bd1362) (ReplayFast.packedGroup 6 0x55e01895611a49044601985c902ae04444ad8fde82af256c652412b8b922ffa088cd13006616842b190ff12b62f6a086c5d1006503fe5248a8f0d461ad435d8baa819b00bc85640ab895e5342053c95502ad01be2918b98806732e41818301052e17c42f182f9060a029c037851d1efa00cc055873d0b8a1a5431e80cd1a7102ae01980a700de02ac6238f7d0a3a0c0c18082970bc60be407f8d0d1842171431e81e70362104c67140ff8066029c037851d03460c042f88d0d0b8a3fc434a8d171936334c0b340338b42068c053806f0156311c7be851d06060c0414b856d01fe0434019812b19a6554c20988aa821b168408690e519c6158c088410d8f8e1f448fe87110002020461040ff8ada14741818301052e03fc0cf84d303aa043461a41d580664804aa9841308120736059807881ff15b428e85f50bc6140c65581fb09b228ca055c0a700de14740d1830306020a5c2f885e305f202ac07f8c5517a217140ff86950c7a31740db8a3903ce28d421486a7146103fe053806f03460c0c180829701fe07fc0db887481ff02ac053806f0a3a0c0c18082970be2178c17c8c0317fe0a242e286950c7a3014066c1e7085222bc45b86a7117502ae053806f0a3a068c2d080ab01fe073460180cd179a158c2bb87c70fa242ec38890d5000202020e6c1ff0092062461a8f7d21e103fe62d8bd101fe301c8cc90b3219102ae053806f0a3a15b40d1830306020a5c2fa85e3060a0734055850103a7015478641cd8a3a168405a8c47039a136465593bb031107362b6851d0bc617d428180b51efa28ca053c3030bea146a037c1a30b420c0c18082f9060a029c03785cb0b8a349c62782ef1a4a0a249288049285a1c5438d80b50e121f243ae82af233230b4055803d09a6354c2be90a704e20d6c66c406f814e068c1818301052e168417c81cd085207cc2e981f10a8e10441f781d500de300c14481d280df178c2f8867f03da01bc69c41f386060c0414b85a10bc60be418285c11a4e313c177863d1a5a06dc024856b115e22dc353941a83e3073405381a306060c0414b85a10ba6151c20881d503e22ffc0f68d3283e30c0c180829703e6300c6028be70512158c0f8955b179a50945ed41f39a2607b60248289031207b415781f903e5075662d8c551886158caad81d5187107c62b181f1291e431c5f341f3a4a21c5438d87090f921f5c8cc81f3195e32941e58d2b0ffe31b464f86af098222ba0f9c1f30ac61ffc0fa8c3723aa02aa0fac6a32ae907ce69b8c31078e00f481a82711aa507c65ed802d231e4a84387875d0fae0abc35187fe83a72ffc60285f10bc60c0417c8be307de19fc0e941ed80921fdc3ab41cd86020c0c14b81b71155029e05381cd1a0d07762f182f90c7d07360db83010b820c0c14b888b04f609e40dcc147240105b613d888a814f015c0d1830306020a5c17c8037033e354c2c080a702da349c627955319b20a24209840903720614a0e83ec83730b7416d88a506ae229a0c2c5f10bc60b7416d8ad915be0d841af8aeb091e26720b6c1a706060c0414b85f10bc60be416e82db0b9615141f7867f02da06145158ad915be2ba457583190c1207320c2c2dd05b6061418e81dd15ba2b8c5848b0706ae180c0dc41dd863a0b7416d81dd160a2b8456d81df06b6182417341dd85ba0b6c35a876520720d6c56b4185945228d43b28a3682db05b4150818519c20a24620416d860217c434a82dd05b605b45a88b1516a62c6c5a38a4f064617f40e6c3610373077c173416d82da23c40ee82dd05b606e45888b17063218241b082e6837317f4102869d0e8e1fd4a3a416d85ba0b6c51e8a41149629341b0816c814f068c0cf80371aa6160426981a70b4209c40dc948f0b42073462d8c55014e301c2b58d30839b16840e68c35186215ac9a98bec839b16840868d330362413a0dccc4f1a4a043461641b79efa33141458c3c8347068c18181b706020a5c2f181b90b8a0cdc0e68d0719723df40f3caef152a2bcc2c0852115d9073617c81b70606089c116803700ce461a0dcc2f9060606dc1168227006e17d42f182e1039a104c0338501037254620e6c1b705f20c0c1138301052e073465c81c51efa222a0e6c5a103ee06dc17c8303045a341c65c94c5039a338c68690e50fa2311c3af93c4839b5314181830105f20c1439e8cf709ae23e20dbc1a303ee16842f885e306020be42a485530b9617040db821b039a331469c8c0303ce0fbc33f806f80de33820f3ccc503b630d48cc870f0eba3df415641db807a09c4a8c41d3878e196c57541cd834615242a985cb0b8206dc10d830306020a5c18282e100aa07347be81b911150736181830500aa0b8461e828b03722a520e1c69d0d422be20dbc30305f20894a6283010be21a5414b8305036e1cf46558f2319ed06de0db8d0d19c6137c64d41b7924a22c42cc892c834714f488e419f806e55620ccc2db05c241020c4c2892859061616e82db147e0b7416d835b06d628ea0b3c5a106060c0414391a10522287c51c90e90b061d5c51b86a30555056ea9c91690fcd055e26f8cee81972554492889912520afc29480ca825750b40239186822315dc26994c4821b54e43e387d121761c449bf93ec819b134c181830105f20c1417784d909ae2f6c0668be681ff134c62784d909ae30e462180cd808a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15465c830306020be418282dd01f202bc015819f186230340738167185205ac98489d301760cf460c826d1b4105ae2f185f705b6112c61280c3022a4cca0b3c30306020be418282dd05b610d421c80c3184a052c9848c1913a60cf405dc2f906020c1418189d3181a0b740b58c2902aa250a057c03300ce32e40448bcc806732e402e8301060a0b7407f8041015e02ec01981db09824c248dd8171016e0642019c0af00ce0be418282db01f2030c0338055197200cc0d58055086a00cc0e9806b8b16161c11d84d300d502ee05780ff0082019c02a8cb90bc60be42fb830505b611cc22580c301c603e481e8c8f005e02ec0b3812922ea31020b3c02f06f502ee647806717ea2f8c25584390252068a057c1d701fe010405d80af03aa045403385e306020be48e581db0982052c24684bf07e218fc0b341db80ce32e45f88c4d1b76327a0ebc0ff017602bc21181d59972178c17c85f7060a005428e8641278d06ae0d583dc81ff019c07f41d38bc617dc244844a811f32e4044808e836f05c40c841af8ac61e72047ccb9011e3082053c247036101ee14582470cdd01b6145954480cf344c0d7911d0bea178c02a807b0a0e32e40db803303aa07dc03380a70bae313c7ef806d051628940e9406d989e3f7c2b58c2d051600b412387f080cf0754033806d230d075668981af223a17d42f1805500f6141c0db8cb900660be432080a5189e3f7c00a828b185a55140e9d3a11a4906be65c803306060c042f58417044206ba03dccb900660c0c18085eb042a01ec20b81af9c860a640d741b780aa338a0d7c42b059a1b8c0ee41ab8a3a00520cfc089197101ee02a8cb91daa085401b955280ab32e409580550072104c8c18409086a01ec67f8c471a06490463d407b8be20c0434c8033085612a42f182f90332573c078807b022a04fc0c5863d0d0201e410a8c8f033e33fc0d1c46d09021e843d58711010a001c016871f0ad632aa0cfc033167a348202ac303060a01546dc4185822e054c41f41678be20c0434a8033167a31746028c871a42318497b41578092091c94d90da828724c441b891282570224610410d882a01ea065c23b249102d62d2918e814f178c9dc4033814e04340958cc3016a3304019823b01963224127824d182a3fe401e81db0a92354a065c10d014e04ac0658cc28257029c05a810d0b823302086c033047a04ac08680b50b823f7a095c03304860434019823d1949043608691010b8202d405380331f9e30b2086c033025601f4086412b8256050c019823b05be0b6c0b3854902ae075a0b3c03304760b7c16d81cf02af00f41218c308287029c019823b06060be41168166825700cc11d80371aa6086c05a80a7006608ec7e79411185902d601980b50482029c65c410d84b63e5205ac51d021a02d40a180a7006608ec18182f9048630540958c888287029c019823b06060be46528c310257059ca08822c816b043405a80a7182a440464440b5821a308428e82f90bc6171431e8301014e00cc11d8303052250441169101195632bc05a82870c6a28d2086c10d014e00cc11e8245196504360868157028604aa0abc0a7006608f460a412b8a3a0be408685c5060217c434a80a7006608ec1818291223a069c11382dd05b60fd41c8857f036e0b6c0ab81ab035e28a2086c0a70066032c11e8cc28197092401940a78066172404480a70196092461840cb8066172405381a70e59029e04485cf0bc617442f885c9006608ec16e82db014e329461881670586092c81a8391071e052c33e40a78ba217242f885e3019619f406580890b92173c019823b021a059c16180a7006608ec16e82db02960e3a065c0890b92173c019823b05ba0b6c095816705860e4412780ca82cf17d42f182df05b6073c0e880450a0104ae0448033021b093c60840cb849a3062037c02b23661c5438b87890c8601bc20040a78be2178c2e485d10cfd00ce68980330bea17c42f1830105f2032c2e785c90ba2447434a863d025625d4a088503298a043468b80a7159a2b4456785990d522a5c15d8aa8825700cc2e48d0d1a2604ac1458c468257344c2b18033057e0b0415c80cb0b9e447418085f10ba21a542e485a10bc60b6c0b3803704ca067c624867f09a6104c20485770f8e43a468b8ccd0cb608dc095818482cf17d42f18503298a055c053c955014e3f7a0abc2f90bc618f45198ae716022c0c57f86a90a5234b2095c35715b9044614180fb8ff24662065c0cb01f6011407fc303060a2dea07dc0330b9203ec07f810da09e017461840ff8066173c07d80ff19de023c61640ff81f6344c2b185a101fe43fc60e9297188503fe01985c901f62f9c02e8bcc819700cc2e785c901f6344c2d080ff021a032c827812b194a315490f8c30819700cc2e782f9223a178c2e8863d0b9217d428185a11a2603ec07f80cb021b0c0c18082f9060a349467782ef185a32347ef40ff8066173c2e480430bc617d42818425081503ee181830503a600cc2e780330bea17c42f1830306020be488e80fb17ce33bc2e485d112b6140467986950c7a33e41158c95153e4de40fe82c104d610a433f80fe81f700cc2fa85e30222069c07d85c906060be408881a7045600c42f1810d0c7a0c042f88695223a344c01985a102ae136c9bc87a7215a10a4160826b025634dc33f81fd01fd) (ReplayFast.packedGroup 6 0x40e408e835d1cd50476094811d1eb90dbe361911317461aa459f435d824238321acc35915320dbc589835d16310d661e183591531154604f8041274a031a2a5c2850a8f01245cc87130125003e11f800e8a8b00eca1742bb857646622a1c00b26b915063858643173114fe48e86b1123d14f693b874c870b01241c2453b8092436a29ccffd25aa403a29bd57b2b561c92055c70d21c246943838797024a056405595008a5f1ccc398872321764ec2295c035230114862908e2904963f1a055c457015514a601a93a701c1148612388e08a37091c7dd82571f8d14669bf808081d70104178813f01d62df2084c14101e200dc04f94052656551c084451782523004871925e8a2b04a408f8e8285cb0b94113450f88de047c9d74509a99e04b4925816522d5141e01a86f2870f05641c3450589e209cc268802122cd088e1118c448a07027c09692c48a0342949b48f1289fb04948e844f7910621fc2958884874f027c14d8055008a099417884a12b5e13b49c142cb84820e9a0f2c193032e079416544f584823fe2189c4f50bf20c4c1a2839689c3099488544d185e204fc5c144cfa0ae04a481444cb82523fe2162c50b058912861a3881129d9068627e81a0893f0494091903e854704fc15182f101e2561a20ac0f12a490b7e33d82de875f03643ea4231846253b41a3954c856f111415b91b88733135c20a43538cf6052c13982f1072e0e641d7835288874cd42c6443da4963812207c443008a103c268843c893b118447f449b88de564a00cc0192791076631b863303b11266136939e864304a41904493a03644047de448f9b2a13646e444858b9a4d82128c25504a240d21fec4d707f9120632e905c88ff04cc748447d8e461d2c23f43c988b640541e48ff888f7097c32f81270359102e2208347242d00fe32f803f196e102c21a84d323f2316223cc65f233911de143933888c700649a8445b878a4c4a22cc1270ec1068613981a10b19114e3a592b8836f1c243a581b6803f007c8ef406980d2495a1fec43907f90916122924884bb136c12e83a48213553c92b400f850a0cf4238815d25a21c54391874b001e042220ec013083a1cfc0d94233850e001499c41078ad60a1c11f810708de106cacd400f801e08ca21fc3bd229a0a5a218c41b2a7d10b62df928e882b15941268576881b196436243f182521f8a034c0ed00d1084614381f9047a08421f7c12d28f50fb62b582872b2a48520f4c1e90a7243da17ad25d22fd043e0ae811f2179034e04f803b260e043c995816f0572034c06d862105ea02fa1f4c6a30d5224f21f3cc6523710f8619481c729d10f6e304945887b3249c2978936858b295487b82c487ab168c8144385824a0e121e8c3d12122406c2d5909687a30f4480c85a320390f462d385b121250f3e23691b087574d1487e9522874f092c7fc43a5805e4c321cdce3f0cbe392a16bc19905ad0dc611f959c85a70514169406584da5112031c06300c90dbe1b7837087170f0c1c54391805e100217cc41305f102460138090871f3624721438b96962d3a081c11b020506d601881b4871306a4a05438782ba3c4a1abc35705160a1c75f438582b242f21c1c02722f50df6a14827886f707fc10741c98ac60c6490141bd887206aa011c1bd0392008a0d2c02304de546c0d2437380a2114a1b4d2f3237d0d96061959f017d0d8e02082f104e604fc404435f88de4f9a1abd007050a3b8a1a6d03904ae40521a0c32d222a031219bc46d24510cd62d3825b03120a2400090ee83cb0cd40f24333a3be0084aa340a380a2028a198d3e10f250cae8af9520864700b412e8080863b096c14292070aca001400094c304690c6626b93b286031f3c9bb42ff8476504415ac1ef056a1f8471842f980721022177c43927d10b9e33982f104e64ffa0f2c1e502d50b7e139858e83db07b420142dd89ae2fe216dc02f27d9068633686770f7e13f422081a105450b565d18ba50d6a2cfa169c4c328a90b1e14a9034858718d42589416857708ec37e42b985fe0bec0b742b7808611141c142aba54a162a151c27322cd0a86236865925c10a760fc8029041d0a4612390b484e311b49b3426b886a52320f3c56303cd099e12d90c90f8e1f4485d871121aa00049f6406fa3661c6c3eb8717004e01242b5828b00de49342cd4237826e531c995816e83e709540fc81f2807b00f411f9034807b08ec1208e1f047a3dec01e955484630284020814b05e210fc063422d8b5607fca15422b95e244b45ba42258cbe4d3c21c93a2842716fc95e42119f6a4682107c04917321c4c86a420780865222102c46d24ca196425681f5a6ca1f320f9c5a7285507c6130919883db4aec3c741e78b464d620eec4fd0b11076e269950683af4d3c94a878683ab0fe47b341d38822102a0dbc24120864aa20d5c02f023e11bc9cc41a385e20104ab9419f877a49c20b5c3bd2a91059e01c82e52321042e085916e81ff45042c540f9847e4e0207bc435242102ee20f84ab275902de34d85a90d163212057c0af00a60144acb40af80e601d410880f6811f01546718033815e32e40448033011e00ac02a80bb01f246ec05b80fe81f330a41fc8c25269e1e1ca7f8c34817730a42f185f705b602ec2258c2522a2030c21c846d272902ee180830505ba13049848141036d023e019808f00ce)) (q (ReplayFast.packedGroup 6 0x504260921301e206641e18191029e0ecc71a8df50b5603c401a8289267a4d54611871b04761d7415881f703f647bc92b801f1c511b3672d86cd0282130407986cf0ba24f5c36c841911fe18d473046d9884a460a366c4c10d990b5634582d48daf12c447b45f983120ab400585f90eb11b562d4921a8da743743c784512b9a453a0f6c1fb09b607b2210c421059d1b3e260842b2376111420c46cd98460b5e0a082d68a67136c0fd85330805018e03182988d970b34361d11121890b5e16b92128d830504078921303220f5c0b846bd836e3e121b8c2750a8a0dc20f2c3eb26c2493c0f246bb8b3e3dfa270c13509c11ae60a095468d6f39b41fe8e628bf31ce42fc46b587fa396a359c14b09c11ac610a941c8d5f38a471a859f1cb51ab66fa86ab9c820914714455784ca155a351d4350d461fc2297c52f28051aa612385ec8d4f18e47ef46a3800a4a1a350d0e91ac9194e02180b30811056e142815b2a71192e83786531e99150ea128f908367150c0d9462984760a94a6481150ed118960d0820a8b3f07ec0cd823d1f9516761428628801f3b6c82a9027001e3cfa1b8cf1306e202347c4459b811a3f122b8d1e11b6d13261e2857088fb3f9c6b0429f822e35ca11cc29f054e151a0a2c14527e61db42ce859b0c9613243ca41458c4a189c2cf4101828a09b433d950d232a02e47f9400982a611f438a935f0016002408082388d3b360c6b78d411ab244dc81846959a8e0a546f242c7858e3502347c0151a911a367fc824f02463e1a2e1c5c3294111e62b2847886df0fcc1b746638cc637c2343d0d9012517565b885d5129d1a160ce86408d03444434b467f8516424a1f3c44507cd19ce222926888f3046c237824d08f10df61be8a70837f06fc062466fa8523fe2336c8292282209a20dc11f08de106a332c7090e46555c9b4441b8ad6092c19e841b23f50ea60ce83a88cc718e46cf46618ac60a2c124819b24aa0034933465da1760a2ca1f94fe8cb7039c70f4653886240ca326ce0108623902322c2630be918fe6af916688f311e419e87028c7b3e24218c24d086118e60169301254d18de7e881e72099154609a85508c674c5c8b4933c8aa30bc42a846098c1235f2317c5a723e20a243e8875f23c112be32f84df268a12bc3c7841f2a5512be9ce934486d3049c257815906d20baa0d7c46f035d013e0278ee68c0304fc30044c38ce2130c316c4452b6118ae01b954f00e118a61438f028c0303c4300455f8d16157a0fac65f03ea54ea027d07127da1c1c85d870f0fae1d7467e804f20e1188e12d860f010118868d4903504b639022bbc68b0aed183e387860f0e0d180e77b8ff88ae70d5c2b9460185e200621a3c683068e19f2027cd01009e41ca251c0310c050e9626b83a4889b03c4a0641d988de11b47a541618f0e42ec99e415f894605840af844d03b106de144856b048206dc3f887150c01187e91681050f0d0ed61da8f928c3710d40b7c13702dd08fe01592f08043008411f461586ea45da308c5a327ed183e3ae87d72176013a306ced9204a3cf4305d3dd0e0e469a0d1c14b034518162598604827704eca638609a656535ca92460789661992302c471023214bca9e460389be55ac9a243ab8ac60eaa283c3110a0d05be8cd932b2aa205ba0adc15b0f8e002cab34601800243522ffc5091e9d17f638a80070ed9175e1fc85d705d50ed637683b50dcd17ee81a840b1e9d14661208518870b009c1c245f983f613649a545f789b252022eac46116bd10be32785d4818f036421780c68beb04a49fd83f08be717849ab45f182b2547a2f7c0e722e5178e12a85e28bdb11b427e43ad904631ca17bc7b329a1077e0a9953c809f096c2d385630512099c19a90d50ffe4cf4a19859b03be144402783ad05ed17ae1498af68bc743243e390e92341177e99e85d78e3a06ba2eac68514c248722e6c4512379171e07884d083bb09a40ee45598d1612c416ac69b174e55fc8a0855905a916fe2d685b987960a1c12081b7234516dea979135279d1636ac4951c8b07048c918457f829e531c1c3457d88e20fb22bbc2870abd0fb62d683ec8abf15ac2af91a08ae3095c2b84573852622d22b8d0ed277d15be34585618b5215ac14592b90abf50642ce455da2822e9a191c32321c60c821b7c6c306de157436086af178915761b786c3169a1a9c5a4455b96762dc43548b74812302448cc45598d2e1a4c17d85dd0c79155e09f80f11b4514c62ab8531126e1a9c49d45579246247c352891c846335ac11843cd822e0f3224fc49f1f5d14fe87a853e83433adc0d041ef8ada07ba0b3c05302cd08fe9378170824308fc09481211c01155647e88ff0a4a23ea11fce411e66047c817401980322e0a105c23f1ff209047204063806e0c3417e820b27fa018c92b423f847e092c71a45539cb600548264387870e3b747cd81531e810e1e1c38e9b02aa3a1227bc4f70aa61ae435f893c8aa723bc35888f08a7f44cc53781d08a631af4355893e8a5b14fc490435d86ba14b435f86ad127d14b649b86a9127513de49c89370d6a23b216ac2d509ee2ea435f8b4289ef1ae435b86b116810fa6a0483e9225e23ba1ecc191161e065a0e1cafb03862bf21b5c09b2072450ca04435d91da23bc35288f286b713dc1ec85310a5a24a204dcf3901360d6c1b588bc823b) (ReplayFast.packedGroup 6 0x140c2608141290e4a6401387230562167a0a2c437087605122cfd0c71f81140e37194870e5a521c37180a71b81064e6d38dd317d62fa431140f389820504a43851d08e6007c2e7932d01e600548b88dc103264b3496d91410a624a647ec4193804e529c3848fd103e2413a010c473003e00840c985030b3e3f7c0538f9c8b3f140c2cf807b0d75167e28187248a373f9c7b74503a356361c01387131f010dfe6418c7f1f66188c7c2419388e6007c0c992991ee9064e239801f032619cc239801f1eea01ec0c98f96839301747cb4193a356361a010c473003e064c89280212532009c7ef871300de3ee2010d125004207241bf85030b3e3f9c6e345039b5a01ec6d2437f8982050401a80f12426111c0c892cd0786053c397844f0faa10d418c828904a64eac8a985ab0b5a419a18cd0151ffa48b43c787ad201e16a431a900d0d1612c436341c99fbe1cb4260814101e2484c0c883c3029e3eec14485ab267a4eac7e887150476328428d4021a24a0504010802d03920c641bf8bfb17ee188c6f5437fa59606246e443199b5a36946d784db0da50726260814101e2484c0c883c3029e07241448253267a4eac38a85a70b561c249df90648393403c0e49010804344940108d95005e1c0a010d1250982050401a80f12426064418c83b322e20dfc8b28c81004202fa0c9c4c1028211cc00f912502021b040c9802700ba529c37e904e8327009c02e94a71fae1c240408a5907be0d0c0c980e30623053c36441018982050407983dd020200d407882d70322140c188830b02e11b0636091250e62017437d8dc68d8313040a080f3006a03c416b83430a060c44360473189821cc402e83dd193a0b5a398cd9519320b5a364c0271fe9119e23384650d911cbe899949301851cb66c88fe71b291cae260842a8e4b3dbc7f38f728e47325c6498fb90c463f5a389d3c1041d1c0e6c88d9f17ba2f6431146fd8e1207c237dcdc9091e0984a4087c721d24ae21eec4c10b920f7236dd2ff0f1d1ace676862320c9072613081c91ff90c6614083f712a222647e883191fc119ce00a8f9c81df00e420982f50bce03ba30dd0fb00c517e6044817f1e4d17ae014804903f24aca216c15310c50cae1aa817302a6217c19588a8839b4804a08841305f253140e281cc86b30f140a9811923ca4cf20e4c5a300620722154c04906b105fe024842c80c7018c72b406d8516434c40a40638db201b46fa82a900c605fa238c2690ce2532a1cccd471a9203fc29f86d51a9d05fe6a2817f00564a4c72442a9855237d21acccb124a10aa6154948f00c635142388e588553018c1548fb721aa1c5c3218e5b239e3512154ce350552018c7db8e5b0732018c72d8fb706b217442154471847e3922154ce3500c610647db8e5b05520e6625f83588553396c7db82a906b317e42d485a31cf50aa60b985d11cba39642d181590966285c3398168841b47fc93f83592071018e6fa817300c6083420b839909e2170410d872905be11c471a82930b820a245788a2d05522b92238c5c107e61b6c2c34399841a11c41cc45e9897e17a2238c289291e05cc72e8e491cb2169c17585d70e3611c43ae8e0123c204ec720439980c638d2106cdf5041a018c1cc8e351cb6396414485ab05d612cc38d87ad0bd612fc73083cb0c6a1a2c36343998b42171471a8e5b1cb2398417584b3079618d4345871b0f5a1b1a106c06302e646ac71a8e5d1cb6392472c85d7041a11c4310813b1c0108362b1920521d600048fe87c680c7085410683990b9209a416792bf128a55fc30d8269042a172416482cf07620a6c0338c2f00c5186e72c86d51cc10e666fa8399041b085401b84170b9e432c10694d4873346ac1cc45f99cba396473085630516056490a931b012d0e6610a86b31cb639747248e410b460e62192c28b012d01b636c806d0649101e20884ef080d10b6a0794688427084c714417f81ce05fa192cdf51c523514109c0e7005205fe1928e5880db1b640368df50d5e17e471a8417042616b473085c1097e19c42168495022a39640ac82eb09661c648d2817f07860aa4376854d14a5084e14485c10426396473083cb0d165602109c5c102e612fc109823b1cb205642598a1726aa2bdc21f83c50cd639022fcce350bf238a472e82551cb2392426f932105d517e6a4386ae831307ec2d582550bf200040c445f983f60a242d582550bf101b66fa86d9006a01b420b85cf0442432c29bc079041b014c07a820c80db46ac03685c92a0639648d58e491c5200c472d84db02e63904355874d0a6e1e2c700861b080501b6724806d1c510c7e5b6831f1c9901b60368e5c8df305641744399851609341cc955f21591bce92880e725f11b6600f8fa1027a395c00fc01f0db11ba61438ae48dcf36147cf81f31ee50eae2d383aa878f35fc6c683ab1b01007e09e801e855f0f1c2d682ae803f37d400f86e31a8a1b9c26081411c6a0a7471482b1291e3922373c1410b9e46ec21a84c108561044724802b24151b8e20b84c1028200d4078921322e253548049165017d007e00f86e31f411b962d492188dc704f400f8e568dc35314209851311f5007e00f86d88dbb08ec6c3822d1f011b6687d8e168d9b465c3c3401f827a007c72d42b180564944a548714803f1b34260801f1c6a37d46a281ff041e00ac8868e48803f))) (q (q (ReplayFast.packedGroup 6 0x3ca2060c72f075e0302058c0b7016206dc1a1801f016e02c404782b1071610447de8fbf1b22322c23684ab0092009c0878f1b0086074c204948908163f043228ff88563531417c92d520d2134c21a90151f76106c18082b120210c0680d856304c21694180441b805a405c65f90210ac609842d2865927ee46147fc811f08163cb21a1c0b7016206dc05b80b106860fde7dd838ba532369a1a1c0b107f6104c10681f3202a3eec806868b0ac214e20f9c5c52b8502c60318e2901620d0c71a82071a8a07cc72e4343a98a0be496a906909a610d471a8e611cb2397412a8204816338a40588d45053a38d2194c007083902c67148063082638d4144820d0162131473085ad0abe3962058c42b0b8a02c414988ae841b0be4a428039298a104c10180f1235a402403c805305ca153419782fb0652117c34c80bf06ea131409f834f0ba60a0410643178512097612080fa819736a46ee8bf317de188a05bc01f016e032c12e851d002a4cb47e892991b81097612e83170716005403d8342871741341a1802d0b92412c1c595cb07ee14ec0fe91490dfe151c09487090506466424c823b2072103607f946c87ef15bc6e5438b871615bc829438b81e213141f5844d032e04b479e841b20490d0e7e8802f08720ffc3c381051fb90c5e1c5805d209a412c2558343062e413c255856304c213642d1948126b61f346e5879b0c6a1a2c206431787ee13141f585d1062e1b0c11d82cd050603ec6e4848f0b462e721a1c4ab005a0d0c827905309b2168c31a868b0cb231c465186c4868703c426283430a3d0e2e02e8fd084bb146c7ed9049002a41242e484db07221e3c37b87ad20da097483a85a90c6a1a2c25885350d8a1b1c0fb865707860b34896819d227e0e2a12ec4c507d6573c20c806501e240bc0cb811504b914962d486350d1624dc9c5893a8a3f413c30890248a37146c28f829503ce415a28fc05d20b1146e7f482951fa50346824829520e1032e05b829b011e007c02180d10196173c99684112912074cae784090856134c21a84a909f20124013851b0a3e4bf483c8d0f0646043c2fd451f9fc23f742b186590b4a11b440d93668a373464843907d1fca11b408782610bea3d4c205903889f3374c6eb82b11b9d067e8c48c70819703440cf80cb043a13e497d851b1fbe4a646e8451b8b92146c37292991fc9146e6eb8d971b9e18d42d4868b06462f146da826d01fd140e21188fc89f3172426283eb0d860eb616683098d0a56fa10ec4f90892471a065c3ad25f608741848fdf210641fc2d280ca86131b94184434d8eda204c362421d8b4208747ef80cb805a032a10ed2fb043a10a447f863506130c247f2421d843a23fc47b8635095641f210ec21d069a0c221d6c4c507d6174418b86c3059a08ec14180fb1ba2374c6cb8dcf0ac613642d1948109560eb2229c531228214b2065d083019641fa184c1e7210d08767ef943b1fc9067e02180f108260be49698bfd00f2573ca49804700a6087418485c90a06146c28f832308a640cc68583df0932067c0c7451f9a320e247a9815d048e0c6a28dd07708a641f2281cfdf08a63f92184c41305f2521407895cf2926117c2548043298a03bc101830b07ae1a4c5b78389084e49fc841908703b23f9483e8f530ac609842d1811f02ba48dc6b240d18086034499684112912074cae784d31fb6373483890750ac609842d2935a81a303441844317898a0fac361936086133f6c94c8dcc81a3104cae780d10b9241d4a6290f50826114c83740d18826573ca6290f501e20be4a42845f089203bc10183d70d2619f4213927f20e9032e2b18261217d02de14d808f003e018c71480b70a06146c184851f019635140ea8e48819717247268e73019600c421c84b701a20c5c9b993e8862f30ac2378e05025a492c9959405030e170a068c5c90856539c976865709a6153c06890c1062e44f432886ee8a3f01946a28e49269e1e3c3a886aa819739346a3853d01950c2628d85c90832154cae78e610b5218d41848b708a37018c99685531cb211b472483f90872136c2b583308a0702dc02194891cb602dc02194890b92140c7148d4503fa146c97d8e591cc216a431a868b15161a045e2451b83fa172403184c507d61b0c1669131033a39642558a7714ea147c2928a7314f213e43204503808652242e484132b9e50dc72d8e6108a716a497140b780c602dc22980631a8a39747248e5908cf158c1fc909c88a7018c714932d0aa639642368e5d1c92158c26c83f908720cc205bc0b7008638a42298e5b0822074cae7840909a610d472c8e5d1cc20ac61588c7088a735140fe84531cc216a431a8e5d09b21f0463844538a3a39646a281fd095613141f585d11cba168c3618a76869b18d425b9416816f4cb40788413298a0be407795cf286e080c30e948507ae19f4349845f084e02dc93f8e76816f398493f80b71cb10ac68c482a0841f50f49a240f3804e0bca010cf73053a3dfa00fc021041e03cc239801f0562029c28d42b1a90e3dfc15887150afe4cf2158c4531ee5083e079948708e6007c31c820e854b173c01a90cb0442105c29b420f8a3a00547b940f3a90e11cc00f80f30a060ac494c80271fa23eec1449251041e0e0c38a871b0e121e2415d87ad233248b432b867b0ce20a9c152846706990ac6239801f01e6) (ReplayFast.packedGroup 6 0x4c2499d834b26e104b606881bf02e61b6405b81a90c1a04b40c9c1931ffd04b604f812d098a4b62068c1bf02e61b6405b81a90832573c068830120a50c1601394a68603130436b41e58f921c241318d352332372a0dfc1730db202dc0d480f31b8906a609e8173016e413c0d481e502e6007c05b8e49037e3ff20f2c173003e02dc16081e5209d0b0610a803720d2105c16041e582e6007c10a855703520b5c0b9801f08e602dc825846d095640941f887a90a1211440f2864a85af05cc05b8e488583432c86685cf236e014c6c7838e835305cc05b904f02e602dc00f86d9058206a47fe8267066a134c0fb8600835305cc05b86d9209605cc00f80b70c1a14240d48ce502110b060b980b70582416467a84c105ad0b060b9801f042a155c0b980b7204a05cc00f80b705824b04284812d013e014c35c9122858305cc36c82c10c1605cc05b8f3c858305cc11cc0b7209503968f8865f01c9051601783f9051249441bd80fb04721c5438d87890fae10040a2922c857b16ac6f542bb804e0dec67886b284bf093c0664253a18e406a117c1a10aa108ae09a860881a704cc069420f84be12ba105c3050a0d07ee531872e814b134c05241e18e120aea0e5c3f9066104862398120838f00bc13384d71a0a342431141bf8ac6099c19a85a7231a134c0fb860120490656366934e831710e41fc83310e3e135c3c3934f0d1d036610d95d2818b193472e40b7815e02dc06280d9168a06dc6d3811d804e32ec0d0828b0ad6082c3f840d9a91e036408e912503250366047820f0316369c01380d88317523c0228413298a0be48d691ab01e246dca42801d00f219042e381c708be02fc262818b0ba6405434184f68327064c013925106f61c54384922520fd064e6e882890b56373c6e68dd3032611b41338335000e148c91e411d882653140788079038a569a06cc2f32021031605b80af0536023c06280df041e522ca4792fb02be01140fd80d923e610242698513086a521408e84b711ee109c47f819511f623f435f957f225a164c572411da10615540ca85a107761a5c08e83c107dd0366a4792fb01b212dc211842508a503660af948f25f607ec06c8429037e420c2d19086837f11cc08e812d068e214cae4812920710366a47804502be4bec0fd81cb1a221094115822f290a036406a81e1037e296a117c45d045e12ac48d891f1222164c2308382845f093c850422b923a24dc08e84690622492a107c5db0bc217741ce41fba91e375c25b8dd10c6a16a40fd8b71084e2d8a0fdc4231bae16a431a84b7084a2e8a08ec02708e6072c08e83df2b9244ac271411d88e6047481c807f27ee1c1c91c8f6a839708ec94b4195845e13e2085d49321ea296a06fd48f098a0fac2e880df14b6083c88a86130759037ea4784ff03290316a478045021607ec52d84090f7e13fc0ca92fb23760b040e580d901aa115406280df260507eea47810b02be1114224948503f610140ca8dcd20ea4bec18041fba91e1114a42844923e6545c32081fb045610a42c482bc845751bc0e5c45d049e41c2085d48f02be011411d826904ca042c52d840909fe072c8dd8dcd032a1a0c83a917301c64bec06182530852062c27b4195898a08aa085d48f02be011422284491b9a042c19694930a16190426283eb0c2a0652085d48f290a111408584052b9e41d4180c8ff11ea18d4230867f0705042e222826504d2523c8f9820f0d06042c160c429057b41d428185a90b4a4242085c10b058255fc15e835b0a624252085c10b01c602ccae086c88217065c0ca80bd02162adc1b542538faa0364062422f91f623fc47a890308c216641c1422b87d617441848def038a0b32107d48f008a13141f585d103f61bac376820f04d20994217420fa49e56fc37586ed059a193c117840e83f713141f585d12b7e37ba0fac28b070507b623684ab0c8907962b185a304c62a4a05bc0af291e02dc0f28b451c6a396c6118d450c4a08b20f2c0b700c638d472e8e590b4e158c23684ab03ca3edc19b41e588260be40788435201207d42e38e40836b171c00e91ac816f522c095806308e602dc13283df027e5724271815d0ca219f42ed85e10c322ab205bc0630256523c23980451cb6396472e8e4108da12ac2b185a30cbe02dc096809f036a131497d86831cc21a2c31a882b069906d672e80631c82197c6118e5908e653340da86831cc21a5c2bd41b587d6174486295d107520b3205bce4108e6380409080b682bf104c358415d898a17440f240b782ba4a0c24d40b187f2158c10740af803e01ec31c8f7480cb104c2e4842b00ca131a03dce17003f007c05b80b102be06dc03d80631c5202bc1a183f926320f3c6a340af80c60a240da83f908720eac1e79069082e30a46158e731cde16b42e0822b16ae2bc43448035015e0bec1d887530ab506d683482891c9a39542d6855e82bf007c05b80b11c6a402c7dd838b1ff901ee03d815f036a07b412985b529ea41320f6c1b51fa210e4916878721764cf40a7924b060106d60da8fdb259641ba0dad0570b6a3f4a0afc0631c9210e47148e5908da12ac72d803107f207ec2d584db036a100c198853303da1e1c2b385690c4e14342cb879702be129a03dce351ffa01ec7dd838b8db6491a03dcffd203201ec7de4343853a350a180cfd11e424f947ed42b1837a)) (q (ReplayFast.packedGroup 6 0x2dc16c95cb01fe14fc020829b011e0284239807f07be5724178813f093211d4271835d0cee0d9410483b719f6474a03fc091014205cc03d807d016e007c04b805705b2572c01385c904d214fc07c80ff024201fc32e8706824311cc09484cf0daa40e2088d27d24bd03e682f86e520c5025e048817300f601f400f8269016e02842e480d105b2572c29f80ff012e10e430f8de30dca37a204bcdc71b961b546e2407b814202440b9809701f201ec88080b70222048498c8e4882430754719411182e6024403d9101016e03e402b8097014204c472640f9812e0284048817300f6440405b81111a86351c69f83f9087211b4255856b07da09c4991876b1a9e1d441738d4106ce03e2088c07b012244040208173016e028423980f10a12396408882f1054604fc27d8364822315ac72483f9087204849914097814202440b9811100ae01242e4807b12b609a416c80b72b9614fc07f812d07f24d3c3c3878b217604142b5828b0f26025c237814f087904b67268e4f0daa3952088c0910b9204441fd807b12b609a416c80d12b960e62088c09102e601ec4ad80b70222350a03dc173027a01ea050c0910ada05cc36c807d003e069c05082d102c206a40968145051601bc77b838320323fe40718504825b06a40b0812d014205cc36c8fe71b5106a6048816102e61b6405082d100fa007c0d3856d035205140dfd1b31dee1c547fc867b03c106a60b080a102e61b6403e801f012206a42e084f105be06fa0d4c1730db202847f381730db202840968161012213040a081a905264b341458ef7036240540fd8ff9047612c433d8f8f038506fe16581b0835311f46d54161825a05cc36c80a100fa007c05b809103520b640b0818b0b9209a4ae58ddb0a7e03fc36a8de0835302440b986d900fa007c09680a1016e062c6ec816180de0052096c1730db2028403e801f012203440968fe7201504b6096809102e61b6403e801f02ba00dc05080b7098203c40a0921303224b341e1814f018210d49168161063104b604881730db201f400f80d184d2172410a93f905920f5c9608053053102860b986d900fa007c05b8091014203440d4812d209205cc03e801f012213c42e080b706ae050416f92cd1ffa37048ac871b0eba40948298257055d04b604881730db201f405b801f014203440d4817300fa02dc0968027037e0dec82641bf82e606ae05b8ffc825b05cc03e812c835309a40c582d90b92572c82b840d20b9062e16c83dc814305cc36c807d003e02dc048811101e2062c13984150b8e0bc407582a306c604fc17080a127fa030c27584fb0432112c18985e506a5062e07881a90316498c284418b8316003a0d4c0f1011e32d47ff8109031713040a08191259a45dc1ec415da0d2105c2e084f1043646dc39490cf0b0d044613485c91daa4fe49608ce5241d03460b986d900fa08e205acde526324082048c13d012205747f38111012205cc00f81a7016a062c0ae81a901a207546d741a99bca347c0a2805d2041062e05a8173003e02441fd811108e610e40ae9079095606ac2ff415d816a3972088c0d1016a05cc04886d91fce4042068c0b50122017472e40b58122431c04880b501a2044421c856307f204c423684ab29061dac9b387870fae195c32c865f07fa4d3c6a78d411a9234fc26285cb07c619a43ff41319a8e4c6471c4111812205cc86386d881a302d4048856302e6007c1fc82950db210e406885cf042e11d408884ab290609c43c3865f269e0b1a088c17301220a5436c80b50ac60fe434a8049269e1e1c85d871f08de3814925814f064903460b98091052a1b6423980b50ac6007c0c5846d1cda1adc26b85a30f1e114463885751ce6197c0ae9030816b02440b9801f016a04c406c856307f20344a41878707fa044472d40d181a23962098c173003e03640b986d9016a024412f81730db204460e3900e81a3071c80640b58122158c0b9801f07f20a5416086d91cb2520c3c386b4812304f40b980b7209e0b5c0488173016e06a40df409181a205cc00f80b70352085c2e7847505ae02442398dc1004e044434180b508da12ac3228cad207102d681894bb20c5024616b8173003e034410b85cf08ea14742b181a7016e06a404882bb004e0444098902720ba120413180b48263173c260813103ca40e42d284b1123904c618281310c1904461f58485059a08ec08842bb82e604b605b8dc0812333ac6e28ce92062098c04840d18ac605cc05b81a901a204b415d81bf81e606fa15dce4d1a8638cc727846d24a217f41bd41bf836e3692096c0d108e605cc00f812d07be09940ae813f2b920bc427186510cfa186430b863e8327204c40e876c82bb09940ae412d825a03440b980b70352064c25581bf01e6372c6d98321231234d20dfc46d098a174448e864507a9064e2b1905f1ac640c2096c0d10ac605cc00f80b71c9a393c23684ab0b4604b4132815d1caa14fc32c868b0c6a1b14409876d10564504416415d8536023c09f815c825b168c0b980b71c9a12ac23684730ac60e6c71f812d1caa1a0c34586350d8a204c3b68825104210a4413412d88da158c26283eb0ba22cfc41194830f8e1e842bc836d090503460b980b703521b640df80d10326130409682d30ba616bc2ac8dcb05764052096c1a902e602dc36c80d1032613040df860d025a) (ReplayFast.packedGroup 6 0x500454d40738062000614582f3049e00140008686808b00c40228073014603cc00a80c481e700c401b804500e6028c07986a70b9e12e4092856b051603d433184ef2912101c012843526d21fc4386823b21c232442c740f585160bcc127800528e650d2079cd99052202e60ac8dd8814700c401b80a3024a12e407a85cf0442105c03c80e3017200b49b487070e1a42ec8d2818307860b341418093008e1bc205cc0a3003e00c401b80f301ea105c110807901c6173c21584b9024a02e407c83e5047650d438691a502fa05640d88fd481f300c400a8fd68173105c11080790b9e36245ae829b00ce00c401b807d0ada158c9358035188a03b405c827f012e431c78f40f58d4e00c2079c07f0d4d028e0188037003e03cc07a80150146415207ac07f20dd03ce7ef807f002a3f4a03fc29b00ce01fa039c0f3054a01140188037290e005403940f3808a00c401b8fdf005a03cc14880a705e6054c6e38deb07ce35e2079cfdf006200dc8d580150146417a062c6391b2901ce6ca8291029e054ca638d70808b01cc02280c5006200dc7e894971fb5031631c8030808b01cc0228031014e00c401b904b0147056414840458062011403980a300fa3f4429081b08147172428e826d0cf60634a834073808a00c400f80730c72365a039c5c90a3a531420991ab0a2610ac263855511fa1b447d64045814600c402280430a3a00c4a6282f9082617cc92d84cd015201cc31c8fe081530be428e80a928723e3403740738b4601e4039854d06e602ce22f842711f9028e018805d209e147431b803080df104c28e887d16c21b82022cdd303ce365a01bc03100fa007c0578037008a00547ce806f05b23e7a037c03101e602ca022c031016601f40578037003e028c13485c900de011203ace2f260a07dc28e84d319be01d2022c02723660a2c38a83830e12038c0228f892a4a51042808f9881730b2416783b1075102ce018801f00fa02bc05182690b920a6c0478d8700d3010410a8068814700dc018801f039100de018807d015e522c0188037003e03cc7d24045849603ea01bc01f1b0e00dc239803100fa02bca4780450536023c00f8215298a0be4209801b0a2601e405980b92872073c13280a30a4e3e8a051c07d2a2a16ec0504037803e361c00f91ab1f4100c604480370062018c06280f4806f00dc94580a281ef09148bc90da806f028c2e481dd006d03d604480f50db200c4024801f032a385207ac0a325160192051c089014502de9a7878721761c7c2378f13265e4db2052c65f024e12e401492e70dfe467c23d80f7090d028e018801f00c600dc052865b1c3e30cc25c91e70006394470483a7014502960188063014a02dc062d1e71c9102de00f803100c602942b18e1507f24d3c3c394831c35029601b803100ca523c03184b901ce015c00f80a51cb6168c01993cd29ae466c329842508462472052c03100c6019407384b900063802051d035024e4bdc737405ba5ea489a01bc031042602ba019c839106610a441a4031806200cc4ad8d44806700c414d805b006600dc10a80a30b9209a4034c2cf05920ec40ce8299061e01a49fe40a38062085401b895b00c611cc14d805b0066007c05185cf082e432ca6a8b5d08563624029805101ea131c62287c50ef20b340b583b702260312051c031042a028c4ad806300b60fec08180a51c02138472040a58062016c4ad80a31cba018c25c843918b21ea43d287510f160ffc002828b194d028e018895b00c901d626980a5065a0742018c0890146016c1fc80af00c600c42b5828b1a8e0564236879d0e3a0252018c5cf082e088401a807900ea038c029838f0c62018c21c80af097238a4018846b2489028e044805b07f6154c0318e2924f21e1c0828e5880b7016c4ad8e4900b6256c6a2812b12b6018c020821505f2104c5a2807916ba006c05980b9039e099406280a1061617949e940a1a6563112032c01f1c2d016e02d8089015e01942e780a11a86389c01a84170442432c2158079008e066c05183e504761be472640a39c4e0c7c72840a1811202bc25c8473003e010c095841103a61024a44843500fe34f45e78d4b102a1d3c8708c592a6635042058d3a80ff104402184090882074c27284f30b9e0884865842b00f22d746c4805300a20dcc21984c7188a0e3c34887c5199601fc32a40658112016c724808900ca3512048c11b02a64a0ca9940658256010c0448473003e531417c84130882019404885c9085652142638529184613a439b86670d220d2432a40918112010c03282f9086a104ca62812b015e12e492d85e7099a028c39b80970d5a39740488e40812f04d49954091851a3162032c413015e11cc00f809100ca1ab47008e411cb21d3c393957a812302bc25c8e5b1c52397470085a30ad62054124811b08de1a8203fc3b7059901ee24d81532505016e0448062803f05cc04880a100f601f400f807f012e00bc21c80b700924d3c98c91550f2204a43828ff92326016c0fb80e306c502de03d807f016e06dc6d340b7812e01ec05080f9095601fc0b9807d003e02dc2398509036e0ac207cc07b036e01fc806409780f606dc03f817300f601f40d5407f82e601ec03e801f0142024413480970092172403f934f0f0e1e4485d870522b24d1c8c9407f812217240b9807b00fa007c134809700ae)))) (q (q (q (ReplayFast.packedGroup 6 0xc425c862f01e650946d9920102660a4c798881902a611bc2ef40f38c5e169c1448dc1240204cc0a38f311f8a054c23794070312177c22d90290b96206a05bc03d0002001c05b942521f607340798ddd206a0da46f240f3839a43ec0038dcd0c5e50940038db4816f03e401e40a58fa61f643eb87090ebe4e440ba8082807b000401e80939c9201960db8000807b001c01e80630126134c1338065000e374a049d22f298a3732032d1ab20e100f603294c509a600f40db8e5c80f70a24018829304fa1884445406580ca523c25c8289000e00c414988af00f622d42d382bc80f710a445540738c5e35045f08be504b6183ca1a406982a654cc98e933c80cb00c402fc289004900f62d3815a804b0a4c15a816c8003001c0188001007a02347fc80251b4a50449008275026605247dc8f271ffe091419e874f0e4e504a012c031004a50449008413168a08ec0998c09008e3eec7948153063500f60008031007a017c87d8ffe80bf00c400380451b525044a6282f90826441c03c81c506f9011603e861a807b00040038031097200f46d290052402158c08a8133028e3c9c03d8ff8807b00f40e68024807b11cc018803d2402531417c84130266051c21a8441220e02f40568c091ff201e40b3804706e607a42a68143008a080c88d8227065e0bec1a7809a808b01e425c80310a9223f42c9859101261c5438c919f0f5e3164797957d204100f600380311b5e36446058d6d02a611bc3304001806200047fe8025006246ac80540258062001c6d34001806238d423980010062001c012803d1b4a32d41ab856b0d4649ac1258f27045e3fe201ecb4517be0684165856b05161a8a012c031004a18e47dc40258062009417c8435248200de31c8fbe804b00c41fb4001818a00c40009010804316f47fc4007804a001c010807d03ae1b62010c0250062007c01b8021000e384401e81bf1f0500f60eb8006804b05fc00340218042009401bc00705124c6412e86d8804b008400383f90062007c7c38563004a01f405b86d8804b001c00f802100623e1c01582f31c210086003804928d21bfc3c487090056039c7fa814f047e479c1548031003e008401294c7202d009600382a90056039c7fa815307f617e2010c02b00c64e348cc811504761a34810815103dd001e01e801f004a00c40038f7f24a21c543a580371c2a0dc400f80250062001c010403d803e009401880071efe494438a87c9006e385436c80571f3e1b9c8f894251f11001e022800700be009414e9101003e3dd2003c065291e017c92887150f921c740228037004a1b6400f806906f608b46058007007a06bc78940698a8647c47d9406580be494438a87c9008a00dc01286d9003e0a747bd91f128523dc202fc02500b700c400f8f80808b009401b8064804b039c012805f00b6494438c91a5008a01a496f827501e6039c84d9423014901a6022805b24a21c648d280e70bd6017c0128037015e3f4ca11859a808b016c92887170c864b9c002871b0eba1c543a5805f004a01a407b8289284a01cc022936e81ef01a402d92510e2e190c97380050e32469438a874b00be508ca128477206901a602d92510e2e190c97380050e2a1d2c07385eb004a11dc7eb405b804a00dc018805b0c363ffa02dc05f004a039c02480312136016c793854500d209d47dc405f804a039c01b803100c638cc25c828924a21c5438b874b0c864b9c02f8005052622bc45590d108520a9c2b940f3811a15140a4902706b23cfa052c08d0a8a3cc2039d05923d2409a034c54504760d5c994405b80620094802805b01ce12e40018f2702723fe409392f72001016e0128049006201b47dc402581ce016c012931f00d21bcc2f591011fbd01a602d8025220200c402d8025006e02bc805931f009200c40468ff9024e4bdc7df80f7203d009602d80e7006e018c07986f324a217ac38b87190c8646949739423004a52247ef8c2f0342391202dc03100d201cca4790fb00b60a2437992510e361d7405283d121224784a12903a814b494438b864325ce0014073805f0e32469438a874b0149016e02d90fb0062402a02dc0e7213612e401894251ff2049c02d814f26da3ca2039c06901ce00dc057807324a217ac38a87170e321d2c32191a525ce017c00280a508ee3fa2052c62921a101ce01880a5009201ca052c0310cde00c409392f71f7e029481040f980620df2034c03700d2523c07986f324a239d438a87170e96190c11992e681e700dc062c0311c6901a602b8031003e039c03482890de617ac7ef8411106622ac9e693d1052d01a601b803100d102be239861a80e7406c0368fbc80d30124711806d1c75011611d90d0806f00c400f80c5006e0c5c7bf403780fa02bc0138031003e523c01b86bd06f6047201bc07d015e523c0138031003e0dfc1bd80011f0d00c601b806901e601cc0228031003e370402e92ef04d2510407c8137013e4cd42c540f980fa3bdc34e40f58b92076a01bc0f300d2373403480f300e600c401b94971b8101ce079804500d201cca458dd281e700c40628036808b00c401b8045018b039c0fa406980ae01a402240a3810601be859948080d301bc03980a30536019c13485c900d1028e018805d209d01be0398215006200dca4794c508262d1427f80790036142c037856b051646ac84886a30476) (ReplayFast.packedGroup 6 0x260048001001e414403394c52356134c276801b198e407425084b9024a008200dd48f0826085403c801b0152194c69480a0801f0024000905100ce000417c91ab086a003c80e92412045003e8d58413298a00d404f807d00fe0bd42f3826f00a2093c39b809729210026000905100120adc839400980020e846ea400783e247d429d40018002001c36c81b70011001e000801f0012003c01e808d000e480409991011e2611bc0188f9707f2041c8d88f708063000400f92010266504411d9101011a00c401d8207298a0be42098585220e02f40568c0902ce01e402382e5065e3dd417d911703360ba404d8f10800f003c01e808d00120004003801f1b0600dc0838f12807b003c0048289000200c400f803d24025044099814704763c4c13c846f039a01141fc8439020e40d42b1922b24b1011631e8f9e807b003c0048001000e00c400f8d8d0b4e00f478980451b0a4d4c21c87c7078e47c4a128d82807b11bc2188d83028e508401e8d7e808b36342d3803b0266021c0ad84d303a61b746c5403da3620034036400f8012000400f81b71c2d002602d8001801215b4018801f001e00ec046803d00020a4c022804f05123d240a980f6809f3fe4795808b092615ac145833d02a6046411d819b24c2499c049874e800300f40078001097210e402f828900d201cc9008115009e3d2a039c001087212e402f8069007a0024007808d000e35bc1b48d7680bf003c018803d0972000421c8009011a3fe409383f90ad602449918f2c807b003c00f803781a61512007c001006e017c01b800f007a01cc25c8001087201a4702403d8012003c01e8473006e01ec04a807380020fe42b58072812b30ac1178e2d047a53c485a407b8062003c000803707f215ac0988073a4760baa01ec037001e00f40078e5880cb0fe49a1403d86d2390201bc009000200c400f803d006a0194031807b012a029433d814b02d200dc13982f106a60ccc9fe80c7072e0d1407084e6806f01cc89b8036814b3cac145815322964f3a04ac09f026a49ec0528cbd045e0252052c135298e19ac33d932b097e405406b83f525d60fa204ac0a71f7901ee0328063000200c43014073814e3c6a032c00f0189013e0ac94ad263a025201ec031001200040038d3f17be525c6d4803d1b220a4c14581b104760b2ca70814b09d62114118829e807b029c0004009809e01f4057804f001200f414480070062007c0328ddd24025044099814704763d6481a8153078a4d5419583d1087e105c2164065809e002401e8001097210e4034806500f601cca12903506d23d8203dc065009e00c49009411028e09e2039c1332401019601e84b9000210e4034804f0012001c0188d7b00ca04e481a836901690196027803b0012001c01e84b9000210e40348d7b0266021c11d8d9f262242d2027c001007a013c239805e809f00f4000804f00bf3f9c031404f801200f400084b9087201a40278fe71c11013e02f804f001200041fd80650aa240d2032c0010872002401e836900ca39ba02fc03100be00f2032c12722a9013e004803d0002001c7f38d4a8013013c004847300890026032804f000200f42d3856305120fec003803100e65044900823b022a04cc0a3829300f622b421b843b014a3cd46688cd502a64d4c0ad800924ea0cfc3e384d507961762052c289078a0cac7a4407b828e04cc4ae910714c202f41a888311172229445380e906c219241ed8f3507964faa039c5a7051202e4319933d1b321c6ca12875d0ae101960278001007a001c21c8073075618bc0329201028e40c2032cd9b284a40c2027c001007a169c2b18289009e11cc031802f05b6099c12d83350992463c052870f09ba2f2c3ff875d0a22191c94087e8809f000401e806500c600bc0274065800200f42b184b90872024403980651fce3812032c001007a01941fd803100f6154402f407b80f600f2039c46d0bad0196000800700620194031802f019501960008563007a001c25c8439012201cc69d8bd317aa0192039c03d000e01cc00084390756007c11580071a7a03cc6cd4065805e188a01ec03d21f600c4000803d00ca001c6d792012036040c0998f2e80cb019401e40938e4e0de2032c07d00ca02bc08a8001000e00c49008dab1b5211b421c812701623fe4a108d9080cb43ec000803100ca10e48054065806200042b183f9000e01949008133028e3fe404980b7201e135c80581d9039502de0188293082e5354883828b1159024e00080311f76083c80540659b564c8c6d4403d807a00c4808403d807a11cc03190c7000100f606280010062094c007d4970003000401e80650126001c018801f016e003a049c2890062024c02280f9000e3732049c08d051200c404980f9882651aa049c00701260da46da400f811a03e490081330292003a07cd0fb1b8502de0468289016e48040998293070e03de0b4885e816f36cc1b48dc48127001c6e74065812601940314093800200f405b809281e7049425c815905d649040798719234a115a079c15905ee0baa05bc4b90512001c0188043291202dc5a292ad052622bc21488b50b5606dc6a440b78086522401881b70d5d00f60008007007a02dc0798dc924020454099814702923d1481a905902a611bc25c852e81e703cc05b803d00fa02bc82440f3816e00f40008289000e)) (q (ReplayFast.packedGroup 6 0x1a4c254842724fe39f484c90a31fee40e423680448107000400180210536023c20995cf05f253141ef815f021a03c409f818f089a50dc077820300f22adc1dc8b6f072a0afc93f908880f746ac010c02100e304f4001403d87f200f2010c021000242140188071000241440188001000601748dd8435245a1e44388801b05b64212038d4a5004901b600088fd203a16cc84c406984e6138a033c11f0cb212dc1af40518b9a1ea2027c565049e463a023d04d0586414a022d2b521c60fc201ec0bb290500de0788041027e03ac17884d1208e030c1b2801d01fa186431583d30726063a015c13f05d9007e013922503fe1502007cab11292118455c400983fe152a001c0011f4e0024007802b007a011400f800125160234043801b006e008c07380031ea1011687d801f801e00f40188001003e41ea01ec02b001e104c0008169007900ae007800100f605a40158047004600840738044808f105c000803d80f6218a015c02b001e05a40448293000201ec033801a80570024007800100f605a4028802b0b8a00f2015c0010012003c0b4802b00f600c40278025251e011a028c00f000201ec0b480510852218a028c051000200240078169005601ec25f8047808e21ac03488712282161a034c6a50d3e21b4a2f886e80a300c4027802480570024007816900a200ac2e28581282a000403d803d808e12f4434402b80a2003c000807b02d200f403484190046039c5068ff5096600ac8304069800248040a4808710d100f602884d30012003c000803d0062013c01280690b0a19c433d80ff21ea0dbc02340698002124424a8435022a052c93980931e8e401c0369060807b134c000803d00d243d402384bd08a501a6238867126c612441da861312ae19040ce8ca880a30004007807b02d2108c431404fa92e0082023c0911cf900f60008031013638bc0104037800240fc1e2804e801f00dc007402380023752007c001007a008c018800f1baa0e14839400f8002003a011c2b7004500f601e802300020be421a8096807b002401192932465008e000802320a200046ea823f20f5008e0008023006200940108439012900960009072804700240128355013e04dca638035265608dc15c94d7061a036c05f92c5034a008c22140258012000404f81372612531c01a932b046e535c18680db017e069481b838129c100260048025008e00f402883c5000205a403d8069010e21a443084c70dbe21bc32f907280a3000481b403d806e00f2027c0011bbe013c8474047a1f600f60388009004a011c05081230482020c38691a500120f140388051008e0094000816900f6547401e84b31bcd01460048025008e029402880a7078a000424f824101061c348d28001010e060ca8e80e702b2379a053c001207e0e846df405180120a6c0238025000239e47348d4d1c8e12e432f80e723ce508c1e28259024e0144a9a8e530e660a0421a81ad09a6296a052c0710012009402380a102460f14120800101061c348d2858d096617bc6f340a1848200042f78dbe80e3002402380250002353472383c51ce2013e07384b302b2526c9798180808f00940048001008e01c402782410142029484b8f690972054c332873303bd02960048001004a011c038804f048202846fe80830e1a4694043800103be3d6c32f85bd1a5e134ca628f46814340fc79d84b908de06f427e80a12055013e0008e791cd2382c72384b9009d01c602380250012000403d91ab00e2090404983c50246020c38691a5237e05ec259846522aa4182049cf3b206244dc81540718002382c723806d1ce101a600090351ed201b484f4047804a002400080710126090424f8069014a425c023909e814b000404380830e1a469487091bf02b2423c62c843508720be48304069800201a481f40939cf2029473440718126009401a809f026e531c11b816f017e0ae406d92c3259e01c2049c0e3012600940048001014e029473c40a7897211cc012800900020904a1a80470e1a40c48d283c5093e060a052ce470be239c2049c0e3004a002400080ed046e39a4049903f093e0f14041870d234a021c0c140a1886a0be204dc09b02360494705409b8ef639a2012c001004a01ec0b4800905360a4c033c28510bd009609a910500ce009421a8001012f00c48398095a48241ea012c00929da0a6c14280248127425c12d8e68801f003c847408b882620ca043c4b30972423a033c14d0012021c0b48093000201ec0a5883f011602540c28f6300ce3db204ace711cfa019e25985b300cd024e0a58675097e1252048cf6d214644dc835408b9cf2045c7b4408780120a6ca6385e9010e0ae48a3408780120a6c149814b265617a4a63813b046e535c15c82b504f603749758087011605e4142898481172a9c2308aaa810f0a6c1498285128d01ee0a981591ec501ce21c84a2807b015c14d8861239200f2036c1530c0901a6a1a80ab2061019e431805f90d210a4435405b889e03542234051911e225c0e088a0809f126c3c181de808f02aca1a404580563fd201ec0e7105d002600d8009011200c60008e5e8013002400090848013002400dc0012025002602e80090036008600090508037006c8d582f9086a104ca5980011eb649047b1401b849e006a00fc00109663d446ea80e70799006e00085ef1ba9003e00083a11bcd) (ReplayFast.packedGroup 6 0x14463a4001800214520b4c00108fd059e000845882c30004147415b8002315a0acc00118a5055e0008ef482a7000461f415180023bb20a7c0011dc105360008ec882970004752414980023b0a0a2c0011aad050e0008eee8277000476b413580023a0a098c0011d0904b60008e908257000474041218002354208ec0011d0d046e0008e7e82330004746411780023a2a089c0011d8d043e0008c50821b00046fa41058002311a081c0011ab904060008c4a81ff000475540fb8002356207cc0011d5d03de0008eac81e700046aa40ef80023a5a075c0011d3503a60008e8e81c7000477940e180023bf206ec0011d95036e0008f0a81af000475340d580023b3a069c0011da503460008ecc8197000474c40c780023a7a062c0011dc9030e0008ee2818300046ad40bf80023afa05ec0011dd102ee0008ec48173000475040b780023be205ac0011db902c60008efa815f000477f40ad80023b62055c0011dd502a60008e9c814f000477840a580023c1a050c0011e05026e0008f04812f0004751409580023aea049c0011d7102460008e94811b000475e408b80023ac2043c0011d65020e0008f0880f7000476d407580023ad2038c001187500762d6857680374dac38691a50035005e00e8017017d01ae33c94850ba900c603780670b4200c4215406380023b6496a8eea806300042d0872b0b56169c2d684bf1e0a3c24754803100c6504490091db071a0a4c1e486e88063000425f92d51dca3bfc3958ea900d60454245848d00624c2c749406b800212fc96a8ee50e563aa403584970cf640e41f983c9024626fa035c435091201aa037c0011d8101b625a82d480cf000477340618b962bc2027c19f097501261de9341052d011e3d087c718e209ac1504045882607ca020c26d0b9243048a2803d8b92126201cc0011e0100c62598155271a1c1c3868797234a129422b9154804700b413084d900de0212010cc59231247c200fc3f9287a4d3a00dc4b900c10066a1191c3269d003e8f892390f8d00160ff800f000a3f2a007c2870b5607fc1568fcb0eb6002c380400983f200a4321873b0365001e2d391f12a5255c2001c241004e11b495b92a900264a32000c0070032003c10380030092009c000800927824a72004c01f0035000600380190006007c00780270002008401180010006001c00c8207001e009c004908080471efc21a8cc72046068426581108043001c00c82070006007c9498001001e009c80e80092125007e0038019040e000c2e481dd0002003c84081571fc5000e0008dd5000e0064103800308260be407881f3290a4bec045849d11e9006600090510032003c00f8027269e1e4438892a90002000c003800f003e0064a7a91cb0252009c9a787910e0a48d40718b9903ee0084011871125463f0a011c36309e9008600f800f004e00649a787910e0a2e640fb8787217653d411d80070b9252bc1644019803e003c01080190092000400d92ab1fc5006600090510042007c007800120e6000c00384c102820104013805b00361ec437f8715246a2e6407181f703fe090401191530b8213c421a928f00324ac43ea40258282027c33592d8804716748ac402180024144010800f003e015c00380030002005428e921f07ba3faa010c003000e172400f800f00ae0004134818b05b2416cae59093213203fc29f835d0a6201040c383df00ea492ca85401f800237540009051001e0084011801f0872009491687910e224b7400d402580023f8a010c035000603c400380010042416c26081410dc6484c96681fb00b64184abf906b08be011c2984021800241cc0078023006a000c37180208047000c00f800700024cb40808025001e414421c922d0f0e1e348708439000e1724000907b1fc6145c01e90370cae510a00fc0011baa000c09e8001003e11cc01b85090062542c8e59050803f001c00f800302ba0104000800f20a2008600180f1000e000401790730982050496680c1086a0ffc3c3879121761c4428c801a803f000c0688006801f000c09e8030800f01c400090850042001ca4780310002008c024800f0036489438390bb244e053c00f800300024f0c9258f50803f4aac7f7400f804e0084a4784110006000414d85cf2b9e023c395804303a610240128d1520f642247f180390646102c81b40078062003c0038001008a420400f801a808b000418e8db080733d440339088800f00c40108001004600e483d8001004a420423684ab0c8a0124013810f0002001c68a8f51206e0e9c7f14039804200c400780230006009c26086cf0c5a168432b804e8047008c007c001210a011403d800300420be4a428435298a104c000800f010e020c022800f0002000c01094c508260be421a948500f6021c1278039012241a407880790a9a0f842a4845f06ea01b4254950b01190246022800f0002000c01094c508260be421a948500f6021c127861d041a46dc078864100f2402422f83e1095213145c185d3022a01b4046c46d27bd021e2698e711c8e38f473480f104b2081403c8e7d0a9a131422f400f80425314209800305f2011404380f100f21534a47948504f60bfc0074087808a000c0108413036a0832041c31d2045011600090850002000c010807b0536023c20995cf05f25214a6280830d06057c08680f1286e03bc101845f07ae))) (q (q (ReplayFast.packedGroup 6 0x10e405a81ed01a101a6034812922a60342034c0850e161c343c590e1269e497c05a40618096053c21c8059809a454a025c1510006002c17c94c5086a134c025805901de090410280b880b30be421a94c5082603c403c948500de15340fb84d304b649942d982050f9617543cc8549244202da025c0a70016010c20982f9015203c483484c500f24024a42834108bd002ea4b80ad0016013402c815109a650d4387804b291e032c21a85ed019e01d2025d4350e1e1144025800305f210d427e841f29820282005c04d292e053405f800b09a60166a628002801750d438690e1024a05cc0058113019610d40b6400b8aca01c40a994350e16190c3878751024a028c005810305f210d409281730e1a43840b6405581b6030c2db812c80a752540a4404d849e09040a6404b84b64322023c95903fe01ba01ed0fb021a02f425980330b4616ac0a8800f00dd00eea4a810c804f105c25f85cb0855002e127802723d64734005804d009608049c782350746058200fc01f015200a62608053060e0c340a080f123de06440f1852b02e1007e00f803b07f6014c295803d03c607ac21c94f5047647bc01492ef0591007e01d83fb00a614ac02381e323de078c04b90cd003d00ee01d8047005e10e402081110179011e1838303061e0c340718417044500ee01d803d0083047c08e403d806a014c1838303061e0c3406380f1252218ac0a492cb010d00ee029830706060c3c1868e2f2396136c063808701e218aa014c0ef18f203aa00fc053082e470408680ef24da03aa00dc417060e0c0c187809880330c1c17e8303061e0c3437a8078802b02b40a18007021a172400a80af0031003e10385c9020602ac05481dd001d006605e8525014d004e87d8156801f022c0fe8247239a1bfc38487390b0605dc07a80d48013158c0304003817a050c0048019021a000c08140098286003400c810d020601bc0078055002600242d285a3003602aa004c013003e002434586590d36158c20885cf008e19b4a41401f8026002400dc4110116029c13095cf015217b421a80ca8013022c055826109b207f400483292b161f1a009d48f0156168c00980a70ba2206cac5870726d6037c0544013a91e02ac2d1869b02161a2c256865908da158c055863503261b12007c46701590036006810302860064086800f01790036009800d028602f42368103003204342b58029003e03ac092801b29e20e1a014c01302a2003413685c90206050c05e80290156010401e90c12b960efc537846d003e1b540624013820605440068029015609b42e4829b011a010401e83df076e01a4210400d805202ac01480bd02a200640868103004e050c2b5800301aa04a46b4824b07f2004c00680850e1e1c2c38687510c86438411a8321050600ec053806f011a17146f784c507d609a4365403b8206009c06280bf2b9647ac075402982a2081c0818019021a054405e85c108da009c25580ad269e0bbc3c886570e220aaa00cc02924a600a40a18005000e040c0a78089027a05340a5934f00321e4481a8705284247340fc8092805304f40038143000a040c0a390350296022401d814d01ca053c07394230e661cd439c864323ee00e4a4781d30126134c01481f904a20162072c143000a001c0a58103011205340a380192069034e87d810c819f00b4a9b40cb882251fa060c4bf25c902ee2e280af897e19c4028408d800e0434054806f26d617243858643239a07f40ee808a80fb00bc01380c080c3096c6f6918e80a3033c11d95b8804312ac05e400f800601ba004c143015617dc045400782860224a0a813d0152509c03790fb00ce09dc0039031020e045a003c06f04ee0474a9680d4800b001400385a7042200140d380070012008400784d309be1d54060400f800a178c003c08900dd0016057817900420014007800700a2018407c9585023501860288021001e001c00280af02f2256c05f958502550146010800f000e0014057817900a2256c09c80bf1ff2049c25c822480a3032c007d42700a205e4010806101f6003c090406180a20184057817902ce01f49a4813480fb02bc00c817880c301442d38005015e01f40984051a84a02ec2d3829b000a02bc0bc8021001203e4079811b00a202341498287269a01847ef40bb8b4e0a6c00280af02f2008409c800901f203cc1498243050e4d347ef8061011a4a04a948d2a800b05e400280bb0b4e5094004875509a654e43e390e908ee004ca7f807481770224a1280fe800b001405d80cb811203fa05dc95b1ff2256ca4781130b4602bc0bc8563049a462c05d4007828a256c0794005815e05e40108005000e03ea002c0af02f2090c00380f7291e001406940af827a02a203ed52701a100fe25984bd015d0086044806f004200fc209875509a632dc21a9201022a504411d807d21921f34870813d02f501962d185a50135008687d80672402045409e81470266022405684390042032c78980ef08de0392010c4b90ac610e4032812b004204d2032c46f00c900fe0bc84130eaa134c65b843524020454a08823b0ac600fc86487cd21c242e405e403f8112104ca08823b097200fc337417b8db2497c05c4179a1f6019a004c17b02f2104c081808b04aa1364004872082f702ac2088179815a05d68d7808a82db03bc85c80ba82d70e7ca8040518cb2) (ReplayFast.packedGroup 5 0x34c011801b005a4ac40158035296e0ce403b84630e92005a016c38f0057086c0ba4027a98e05bc11b82b9223e1d4c07685d48047025c2dc809a8043108c00cc009002210ac20b8039012e02dc050809b00ca01b2004c027097e034c01780390142169c004401181a6090401785a1003212fc2e58039012e02dc05082db0ac61c1c8c780110cae478c08c4019884e0a6c2e98417277e1c3c22888f72b7200fc32b80d721e6052a005c003000a034c081824123321c3c228870722a610dc21d8435062a0fe40a1800b003213040a080c9004256c432b90f302b2056c05895b501d10086260829b26e210d402c4019805e0fe405c814b296a09042b185a70e0e454c8c7930f086a195c9858f128017050c06981030156039c0b9829b0016531c9848137046e01241dd9531106220f42ca80331072172c01f400b817a039c25991270239001600080668007000400180ad000a055c063813d021a01740294005815a000c87d810d000a002c1bb865702a200bc2d8825b05b9004e2609213028203c40c883b3033200d4084917702e2082c904809d037653da005d0fb0015001687d810d00ba052c07790fb0075000e00180ad000a002e086805d029a093c06680dc800b000c000808921f60522001c005021a000ca4a80ac800b00040bc40038006040c01a800102ae053c87d800102ae0434965802f0126090404091530e1e1c2c38684350eba1e2c8d2839109a6002c0fb81a3021a020438691a50002055c14d90351c26048c1e282e30eee0cec9848004801710d400081570566020c25f80c124d240d4002c0e90c0e02c2001c29b0002473c37f87090006053c002810d009a4efa002c0010025000e8e786ff0f121c2491290e7021a43ec03d400182a200040868005027a000c06b81b9240212e409d847902d1000600180010016054400c82950159006600580f100024cb401a815108260be40af80212b9e10d4a4282f525f6179c22f838900460194213806a80170544054800b00065314000841308e601fc26982f9089210d400c4023812a04b401682610a1d006609281430156013c01180a70116174410a8019058a01e2005c0ad00ba0006005804b00c20004001802b015900de09f80f1006a027c9258375025e49ec0b18a0924ad00ae01b824f003e022c037843901e200d423984df268a087c3c78115025201042289047013e492ca67837524ca05940b180fd064e282492b81970056131481c403781d603bc03980908003002c0258061049e0004a7a80ea8003012c2398001006e000a000c04b00c2093c23980690a1203640558001074a02b2034c04b00c2093c081807d00d2)) (q (ReplayFast.packedGroup 4 0xbe45a28435011602a435480bc801300140018001000e043403380a9292e02b2002c009020a0012004c00900061474000856d00ce01bc00685ab008a104c17c80f125f65214059400980061474000856d0b920024033800d008a104c07892fb014e16a403540098536023c002c17300060004003810d0ada019c08080bd015a003423684ab005e007c9cd8129008200dc06a40038002000c00291bb088a0052002c0030282130428e8001000a010c10e9293098646ac222805b0c7608a40238102800b000c0a084c1000202f403780ad07f24b3401280a70afa0472001c001000e04340548003020646ac056801500de16ac05d85b9014d000e0008007021a015c00185ab00de003c00a4003815202f425980e70002001c086805700664f34a6b94c7023a449c0aa80ad00be460a000c001000a46aca4391830206050c0a88003001202ac07385a3007a02f49e694d70966531c02f8155023900260548003800244940024001800a034c056800100ba01ba000c0ad05360014001800b000213040a086e301e200a4909810f06ee004c1979165002e47ba000c00b0006001406980110012008400080a501ae038406d80550b66009a000c02100120044069829b000200c40138019029603a404185b70161006600880090032008414d80010062) (q (ReplayFast.packedGroup 2 0x2f4037808b003a029a002c00500060004003810d015602b42e080af0002001c0868005002a01bc00480a9028616fc05340098002000c05585c1000a00540378143015a001c08684c1028202f496680a70d1612c42d6855d00a100160018001040e02aa001c1430002001c086856d000600140048067001a) (ReplayFast.packedGroup 1 0x18001000e04342b6800500ce0034031802f08720024054816b0179002600180ab000215b40028067001a050c996815d20d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29339 : (runProg 6 (evenMask 217) (s29339,get4 s29339 0) p29339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h72 h74 h85 h102 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R Z7647 u111 111),(R u1 Z3 1)⟩,⟨Z1009,Z5192,Z1009,Z1009⟩,⟨(R (R Z1735 u36 36) u38 38),Z6020,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u57 Z2949 57),(R (R Z6923 u35 35) u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4794 u8 8) u72 72),(R (R (R Z7792 u35 35) u99 99) u119 119),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1147,Z5405,Z1147,Z1147⟩,⟨(R Z2351 u38 38),Z6334,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3207,(R Z7056 u71 71),Z3207,Z3207⟩⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1383 91),Z5574,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2588,(R (R Z6579 u35 35) u99 99),Z2588,Z2588⟩,⟨Z3353,(R Z7167 u71 71),Z3353,Z3353⟩⟩,⟨⟨(R Z802 u8 8),Z5086,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1531,Z5797,Z1531,Z1531⟩,⟨Z2792,Z6781,Z2792,Z2792⟩,⟨Z3616,(R (R Z7425 u35 35) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4583 u36 36),(R Z7679 u111 111),(R u65 Z31 65)⟩,⟨Z1034,(R Z5317 u36 36),Z1034,Z1034⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z6066 u35 35) u99 99),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u121 Z2982 121),(R Z6944 u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4811 u8 8) u72 72),(R Z7847 u111 111),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1206,Z5445,Z1206,Z1206⟩,⟨Z2401,Z6387,Z2401,Z2401⟩,⟨Z3267,(R (R Z7077 u71 71) u111 111),Z3267,Z3267⟩⟩,⟨⟨Z681,(R (R Z4887 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1402 27),(R Z5667 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2649,(R Z6686 u111 111),Z2649,Z2649⟩,⟨Z3441,(R (R Z7311 u35 35) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z866 65),Z5106,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z5841,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2859,(R Z6804 u119 119),Z2859,Z2859⟩,⟨Z3742,(R (R Z7455 u35 35) u99 99),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4752 u8 8) u72 72),(R Z7724 u111 111),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1098 21),Z5352,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u74 Z2152 74),(R Z6126 u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z3102 u108 108),(R (R Z6983 u35 35) u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4832 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1242,Z5479,Z1242,Z1242⟩,⟨(R u104 Z2476 104),Z6478,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3283,(R (R (R Z7109 u35 35) u71 71) u99 99),Z3283,Z3283⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4903 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1470,Z5735,Z1470,Z1470⟩,⟨Z2682,Z6720,Z2682,Z2682⟩,⟨Z3508,(R Z7357 u111 111),Z3508,Z3508⟩⟩,⟨⟨Z920,(R Z5148 u36 36),Z920,Z920⟩,⟨(R u91 Z1598 91),Z5866,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u104 Z2897 104),(R (R Z6839 u35 35) u99 99),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3794,Z7509,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4773 u8 8) u72 72),(R (R Z7761 u111 111) u119 119),(R (R Z167 u8 8) u36 36)⟩,⟨Z1114,Z5382,Z1114,Z1114⟩,⟨(R u44 Z2233 44),Z6250,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3179,(R (R Z7008 u35 35) u99 99),Z3179,Z3179⟩⟩,⟨⟨Z560,(R (R (R Z4849 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5529,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2563,(R Z6526 u119 119),Z2563,Z2563⟩,⟨Z3308,(R Z7134 u71 71),Z3308,Z3308⟩⟩,⟨⟨Z744,Z5061,Z744,Z744⟩,⟨Z1507,(R Z5765 u36 36),Z1507,Z1507⟩,⟨Z2699,(R (R Z6743 u71 71) u111 111),Z2699,Z2699⟩,⟨Z3564,(R Z7389 u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u27 Z954 27),Z5174,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,Z5985,Z1647,Z1647⟩,⟨(R u121 Z2933 121),Z6873,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3830,(R (R Z7536 u35 35) u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,Z7651,(R u1 Z9 1)⟩,⟨Z1016,Z5221,Z1016,Z1016⟩,⟨(R (R Z1760 u97 97) u102 102),Z6038,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u57 Z2953 57),Z6929,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4798 u8 8) u72 72),(R (R (R Z7796 u35 35) u99 99) u119 119),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1158,Z5411,Z1158,Z1158⟩,⟨Z2367,Z6354,Z2367,Z2367⟩,⟨Z3211,(R Z7062 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4871 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1388 91),Z5584,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2592,(R (R Z6587 u35 35) u99 99),Z2592,Z2592⟩,⟨Z3373,(R Z7171 u71 71),Z3373,Z3373⟩⟩,⟨⟨Z815,(R Z5092 u36 36),Z815,Z815⟩,⟨Z1538,Z5808,Z1538,Z1538⟩,⟨(R (R Z2802 u102 102) u117 117),Z6787,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,⟨Z3633,Z7434,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4719,Z7693,(R u1 Z38 1)⟩,⟨Z1038,Z5327,Z1038,Z1038⟩,⟨(R u104 Z2054 104),(R Z6082 u111 111),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6950 u35 35) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4815 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1219,Z5458,Z1219,Z1219⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,⟨Z3271,(R Z7081 u71 71),Z3271,Z3271⟩⟩,⟨⟨Z691,(R (R Z4891 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1422 91),Z5676,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2656,(R Z6696 u119 119),Z2656,Z2656⟩,⟨Z3447,(R (R Z7334 u35 35) u99 99),Z3447,Z3447⟩⟩,⟨⟨Z890,Z5112,Z890,Z890⟩,⟨(R u27 Z1570 27),Z5850,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2864,Z6823,Z2864,Z2864⟩,⟨Z3747,(R Z7474 u111 111),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4759 u8 8) u72 72),(R (R Z7735 u35 35) u99 99),(R u1 Z89 1)⟩,⟨(R u21 Z1102 21),Z5366,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u74 Z2163 74),(R (R (R Z6135 u35 35) u71 71) u99 99),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z3112 57),(R (R Z6992 u35 35) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4836 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1250 u72 72),Z5492,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2490 57),Z6496,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3290,(R Z7115 u71 71),Z3290,Z3290⟩⟩,⟨⟨(R u74 Z715 74),(R Z4956 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1489,Z5747,Z1489,Z1489⟩,⟨Z2686,Z6727,Z2686,Z2686⟩,⟨Z3517,(R (R Z7364 u35 35) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z926,(R Z5152 u36 36),Z926,Z926⟩,⟨Z1622,Z5872,Z1622,Z1622⟩,⟨(R u104 Z2901 104),Z6845,(R u104 Z2901 104),(R u104 Z2901 104)⟩,⟨Z3811,Z7516,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4777 u8 8) u72 72),Z7767,Z181⟩,⟨Z1134,Z5387,Z1134,Z1134⟩,⟨(R u44 Z2242 44),(R Z6276 u111 111),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3187,(R Z7025 u119 119),Z3187,Z3187⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4853 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1330 u10 10),Z5537,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2573,(R Z6549 u111 111),Z2573,Z2573⟩,⟨Z3314,(R (R (R (R Z7140 u35 35) u71 71) u99 99) u111 111),Z3314,Z3314⟩⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z5069,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨Z1511,(R Z5775 u36 36),Z1511,Z1511⟩,⟨(R u37 Z2714 37),(R Z6747 u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3574,(R Z7395 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R u91 Z971 91),Z5178,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,(R (R Z5993 u35 35) u99 99),Z1651,Z1651⟩,⟨(R u121 Z2937 121),(R Z6877 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3854,Z7554,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R (R Z7657 u35 35) u99 99),(R u1 Z16 1)⟩,⟨Z1025,Z5281,Z1025,Z1025⟩,⟨(R u104 Z1856 104),Z6046,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 Z2974 121),Z6934,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z4803 u8 8) u36 36) u72 72),Z7837,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5416,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2376 u102 102) u109 109),Z6359,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3241,(R (R Z7066 u71 71) u119 119),Z3241,Z3241⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4876 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1392 91),Z5605,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2618 u35 35),(R (R (R Z6593 u35 35) u99 99) u119 119),(R Z2618 u35 35),(R Z2618 u35 35)⟩,⟨Z3380,Z7296,Z3380,Z3380⟩⟩,⟨⟨(R Z825 u72 72),Z5097,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1548,Z5813,Z1548,Z1548⟩,⟨Z2811,Z6794,Z2811,Z2811⟩,⟨Z3641,Z7440,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4737 u8 8) u72 72),(R (R (R Z7700 u35 35) u99 99) u111 111),(R u1 Z45 1)⟩,⟨(R u21 Z1044 21),Z5333,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2106 121),Z6090,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3052,Z6956,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4820 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1226 u8 8),(R Z5465 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2441 44),Z6399,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3275,(R (R (R Z7086 u35 35) u71 71) u99 99),Z3275,Z3275⟩⟩,⟨⟨Z701,(R (R Z4895 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1426 91),Z5696,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2665,Z6700,Z2665,Z2665⟩,⟨Z3469,Z7343,Z3469,Z3469⟩⟩,⟨⟨Z904,Z5129,Z904,Z904⟩,⟨(R u91 Z1584 91),Z5854,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2872,(R Z6827 u119 119),Z2872,Z2872⟩,⟨Z3756,(R (R Z7481 u111 111) u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4763 u8 8) u72 72),(R (R (R Z7739 u35 35) u99 99) u119 119),(R u65 Z116 65)⟩,⟨Z1106,(R Z5373 u36 36),Z1106,Z1106⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z6156 u71 71),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u121 Z3138 121),Z6998,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4840 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1254,Z5498,Z1254,Z1254⟩,⟨(R (R Z2537 u97 97) u117 117),Z6509,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3296,(R Z7122 u71 71),Z3296,Z3296⟩⟩,⟨⟨Z725,(R Z5018 u36 36),Z725,Z725⟩,⟨(R Z1498 u85 85),Z5751,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2690,(R Z6732 u71 71),Z2690,Z2690⟩,⟨Z3524,(R (R (R Z7368 u35 35) u99 99) u119 119),Z3524,Z3524⟩⟩,⟨⟨Z931,Z5159,Z931,Z931⟩,⟨Z1634,(R Z5958 u71 71),Z1634,Z1634⟩,⟨(R u104 Z2905 104),(R (R Z6852 u35 35) u99 99),(R u104 Z2905 104),(R u104 Z2905 104)⟩,⟨Z3817,(R (R Z7522 u35 35) u99 99),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4783 u8 8) u72 72),(R (R Z7784 u35 35) u99 99),(R Z188 u72 72)⟩,⟨Z1138,Z5394,Z1138,Z1138⟩,⟨(R u37 Z2291 37),Z6305,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3198,(R (R Z7029 u111 111) u119 119),Z3198,Z3198⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4857 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u74 Z1350 74),(R Z5547 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2580,Z6555,Z2580,Z2580⟩,⟨Z3319,(R (R (R Z7144 u35 35) u71 71) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5076,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨Z1518,(R Z5783 u36 36),Z1518,Z1518⟩,⟨Z2768,Z6769,Z2768,Z2768⟩,⟨Z3589,Z7400,Z3589,Z3589⟩⟩,⟨⟨(R u91 Z980 91),Z5183,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z6006,Z1655,Z1655⟩,⟨(R u121 Z2941 121),(R Z6881 u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3861,Z7561,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3995 u8 8) u72 72),Z7674,(R u65 Z21 65)⟩,⟨Z1029,Z5305,Z1029,Z1029⟩,⟨(R (R Z1868 u99 99) u108 108),Z6058,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2978 121),Z6940,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4807 u8 8) u72 72),(R Z7842 u119 119),(R u1 Z417 1)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),Z5431,(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,⟨(R Z2381 u102 102),Z6364,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R Z3263 u111 111) u119 119),(R Z7071 u71 71),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z674,(R (R Z4883 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1396 27),Z5661,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2645 u99 99) u119 119),(R (R Z6600 u35 35) u99 99),(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,⟨Z3386,Z7304,Z3386,Z3386⟩⟩,⟨⟨Z830,Z5101,Z830,Z830⟩,⟨Z1552,Z5820,Z1552,Z1552⟩,⟨Z2824,Z6800,Z2824,Z2824⟩,⟨Z3666,Z7447,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4747 u8 8) u72 72),(R (R Z7704 u35 35) u99 99),(R u65 Z65 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5339,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2128 44),(R Z6114 u71 71),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z3074,(R Z6977 u111 111),Z3074,Z3074⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4824 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1231,(R Z5470 u36 36),Z1231,Z1231⟩,⟨(R u44 Z2448 44),(R (R Z6458 u35 35) u99 99),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3279,(R Z7092 u71 71),Z3279,Z3279⟩⟩,⟨⟨Z705,(R (R Z4899 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1430 91),Z5707,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2677,(R Z6710 u119 119),Z2677,Z2677⟩,⟨Z3489,Z7350,Z3489,Z3489⟩⟩,⟨⟨Z910,Z5135,Z910,Z910⟩,⟨(R u91 Z1591 91),Z5860,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2881,(R Z6834 u111 111),Z2881,Z2881⟩,⟨Z3784,Z7502,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4767 u8 8) u72 72),Z7756,(R Z162 u8 8)⟩,⟨Z1110,(R Z5378 u36 36),Z1110,Z1110⟩,⟨(R u44 Z2226 44),(R Z6160 u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3172,(R (R (R Z7004 u35 35) u99 99) u111 111),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4845 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5510,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2554,Z6518,Z2554,Z2554⟩,⟨Z3302,(R (R (R Z7128 u35 35) u71 71) u99 99),Z3302,Z3302⟩⟩,⟨⟨Z733,Z5029,Z733,Z733⟩,⟨Z1502,(R Z5758 u36 36),Z1502,Z1502⟩,⟨Z2695,(R Z6737 u71 71),Z2695,Z2695⟩,⟨Z3546,Z7385,Z3546,Z3546⟩⟩,⟨⟨Z935,Z5164,Z935,Z935⟩,⟨Z1641,Z5973,Z1641,Z1641⟩,⟨(R u57 Z2929 57),(R Z6869 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3825,Z7530,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4787 u8 8) u72 72),(R (R (R Z7788 u35 35) u99 99) u111 111),(R Z192 u72 72)⟩,⟨(R Z1143 u85 85),Z5400,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2342,(R (R Z6313 u35 35) u99 99),Z2342,Z2342⟩,⟨Z3203,(R Z7034 u119 119),Z3203,Z3203⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1378 91),Z5569,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2584,Z6566,Z2584,Z2584⟩,⟨Z3339,(R (R Z7163 u71 71) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z789,Z5082,Z789,Z789⟩,⟨Z1525,(R Z5787 u36 36),Z1525,Z1525⟩,⟨(R Z2777 u38 38),Z6775,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3603,Z7407,Z3603,Z3603⟩⟩,⟨⟨Z1001,Z5188,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6014,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2945 121),Z6917,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3868,(R (R Z7634 u35 35) u99 99),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,Z7648,(R u1 Z5 1)⟩,⟨Z1011,Z5199,Z1011,Z1011⟩,⟨(R Z1737 u38 38),(R Z6022 u119 119),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2950 57),Z6926,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4795 u8 8) u72 72),(R (R Z7793 u35 35) u99 99),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1148,Z5408,Z1148,Z1148⟩,⟨(R Z2353 u38 38),Z6335,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3208,(R Z7057 u71 71),Z3208,Z3208⟩⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1384 91),Z5576,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2589,(R (R (R Z6582 u35 35) u99 99) u111 111),Z2589,Z2589⟩,⟨Z3355,(R (R Z7168 u71 71) u119 119),Z3355,Z3355⟩⟩,⟨⟨(R Z803 u8 8),Z5087,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1533,Z5799,Z1533,Z1533⟩,⟨Z2794,Z6782,Z2794,Z2794⟩,⟨Z3619,Z7428,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4659,(R (R Z7680 u111 111) u119 119),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1035,Z5318,Z1035,Z1035⟩,⟨(R u104 (R u103 Z2042 103) 104),(R (R Z6068 u35 35) u99 99),(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6947,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4812 u8 8) u72 72),(R (R Z7848 u111 111) u119 119),(R u65 Z443 65)⟩,⟨Z1208,Z5451,Z1208,Z1208⟩,⟨(R Z2403 u39 39),Z6389,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3268,(R Z7078 u71 71),Z3268,Z3268⟩⟩,⟨⟨Z685,(R (R Z4888 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1403 27),(R Z5670 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2651,(R Z6688 u111 111),Z2651,Z2651⟩,⟨Z3443,Z7314,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z872 65),Z5108,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1564 27),Z5847,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2860,Z6805,Z2860,Z2860⟩,⟨Z3743,(R (R Z7457 u35 35) u99 99),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4753 u8 8) u72 72),Z7727,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1099 21),(R Z5353 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2160,(R Z6130 u71 71),Z2160,Z2160⟩,⟨(R Z3103 u108 108),Z6986,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4833 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1245,Z5480,Z1245,Z1245⟩,⟨Z2477,Z6482,Z2477,Z2477⟩,⟨Z3284,(R Z7112 u71 71),Z3284,Z3284⟩⟩,⟨⟨Z711,Z4925,Z711,Z711⟩,⟨Z1476,Z5736,Z1476,Z1476⟩,⟨Z2683,Z6721,Z2683,Z2683⟩,⟨Z3510,Z7358,Z3510,Z3510⟩⟩,⟨⟨Z921,(R Z5149 u36 36),Z921,Z921⟩,⟨Z1606,Z5869,Z1606,Z1606⟩,⟨Z2898,Z6842,Z2898,Z2898⟩,⟨Z3795,(R Z7510 u119 119),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z7762 u111 111),Z175⟩,⟨Z1115,Z5383,Z1115,Z1115⟩,⟨(R u44 Z2235 44),Z6252,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3180,(R Z7022 u111 111),Z3180,Z3180⟩⟩,⟨⟨Z565,(R (R Z4850 u8 8) u72 72),Z565,Z565⟩,⟨Z1307,Z5530,Z1307,Z1307⟩,⟨Z2568,(R (R Z6534 u35 35) u99 99),Z2568,Z2568⟩,⟨Z3309,(R (R Z7135 u71 71) u119 119),Z3309,Z3309⟩⟩,⟨⟨Z751,Z5065,Z751,Z751⟩,⟨Z1508,(R Z5771 u36 36),Z1508,Z1508⟩,⟨(R u37 Z2703 37),(R Z6744 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3566,(R (R Z7390 u111 111) u119 119),Z3566,Z3566⟩⟩,⟨⟨(R u91 Z964 91),Z5175,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1648,Z5986,Z1648,Z1648⟩,⟨(R u121 Z2934 121),(R Z6874 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3835,(R (R (R Z7537 u35 35) u99 99) u119 119),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R (R Z7654 u35 35) u99 99),(R u1 Z10 1)⟩,⟨Z1018,Z5233,Z1018,Z1018⟩,⟨(R (R Z1761 u97 97) u102 102),Z6040,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u57 Z2954 57),(R Z6930 u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4799 u8 8) u72 72),(R Z7833 u111 111),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1164 21),Z5412,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2368,Z6356,Z2368,Z2368⟩,⟨Z3219,(R (R Z7063 u71 71) u111 111),Z3219,Z3219⟩⟩,⟨⟨Z647,(R (R Z4872 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1389 91),Z5586,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2593,(R (R Z6588 u35 35) u99 99),Z2593,Z2593⟩,⟨Z3375,(R (R Z7172 u71 71) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z819,Z5093,Z819,Z819⟩,⟨Z1539,Z5809,Z1539,Z1539⟩,⟨(R (R Z2803 u102 102) u117 117),Z6789,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,⟨Z3635,(R (R Z7435 u35 35) u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4723,(R Z7695 u119 119),(R u1 Z39 1)⟩,⟨Z1039,Z5329,Z1039,Z1039⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R Z6084 u111 111),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6953,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z491 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1223,Z5461,Z1223,Z1223⟩,⟨(R u44 Z2436 44),(R Z6394 u119 119),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3272,(R Z7083 u71 71),Z3272,Z3272⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4892 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1423 91),Z5677,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2658,Z6697,Z2658,Z2658⟩,⟨Z3449,Z7337,Z3449,Z3449⟩⟩,⟨⟨Z896,Z5113,Z896,Z896⟩,⟨(R u27 Z1571 27),Z5851,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2866,(R Z6824 u111 111),Z2866,Z2866⟩,⟨Z3749,Z7475,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4760 u8 8) u72 72),(R (R (R Z7736 u35 35) u99 99) u111 111),(R u1 Z90 1)⟩,⟨(R u21 Z1103 21),Z5370,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2164 u108 108),(R (R (R Z6136 u35 35) u71 71) u99 99),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z3117 57),Z6995,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z512,(R (R Z4837 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1251 u72 72),Z5493,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2516 121),(R (R Z6497 u35 35) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3291,(R (R Z7116 u71 71) u119 119),Z3291,Z3291⟩⟩,⟨⟨(R u74 Z716 74),(R Z5013 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1494 u85 85),Z5748,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2687,Z6728,Z2687,Z2687⟩,⟨Z3519,(R (R (R Z7365 u35 35) u99 99) u111 111),Z3519,Z3519⟩⟩,⟨⟨Z927,(R Z5153 u36 36),Z927,Z927⟩,⟨Z1626,(R (R Z5918 u35 35) u99 99),Z1626,Z1626⟩,⟨(R u104 Z2902 104),Z6847,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3813,Z7518,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4780 u8 8) u72 72),(R Z7768 u119 119),Z182⟩,⟨Z1135,Z5388,Z1135,Z1135⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6280,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3192,Z7026,Z3192,Z3192⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4854 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1331 u10 10),Z5540,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2574,(R Z6551 u111 111),Z2574,Z2574⟩,⟨Z3315,(R (R (R Z7141 u35 35) u71 71) u99 99),Z3315,Z3315⟩⟩,⟨⟨(R Z773 u111 111),Z5072,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1513,(R Z5776 u36 36),Z1513,Z1513⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6764,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3575,Z7396,Z3575,Z3575⟩⟩,⟨⟨(R u91 Z973 91),Z5180,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,(R (R Z5995 u35 35) u99 99),Z1652,Z1652⟩,⟨(R u121 Z2938 121),Z6878,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3858,(R Z7555 u119 119),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3888,(R (R (R Z7658 u35 35) u99 99) u119 119),(R u1 Z17 1)⟩,⟨Z1026,Z5282,Z1026,Z1026⟩,⟨(R u104 Z1857 104),Z6048,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2975 121),Z6935,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4804 u8 8) u72 72),(R Z7838 u119 119),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z5417,(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,⟨(R (R Z2377 u102 102) u109 109),Z6361,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7067 u71 71),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4878 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1393 91),Z5606,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2641 u99 99) u119 119),(R (R (R Z6594 u35 35) u99 99) u119 119),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,⟨Z3382,(R (R Z7298 u35 35) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R Z827 u72 72),Z5098,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1549,Z5814,Z1549,Z1549⟩,⟨Z2813,Z6795,Z2813,Z2813⟩,⟨Z3661,Z7441,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z7701 u35 35) u99 99),(R u65 Z62 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5334,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6092,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u44 Z3066 44),Z6972,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4821 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1227 u8 8),(R Z5467 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2442 44),Z6450,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3276,(R Z7089 u71 71),Z3276,Z3276⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4896 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1427 91),Z5700,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2670 u36 36),(R Z6702 u119 119),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3470,(R (R Z7344 u35 35) u99 99),Z3470,Z3470⟩⟩,⟨⟨Z906,Z5131,Z906,Z906⟩,⟨(R u91 Z1585 91),Z5855,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2874,Z6829,Z2874,Z2874⟩,⟨Z3757,Z7483,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4764 u8 8) u72 72),(R (R Z7740 u35 35) u99 99),(R u65 Z117 65)⟩,⟨Z1107,(R Z5375 u36 36),Z1107,Z1107⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z6157 u71 71),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z3144 121),(R Z6999 u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4842 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5506,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2541,Z6510,Z2541,Z2541⟩,⟨Z3297,(R Z7124 u71 71),Z3297,Z3297⟩⟩,⟨⟨Z726,Z5021,Z726,Z726⟩,⟨(R Z1499 u85 85),Z5752,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2692,(R Z6733 u71 71),Z2692,Z2692⟩,⟨Z3525,(R (R Z7369 u35 35) u99 99),Z3525,Z3525⟩⟩,⟨⟨Z932,Z5160,Z932,Z932⟩,⟨Z1635,Z5965,Z1635,Z1635⟩,⟨(R Z2907 u119 119),(R (R Z6853 u35 35) u99 99),(R Z2907 u119 119),(R Z2907 u119 119)⟩,⟨Z3820,Z7525,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4784 u8 8) u72 72),(R (R (R Z7785 u35 35) u99 99) u119 119),(R Z189 u72 72)⟩,⟨Z1139,Z5397,Z1139,Z1139⟩,⟨Z2329,Z6306,Z2329,Z2329⟩,⟨Z3199,(R Z7030 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4858 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1353 74),(R Z5548 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2581,Z6558,Z2581,Z2581⟩,⟨Z3322,(R Z7159 u71 71),Z3322,Z3322⟩⟩,⟨⟨Z777,(R Z5078 u36 36),Z777,Z777⟩,⟨Z1520,(R Z5784 u36 36),Z1520,Z1520⟩,⟨Z2771,(R (R Z6770 u35 35) u99 99),Z2771,Z2771⟩,⟨Z3591,Z7401,Z3591,Z3591⟩⟩,⟨⟨(R u91 Z982 91),Z5184,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,Z6007,Z1656,Z1656⟩,⟨(R u121 Z2942 121),(R Z6891 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3862,(R Z7562 u119 119),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4035 u8 8) u72 72),Z7675,(R u65 Z22 65)⟩,⟨Z1031,Z5308,Z1031,Z1031⟩,⟨(R u37 Z1882 37),Z6060,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2979 121),(R Z6941 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4808 u8 8) u72 72),(R Z7843 u111 111),(R Z429 u10 10)⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨Z2388,(R (R Z6366 u35 35) u99 99),Z2388,Z2388⟩,⟨Z3264,(R Z7072 u71 71),Z3264,Z3264⟩⟩,⟨⟨Z675,(R (R Z4884 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1398 27),Z5662,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2646 u99 99) u119 119),(R Z6656 u111 111),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,⟨Z3388,Z7308,Z3388,Z3388⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5103,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1553,Z5837,Z1553,Z1553⟩,⟨(R Z2829 u39 39),(R Z6801 u111 111),(R Z2829 u39 39),(R Z2829 u39 39)⟩,⟨Z3668,(R Z7448 u111 111),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4749 u8 8) u72 72),Z7719,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1095,Z5340,Z1095,Z1095⟩,⟨(R u44 Z2131 44),(R Z6121 u71 71),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R Z3099 u108 108),Z6979,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u74 Z503 74),(R (R Z4825 u8 8) u72 72),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1236,Z5474,Z1236,Z1236⟩,⟨Z2451,(R (R Z6460 u35 35) u99 99),Z2451,Z2451⟩,⟨Z3280,(R (R Z7093 u71 71) u119 119),Z3280,Z3280⟩⟩,⟨⟨Z707,(R (R Z4900 u8 8) u72 72),Z707,Z707⟩,⟨Z1447,(R Z5713 u36 36),Z1447,Z1447⟩,⟨Z2678,Z6715,Z2678,Z2678⟩,⟨Z3491,(R Z7351 u119 119),Z3491,Z3491⟩⟩,⟨⟨Z911,Z5136,Z911,Z911⟩,⟨(R u91 Z1592 91),Z5861,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2882 u40 40),Z6835,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3786,(R (R Z7503 u35 35) u99 99),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4768 u8 8) u72 72),(R Z7757 u119 119),(R (R Z163 u8 8) u36 36)⟩,⟨Z1111,(R Z5379 u36 36),Z1111,Z1111⟩,⟨(R u44 Z2227 44),(R (R Z6162 u71 71) u119 119),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3173,(R (R Z7005 u35 35) u99 99),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4846 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5518,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2557,Z6520,Z2557,Z2557⟩,⟨Z3303,(R Z7131 u71 71),Z3303,Z3303⟩⟩,⟨⟨Z737,Z5033,Z737,Z737⟩,⟨Z1504,(R Z5759 u36 36),Z1504,Z1504⟩,⟨Z2696,(R Z6738 u71 71),Z2696,Z2696⟩,⟨Z3547,(R Z7386 u119 119),Z3547,Z3547⟩⟩,⟨⟨Z936,Z5165,Z936,Z936⟩,⟨Z1642,Z5974,Z1642,Z1642⟩,⟨(R u121 Z2930 121),Z6870,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3826,(R (R Z7533 u35 35) u99 99),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4788 u8 8) u72 72),(R (R (R (R Z7789 u35 35) u99 99) u111 111) u119 119),(R Z193 u72 72)⟩,⟨(R Z1144 u85 85),Z5401,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2345,(R (R Z6314 u35 35) u99 99),Z2345,Z2345⟩,⟨Z3204,Z7035,Z3204,Z3204⟩⟩,⟨⟨Z618,(R (R (R Z4863 u8 8) u36 36) u72 72),Z618,Z618⟩,⟨(R u91 Z1379 91),Z5570,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2585,Z6568,Z2585,Z2585⟩,⟨Z3341,(R (R Z7164 u71 71) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R Z798 u8 8),Z5083,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1526,Z5789,Z1526,Z1526⟩,⟨(R Z2778 u38 38),Z6776,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3613,Z7408,Z3613,Z3613⟩⟩,⟨⟨Z1002,Z5189,Z1002,Z1002⟩,⟨Z1712,Z6015,Z1712,Z1712⟩,⟨Z2946,Z6918,Z2946,Z2946⟩,⟨Z3873,Z7640,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,Z7649,(R u1 Z6 1)⟩,⟨Z1013,Z5214,Z1013,Z1013⟩,⟨Z1752,Z6026,Z1752,Z1752⟩,⟨(R u57 Z2951 57),(R Z6927 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4796 u8 8) u72 72),(R (R (R Z7794 u35 35) u99 99) u119 119),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1151 21),Z5409,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2354 u38 38),Z6336,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3209,(R Z7058 u71 71),Z3209,Z3209⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4869 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1385 91),Z5578,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2590,(R (R Z6585 u35 35) u99 99),Z2590,Z2590⟩,⟨Z3359,(R Z7169 u71 71),Z3359,Z3359⟩⟩,⟨⟨Z809,Z5088,Z809,Z809⟩,⟨Z1535,Z5805,Z1535,Z1535⟩,⟨Z2797,Z6783,Z2797,Z2797⟩,⟨Z3620,Z7430,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z4667,(R (R Z7688 u35 35) u99 99),Z35⟩,⟨Z1036,Z5321,Z1036,Z1036⟩,⟨(R u104 (R u103 Z2043 103) 104),Z6078,(R u104 (R u103 Z2043 103) 104),(R u104 (R u103 Z2043 103) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6948,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4813 u8 8) u72 72),(R Z7851 u119 119),(R u74 Z486 74)⟩,⟨Z1212,Z5452,Z1212,Z1212⟩,⟨(R Z2404 u39 39),Z6390,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3269,(R Z7079 u71 71),Z3269,Z3269⟩⟩,⟨⟨Z686,(R (R Z4889 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1404 27),Z5674,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2652,Z6690,Z2652,Z2652⟩,⟨Z3445,Z7317,Z3445,Z3445⟩⟩,⟨⟨(R Z878 u85 85),Z5109,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1565 27),Z5848,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2861,Z6819,Z2861,Z2861⟩,⟨Z3745,(R (R Z7458 u35 35) u99 99),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4754 u8 8) u72 72),(R Z7728 u119 119),(R u65 Z71 65)⟩,⟨(R u21 Z1100 21),Z5354,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u74 Z2161 74),(R (R (R Z6133 u35 35) u71 71) u99 99),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z3105,Z6988,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4834 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1248 u72 72),Z5481,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u104 Z2481 104),(R Z6486 u119 119),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3285,(R (R Z7113 u71 71) u111 111),Z3285,Z3285⟩⟩,⟨⟨Z713,Z4945,Z713,Z713⟩,⟨Z1477,Z5737,Z1477,Z1477⟩,⟨Z2684,(R (R Z6722 u35 35) u99 99),Z2684,Z2684⟩,⟨Z3512,Z7359,Z3512,Z3512⟩⟩,⟨⟨Z922,(R Z5150 u36 36),Z922,Z922⟩,⟨Z1620,Z5870,Z1620,Z1620⟩,⟨(R u104 Z2899 104),(R Z6843 u111 111),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3799,Z7512,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4775 u8 8) u72 72),Z7763,Z176⟩,⟨Z1132,Z5385,Z1132,Z1132⟩,⟨(R u44 Z2236 44),(R (R Z6257 u35 35) u99 99),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3181,Z7023,Z3181,Z3181⟩⟩,⟨⟨Z570,(R (R Z4851 u8 8) u72 72),Z570,Z570⟩,⟨(R Z1328 u10 10),(R Z5532 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2570,(R (R Z6536 u35 35) u99 99),Z2570,Z2570⟩,⟨Z3310,(R Z7136 u71 71),Z3310,Z3310⟩⟩,⟨⟨Z753,Z5066,Z753,Z753⟩,⟨Z1509,(R Z5772 u36 36),Z1509,Z1509⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6745 u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3568,Z7392,Z3568,Z3568⟩⟩,⟨⟨(R u91 Z967 91),Z5176,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,Z5987,Z1649,Z1649⟩,⟨(R u121 Z2935 121),(R Z6875 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3837,(R (R Z7538 u35 35) u99 99),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R (R (R Z7655 u35 35) u99 99) u111 111),(R u1 Z11 1)⟩,⟨Z1021,(R Z5270 u36 36),Z1021,Z1021⟩,⟨(R Z1762 u97 97),Z6042,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u57 Z2955 57),Z6931,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4801 u8 8) u72 72),(R Z7834 u111 111),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1167,Z5413,Z1167,Z1167⟩,⟨Z2371,Z6357,Z2371,Z2371⟩,⟨Z3233,(R Z7064 u71 71),Z3233,Z3233⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4874 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1390 91),Z5587,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2601,(R (R Z6590 u35 35) u99 99),Z2601,Z2601⟩,⟨Z3376,Z7293,Z3376,Z3376⟩⟩,⟨⟨Z822,Z5095,Z822,Z822⟩,⟨Z1540,Z5811,Z1540,Z1540⟩,⟨(R (R Z2804 u102 102) u117 117),Z6790,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,⟨Z3637,Z7438,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4727,Z7696,(R u1 Z41 1)⟩,⟨Z1040,(R Z5330 u36 36),Z1040,Z1040⟩,⟨(R u57 Z2074 57),Z6086,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6954 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4817 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1224 u8 8),Z5462,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2438,Z6397,Z2438,Z2438⟩,⟨Z3273,(R Z7084 u71 71),Z3273,Z3273⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4893 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1424 91),Z5678,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2660,Z6698,Z2660,Z2660⟩,⟨Z3451,(R Z7338 u111 111),Z3451,Z3451⟩⟩,⟨⟨Z898,Z5114,Z898,Z898⟩,⟨(R u27 Z1572 27),Z5852,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2868,Z6825,Z2868,Z2868⟩,⟨Z3750,Z7476,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4761 u8 8) u72 72),(R (R Z7737 u35 35) u99 99),(R u1 Z91 1)⟩,⟨(R u21 Z1104 21),Z5371,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2171 44),(R Z6146 u71 71),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z3118 57),(R Z6996 u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4838 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1252 u72 72),Z5494,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2523 121),(R (R Z6498 u35 35) u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3293,(R Z7118 u71 71),Z3293,Z3293⟩⟩,⟨⟨Z717,(R Z5014 u36 36),Z717,Z717⟩,⟨(R Z1495 u85 85),Z5749,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2688,(R Z6729 u119 119),Z2688,Z2688⟩,⟨Z3521,(R (R Z7366 u35 35) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z929,(R Z5154 u36 36),Z929,Z929⟩,⟨Z1628,Z5954,Z1628,Z1628⟩,⟨Z2903,(R (R Z6850 u35 35) u99 99),Z2903,Z2903⟩,⟨Z3814,Z7519,Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4781 u8 8) u72 72),(R (R (R Z7782 u35 35) u99 99) u111 111),Z183⟩,⟨Z1136,Z5389,Z1136,Z1136⟩,⟨(R u37 Z2278 37),Z6294,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3193,(R Z7027 u111 111),Z3193,Z3193⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4855 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1345 74),(R Z5545 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2577,Z6553,Z2577,Z2577⟩,⟨Z3316,(R (R (R Z7142 u35 35) u71 71) u99 99),Z3316,Z3316⟩⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z5073,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨Z1514,(R Z5779 u36 36),Z1514,Z1514⟩,⟨Z2753,Z6767,Z2753,Z2753⟩,⟨Z3577,(R Z7397 u119 119),Z3577,Z3577⟩⟩,⟨⟨(R u91 Z977 91),Z5181,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,(R (R Z5996 u35 35) u99 99),Z1653,Z1653⟩,⟨(R u121 Z2939 121),(R Z6879 u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3859,(R Z7558 u111 111),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3890,(R (R Z7659 u35 35) u99 99),(R (R u1 Z18 1) u5 5)⟩,⟨Z1027,Z5283,Z1027,Z1027⟩,⟨Z1860,Z6054,Z1860,Z1860⟩,⟨(R u121 Z2976 121),Z6936,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4805 u8 8) u72 72),Z7839,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R Z5421 u36 36),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨(R (R Z2379 u102 102) u109 109),Z6362,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨(R Z3260 u111 111),(R Z7068 u71 71),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z671,(R (R Z4881 u8 8) u72 72),Z671,Z671⟩,⟨Z1394,Z5607,Z1394,Z1394⟩,⟨(R Z2642 u119 119),(R (R (R Z6596 u35 35) u99 99) u119 119),(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3384,Z7301,Z3384,Z3384⟩⟩,⟨⟨(R Z828 u72 72),Z5099,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1550,Z5815,Z1550,Z1550⟩,⟨Z2815,Z6796,Z2815,Z2815⟩,⟨Z3663,(R Z7442 u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4744 u8 8) u72 72),(R (R Z7702 u35 35) u99 99),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5337,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2117,(R Z6094 u119 119),Z2117,Z2117⟩,⟨(R u44 Z3069 44),(R (R Z6973 u35 35) u99 99),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4822 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1228,(R Z5468 u36 36),Z1228,Z1228⟩,⟨Z2445,Z6456,Z2445,Z2445⟩,⟨Z3277,(R (R Z7090 u71 71) u111 111),Z3277,Z3277⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4897 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1428 91),Z5703,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2673 u36 36),(R Z6704 u119 119),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3471,Z7347,Z3471,Z3471⟩⟩,⟨⟨Z907,Z5132,Z907,Z907⟩,⟨(R u91 Z1586 91),Z5856,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2877,(R (R Z6830 u35 35) u99 99),Z2877,Z2877⟩,⟨Z3776,(R Z7484 u119 119),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R (R Z4765 u8 8) u72 72),(R Z7754 u111 111),(R (R Z139 u71 71) u99 99)⟩,⟨Z1108,(R Z5376 u36 36),Z1108,Z1108⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z6158 u71 71),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7000,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4843 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5508,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2547,Z6511,Z2547,Z2547⟩,⟨Z3299,(R Z7125 u71 71),Z3299,Z3299⟩⟩,⟨⟨Z728,Z5022,Z728,Z728⟩,⟨Z1500,(R Z5754 u36 36),Z1500,Z1500⟩,⟨Z2693,(R Z6734 u71 71),Z2693,Z2693⟩,⟨Z3539,(R Z7383 u111 111),Z3539,Z3539⟩⟩,⟨⟨Z933,Z5162,Z933,Z933⟩,⟨Z1636,Z5967,Z1636,Z1636⟩,⟨(R u57 Z2915 57),(R (R (R Z6854 u35 35) u99 99) u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3823,(R Z7526 u111 111),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4785 u8 8) u72 72),(R (R Z7786 u35 35) u99 99),(R Z190 u72 72)⟩,⟨Z1140,Z5398,Z1140,Z1140⟩,⟨Z2339,Z6307,Z2339,Z2339⟩,⟨Z3200,Z7031,Z3200,Z3200⟩⟩,⟨⟨(R u74 Z605 74),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1355,Z5556,Z1355,Z1355⟩,⟨Z2582,Z6560,Z2582,Z2582⟩,⟨Z3325,(R Z7160 u71 71),Z3325,Z3325⟩⟩,⟨⟨Z780,Z5079,Z780,Z780⟩,⟨Z1521,(R Z5785 u36 36),Z1521,Z1521⟩,⟨(R Z2774 u38 38),Z6773,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3596,(R (R Z7402 u35 35) u99 99),Z3596,Z3596⟩⟩,⟨⟨Z985,Z5185,Z985,Z985⟩,⟨Z1657,(R Z6010 u111 111),Z1657,Z1657⟩,⟨(R u121 Z2943 121),(R (R (R Z6892 u35 35) u71 71) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3864,Z7563,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4039 u8 8) u72 72),(R Z7676 u119 119),(R u65 Z25 65)⟩,⟨Z1032,Z5312,Z1032,Z1032⟩,⟨(R u37 Z1883 37),Z6062,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2980 121),Z6942,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4809 u8 8) u72 72),(R (R Z7844 u111 111) u119 119),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1202,Z5441,Z1202,Z1202⟩,⟨Z2389,(R (R Z6368 u35 35) u99 99),Z2389,Z2389⟩,⟨Z3265,(R (R (R Z7073 u35 35) u71 71) u99 99),Z3265,Z3265⟩⟩,⟨⟨Z679,(R (R Z4885 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1399 27),(R Z5663 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2647,(R Z6676 u111 111),Z2647,Z2647⟩,⟨Z3390,Z7309,Z3390,Z3390⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5104,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1554 27),Z5839,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2830 u39 39),Z6802,(R Z2830 u39 39),(R Z2830 u39 39)⟩,⟨Z3670,Z7449,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4750 u8 8) u72 72),Z7720,(R u65 Z67 65)⟩,⟨(R u21 Z1096 21),Z5341,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2148,(R Z6122 u71 71),Z2148,Z2148⟩,⟨Z3100,(R Z6980 u119 119),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4826 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1238,Z5476,Z1238,Z1238⟩,⟨(R u44 Z2454 44),Z6472,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3281,(R Z7094 u71 71),Z3281,Z3281⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4901 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u21 Z1455 21),(R Z5716 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2680,Z6717,Z2680,Z2680⟩,⟨Z3495,(R (R Z7353 u35 35) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z914,Z5137,Z914,Z914⟩,⟨(R u91 Z1596 91),Z5863,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2884 u40 40),Z6836,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3787,Z7506,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4769 u8 8) u72 72),Z7758,(R (R Z164 u8 8) u36 36)⟩,⟨Z1112,(R Z5380 u36 36),Z1112,Z1112⟩,⟨(R u44 Z2229 44),(R Z6166 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3174,(R (R Z7006 u35 35) u99 99),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4847 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5519,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2558,Z6522,Z2558,Z2558⟩,⟨Z3305,(R (R Z7132 u71 71) u111 111),Z3305,Z3305⟩⟩,⟨⟨Z739,Z5039,Z739,Z739⟩,⟨Z1505,(R Z5761 u36 36),Z1505,Z1505⟩,⟨Z2697,(R (R (R Z6739 u35 35) u71 71) u99 99),Z2697,Z2697⟩,⟨Z3550,Z7387,Z3550,Z3550⟩⟩,⟨⟨(R u27 Z941 27),Z5171,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,Z5975,Z1643,Z1643⟩,⟨(R u121 Z2931 121),Z6871,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3828,(R (R (R Z7534 u35 35) u99 99) u111 111),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R (R Z7790 u35 35) u99 99) u111 111),Z247⟩,⟨(R Z1145 u85 85),Z5403,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2348,Z6328,Z2348,Z2348⟩,⟨Z3205,(R Z7036 u119 119),Z3205,Z3205⟩⟩,⟨⟨Z619,(R (R (R Z4864 u8 8) u36 36) u72 72),Z619,Z619⟩,⟨(R u91 Z1380 91),Z5571,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2586,(R (R Z6577 u35 35) u99 99),Z2586,Z2586⟩,⟨Z3351,(R (R (R Z7165 u71 71) u111 111) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R Z799 u8 8),Z5084,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1527,Z5793,Z1527,Z1527⟩,⟨(R Z2779 u38 38),(R Z6777 u119 119),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3614,(R Z7409 u119 119),Z3614,Z3614⟩⟩,⟨⟨Z1005,Z5190,Z1005,Z1005⟩,⟨(R (R Z1733 u36 36) u38 38),Z6016,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u57 Z2947 57),Z6921,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3874,(R (R Z7643 u35 35) u99 99),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R Z7650 u119 119),(R u1 Z7 1)⟩,⟨Z1014,Z5215,Z1014,Z1014⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6030 u71 71),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u57 Z2952 57),Z6928,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4797 u8 8) u72 72),(R (R Z7795 u35 35) u99 99),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 Z1152 21),Z5410,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2355 u38 38),Z6346,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3210,(R (R (R Z7059 u35 35) u71 71) u99 99),Z3210,Z3210⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4870 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1387 91),Z5579,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2591,(R (R Z6586 u35 35) u99 99),Z2591,Z2591⟩,⟨Z3372,(R (R Z7170 u71 71) u119 119),Z3372,Z3372⟩⟩,⟨⟨Z813,Z5090,Z813,Z813⟩,⟨Z1537,Z5807,Z1537,Z1537⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z6784 u35 35) u99 99),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,⟨Z3632,Z7431,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4715,Z7691,(R u1 Z36 1)⟩,⟨Z1037,Z5322,Z1037,Z1037⟩,⟨(R u104 (R u103 Z2045 103) 104),Z6080,(R u104 (R u103 Z2045 103) 104),(R u104 (R u103 Z2045 103) 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6949,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4814 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1214,Z5456,Z1214,Z1214⟩,⟨(R Z2406 u39 39),Z6391,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3270,(R (R Z7080 u71 71) u119 119),Z3270,Z3270⟩⟩,⟨⟨Z687,(R (R Z4890 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1421 91),Z5675,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2654,(R Z6694 u119 119),Z2654,Z2654⟩,⟨Z3446,Z7333,Z3446,Z3446⟩⟩,⟨⟨Z883,Z5111,Z883,Z883⟩,⟨(R u27 Z1566 27),Z5849,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2863,(R (R Z6820 u35 35) u99 99),Z2863,Z2863⟩,⟨Z3746,(R (R (R Z7459 u35 35) u99 99) u119 119),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z7730 u119 119),Z88⟩,⟨(R u21 Z1101 21),Z5361,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u74 Z2162 74),(R (R (R Z6134 u35 35) u71 71) u99 99),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z3106 57),(R Z6990 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4835 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1249,Z5487,Z1249,Z1249⟩,⟨(R (R Z2484 u108 108) u111 111),(R Z6488 u119 119),(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,⟨Z3289,(R Z7114 u71 71),Z3289,Z3289⟩⟩,⟨⟨(R u74 Z714 74),Z4952,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1483,Z5746,Z1483,Z1483⟩,⟨Z2685,(R Z6726 u111 111),Z2685,Z2685⟩,⟨Z3515,(R Z7360 u119 119),Z3515,Z3515⟩⟩,⟨⟨Z924,(R Z5151 u36 36),Z924,Z924⟩,⟨Z1621,Z5871,Z1621,Z1621⟩,⟨Z2900,Z6844,Z2900,Z2900⟩,⟨Z3810,(R (R Z7513 u35 35) u99 99),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4776 u8 8) u72 72),Z7765,Z177⟩,⟨Z1133,Z5386,Z1133,Z1133⟩,⟨(R u44 Z2239 44),Z6272,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3186,Z7024,Z3186,Z3186⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4852 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1329,Z5536,Z1329,Z1329⟩,⟨Z2571,Z6548,Z2571,Z2571⟩,⟨Z3311,(R (R (R Z7139 u35 35) u71 71) u99 99),Z3311,Z3311⟩⟩,⟨⟨(R Z771 u71 71),Z5067,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1510,(R Z5774 u36 36),Z1510,Z1510⟩,⟨(R u37 Z2712 37),(R (R Z6746 u71 71) u119 119),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3572,(R Z7393 u119 119),Z3572,Z3572⟩⟩,⟨⟨(R u91 Z970 91),Z5177,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,Z5990,Z1650,Z1650⟩,⟨(R u121 Z2936 121),(R (R Z6876 u111 111) u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3839,Z7553,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R (R Z7656 u35 35) u99 99),(R u1 Z15 1)⟩,⟨Z1022,Z5279,Z1022,Z1022⟩,⟨(R (R Z1763 u97 97) u102 102),Z6044,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u121 Z2973 121),Z6932,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4802 u8 8) u72 72),(R (R Z7835 u111 111) u119 119),(R (R Z321 u5 5) u8 8)⟩,⟨Z1173,Z5415,Z1173,Z1173⟩,⟨Z2374,Z6358,Z2374,Z2374⟩,⟨Z3234,(R Z7065 u71 71),Z3234,Z3234⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4875 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1391 91),Z5596,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2616,(R (R Z6592 u35 35) u99 99),Z2616,Z2616⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩,⟨⟨(R Z824 u72 72),Z5096,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1547,Z5812,Z1547,Z1547⟩,⟨(R Z2805 u102 102),(R Z6791 u119 119),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3639,(R Z7439 u111 111),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4734 u8 8) u72 72),(R (R Z7699 u35 35) u99 99),(R u1 Z42 1)⟩,⟨Z1041,Z5331,Z1041,Z1041⟩,⟨(R u121 Z2093 121),Z6088,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6955,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4819 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1225 u8 8),(R Z5464 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2439,Z6398,Z2439,Z2439⟩,⟨Z3274,(R Z7085 u71 71),Z3274,Z3274⟩⟩,⟨⟨Z700,(R (R Z4894 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1425 91),Z5693,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2662,Z6699,Z2662,Z2662⟩,⟨Z3458,Z7340,Z3458,Z3458⟩⟩,⟨⟨Z901,(R Z5128 u36 36),Z901,Z901⟩,⟨(R u91 Z1580 91),Z5853,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2870,Z6826,Z2870,Z2870⟩,⟨Z3754,(R Z7477 u119 119),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4762 u8 8) u72 72),(R (R Z7738 u35 35) u99 99),(R u1 Z99 1)⟩,⟨(R u21 Z1105 21),Z5372,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z6154 u71 71),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨(R u121 Z3132 121),Z6997,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u27 Z524 27),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1253 u72 72),Z5496,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2529 121),(R (R Z6500 u35 35) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3294,(R (R (R Z7119 u35 35) u71 71) u99 99),Z3294,Z3294⟩⟩,⟨⟨Z724,(R Z5017 u36 36),Z724,Z724⟩,⟨Z1496,Z5750,Z1496,Z1496⟩,⟨Z2689,Z6730,Z2689,Z2689⟩,⟨Z3522,(R (R Z7367 u35 35) u99 99),Z3522,Z3522⟩⟩,⟨⟨Z930,(R Z5155 u36 36),Z930,Z930⟩,⟨Z1631,Z5956,Z1631,Z1631⟩,⟨(R u104 Z2904 104),(R (R (R Z6851 u35 35) u99 99) u111 111),(R u104 Z2904 104),(R u104 Z2904 104)⟩,⟨Z3816,(R Z7520 u119 119),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4782 u8 8) u72 72),(R (R Z7783 u35 35) u99 99),Z187⟩,⟨Z1137,Z5390,Z1137,Z1137⟩,⟨(R u37 Z2285 37),Z6295,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3194,(R Z7028 u111 111),Z3194,Z3194⟩⟩,⟨⟨Z596,(R (R Z4856 u8 8) u72 72),Z596,Z596⟩,⟨(R u74 Z1347 74),(R Z5546 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2579,Z6554,Z2579,Z2579⟩,⟨Z3317,(R (R (R (R Z7143 u35 35) u71 71) u99 99) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z5074,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨Z1515,(R Z5780 u36 36),Z1515,Z1515⟩,⟨Z2764,Z6768,Z2764,Z2764⟩,⟨Z3579,Z7399,Z3579,Z3579⟩⟩,⟨⟨(R u91 Z979 91),Z5182,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z6005,Z1654,Z1654⟩,⟨(R u121 Z2940 121),Z6880,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3860,(R (R Z7559 u111 111) u119 119),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3891,(R Z7673 u111 111),(R u65 Z19 65)⟩,⟨Z1028,Z5294,Z1028,Z1028⟩,⟨(R u104 Z1863 104),Z6056,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2977 121),(R (R Z6937 u35 35) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4806 u8 8) u72 72),(R Z7840 u119 119),(R (R Z326 u5 5) u39 39)⟩,⟨(R (R Z1199 u71 71) u119 119),Z5425,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R (R Z2380 u102 102) u109 109),Z6363,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7070 u71 71),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z673,(R (R Z4882 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1395 27),Z5660,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2644 u99 99),(R (R Z6598 u35 35) u99 99),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3385,Z7303,Z3385,Z3385⟩⟩,⟨⟨(R Z829 u72 72),Z5100,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1551,Z5816,Z1551,Z1551⟩,⟨Z2817,(R (R Z6797 u35 35) u99 99),Z2817,Z2817⟩,⟨Z3665,(R (R Z7444 u35 35) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4746 u8 8) u72 72),(R (R (R Z7703 u35 35) u99 99) u119 119),(R u65 Z64 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5338,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2119 44),Z6098,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u44 Z3072 44),Z6976,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4823 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1229,(R Z5469 u36 36),Z1229,Z1229⟩,⟨(R u44 Z2447 44),(R (R Z6457 u35 35) u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3278,(R Z7091 u71 71),Z3278,Z3278⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4898 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1429 91),Z5705,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2675,Z6706,Z2675,Z2675⟩,⟨Z3472,Z7349,Z3472,Z3472⟩⟩,⟨⟨Z908,Z5134,Z908,Z908⟩,⟨(R u91 Z1590 91),Z5857,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2880 u40 40),Z6833,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3780,Z7501,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4766 u8 8) u72 72),Z7755,Z141⟩,⟨Z1109,(R Z5377 u36 36),Z1109,Z1109⟩,⟨(R u44 Z2224 44),(R Z6159 u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3158,(R (R Z7003 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4844 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5509,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2553,Z6512,Z2553,Z2553⟩,⟨Z3300,(R (R Z7126 u71 71) u119 119),Z3300,Z3300⟩⟩,⟨⟨Z731,Z5026,Z731,Z731⟩,⟨Z1501,(R Z5757 u36 36),Z1501,Z1501⟩,⟨Z2694,(R Z6736 u71 71),Z2694,Z2694⟩,⟨Z3545,Z7384,Z3545,Z3545⟩⟩,⟨⟨Z934,Z5163,Z934,Z934⟩,⟨Z1640,Z5968,Z1640,Z1640⟩,⟨(R u57 Z2916 57),(R (R Z6855 u35 35) u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3824,Z7528,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z191,(R (R Z4786 u8 8) u72 72),(R (R (R Z7787 u35 35) u99 99) u111 111),Z191⟩,⟨Z1141,Z5399,Z1141,Z1141⟩,⟨Z2341,Z6308,Z2341,Z2341⟩,⟨Z3202,Z7033,Z3202,Z3202⟩⟩,⟨⟨Z608,(R (R (R Z4861 u8 8) u36 36) u72 72),Z608,Z608⟩,⟨(R u27 Z1377 27),Z5568,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2583,(R Z6562 u119 119),Z2583,Z2583⟩,⟨Z3326,(R Z7162 u71 71),Z3326,Z3326⟩⟩,⟨⟨Z783,Z5081,Z783,Z783⟩,⟨Z1524,(R Z5786 u36 36),Z1524,Z1524⟩,⟨(R Z2776 u38 38),(R Z6774 u111 111),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3602,Z7405,Z3602,Z3602⟩⟩,⟨⟨Z989,Z5187,Z989,Z989⟩,⟨Z1658,Z6013,Z1658,Z1658⟩,⟨(R u121 Z2944 121),(R Z6897 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3866,(R Z7566 u119 119),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4043 u8 8) u72 72),(R Z7678 u111 111),(R u65 Z26 65)⟩,⟨Z1033,Z5313,Z1033,Z1033⟩,⟨(R u37 Z1885 37),Z6064,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2981 121),Z6943,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4810 u8 8) u72 72),(R (R Z7846 u111 111) u119 119),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1205,Z5443,Z1205,Z1205⟩,⟨Z2392,Z6378,Z2392,Z2392⟩,⟨Z3266,(R Z7076 u71 71),Z3266,Z3266⟩⟩,⟨⟨Z680,(R (R Z4886 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1401 27),(R Z5664 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2648,(R Z6677 u111 111),Z2648,Z2648⟩,⟨Z3401,Z7310,Z3401,Z3401⟩⟩,⟨⟨(R u65 Z859 65),(R Z5105 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z5840,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2831 u39 39),Z6803,(R Z2831 u39 39),(R Z2831 u39 39)⟩,⟨Z3726,Z7450,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4751 u8 8) u72 72),(R Z7721 u119 119),(R u65 Z68 65)⟩,⟨(R u21 Z1097 21),Z5350,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u74 Z2150 74),(R Z6123 u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R Z3101 u108 108),Z6982,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4827 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1240,Z5478,Z1240,Z1240⟩,⟨(R u104 Z2475 104),(R Z6476 u111 111),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3282,(R Z7108 u71 71),Z3282,Z3282⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4902 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u21 Z1467 21),Z5734,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2681,Z6719,Z2681,Z2681⟩,⟨Z3496,Z7356,Z3496,Z3496⟩⟩,⟨⟨Z918,(R Z5138 u36 36),Z918,Z918⟩,⟨(R u91 Z1597 91),Z5864,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2896,(R Z6837 u119 119),Z2896,Z2896⟩,⟨Z3789,(R Z7507 u111 111),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4770 u8 8) u72 72),(R Z7759 u111 111),(R (R Z166 u8 8) u36 36)⟩,⟨Z1113,(R Z5381 u36 36),Z1113,Z1113⟩,⟨(R u44 Z2230 44),Z6248,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3178,(R (R (R Z7007 u35 35) u99 99) u119 119),Z3178,Z3178⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4848 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5521,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2560,Z6524,Z2560,Z2560⟩,⟨Z3306,(R Z7133 u71 71),Z3306,Z3306⟩⟩,⟨⟨Z742,Z5059,Z742,Z742⟩,⟨Z1506,(R Z5764 u36 36),Z1506,Z1506⟩,⟨Z2698,(R Z6742 u71 71),Z2698,Z2698⟩,⟨Z3551,(R Z7388 u111 111),Z3551,Z3551⟩⟩,⟨⟨(R u27 Z945 27),Z5172,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1646,Z5984,Z1646,Z1646⟩,⟨(R u121 Z2932 121),(R Z6872 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3829,(R (R Z7535 u35 35) u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4793 u8 8) u72 72),(R (R Z7791 u35 35) u99 99),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1146 u85 85),Z5404,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2350 u38 38),Z6333,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3206,(R Z7054 u71 71),Z3206,Z3206⟩⟩,⟨⟨Z621,(R (R (R Z4865 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨(R u91 Z1381 91),Z5572,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2587,(R (R Z6578 u35 35) u99 99),Z2587,Z2587⟩,⟨Z3352,(R (R Z7166 u71 71) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z801 u8 8),Z5085,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1530,Z5796,Z1530,Z1530⟩,⟨Z2790,Z6779,Z2790,Z2790⟩,⟨Z3615,Z7424,Z3615,Z3615⟩⟩,⟨⟨Z1008,Z5191,Z1008,Z1008⟩,⟨(R (R Z1734 u36 36) u38 38),Z6018,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u57 Z2948 57),Z6922,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3875,Z7646,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29339 ok29339)
