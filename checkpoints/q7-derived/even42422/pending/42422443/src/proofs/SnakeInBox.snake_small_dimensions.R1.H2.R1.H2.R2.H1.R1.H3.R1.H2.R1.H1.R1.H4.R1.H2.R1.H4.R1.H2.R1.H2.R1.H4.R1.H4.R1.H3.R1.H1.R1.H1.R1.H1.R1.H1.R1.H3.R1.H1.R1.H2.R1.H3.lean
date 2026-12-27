import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 1135014321366990912) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 9445624753240890982408) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8191345248612301635616) (lf 1908841) (lf 1908841))) (node (node (lf 900812294652502150) (lf 3244363) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449468943) (lf 123156577386536) (lf 7449468943) (lf 7449468943)) (node (lf 1513262256791076936) (lf 7674728317161321299980) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13503584176538181550126) (lf 130857722298476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 139653412798566) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 7674638246268285353998) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549813) (lf 129755526299716) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414157133615890572) (lf 878307491057238046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575611) (lf 8412616123096857378880) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 8117450179329202356244) (lf 123710025212065) (lf 123710025212065)) (node (lf 14093889002893577404510) (lf 127558247841886) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 1144030866671910996) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 7231763265011608305676) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 120958090969136) (lf 15638257865) (lf 15638257865))) (node (node (lf 1216014783430770703) (lf 3424599) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 26941189365801) (lf 136350985551916) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 8560226075896518934540) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040927441) (lf 8560226095687728234544) (lf 16040927441) (lf 16040927441))) (node (node (lf 720660063086346376) (lf 3408255) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026797) (lf 9371909845535072895004) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 9445624756539425865742) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523849851) (lf 8781587036667273412678) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606352326799) (lf 1008913530189774888) (lf 122606352326799) (lf 122606352326799)) (node (lf 70922862567457) (lf 7674476113383164837896) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023779) (lf 127553281785876) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841345) (lf 8781713150650979549278) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 882786900221427845) (lf 3522869) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1417261) (lf 1144039662764933220) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 6936696424625011425292) (lf 128106595147913) (lf 128106595147913)) (node (lf 909419) (lf 130855037943876) (lf 909419) (lf 909419))) (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387172460931514421) (lf 138550948364346) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 9003002017000365523092) (lf 9445777877827245113356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153052362330144944) (lf 8781532987974186729532) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 9150485872852442087464) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364418591) (lf 9445804900524521013262) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727732019293) (lf 9445732873716808532038) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 53330676293661) (lf 1116999921515298860) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197728417) (lf 96766150443016) (lf 141300197728417) (lf 141300197728417)) (node (lf 13134604257418583777348) (lf 140748226822176) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 141304358969537))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 129754989985965) (lf 102265050841116) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794243) (lf 129751768203276) (lf 1794243) (lf 1794243)) (node (lf 16980484331) (lf 1802332) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822122132367603810436) (lf 3309933) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 123159530176596) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 8191075022739054264334) (lf 8255152219) (lf 8255152219)) (node (lf 8389599349) (lf 8707854098070271393852) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537312397) (lf 1008913529116033048) (lf 10537312397) (lf 10537312397)) (node (lf 139100905971869) (lf 8265105209906579554348) (lf 139100905971869) (lf 139100905971869)) (node (lf 1144036915530088606) (lf 120956211920916) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224719037) (lf 8781641085360360095824) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 864779649745649816) (lf 1008913530995081268) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1728707) (lf 7231970428395444469768) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 8191246169420499304480) (lf 61029808365639) (lf 61029808365639)) (lf 3383707)))) (node (node (node (node (lf 286727) (lf 3375385) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 1008916280780783688) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848834) (lf 8560226073697495678984) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500755017) (lf 9445723845626832846880) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 147337511018500) (lf 3178833) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318524477583) (lf 138549740404776) (lf 97318524477583) (lf 97318524477583)) (node (lf 184724396580936) (lf 8781532961585907662860) (lf 184724396580936) (lf 184724396580936)) (node (lf 17114718439) (lf 7305793455477668479024) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143619768329) (lf 3449251) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526425) (lf 7379400274593406222360) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861204) (lf 8781496933888400261134) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9298276040562678857908) (lf 8560280149878373056580) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52229017165839) (lf 1026927928028200990) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325103) (lf 8412670170690432434248) (lf 12819325103) (lf 12819325103)) (node (lf 141302345474257) (lf 8117459186528457113620) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358985951) (lf 129757942218856) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 1117010368419266646) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 8117206980551277395980) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241449) (lf 107764756545596) (lf 15638241449) (lf 15638241449))) (node (node (lf 11678113926) (lf 3178845) (lf 11678113926) (lf 11678113926)) (node (lf 1369121227842879528) (lf 105564793733166) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12544308438262509879316) (lf 120955675049996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16040730801) (lf 129754184122416) (lf 16040730801) (lf 16040730801))) (node (node (lf 828750302635262088) (lf 3211649) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570860085) (lf 8264916051025648255006) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344028) (lf 8707800029585975410702) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8523833403) (lf 127556637229126) (lf 8523833403) (lf 8523833403))) (node (node (lf 14966579343) (lf 1135014319756378152) (lf 14966579343) (lf 14966579343)) (node (lf 96718788228421268288241712) (lf 8559919828922833928200) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504007331) (lf 8191345242015231868948) (lf 15504007331) (lf 15504007331)) (lf 70926889590881))) (node (node (node (lf 2617319431) (lf 3473719) (lf 2617319431) (lf 2617319431)) (node (lf 4094009357) (lf 1135043458626453624) (lf 4094009357) (lf 4094009357)) (node (lf 128107132035209) (lf 87970325725196) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943843) (lf 120959567364166) (lf 16040943843) (lf 16040943843))) (node (node (lf 83417800140907063963435012) (lf 3359079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859493557) (lf 126456722931776) (lf 134702859493557) (lf 134702859493557)) (node (lf 1540282755446358038) (lf 7231790287708884205582) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1153051262549885104) (lf 8117459208518689669180) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 33537319477261) (lf 15033983072) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187757) (lf 9150620980841263448104) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664121374) (lf 7305631310497920057364) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727329366109) (lf 8781713137456840015942) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10625756967207516225564) (lf 878307492130979886) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9445602264933595545776) (lf 114358336749576) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134705812644037) (lf 103364830920736) (lf 134705812644037) (lf 134705812644037)) (lf 141304224751841))) (node (node (node (lf 40134926082057) (lf 3260741) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877965025420) (lf 138548935098396) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465223) (lf 7231916387398939181068) (lf 5436465223) (lf 5436465223)) (node (lf 139104127639725) (lf 1949806) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309060) (lf 3244399) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 104465954029718) (lf 126458199326806) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832853203) (lf 103363622961166) (lf 14832853203) (lf 14832853203)) (node (lf 8389566565) (lf 8117459212916736180292) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832345229) (lf 878296495806578716) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401697948) (lf 8486529189186280128556) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690051105) (lf 130851816718356) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104664527069) (lf 8781650092559614853200) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453079192) (lf 1144021519816441908) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940565910847266882) (lf 8191201120230085984264) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13208364209916567142438) (lf 114359947362336) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 1135017070347386952) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023044231) (lf 122054918258696) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500738601) (lf 8707908125872637149216) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10470137988) (lf 3293521) (lf 10470137988) (lf 10470137988)) (node (lf 131404458745999) (lf 102266124582956) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 8191246158425383026700) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485231) (lf 8560172052492199690288) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 7895918118056491204636) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441811996) (lf 8781532962685419290638) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1693423836756607032) (lf 9445732872617296904260) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10551960982613777367054) (lf 878296496611885096) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325167) (lf 9372062992111659581512) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 9445624759837960749076) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1153061709118554334) (lf 140753327095916) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123400) (lf 1035951072684589152) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 81373255860236) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638012073) (lf 129754989428796) (lf 15638012073) (lf 15638012073))) (node (node (lf 1543675923) (lf 3342685) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783081) (lf 126455514972206) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 130851279847436) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248919761) (lf 8707863098672456384560) (lf 17248919761) (lf 17248919761))) (node (node (lf 14698373277) (lf 13087522846) (lf 14698373277) (lf 14698373277)) (node (lf 35738221977645) (lf 8486276985408123666472) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826911) (lf 122055320911886) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 8191345269503022563398) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 878304193461829676) (lf 1318945) (lf 1318945)) (node (lf 96718788228420168508112928) (lf 7305550239107557474312) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 59930162520133) (lf 107762877497376) (lf 59930162520133) (lf 59930162520133)) (lf 14167680482238421467232))) (node (node (node (lf 4764852231) (lf 3195197) (lf 4764852231) (lf 4764852231)) (node (lf 59927477755949) (lf 94568200896536) (lf 59927477755949) (lf 59927477755949)) (node (lf 1044945627757707400) (lf 103363488743436) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478821) (lf 140750776959046) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 99516071190675) (lf 3506535) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675520925844) (lf 116561655005256) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122060220809414) (lf 8117234003248553295886) (lf 122060220809414) (lf 122060220809414)) (node (lf 2056437) (lf 9445624781828193304636) (lf 2056437) (lf 2056437))) (node (node (lf 51129237020685) (lf 16913031292) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399599773) (lf 7084387488397454164012) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862815) (lf 8707583860102396117012) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768237) (lf 122059750096976) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677910173) (lf 1026927929101942830) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602263833815416992) (lf 127552476479496) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1062977070778040516) (lf 8781496943784004911136) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 17249018081))) (node (node (node (lf 9740205152083657170950) (lf 3211591) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3288719375) (lf 136350046027806) (lf 3288719375) (lf 3288719375)) (node (lf 6375989319) (lf 8191147079233580695564) (lf 6375989319) (lf 6375989319)) (node (lf 1135037413930598572) (lf 129757136912476) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838725143) (lf 3342703) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 126458870415456) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 1163278) (lf 16846151899) (lf 16846151899)) (node (lf 7852564533) (lf 9445624786226239815748) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682645) (lf 954870333855924252) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592315) (lf 9372080991117006307372) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313297) (lf 7231970434992514236436) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131228) (lf 8781713142954398154832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15167963299) (lf 1144021520219095098) (lf 15167963299) (lf 15167963299)) (node (lf 125908377215173) (lf 8560172030501967134728) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608413863) (lf 8781587015776552484896) (lf 128108608413863) (lf 128108608413863)) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 10920940896786848227366) (lf 1026937276360065108) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8486466154191170060422) (lf 140746616209416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757233557544) (lf 107763951239216) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410574) (lf 117659287601196) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698602707) (lf 9445624755439914237964) (lf 14698602707) (lf 14698602707)) (node (lf 17248936173) (lf 8560181059691454447664) (lf 17248936173) (lf 17248936173))) (node (node (lf 101715631349909) (lf 3416479) (lf 101715631349909) (lf 101715631349909)) (node (lf 16845873339) (lf 7896071240443822080028) (lf 16845873339) (lf 16845873339)) (node (lf 121510733455517) (lf 8191246159524894654478) (lf 121510733455517) (lf 121510733455517)) (node (lf 140754200461496) (lf 8117504250012521594950) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14966595743) (lf 878307491728326696) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 9372081019704308629600) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564843680) (lf 8707800032884510294036) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1148555359906676926) (lf 8781650099156684619868) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 1342104577880981538) (lf 1144037463741677664) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 128106595147973) (lf 81373255860236) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1605700) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237139) (lf 3342687) (lf 1237139) (lf 1237139)) (node (lf 11879686313) (lf 102266661453876) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269653364932) (lf 8781641047976964751372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248886961) (lf 107764756545596) (lf 17248886961) (lf 17248886961))) (node (node (lf 119857371906194) (lf 13087653934) (lf 119857371906194) (lf 119857371906194)) (node (lf 68723839311917) (lf 7822320299542938452008) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701855) (lf 140747018862606) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846250171) (lf 9445723866517553774662) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528793625) (lf 963877534184423468) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744801) (lf 81372987424776) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598678076773038304280644) (lf 122056528871456) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 17249067261))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 116558433779736) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 1146892) (lf 745551) (lf 745551)) (node (lf 1639378441399517228) (lf 127557308317776) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 99516071190661) (lf 3178861) (lf 99516071190661) (lf 99516071190661)) (node (lf 516135) (lf 126457259802696) (lf 516135) (lf 516135)) (node (lf 999917328870719638) (lf 7231844330904412749838) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056403) (lf 127555966140476) (lf 2056403) (lf 2056403))) (node (node (lf 10805813397) (lf 878297595049787416) (lf 10805813397) (lf 10805813397)) (node (lf 106115557073053) (lf 9298023798844391161900) (lf 106115557073053) (lf 106115557073053)) (node (lf 1144037465621479638) (lf 107762072190996) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139105067180221) (lf 140751448047696) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677893785) (lf 1144021519413788718) (lf 106113677893785) (lf 106113677893785)) (node (lf 680003) (lf 7231916385199915925512) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 8560172043696106668064) (lf 1892455) (lf 1892455)) (lf 3195139))) (node (node (node (lf 756688309476966532) (lf 3375433) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060943) (lf 105564391079976) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 103363488743436) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 130856782774366) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429659287) (lf 3424627) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 126459138850916) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 129751902421006) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 9445669822222513602628) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386137229) (lf 1135014318951071772) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (node (lf 12987084341976450695200) (lf 8560136008302017871892) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9335178535360133824700) (lf 127558113624156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6912598055) (lf 1008913531800387648) (lf 6912598055) (lf 6912598055)) (node (lf 954873085387358340) (lf 8191246156226359771144) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071984270166999206) (lf 127554087092256) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 1144021520621748288) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 114358336749576) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 8560280130087163756576) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 900812294652502148) (lf 3260747) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049777679) (lf 125355600674856) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791076936) (lf 107761535320076) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040943847) (lf 140753327095916) (lf 16040943847) (lf 16040943847))) (node (node (lf 14429642887) (lf 3375481) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 138555109113976) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 96766553096206) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547861) (lf 130855037943876) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 900827138461597726) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9298122889031309770816) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 8707745989688981749780) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093889002893577404478) (lf 129757271130206) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 1008923977362178134) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 7305550241306580729868) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 122057602613296) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961593105864873598982) (lf 3473751) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 35737416622125) (lf 138550008840236) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045637) (lf 8707800028486463782924) (lf 64327672045637) (lf 64327672045637)) (node (lf 16040927409) (lf 120958090969136) (lf 16040927409) (lf 16040927409))) (node (node (lf 828750302635278484) (lf 3441023) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738222026781) (lf 9371954881531346681884) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 114358739402766) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615707) (lf 9445669823322025230406) (lf 8389615707) (lf 8389615707))) (node (node (lf 122608365609119) (lf 1026927928699289640) (lf 122608365609119) (lf 122608365609119)) (node (lf 35737953509409) (lf 76974940848136) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772459235) (lf 129752305074196) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808609) (lf 9445804944504986124382) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 4094042157) (lf 1117019164512288870) (lf 4094042157) (lf 4094042157)) (node (lf 128107132035269) (lf 7231844329804901122060) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 140750642741316) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950966136852) (lf 109964048269376) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098999269653250196) (lf 5903624714399380570126) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1071986469257216176) (lf 9445615774628938547260) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 18143888187405) (lf 14228676692) (lf 18143888187405) (lf 18143888187405)) (node (lf 95509714830349899919622172) (lf 8412670153098246389800) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825364353055) (lf 87970862596116) (lf 69825364353055) (lf 69825364353055)) (node (lf 70926889492573) (lf 8707908146763358076998) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293657) (lf 1135014320024813612) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 103363220307976) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425541) (lf 96767761055776) (lf 128108474425541) (lf 128108474425541)) (lf 17249067233))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 129754184654988) (lf 105563585773596) (lf 129754184654988) (lf 129754184654988)) (node (lf 1925315) (lf 130851279847436) (lf 1925315) (lf 1925315)) (node (lf 15906726061) (lf 1818718) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957885309074) (lf 3342701) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 138552693194836) (lf 1564839) (lf 1564839)) (node (lf 6376087635) (lf 8781370833098833657870) (lf 6376087635) (lf 6376087635)) (node (lf 8121131109) (lf 8707908141265799938108) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684861589) (lf 1026927927625547800) (lf 12684861589) (lf 12684861589)) (node (lf 139100905906333) (lf 9371909854331165917228) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 122055723565076) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 9445723872015111913552) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1008894837821505688) (lf 1026927929504596020) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1859779) (lf 7305757404690416893960) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 8707755003485306273824) (lf 61029808136231) (lf 61029808136231)) (lf 3178761)))) (node (node (node (node (lf 548871) (lf 3408153) (lf 548871) (lf 548871)) (node (lf 15503515783) (lf 1026930679290298440) (lf 15503515783) (lf 15503515783)) (node (lf 98530627489893313900199942) (lf 8707800026287440527368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 8560289137286418513952) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 147337511141389) (lf 3211601) (lf 147337511141389) (lf 147337511141389)) (node (lf 105015240155279) (lf 139649252048936) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206729) (lf 7674737324360576057356) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 7674728336952530599984) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143619751945) (lf 3473785) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 7822122132363240767512) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406669852) (lf 7305793436785970806798) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2039929) (lf 8707854102468317904964) (lf 2039929) (lf 2039929))) (node (node (lf 52228882882575) (lf 1116999920575774750) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 8486529204579442917448) (lf 12819325087) (lf 12819325087)) (node (lf 123709890896033) (lf 8191246162823429537812) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304358887647) (lf 130857453863016) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1409359877) (lf 1409359877)) (node (lf 828759099802173576) (lf 1135024766928781398) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 57729796874309) (lf 8559928838321111941132) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 108864268189756) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11678236815) (lf 3195229) (lf 11678236815) (lf 11678236815)) (node (lf 1369129474381430828) (lf 109962840309806) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510330785989) (lf 122055186694156) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248919785) (lf 130853695766576) (lf 17248919785) (lf 17248919785))) (node (node (lf 10671595667) (lf 3309953) (lf 10671595667) (lf 10671595667)) (node (lf 33539064438813) (lf 9371720695450234617886) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520860) (lf 8781587005880947834894) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114833147) (lf 129755660517446) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218043535) (lf 1144021519011135528) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268288241696) (lf 8707493781512778776584) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8634112179769926238370) (lf 8781641052375011262484) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889590849))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (node (lf 7315365933) (lf 1144050657881211000) (lf 7315365933) (lf 7315365933)) (node (lf 1044949476249747652) (lf 8117288045344570212364) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846282987) (lf 122059079008326) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980732527781374738436) (lf 3408231) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460757) (lf 136352327729216) (lf 134702859460757) (lf 134702859460757)) (node (lf 1540282755446259734) (lf 7305577264003856629774) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 958563) (lf 8191246184813662093372) (lf 958563) (lf 958563))) (node (node (lf 51129505521677) (lf 15302418532) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472891) (lf 6862999537914772619308) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424395685918) (lf 7674566191972782178324) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68726792364093) (lf 9445795924111591833670) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516225560) (lf 900827139535339566) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9445602264933595545760) (lf 1114120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079493) (lf 8117414157129253093408) (lf 134706081079493) (lf 134706081079493)) (lf 141304224751809))) (node (node (node (lf 9740061028098481635332) (lf 3293509) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 94568603549726) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 7305703363693911605260) (lf 6376005711) (lf 6376005711)) (node (lf 16980484325) (lf 2097280) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 3260783) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 107761669537806) (lf 16846135515) (lf 16846135515)) (node (lf 8389566549) (lf 8191246189211708604484) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832607389) (lf 878297595318222876) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808194401632412) (lf 9150611975841031946284) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329681) (lf 140747421515796) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527037) (lf 9445732879214366670928) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1008911880453062808) (lf 900827140340645946) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953868501719538221060) (lf 7305793433487435923464) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608643271) (lf 8117504229121800667168) (lf 128108608643271) (lf 128108608643271)) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 1144024269602144328) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575462789314) (lf 127552476479496) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 57731139051561) (lf 9445777888822361391136) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11543879812) (lf 3342673) (lf 11543879812) (lf 11543879812)) (node (lf 855780697969049742) (lf 105564659515436) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430150867) (lf 8560181039900245147660) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 8707746005082144538672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 8264852999531353325596) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 7674737325460087685134) (lf 123709890978005) (lf 123709890978005)) (node (lf 1693419988130267192) (lf 8781695121958818873412) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10805829783) (lf 878297596123529256) (lf 10805829783) (lf 10805829783)) (node (lf 17114325151) (lf 9298185950421209350228) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714698912) (lf 114359142055956) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1153061709118554302) (lf 140753461313646) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 4630683653) (lf 4630683653)) (node (lf 1044936280432255112) (lf 1117015865977405536) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 12101424440460528091144) (lf 6936642381429482881036) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136904835670185) (lf 130854501072956) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3162463) (lf 10134659219) (lf 10134659219)) (node (lf 11879702697) (lf 136351119769646) (lf 11879702697) (lf 11879702697)) (node (lf 121510330671253) (lf 140746884644876) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248919729) (lf 8781650074967428808752) (lf 17248919729) (lf 17248919729))) (node (node (lf 14698143891) (lf 13087604776) (lf 14698143891) (lf 14698143891)) (node (lf 35738221977629) (lf 9150359772062875484200) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701915) (lf 127552879132686) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114816747) (lf 8560280150977884684358) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022470681) (lf 878307491996762156) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421873) (lf 8707502788712033533960) (lf 106115691421873) (lf 106115691421873)) (node (lf 64328745951333) (lf 114359947362336) (lf 64328745951333) (lf 64328745951333)) (lf 14167680482238421270592))) (node (node (node (lf 4764917767) (lf 3277117) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416781) (lf 95667712540696) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747592) (lf 107761535320076) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792429613) (lf 1704016) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86321931657349) (lf 3539303) (lf 86321931657349) (lf 86321931657349)) (node (lf 134152768102548) (lf 117661166649416) (lf 134152768102548) (lf 134152768102548)) (node (lf 122060220809366) (lf 8559955861018387841038) (lf 122060220809366) (lf 122060220809366)) (node (lf 2007267) (lf 114361826410556) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569877) (lf 17047249022) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021037) (lf 9297996777246626889772) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245099679) (lf 8781370836397368541204) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224768221) (lf 127557308317776) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 106113677910169) (lf 1035935128356700206) (lf 106113677910169) (lf 106113677910169)) (node (lf 1597507) (lf 129751499767816) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004484) (lf 7305793446681575456800) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 17249018049))) (node (node (node (lf 9740205152083657170948) (lf 3227975) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7449485359) (lf 94569274638376) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 8560081960708442816524) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 130856648556636) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 136354475212896) (lf 8120639541) (lf 8120639541)) (node (lf 1827035) (lf 120955809267726) (lf 1827035) (lf 1827035)) (node (lf 7852433461) (lf 114362363281476) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914654638221) (lf 1008913529384468508) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592303) (lf 8412616113201252728878) (lf 4362592303) (lf 4362592303)) (node (lf 53332555735073) (lf 7305757411287486660628) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131196) (lf 9445795929609149972560) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 900827140743299136) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 7674737322161552801800) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 9445669802431304302624) (lf 131407143526599) (lf 131407143526599)) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3326241) (lf 1335431) (lf 1335431)) (node (lf 10920940896786378440712) (lf 1035944475614822484) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1035945575395639430) (lf 8781713103371979554824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257893) (lf 108863462883376) (lf 15638257893) (lf 15638257893))) (node (node (lf 1215997190170861574) (lf 3490133) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8781505959783715618958) (lf 123156845821996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 114358605185036) (lf 14430134419) (lf 14430134419)) (node (lf 16040960209) (lf 114361021104176) (lf 16040960209) (lf 16040960209))) (node (node (lf 101715094446217) (lf 3539325) (lf 101715094446217) (lf 101715094446217)) (node (lf 137451705696443) (lf 8486367050803601473564) (lf 137451705696443) (lf 137451705696443)) (node (lf 139103053766813) (lf 8560181040999756775438) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905574121656) (lf 8191291226307494019142) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 88521357582479) (lf 900827139132686376) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862583857) (lf 9150621013826612281444) (lf 70922862583857) (lf 70922862583857)) (node (lf 1153045214430625952) (lf 9445669795834234535956) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 2105473) (lf 9445732885811436437596) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966160048162) (lf 1035953271707844708) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 110514274869385) (lf 8117234002149041668108) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 120959433146436) (lf 893035) (lf 893035))) (node (node (lf 1728659) (lf 3490145) (lf 1728659) (lf 1728659)) (node (lf 12953460909) (lf 105565196386356) (lf 12953460909) (lf 12953460909)) (node (lf 990909030104334484) (lf 8707863078881247084556) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 15638077617) (lf 8117450201319434911804) (lf 15638077617) (lf 15638077617))) (node (node (lf 119859250970780) (lf 13087703092) (lf 119859250970780) (lf 119859250970780)) (node (lf 68723839311901) (lf 8265042157312772997160) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451415) (lf 9445723835731228196878) (lf 69825364451415) (lf 69825364451415)) (node (lf 16846119099) (lf 8560289158177139441734) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293663) (lf 1008913530458210348) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171377) (lf 87970057289736) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418583777378) (lf 127554087092256) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304359002337))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 123155503644696) (lf 130304007577741) (lf 130304007577741)) (node (lf 876623) (lf 120955675049996) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 129756331606096) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136316053) (lf 3195245) (lf 117110136316053) (lf 117110136316053)) (node (lf 1396149973103722518) (lf 136352864600136) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1794139) (lf 7305631307199385174030) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 129754989428796) (lf 1859795) (lf 1859795))) (node (node (lf 10805813389) (lf 878307490654584856) (lf 10805813389) (lf 10805813389)) (node (lf 139101174472877) (lf 9371810775139363586092) (lf 139101174472877) (lf 139101174472877)) (node (lf 1008928926708973726) (lf 108861583835156) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139105067049149) (lf 8191345275000580702288) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863938201) (lf 878304193998700596) (lf 123705863938201) (lf 123705863938201)) (node (lf 811075) (lf 96766150443016) (lf 811075) (lf 811075)) (node (lf 61029942616163) (lf 7674737335355692335136) (lf 61029942616163) (lf 61029942616163)) (lf 3252619))) (node (node (node (lf 900803497552822404) (lf 3457353) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3154436111) (lf 109962437656616) (lf 3154436111) (lf 3154436111)) (node (lf 7449731087) (lf 8117414146134136815628) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538450182222) (lf 140752387571806) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671546515) (lf 3473779) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 139653278580836) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 130851414065166) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114357) (lf 120959433146436) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572181645) (lf 1144021518205829148) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 9298023803242437673012) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976316379168) (lf 8781496937186935144468) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9445872510601273245884) (lf 129757136912476) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11342766243) (lf 1026927930309902400) (lf 11342766243) (lf 11342766243)) (node (lf 1026930679425286276) (lf 8560181037701221892104) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1044962122311188646) (lf 129753110380576) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 954873085252239432) (lf 15503515811) (lf 15503515811)) (node (lf 56629748359175) (lf 8117504215927661133832) (lf 56629748359175) (lf 56629748359175)) (node (lf 57731273498697) (lf 8707854082677108604960) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (node (lf 61027123585039) (lf 126455112319016) (lf 61027123585039) (lf 61027123585039)) (node (lf 184723389923400) (lf 8117450174931155845132) (lf 184723389923400) (lf 184723389923400)) (node (lf 17114718443) (lf 140753461313646) (lf 17114718443) (lf 17114718443))) (node (node (lf 7895918115861830975622) (lf 3408249) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 139654620758136) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 7305757407988951777294) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547829) (lf 140750642741316) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022421519) (lf 954870333990141982) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 9298167925027583557696) (lf 12953575583) (lf 12953575583)) (node (lf 123710025113761) (lf 7674737328758622568468) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093889002893577273406) (lf 130856782774366) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222793) (lf 1026938375871692886) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874311) (lf 7674485122781442850828) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016101) (lf 129754184122416) (lf 16712016101) (lf 16712016101))) (node (node (lf 96217938911367) (lf 3490135) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622121) (lf 139649520484396) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 8781587004781436207116) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248936145) (lf 122057602613296) (lf 17248936145) (lf 17248936145))) (node (node (lf 828746454143238280) (lf 3506559) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311931) (lf 7084324430306089467934) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520916) (lf 8117504219226196017166) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615675) (lf 120959567364166) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546511) (lf 1035935127954047016) (lf 10671546511) (lf 10671546511)) (node (lf 70922862469153) (lf 8117197971152999383048) (lf 70922862469153) (lf 70922862469153)) (node (lf 15369789603) (lf 130851816718356) (lf 15369789603) (lf 15369789603)) (lf 70927023808577))) (node (node (node (lf 1006706695) (lf 3408183) (lf 1006706695) (lf 1006706695)) (node (lf 3288702989) (lf 1135033563021803622) (lf 3288702989) (lf 3288702989)) (node (lf 114912455598217) (lf 7305631306099873546252) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726115) (lf 114362497499206) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387172460663054356) (lf 116561118134336) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1761367) (lf 81373390077966) (lf 1761367) (lf 1761367)) (node (lf 1153052362329948336) (lf 7674737350748855124028) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 33537319477269) (lf 14362894422) (lf 33537319477269) (lf 33537319477269)) (node (lf 95509714830349899516968988) (lf 8486529186987256873000) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424664186958) (lf 6936696429023057936404) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889492541) (lf 8781695123058330501190) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625612834976808796184) (lf 1144021519279570988) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197695649) (lf 107761266884616) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307497681093) (lf 8707655924293503942688) (lf 130307497681093) (lf 130307497681093)) (lf 17249067201))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025420) (lf 123155772080156) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 140746884644876) (lf 1925339) (lf 1925339)) (node (lf 139104127639781) (lf 1900648) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230218758660702340) (lf 3162479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 139652204838996) (lf 1564823) (lf 1564823)) (node (lf 8255168603) (lf 9445453619753585475598) (lf 8255168603) (lf 8255168603)) (node (lf 8121131093) (lf 7674737355146901635140) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832345237) (lf 1135014318682636312) (lf 14832345237) (lf 14832345237)) (node (lf 7084401006900703232156) (lf 9150593961442522431532) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051153) (lf 127553281785876) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224653501) (lf 8560289163674697580624) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8265006124671624773784) (lf 1116999922052169780) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1613893) (lf 103363220307976) (lf 1613893) (lf 1613893)) (node (lf 13208364209916567371814) (lf 8781541979780278698016) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3211529)))) (node (node (node (node (lf 548899) (lf 3522841) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 1035937878545055816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 9445669789237164769288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 8707863089876363362336) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1206988891270258692) (lf 3244369) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 131403519221903) (lf 95669054717996) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034097864) (lf 108861046964236) (lf 15034097864) (lf 15034097864)) (node (lf 17114718383) (lf 107763951239216) (lf 17114718383) (lf 17114718383))) (node (node (lf 31338296188937) (lf 3506553) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416524441) (lf 7084306412609045069848) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861148) (lf 107761669537806) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1693423836756607080) (lf 8781641078763290329156) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10551960982613844549654) (lf 1135014319085289502) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325179) (lf 9150611991234194735176) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474209) (lf 8707754996888236507156) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358756543) (lf 140753058660456) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (node (lf 1044936280432255142) (lf 1144031966183538774) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 44535120437257) (lf 8781289767206029213708) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016073) (lf 1540156) (lf 16712016073) (lf 16712016073))) (node (node (lf 95668115988614) (lf 3277149) (lf 95668115988614) (lf 95668115988614)) (node (lf 1369129474381414440) (lf 116559910174766) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510330785941) (lf 127552744914956) (lf 121510330785941) (lf 121510330785941)) (node (lf 15906709713) (lf 140749300564016) (lf 15906709713) (lf 15906709713))) (node (node (lf 12550660253) (lf 13087473688) (lf 12550660253) (lf 12550660253)) (node (lf 68723570860077) (lf 8265006123018195828766) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703452) (lf 9445669792535699652622) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599019) (lf 130855172161606) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592719) (lf 878297596391964716) (lf 122608365592719) (lf 122608365592719)) (node (lf 96718788228421268288176160) (lf 78074452492296) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 8707863083279293595668) (lf 1876069) (lf 1876069)) (lf 70926889394241))) (node (node (node (lf 1543626759) (lf 3522871) (lf 1543626759) (lf 1543626759)) (node (lf 7315234829) (lf 1144052856904466556) (lf 7315234829) (lf 7315234829)) (node (lf 936859236700815496) (lf 8707583855704349605900) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1126030764565946594) (lf 129755660517446) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 83418980840616371656237060) (lf 3424615) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103366442524820) (lf 138551351017536) (lf 103366442524820) (lf 103366442524820)) (node (lf 122609976631495) (lf 7674512145478718750734) (lf 122609976631495) (lf 122609976631495)) (node (lf 811091) (lf 8707755018878469062716) (lf 811091) (lf 811091))) (node (node (lf 51131384602653) (lf 15436636262) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665325) (lf 7084360466799689891884) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862871) (lf 87970862596116) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 9445804931310846591046) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625756967207516209176) (lf 954870335063883822) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9445602264933595480224) (lf 120955406614536) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074085041039229124) (lf 8191201133424225517600) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 17249050849))) (node (node (node (lf 9740205143286557491204) (lf 3342661) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288719399) (lf 109961766567966) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 7674638245168773726220) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 122060555403356) (lf 15906676909) (lf 15906676909))) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 139652339056726) (lf 4362543157) (lf 4362543157)) (node (lf 1810651) (lf 108861181181966) (lf 1810651) (lf 1810651)) (node (lf 8389566517) (lf 8560181070686570725444) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521223348365) (lf 878307490923020316) (lf 88521223348365) (lf 88521223348365)) (node (lf 9298010295745849426076) (lf 9298276000423524368428) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332689952801) (lf 7674638249566820237332) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664395965) (lf 8707908152260916215888) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1335331) (lf 1008913531397734458) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 7674728314962298044424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 8191291205416773091360) (lf 131407277777095) (lf 131407277777095)) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 963886881576763476) (lf 57727649128457) (lf 57727649128457)) (node (lf 963880284776317062) (lf 129751499767816) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500509225) (lf 8781713116566119088160) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11544002701) (lf 3375445) (lf 11544002701) (lf 11544002701)) (node (lf 1071961176731410598) (lf 109962706092076) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586323) (lf 8707754992490189996044) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983726) (lf 8781532981377116962864) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88520954929289) (lf 3375485) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414197357364871227) (lf 9371657643955939688476) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 139103322218715) (lf 108861181181966) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754200461544) (lf 8781713136357328388164) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10805829775) (lf 878300894658461736) (lf 10805829775) (lf 10805829775)) (node (lf 1581121) (lf 9371972933313251541088) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 8117504222524730900500) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153061709118423230) (lf 8560289170271767347292) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 9463472261) (lf 3326257) (lf 9463472261) (lf 9463472261)) (node (lf 3959808045) (lf 1135030264486920288) (lf 3959808045) (lf 3959808045)) (node (lf 12101532530700077023240) (lf 7231790286609372577804) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9150634525732254580904) (lf 108864805060676) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220755) (lf 3277151) (lf 1220755) (lf 1220755)) (node (lf 12953460911) (lf 138550143057966) (lf 12953460911) (lf 12953460911)) (node (lf 134705007206549) (lf 8191345237617185357836) (lf 134705007206549) (lf 134705007206549)) (node (lf 15906513073) (lf 8781713125362212110384) (lf 15906513073) (lf 15906513073))) (node (node (lf 14698373279) (lf 13087637548) (lf 14698373279) (lf 14698373279)) (node (lf 68723839311925) (lf 7379481348182792060968) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701911) (lf 129751902421006) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816731) (lf 8707854103567829532742) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749213) (lf 900827139401121836) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421857) (lf 81372987424776) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930430971973) (lf 1310752) (lf 59930430971973) (lf 59930430971973)) (lf 14167680482238152835136))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 105563317338136) (lf 59927477723149) (lf 59927477723149)) (node (lf 1044949476249731208) (lf 108861046964236) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1639378441399517284) (lf 120960238452816) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 99516339658901) (lf 3211625) (lf 99516339658901) (lf 99516339658901)) (node (lf 134153036538004) (lf 123158724870216) (lf 134153036538004) (lf 134153036538004)) (node (lf 118211594469526) (lf 8781316789903305113614) (lf 118211594469526) (lf 118211594469526)) (node (lf 2007251) (lf 120958896275516) (lf 2007251) (lf 2007251))) (node (node (lf 51131384569869) (lf 878294296514854936) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557138589) (lf 8265006130714777223212) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699612319) (lf 96766955749396) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768189) (lf 129756331606096) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123705863954585) (lf 1116999921649516590) (lf 123705863954585) (lf 123705863954585)) (node (lf 565315) (lf 130851011411976) (lf 565315) (lf 565315)) (node (lf 1099008066820260036) (lf 107762877497376) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 17248821441))) (node (node (node (lf 110512261111941) (lf 3293511) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026184060967) (lf 95668786282536) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302181903) (lf 8707655913298387664908) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324327) (lf 140752253354076) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10671562903) (lf 3359091) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 138553498501216) (lf 4362543145) (lf 4362543145)) (node (lf 1794259) (lf 122055320911886) (lf 1794259) (lf 1794259)) (node (lf 16980582645) (lf 8560226106682844512324) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506840682637) (lf 1026927927893983260) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592287) (lf 9298194936729743179822) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313249) (lf 103364025614356) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345000124) (lf 9445804936808404729936) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3154452519) (lf 954870336271843392) (lf 3154452519) (lf 3154452519)) (node (lf 125907571875973) (lf 108860778528776) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 120957017227296) (lf 131407143297191) (lf 131407143297191)) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 1117009268907638868) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 78074720927756) (lf 1646665) (lf 1646665)) (node (lf 128108608659625) (lf 114361021104176) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1216014782356905990) (lf 3359063) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071961176664227982) (lf 125355869110316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 8117504218126684389388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040960177) (lf 8117504237917893689392) (lf 16040960177) (lf 16040960177))) (node (node (lf 101715631349897) (lf 3359103) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548349) (lf 9298023790048298139676) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 8707754993589701623822) (lf 139103322218709) (lf 139103322218709)) (node (lf 140754200363192) (lf 8560226107782356140102) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 122606352326807) (lf 954870334661230632) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221944865) (lf 76974940848136) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913040483) (lf 120956211920916) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841401) (lf 9445777921807710224476) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221601413) (lf 3473717) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966965370924) (lf 1117018065000661092) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 128107132035271) (lf 87970325725196) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960547) (lf 122058944790596) (lf 7449960547) (lf 7449960547))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 12953460905) (lf 138550545711156) (lf 12953460905) (lf 12953460905)) (node (lf 1098999269653364884) (lf 9445732841830971326476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248690353) (lf 8191237177614407335996) (lf 17248690353) (lf 17248690353))) (node (node (lf 119859250954386) (lf 13087752250) (lf 119859250954386) (lf 119859250954386)) (node (lf 68723570810925) (lf 8412616109902717845544) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938719) (lf 8560289127390813863950) (lf 52232909938719) (lf 52232909938719)) (node (lf 9372081034554964132026) (lf 8707863110767084290118) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342732825) (lf 1026927928967725100) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197728441) (lf 7305631303900850290696) (lf 141300197728441) (lf 141300197728441)) (node (lf 13134568226422340206660) (lf 129753110380576) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 141304359002305))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 138548666662936) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 122055186694156) (lf 876635) (lf 876635)) (node (lf 1639378441399468076) (lf 130855843250256) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 117110136348821) (lf 3244397) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 138551887888456) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 7674566188674247294990) (lf 6376104027) (lf 6376104027)) (node (lf 137455329886418) (lf 130854501072956) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 12684894365) (lf 900827138058944536) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472861) (lf 8412616112101741101100) (lf 139101174472861) (lf 139101174472861)) (node (lf 1144037465621479582) (lf 114359142055956) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224719085) (lf 8560280156475442823248) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454621) (lf 878307492533633076) (lf 123708011454621) (lf 123708011454621)) (node (lf 1614019) (lf 8560081958509419560968) (lf 1614019) (lf 1614019)) (node (lf 57731273482311) (lf 108862389141536) (lf 57731273482311) (lf 57731273482311)) (lf 3318163))) (node (node (node (lf 900812293645844612) (lf 3162443) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468967) (lf 116559507521576) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 8560136003903971360780) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 129757942218856) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429642899) (lf 3506547) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 136354877866086) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 140747018862606) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549861) (lf 122058944790596) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730837) (lf 878294296917508126) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341871) (lf 9298023806540972556346) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212113) (lf 7305793440084505690132) (lf 123710025212113) (lf 123710025212113)) (node (lf 2089087) (lf 130856648556636) (lf 2089087) (lf 2089087))) (node (node (lf 11745435815) (lf 1035935129564659776) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 8707754990291166740488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071984270166769830) (lf 130852622024736) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3260687))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 155655) (lf 155655)) (node (lf 11745419399) (lf 963880284506996808) (lf 11745419399) (lf 11745419399)) (node (lf 56630687948871) (lf 8191291192222633558024) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 8781641058972081029152) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 147336437276676) (lf 3342667) (lf 147336437276676) (lf 147336437276676)) (node (lf 91277957943850287122137102) (lf 136350717116456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184724396580942) (lf 8560172032700990390284) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040943791) (lf 103365904662576) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 139654889193596) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 103363622961166) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443416757) (lf 8191345268403510935620) (lf 16443416757) (lf 16443416757))) (node (node (lf 34636831121423) (lf 1008913529518686238) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114341567) (lf 9298194946625347829824) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490593) (lf 108861583835156) (lf 141302345490593) (lf 141302345490593)) (node (lf 14093889002892771967038) (lf 140752387571806) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 128104984289417) (lf 1035945575126450262) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120453641) (lf 78074720927756) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 130853695766576) (lf 15638241481) (lf 15638241481))) (node (node (lf 10604372102) (lf 3539287) (lf 10604372102) (lf 10604372102)) (node (lf 35737416605737) (lf 98967723868206) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 9445669791436188024844) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248936113) (lf 127555160834096) (lf 17248936113) (lf 17248936113))) (node (node (lf 828750302635278472) (lf 3178881) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504365) (lf 7895981169550786134046) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008927827197329564) (lf 8191291195521168441358) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8523833435) (lf 122059079008326) (lf 8523833435) (lf 8523833435))) (node (node (lf 12819095695) (lf 1116999921246863400) (lf 12819095695) (lf 12819095695)) (node (lf 96716463925156082222497824) (lf 8190984947447971807240) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15772475619) (lf 140747421515796) (lf 15772475619) (lf 15772475619)) (lf 70927023611969))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1543577607) (lf 1543577607)) (node (lf 7315267629) (lf 1144040762276560998) (lf 7315267629) (lf 7315267629)) (node (lf 128106595131529) (lf 7674566187574735667212) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 1622086) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 123158187999296) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 6936642382528994508814) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153052362061512880) (lf 108864268189756) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 51129505521685) (lf 15033172035) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557187765) (lf 9150611973642008690728) (lf 106115557187765) (lf 106115557187765)) (node (lf 105784551419033653416149022) (lf 7231844334202947633172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889361469) (lf 9445777909713082318918) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756950164884652056) (lf 878300895061114926) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7121298999747529801888) (lf 108860778528776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307766132933) (lf 7305757417884556427296) (lf 130307766132933) (lf 130307766132933)) (lf 17249050873))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 129754989961356) (lf 125354795368476) (lf 129754989961356) (lf 129754989961356)) (node (lf 15705260226) (lf 6936768482219049484300) (lf 15705260226) (lf 15705260226)) (node (lf 130307900350637) (lf 1933420) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7822230220957683957892) (lf 3211631) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1368215) (lf 123159664394326) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 96766553096206) (lf 14967087323) (lf 14967087323)) (node (lf 8121131061) (lf 108864805060676) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684861581) (lf 1144021517937393688) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401697964) (lf 9371954890327439704108) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 129752305074196) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224522429) (lf 8707863116264642429008) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1008911880453079196) (lf 1135014320561684532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042054213) (lf 8117414143935113560072) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208337187768711561254) (lf 9445624766435030515744) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3227913)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 1117002671837872200) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 120955406614536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 8781650066171335786528) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 94568470126724) (lf 3260753) (lf 94568470126724) (lf 94568470126724)) (node (lf 131403384938639) (lf 98967589650476) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 8117459182130410602508) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 8117450194722365145136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330428900450345598996) (lf 3539321) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622825) (lf 8264898033328603856920) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788973043740) (lf 8560172033800502018062) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 13872528070710125199416) (lf 8560289157077627813956) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 86441664369572614550765582) (lf 1144021518340046878) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 9150620998433449492552) (lf 12819226783) (lf 12819226783)) (node (lf 141302345375905) (lf 8781541973183208931348) (lf 141302345375905) (lf 141302345375905)) (node (lf 140203773386943) (lf 130857722298476) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881915957384) (lf 1026943873429831776) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729259970569) (lf 5903624713299868942348) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016041) (lf 120958896275516) (lf 16712016041) (lf 16712016041))) (node (node (lf 1204243) (lf 3293533) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 125356003328046) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 129751768203276) (lf 117112149942421) (lf 117112149942421)) (node (lf 15906709681) (lf 8781641067768174051376) (lf 15906709681) (lf 15906709681))) (node (node (lf 14698143901) (lf 13087506460) (lf 14698143901) (lf 14698143901)) (node (lf 68723570860061) (lf 8412490009113151242280) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 120955809267726) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599003) (lf 140750776959046) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843072142) (lf 878300894926897196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268019740704) (lf 6493893499862860808200) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731139264581) (lf 8781713109969049321492) (lf 57731139264581) (lf 57731139264581)) (lf 70926620958785))) (node (node (node (lf 2617368583) (lf 3359035) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350157) (lf 92369177608216) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560226109437932765320) (lf 96766418878476) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 130855172161606) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 3457383) (lf 86321931657363) (lf 86321931657363)) (node (lf 134153036562613) (lf 139650862661696) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976533143) (lf 81373390077966) (lf 122609976533143) (lf 122609976533143)) (node (lf 1666398940121808978) (lf 8781541995173441486908) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 33537050976269) (lf 16644595832) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021045) (lf 9297969755648862617644) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025162911) (lf 8117288049742616723476) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 120960238452816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357631641) (lf 1008913530592428078) (lf 88521357631641) (lf 88521357631641)) (node (lf 9445602264933327044768) (lf 122054918258696) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008067021611234) (lf 8707709967489032486944) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 17249050817))) (node (node (node (lf 9740205152082650513412) (lf 3162439) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228259887) (lf 126454441230366) (lf 4228259887) (lf 4228259887)) (node (lf 5436465167) (lf 96766418878476) (lf 5436465167) (lf 5436465167)) (node (lf 16980484269) (lf 127558113624156) (lf 16980484269) (lf 16980484269))) (node (node (lf 5838675991) (lf 3309935) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 125359358771296) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 114358739402766) (lf 14967070931) (lf 14967070931)) (node (lf 7852564565) (lf 8781541999571487998020) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914654638229) (lf 900827138327379996) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808193998979228) (lf 9372062976718496792620) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329633) (lf 96766955749396) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104127525053) (lf 8781695128555888640080) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 319523) (lf 1135014320964337722) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 107761266884616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777063) (lf 8707800039481580060704) (lf 131407277777063) (lf 131407277777063)) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 1008922877850550356) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035937878814244998) (lf 130851011411976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 9445804910420125663264) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 94568470126724) (lf 3391829) (lf 94568470126724) (lf 94568470126724)) (node (lf 1071953480082833550) (lf 116559775957036) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295916691) (lf 8781541968785162420236) (lf 14295916691) (lf 14295916691)) (node (lf 16040960233) (lf 108863462883376) (lf 16040960233) (lf 16040960233))) (node (node (lf 88520954912905) (lf 3391869) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819341499) (lf 7084324429206577840156) (lf 12819341499) (lf 12819341499)) (node (lf 123709890977949) (lf 8117459183229922230286) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410180968632) (lf 114362497499206) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12819112095) (lf 878304193193394216) (lf 12819112095) (lf 12819112095)) (node (lf 35738356260897) (lf 9371981940512506298464) (lf 35738356260897) (lf 35738356260897)) (node (lf 9445746397716005126304) (lf 8191291198819703324692) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1153061708313116862) (lf 8707863122861712195676) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (node (lf 7181033507) (lf 1144037459110920259) (lf 7181033507) (lf 7181033507)) (node (lf 114912455614661) (lf 7674512144379207122956) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 114362363281476) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766697) (lf 139649654702126) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470204565) (lf 8560280119092047478796) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248886993) (lf 7305793462074738245692) (lf 17248886993) (lf 17248886993))) (node (node (lf 102265185861778) (lf 11677491246) (lf 102265185861778) (lf 102265185861778)) (node (lf 35738221912093) (lf 7379562412976084877352) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690001951) (lf 130851414065166) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816699) (lf 8781641079862801956934) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749209) (lf 954870334929666092) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 7674512142180183867400) (lf 106115691323553) (lf 106115691323553)) (node (lf 64328745918533) (lf 120957017227296) (lf 64328745918533) (lf 64328745918533)) (lf 141304359002361))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 109961363914776) (lf 103915728511117) (lf 103915728511117)) (node (lf 647235) (lf 114358605185036) (lf 647235) (lf 647235)) (node (lf 1639370194860933164) (lf 122059750096976) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117108525703317) (lf 3309929) (lf 117108525703317) (lf 117108525703317)) (node (lf 516153) (lf 125357748158536) (lf 516153) (lf 516153)) (node (lf 122060220711062) (lf 6936696425724523053070) (lf 122060220711062) (lf 122060220711062)) (node (lf 2056419) (lf 122058407919676) (lf 2056419) (lf 2056419))) (node (node (lf 10478020867438799912972) (lf 878296495538143256) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 139101174472885) (lf 9150449846254446313516) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 103364025614356) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180253) (lf 130855843250256) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454623) (lf 1135014320159031342) (lf 123708011454623) (lf 123708011454623)) (node (lf 581699) (lf 140746616209416) (lf 581699) (lf 581699)) (node (lf 1099008067021611204) (lf 8117450185926272122912) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 9482770506747171569856))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637904994319) (lf 98967321215016) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449862223) (lf 7305757406889440149516) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324271) (lf 129757271130206) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893319) (lf 3391859) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 139653010145376) (lf 8120705081) (lf 8120705081)) (node (lf 2056411) (lf 127552879132686) (lf 2056411) (lf 2056411)) (node (lf 16712114405) (lf 8781587035567761784900) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719763613) (lf 1116999920441557020) (lf 121508719763613) (lf 121508719763613)) (node (lf 8523358271) (lf 7084387492795500675124) (lf 8523358271) (lf 8523358271)) (node (lf 70925010214945) (lf 8117414150532183326740) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513899808129212) (lf 122060555403356) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6912548903) (lf 963877535526600768) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276696404162) (lf 8117459179931387346952) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1071984270166999238) (lf 122056528871456) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (node (lf 10920940896786848227336) (lf 1135023667417153620) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 44535120453701) (lf 6936615359831718608908) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016103) (lf 1441840) (lf 16712016103) (lf 16712016103))) (node (node (lf 1216014783430647814) (lf 3408215) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8191291194421656813580) (lf 1744981) (lf 1744981)) (node (lf 17248936169) (lf 8191291214212866113584) (lf 17248936169) (lf 17248936169))) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026805) (lf 8265105201110486532124) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 8781541969884674048014) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056315) (lf 8707800060372300988486) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282383) (lf 963877533915988008) (lf 105014166282383) (lf 105014166282383)) (node (lf 70922862567473) (lf 6936606350433440595976) (lf 70922862567473) (lf 70922862567473)) (node (lf 106993846205060452603936802) (lf 122055723565076) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023841377) (lf 9445777922907221852254) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221666949) (lf 3506485) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966965354530) (lf 1135032463510175844) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 114912455614601) (lf 6493974566855176880140) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255299691) (lf 129755526299716) (lf 8255299691) (lf 8255299691))) (node (node (lf 46730922074131) (lf 3162467) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482805) (lf 105565599039546) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 8707908114877520871436) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153052362330144976) (lf 8560172059089269456956) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 119859250970770) (lf 13087801408) (lf 119859250970770) (lf 119859250970770)) (node (lf 68723570810909) (lf 8486403086197690269736) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451359) (lf 8781650056275731136526) (lf 69825364451359) (lf 69825364451359)) (node (lf 2072701) (lf 8781650087062056714310) (lf 2072701) (lf 2072701))) (node (node (lf 53328528777241) (lf 1035935128222482476) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557105825) (lf 87970057289736) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134604255219359170628) (lf 130852622024736) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 17249067257))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 103365905588364) (lf 94568469331996) (lf 103365905588364) (lf 103365905588364)) (node (lf 1486246157188972610) (lf 127552744914956) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906726117) (lf 140751448047696) (lf 15906726117) (lf 15906726117))) (node (node (lf 6641530511650192507012) (lf 3260781) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 139651399532616) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 87970459942926) (lf 6241869907) (lf 6241869907)) (node (lf 2007157) (lf 140750105870396) (lf 2007157) (lf 2007157))) (node (node (lf 14832378013) (lf 954870333587488792) (lf 14832378013) (lf 14832378013)) (node (lf 103915996946589) (lf 9371846803936382615596) (lf 103915996946589) (lf 103915996946589)) (node (lf 1144037465621446814) (lf 1212436) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224719069) (lf 8707854109065387671632) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123708011454617) (lf 900827139937992756) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630403) (lf 8781442887394336833544) (lf 1630403) (lf 1630403)) (node (lf 61029942616135) (lf 8117459193125526880288) (lf 61029942616135) (lf 61029942616135)) (lf 3547567))) (node (node (node (lf 7379454317793297612932) (lf 3195211) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228243471) (lf 117659019165736) (lf 4228243471) (lf 4228243471)) (node (lf 53331750412361) (lf 7305793435686459179020) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538449985582) (lf 130857453863016) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10671546503) (lf 3539315) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 138553901154406) (lf 12953526453) (lf 12953526453)) (node (lf 51133398294557) (lf 7231916388498450808846) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549845) (lf 127556503011396) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730829) (lf 878296495940796446) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341855) (lf 8265042170506912530496) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490653) (lf 107762072190996) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 140752253354076) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11342766215) (lf 1116999922857476160) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276495052932) (lf 8781541966586139164680) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071983720075411622) (lf 140748226822176) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p34347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22b479991391e713cce22d9127073a443432c8f33226d443679a857322193cce1ce845911b6237c48988ed105e22b415682150d3e3ccc89cc573223d4436893910d1e6944de236845b08b23d2479b8659226b15cc0a6913391be3fdc286512b88da449c88e8f2f22561e2c727513189ce1572897cbf917fe3004894c4e70f1644a2896c46b08da116c6f38de11bca43b43c58ddf2257139c894c57f0ab9449e12182471d99449666d911517794476237911d1a29448e2378d14a2431bfc3b9511f829a143288ec45b1e56196446d8913105e02ac13582ab073e3b1a88dc0b50ef5446601490f2a22f43f488ac055014d444e0a4808aa21b3b342358f3d221a05040a98d8d222302d4887c4f3027144362378d1d08b2143445788b710660aac13580aaa217196479551098a422b32883ced10f163b3a880c45b1e7a4404765510582ea0242881c45b1bc6371c880c2510cb143fe34286c4a1fb1fb446d845b0cb22ff464a90fb8052022287cc48921ef0ab487ad0c9112143ce22d90e0a1e3158c29548d791ae0fb2877c02900dd43b66f190df188943ae2b98dd4a1d31e2c2ae50e7807201fa3aac7550ec21b72872c05b0876105a871c2090529438686b8088a1bf1d2c12a815521bb19647db808aa1b7196486cd0b3115d0f161dc83c505d1435e7db8658a1ab3ddc869c5731bed43462358f26a19f11b47c2500b8052085480550cd8bda10e420b50cb8d1a1f5a864c8b71065431e0d0855aa18b224c458848308b2142a843c031210d430e0098096a18300fc25983f8a17f00bc0a18086a17b01f403d830d024542ee0cd819f05d142e60fb8fa4a16f15cc24450b5805e02347db8656a16722dc47050b188ca156a342c68508cd42be07e84d2a0ab0e3482a50ad86a61cc43b9434d869a0b3a168c0d506060b42855c06d21531fdc48887e2a14f16042954887910e117a852c8651115428e01880892143120c84fc7f510aa224a84ec3870791426e03787e792021f9a839c30b0c5a1c7248ed073123942663fc90979226236a84ac24d1d51424e1888fdea11f18bc8475091870e1f141e7485790ae247e48f891ca11f0c3c38b486592262192846d02d07d9421e84380868c6718cc261508b8202422624984d4a10f0fac842c7f510aa21b2841c87312021fea42fc85f10c2246a41dc9091075420606282c2909f247c427507f8c4641f2750cea11d32107c748507d840217ea149c383052541ee83082c2852707f41588292a0f318ac38b506385e6418a14ec3910d1a07f414e5077861e1bd43178716a0430c1c1c382bd07912276839889c9f9b086416d8fcd1039210616d902110211f7e3ef8840a0eb1cac3c848979232225a421c2db0e26210c839c91f120541be17d906e904323cc41049078cde1dda42dc85b1212241a838c72b0ee541be10e906d8e2641ae41088f3121541a617f82d0a0cf19bc132506585f61b9c831c7130582418641c8904a0bf071c3f68913102d417637e866b0b9a1b5c3b8505b8e021dd282cc7df10bd228e45188cf91e6233a47ac6fb060a1c5a3f0c7e111ea1b3a405c8391015415e2d085fa9073246441c50558e6e1e52829c7e110860b6a464c91f1191202608782db1f9a20227eacfd50f754146104868b0bf9413e37a8716a09b0414174504b883e2f12749c7370db93a3e74987431d1d412612690478c761962822c91f11390a663958792852f0a5c1718298a08705c40f5480591da20123bdc4ed02711dde3bd86d10eed410607c903f8926134a80dc6f72035175e37f87788ba308142d485f887a31b4436c84bc8253174436985d6824304a41708120879b0f4416e83cca07b0c3c81dc6f90e3540e60b884b30a4d40de05a8138a06b05d4819c03d01212d565aa87a516cd40c60b6902f8076024246bc86b0c2e1f763ee88d6a05b2374815c90110cd40a617183c8a04f00ec0bd8090a04b0c2c38e5023807a0fea810c909108d105e1ef8416a03f00f404944c3861e1c7225dc4bb0daa130a80ec6d10db212e2415c8f3105508ce07c8126845f08bc16f8232a0370c3c38d501981b612fa80bc3110e394056188871aa0270824808c5a10bf1403e37b8714a01b04042ab839309a61b643ca500b8112402615490078fda244c4175005814e02a403e807b02020e3c1868fb29fc710a47f1500392222092800c3d50b6a00b41f64fff8b6a195a7fec4dd1ff705543a5808b0a1a3fe63f88ff791da22b27fac05108ea0272414c7dd10513fce32184669fe30fb43edc7db10cd3fbe3b486dc9fdb244c4134feb80a23fa613c809e9f733ee44134fe789e6119a7f2c74b0cb53f8e025806e9fc31904139823a9fbf1bd438c4fdd844e01f27edc30d04593f6618483ce9faf13247eac6cf113e3f4e48c88f68fb71f6c3f7808890df24444374fd18c76195a7e7c2db106e3f3648f88429f97042c0e34fc9904a24443f54fc78b6a3e327e2c051013d3f0e018808881a70e4c39580d29f83116c11d4fbf8fd63ef648887f69f7704541744fb992261fe27dbc8e1116e1fca7dac5010dd61d3a45dc8bd11751eee24784c881a715443dd8794819f033c06980249f6708041744125861a03e426a812500b601dc20b4fb186ea06ec1d746938d263ebe10485fe9f5b08042fc4fab85da0cc41604fa981f2134a7d3c2ed063e0ea27d2c59d0bc9) (ReplayFast.packedGroup 6 0x377c2334de189ce15fc3c58525211215626efc64b0c921b726c2c09b0e7e336c6c287451e553616273829f1b0a44a41e68de7073a377c0a08145206e36426efc169027225b400c84670d0e02b26c2c46d09ce3d342bf8d1382d214aa66dc09b19b63c8c78f846f08da11ac6ef90ed1bc244046898d85224f13cc88b4d8588b6361288bc1a1176144063a287471e693c7e78f874b1e31377e04d8cdb1e4644ec2378ddf073a444c3f988b710660aac13590ed1bca4342876cd1d0e96345a791cc950e96323a6efc45b21da377a0e4c39d0391336e04d8cdb2202434478f87451e461634881c4ed0e7e3522880c73f09ce16046a4c15f0a55336e66d8f171e5611bc23684e701361cfc3a28d491a3e43f6690857f211744a43c585251bb7422c2ac4d4988da44ec6a48ddb073a3cfe88987f3116e20cc79cc2ab04d637960d480aa9bb7326464b8dd3835244a26a4c1a92259336e8688f16904f17a479084771e3517a6236846b1e7d026e76391430135150e2c5848c8137026c41385e90a86345466d847b1e5a1a943bb8aa3053e098266dc29f188b05d46a445e98bd23c5a600c4f302752ec62c390e8904f026c2a185e9104e2ec4600847b08f2336c6e9829f04ca311449a8aa315261e6c3bb858b091a2a6c8398aa10f462a943958685070e139c3ca4dd3813617a42a188271762300423c839f1889361679e90df1e61344e22d8c991e96437c79c4cdb992e37847a4858b21e6123401884451ddd311614f8265126a2a8c62286a51e821ddc13884e7151a1a1c2334c45853e0a5c1388a8c9803116c68e8c2321e6437c018802f1a2e342c8a68cca9763150c87e8913105e336c2f485430136209c5d8847b188a0e7c3528c0099b70aac1388bb19a3a308c88c8bb0904f116c78f8c8b2292344c87990df029e11e40188f191b0a3c6c77284ed0b0240e204dc2430136336c0a2839d0282150c68a847908b609c4155882f1226236c4138659220208f46c684f306262ef605a813c91571cc418d485187c61b723fbc0350121026e1218bbd19b6150c04d82711a29026e1ce85430bd2116c22c82ab105e20b4489891111b6209c42888ab0fee19641a18d1d1e3e0c4c23d847904763d24880800909e6026c0c1813b02d23cd428685751ba5336e2a185e91bb6336c881847b11b63794489882f0d4a379c1cf910d84e20aaa885c2711a393b4618483c69b8f400c46c45438a8606546e385431d9b029c0088ec582b602426e3c5430bd2371c7668c771d8a094c88c90f317c6009c018802f00aa3adc6b984451d97045c03d4dc78a8606542a185e92276442c7658141221a0a7c88b8dc70156244c2c5826b105e3b440f34ecb9d9644960ca9114a21b44ec0d09117222a244c4178ecb0b0a02ac0f3826b1da30e541554ecb9e3e322c88c8bf2980344946004de188b63d2464b90df1e6d371e88a8dc708ee31141328aa30d4a1dda6e3cf3d192244645fc4c45a21a2ffa412c11905d1150e2f4829f08b645044128c451d963b346e38ec5224e196446d8913102e24a46f084771d9e1a9476883a50ade1ecc2a181c8988b209414f8c451bc305046a4c261012931162f488252286450422d8459188a0e746a481831e2e453c48988db10a222ac8808659068611dc1898f491bc2143479a816909da0244009813ca29f205c41781c503920aac13580a900220154048914f08ee15bc2b481691e721a9479b514f97f2042c0b08d8a9bc315bc6e9c6a51e953526622839d104a450c8a0845b08b2029c055801104d60244155882f1226236c45591010cb205a479a85690a1931162f4882522820a7c6ed8de108ee379435283cd1bce0e7c5318acd02d21dda412c45b177a3b3463b8253223243cc32c8be30006236402a891101522094135823a977b17a489d910b177a05246464bbd88b6376c6f18c4521da053c88c90f31bbe35245de80311ba645361ee84452181452e02a80a8a293116c78f90dd1915451e00891458352029a8a0c1a92281450e1288e4ca28313cc05380ab0032007409f8467071244fe39c831aa27b06a488d510b991a44ec22d808b0fe622dc470910aa27709441278c94a24721543fa45e98bd2448a799c78b09ce05ec2bf85271e6615622f4d0d1035217a240cc8ed103144d641782aaa23b2094488882ca20f244c4554847908e0b6a799c4ad09a92ff62368f2c8bd311bc2f48d148f0f16b41ff45e988da449c88e846b08b617a47658ed11d9a3b3c88386592252237c76488ed115a2ff46e385870f0d2ff62358ecb08b215cc2868141028e44446b945e988da449c88e846b17fa44542f48bf917fe30042c3878b0f0f15742af84ef014e017426a45e997fa11b4893846b0bd244d479f910111b6244c41780ab04d60aa410a869f1e7517a6236846b224e4474799847d053e116c7a68f4b0eee196446d80ab122609ac364868b0d1a20bc3008aff160e0aac15481f70bd20ddc3c39137919a24244915135a24e2ff42c39135014e017c02e9136a273157c27784d4a26f0f140ad81e6a26b11b4886912f8f1644ae279855c9e673ccc886912522523cf488c8c90a24b3d2c88c8c98a21b3d2488c8c969e67441400880a697fb11bc2369127223a11ac22d8459222a3ccc8928bfd225e196489a8bf69e6743446ee839d224e447422d84592256443432c88df11da)) (q (ReplayFast.packedGroup 6 0x3dac88c80290b1a022c39f87ef1202200c0af84ed0a521dec0f2849f015e02d408380cb1b2d115e1cf846908ae160427391291ee6329c88c802901161cfc3fa8d9110aa3be4436842307d6127c0af8528902711a42398e5c857f124c36e409780e6025c15f4345a26619621a1c2151fc50afe2348ed2813723dc367409780e611c42348e5700e6025c2348f54812f026c04b807308ea11a422d845904a2204c1ce834303062c64692874b029a196446d88df122623b440b8853115a0d1428782bf093e2c6c66680c503892c6e01d8161016a039a58cc1a906852c5e42282da86870944239847508d2116c22c8b1706863494695874b0cb2237c47688ad0a1a158c2ba912f1a592c5e0a08145029a23868888d9486870e74128845b09e6238432c88db11be244c476882f10a60aac1a1826b062602b400c813e91c31d2c2348f4e9027094404b807308ea11a422d8deb19ba1d2c32c88df11da214c45681a900e611a423a8cdd012e37ac470881306860c4c2798929827e249600c80a691c305040a991111a95204e039846908e637c41cf8df30f16025c6f584590a1a158c895409b812e01cc238846908b6026c3c0cf5b193e437c7b3409b812e01cc23a846908b6026c6128d2521be34a204dc07308d2025c04d839d1e7e06a4039846908e6025c23a809b11c20944494839d08e20a7c055829104ca2c643c083cd0eee2d643a2874b1ec51e063cd878b0f021f5458b4781830213cc05a8561027e0c6c36c871f09aa03ac17083c7164a2d6c1bf87810322249445e8812963311a4239809b11c213cc8748f32925305240a68c9c91c3116c7b090df1949026e22d8def1bd6437c6234097812e23842cc807308d23d54039847508d2348c039809711c22c742b1809b035205140a08251073a139c039846908b6101c3a2865911b6244c49487b30efa15843bd896d817602e426a4407a236366a04dc073012e238414f83cd163a0e7427384690d8a026c2a78b8312da2c6423384070d062c6a5c1c4690a423d643a28a011706119c2038683170d026e1ce84e7053e0f3404d896d08ce43fc343864b0ac202b402e84d50daa124c3b9852c81370e7404d8f58963b11a46f448e180e6025c23884690afe3d4204dc7452211025e039847508e211a414f845b01360f3447080971a4e34a466e8d2d09ce09441ce87450cb2237c4768853163a05040a2852b0a4e333437f80b50ee6344e398813c963b11c423484751a4e139c2398d2b163a0d0a04bc8e1053e0f34238846908b6344c7b58f671bda1d141cf82510cb2237c47688531e7205040a2908b1b2e13b401d80b50a4e025c09e86ff21593ce6238847308d23da41a184ed163b0c4c0b48b1d12da04f4293846701761bfc6ef4d139a2611a42398f7109ce06a42ae868d0155344e27388e108b609447ba839d1a26196446d8913105e3ce2689c73f1a253dd6128847308d2116c6f98df10e8a0e7c32c88db122620bc0d484e70aba0aac13580ad003a1a12470c47508d2116c7ba88e1184a34a466e8d2d04a61d1486b91129eeb11c4234845b193e3dac7b382530e8a435c87648e188d2139c470839d1e663cfe651824f1e7d3cce0d48251073a11cc234845b015615741358f330e8a196446d891322693cce3468f7491c3116c6f78df3188e09443a2865911c222dc3f9808b0282053c89e8d4a9ba70f7422390c0813701cc239847508e211a404d8f671a52374c7b8409b80e611cc23a847108d2116c128809b0cb2237c476885321a242346938d2b19ba139c3c59129073a15640808f33199a05141a1831302d204f4295802101761d7c6f3508da11a11cc2348dd31cb9434622d82510136196447088b70fe601cc23a846921da4344612911319b943b62388469193e444c6f650d180e6094422d809b0cb2238445b87f31ba611cc2348df122263292845c14109da14aa04dc73f00e611cc23a847108d2026c6938d2b09ce422a04dc0730e7e11cc234809b211b11c42348f508137026c7ab4f4d806216d47f84f4781ea42f2778c48b158537862858cdba20e222a622c8db1226222a04dd12903563782039c09b1d8d01c6039800100e1026e795809b188a336a6edcfff0b6a4232622cc451e5536461ee8d910a49346e25884ab1bbd311604d8c451a361d146ed86a51e5d376e6ed8f2c9bc73edc0464ddb88ee3c9a6c8c4b10956379a68dcc450136346c2be873f09ce344a68dcddb01361cfc622857d09ce14ac0a0913b1a36325404587f3116e20cc0af8de3073a442c1554d1b8e7e15f427385250a561d140b28d1b07ba12c425584671b22348423d8ddf1e99364635290ec9a3715f4273852b0282116c68d8d2119323bc46c8847b216a3d342da8f469a3715f4273852b02821a9422d90d1220244b485a85b50d6e346c23d8f449e8f1a847a351418ab2040426a512d984611ec64b51019a1611ec77750fd9202200a876cd1508f63cb2868cccb08f6363a450c9091141429e0fe82949bb73cac0d4809b0e8a31142be873f09ce14942ad855d1ca20a7c894878d09261354173805d052a02b2622cc451e2d3616894878b1bb5311604d8c451e56336e3a58f24988b336c14f8c451b093c8e27390a69b0b36148684f1f80aa00d403e481b90aa206a6c2c46d08de026c39f84e71b0a347468f874521f936160d48d849bcf) (q (ReplayFast.packedGroup 6 0x4586437886299033204438515f90de1f8a8aec6710a460ffa880c0332201456e21d915980b601ea8abc78b0ab145567de809ca2a7065c09e9151863622ac36c914f8da212fc29651498e8619728a1c6510a1d44f600c807aa26717b4209512f87f244b638185cea257127c1ff51278e86196288cc27122321fe404f51199fda18ec138887d001a08ea88bcf5d07d9444e070870506060b3a885c42307d544266f88078a203195c816908ca1ff01147f450eda19a10e400883fca1d3056481b50dd85160c6a86cc4dd110d434625786dca18f0544017808ca18300fc1ff50af88ba1432856c1591e992ec62798bb08317062c426508d894a0fba845c115044141e6477867ca0ef00e402d843b00f941ce2ef840ca0c71034811c67d204323bc43a501b8052021a80cc03f09660ffa803c28d0151401621c8f64a003011404e482584a643ea088c11110493fc614680aa9fa7011404f485f90be1d3a7d3c06101593d3605a80e08bdf17bc1064ded8112000404f4c4784e208f2495c737071a0c6a48cc2791f89245e31c82790cfd244e2f6841692230184866422184420894174490980c2029a480c0450fd63ef404f48ff813e002411d48fd805237b246bc3d511ad23ee02a9004824b124c09248f980623fc2479c469188d020e2348082919b0f547a648bd8dce418a441c70720310fae1ea83ea87df0f541f743e987aa0fa21f6c3d507d9103e1eb840e88130f5c204440d87ae1032205c3d7081521861b88fa6904f056446645e9904e11a42f4482390c2208a406c861101921564848882908f2424423480790aa201a400c855100121f6489887c801f244c00748a5917a229244dc8bd1135203e45e880e918b23cc462487b91e621ea04dc9190135239648c89169187246446148b7916e24aa439c90110e5167e488859e9093244442448bf92222392459c91111651b3e47f86ce910b23f4367488391f21b3a440c8fb0d9d167e45f859e88bf220c22f487f9102117a43ec87f08bd212e442845e909321f422f42db90960b6a3ecc84905b5003e3ec800e9b370f5421785b5005a366a7e2c4751f893eae01c83fa9eeb1f4c839449b893642ba7b9c30f20f13dae3e290209ed310bc800441b87be106a209c3df082512761f0849c9ecf1bc47d5441987be106220ac3df082916ae1f185aa87ef0f741fb43ff87ba0ffa1fec3dd07f90fee1ee83fa9ecb0f748604f638f8e41da315c62b20353d861ee902291db127c29348eb91d622d647688b49ebb21943f24bb789d62eda7adc19305d13cfe14482e891df22dc4774f398b86172436e4f338c76093485a4ef98efe19fa766c4e70b02431a761c26b0cf93aee02883d70fca1fe4438806d00de027404f840b01de0dec0fa8dec9be71f943fc806d013a041c0c181e29be3015c02c82e89bdf18e433f4deda1de01b46f5c2f91f99366e1f68d99a05a195a695c1750fed349e20f803119ba12123f4c8550fd133764458c818fda021a623c4250909020e2138484810302040088082981b1d2c2864c0b809643ba422c2db0d9e3f4c422428f80be0a3c0544c078602037a602c1a505d12ede27486dc904f209c23884731ed12e8686c865a845308a4174484d85b6218442643f987ba0fe246ac4f3035223525c3c21500e12e0e3f287ed92261fb2592c3e108cd2c76014834296330e9476f48f79d761d0c76148e193f2280c3d189fe915b22b4476886891bf13dc18d48dd8022236e0ca80a691ab249409c48cd832a446a433c7350f29214e3a58658906b00a410a8089200e0ab2419d0070555205e02a803700f1204e4c889b3054a26b21a2c45b08b21d2c1a248038e8e3dea3facacf158e1e8c56547878e8a1d2c69d4781896a1b746ef83e308cd101e16f8294812f0e74155407380e611a4769807308ea11a46918097032a025c766840688af24244664407812e0654039881308e211a488a845702821e042038ba1029e446c5db47818f023d6c0aa8c9e8f0305043c08c9d02a6444461b47818282053c0aa88e0880f05042038c9f029e446c6cb44078f0e44a43c084068f0f0504651814f223636623c0c2430e8a1e0230cc8551069101e0a08ca7029e101a22bd11500e611a4409824308e2116c22b8ba1180e302c30c90df1809186688a845b225230343a290dc88af115c0398469048611c430c87871eb6327c7b3874b22311e1e03984691cb601cc04b84570c3211a440982430f0211a43a2874b224e3d8a30cc4691026090c2388619193e3d9c88c808b0e8a1fcc7b588b710660ab410a869f1ec9186623488132252396c23482430c321e0688c8c568c3311a4294c7451cbd115e04b911500e611a4409824308b6115c2948ba1180a437c605452980e6025c40984690486445422b847108b61e040398097102611a4121911508ae0e7c1ca85290c32449c7b94619812e01cc234845b08b2196446d88dd11be244c48088ed0fca235443388ad22323274287849f194e161c3c5911708c213c430c87790dfa1a7c6508215085240047f18c81004e0ffa30cc7d70d3e1c2c6508215085240047f186191902009c3c3452988d21fd43a58ca31ee600a404587ed0d3e244c2948f6c8feb11a464e8f630052022c3f6869f12263d74294c7e50685115e1cf847108d2115c60391291819115e1cf839508e211a422b8c9f1ece) (ReplayFast.packedGroup 6 0x8242fc52dd80d21854837472f804a080c174472d8e5a1cbc23352db86fa1e0a148c291033e02aa96cc27304794b5e220805b12254b5620f8482a07b05d4293462b8c5640f41fe52d38dce1c4a968c6eb0a0e1d3a967c06101514b363908782a5971ee41c8868d05312e3e3d08b8d86ee0eaa5c5c37507552d06342879285a30d8416843a98dca1e941d48710821f03140874b3f97162d0459f860316792e2e5c686110c162e2a5c6cb8f0c0e2e3242dc7ab05ee1c4442d83aaa59311bc2429281013d4b1e3958794a58b139c23352c38002021a960c46d090921fe1eb887ea57f4a047e252bd8aca120295dc5df0c2d1f7602592b920e5185e30b87dd10e94ae693a8082a56f0e4c3cc52b58ae21202959cfbf24394ac642488d90cb11b3622b88a10bca1b3426452afa16215641c9879283df07bc0fc823a8947012c26e84a2a427208441e5037a42640da40fc219103e16ea956c04b230a00b41ea87e510e2222c036840b090604242b681bf010e421c3f7889720561bbc1f652ab82be4aa62768526903f230c40f52a788ca149a904c63b09ba48221d4c85b0751455e2bf9156a54b00ec0bd808ea38700ac8e150d1896e4342951c4f32543058481b529fa53a427c93e529d80524a6e0a58086a53349ec241529782ea46ea94ad1550fc5117e22f8ff70a114a4e0ac8199206d4a464108218a51f171c80c528982be4a22946c1a1014d4a2e36d864ca51306640f352878c8e191425884ab0db94a167df916ca507455444452819002224a93fc8891f7a400293ec573090521fe839863910fd49ee3f48892a4b7496c2065279809646160149184a4ef1d8c292527590e62232939ccdb0a2149c662288f2a4df195c936d0b311221212935c02924d3195c933cfb70111499601488f324c7427c044526180561f9c8e1525f805e022292ec02b24b7181c7f152599f7a20b292bc5a1082d49562bf852aa4a711e40c480a0a4a30024916524f87be379a6edc3d51bb549367de8ff4a497006403f524989e606ba923c86507d54446296872d0c9941e60d49110963700f458d47058e0a0b3a425d079109549162298f60a48710741fc52418e7e19c28fac24723e948fe239919ea47b1fa403741ab8356029a91dc00700d548e627884ef2409444e31d82470cae42cc4254fd78c76212243fc87310fd128e27084df005a108c205806d01de0fac1f6840b081a128c2ce8fd6963702d48898b1aa46f18ec43e51b5888e46d291ac4531ec948ce0d69114a463151c2628414a45f09e4050522d8c76091c11d522b8c7608ea914c13d239e04e2913c05b082e23ec20a4fe988f63fa2912c1690121488e2529179115a4592910c7430aea144290fc2f30e1d48761408fc4a4370b9c14a51eba3d61dea402c86910da20143f49217a42e032a90cc52b0a4e1bfc39686dca42f001c03652158e6e0e343c94f5d808a00cc8e18f5d22f1484e1c5813ca2f300cc8bc4ae795aa2b9c2018af0a42306a488a520f84b6024a906c4930979482e1e8864ca413117c7fb9164a40f13dc27a9204a27f0f74420c1a909e6029c055846700320a2c89f813e832321040c852058b8a172c36e5203809600ac214907322be470a900d16523ae20044584f4791de1ffa2d4cf4700f5081610285a903e147fe02a8f3f0442046c40b51fd8202135a8fdc6390cad08a61118228a3f31fb485f51f78dfa173a8fac63b1ffd47ce23b88489e7f029c79f80a8a3e346a404651ef895a469a79fc38f1e7d45962b49164a3db09ac0544bbd82ca2ef28e5c0e7034a472a8f5c1a723d3119c89f813ca3cf139c29251e58fca1fb480d449d816e133424e51e3906e0b028c2c143230a470a8f0c05d00be0ba2839c47320e530160d38c04a3a302d48e89036910b226c44251dfa34e119a8e8c13d034e474244fc48f0b3a12a42dd88c51131225e24784c90952225c44f40af815e032a8eed053103a08727f3cddf1fcd229e2b0855b0f16166a426c10d109a229a8edc3df1fe547660c1809c8ffb20643fe4f4d82ca3d328ebc479031202728e3c421238d475604e8fbf010d474e3218fe6a3a322ac29651cf871622aa8e6c24d1199472e1818126a393011403651c7806216d48e2d1a9010d470e085806ca3831034841809ca37f159c28451bd8b8e3d828ddc25b012946e6842908ca36f20143f851958df646528dac5c71f5546ce06f870701c146c60d09114a35f163429551ad86020b3a8d5c4730bbe10228d4d08507d9469e32386450db9469606f80e10e0e0b3a8d1c70505a93fbe233852b0c8e3fba8d0cbb70dba191c233519f8c8221f28cec3dd08cd466e33887630d8d46662fc91978db6134a8cac3050e3103a605b849c81c703a400980e2a32743ec5c190eea32317142e583f1176e14b48c7c66508cd463627a86dca317232c46185ba964b1da43ab8bb7164a1b728c4c19521d1461e1c488aaa307460c58e51859706021a8c1cb8321f546060a884a5210d45fe3f5917d9f7a45ba8adc03922b545ee110807891ff1fcc3f588291f7a23fa8bcc4a507d545de8b787f90fda022a8bac25b203d45ce1c687370f3145c62dd88c5110145be1388fc4a2db11ec1408fd28fb3233c3ec516b814e017417451698e7e143a87fc47b21fd459e10a842f00de3d741f5516589ba142a7ddc11d1f75458e4369123010d)))) (q (q (ReplayFast.packedGroup 6 0x1d9c295544fa3f2222a394c7290f094796014804523ca01baa26c42f1d4d512e39485390f09512637d9448908f01340278846a8930c1438d5447860a1bec16750698e0e03748345445923e2072a21c24d0119036e18180daa2ef09148bb544187be0f849be509d929200923e0c30b0f824272a1fc38f00f601f407f85a9023607f417450158df24052841d08320e550f656d943ba02e130c04053f7a7ee151aa1cc359079949660509259055550de0a5808aa86b158c2ae52bfa57e23caa19c2a905ea0aaaa18c169011d50be1278155011550b603d863100f14fc62378045042a10c49f8476d8eda1b72a15c4e728554e36023938ca85715f42ae542982c240baa11d0ff04f2508a9aecfbd26b9509e1389425a7c2508e92c82a8a84309c4154541f8ae6121aa0ec4630d29506e0d380b523d1506618383ce9f97051c7e552d98c824b629f9c04b084e4fcaa0bc58509194fce9f98082a82b0c0c166468180c2224434088ef08ba19eaa00d401013d504e02d807ca8230144839540f99b61432a06c6270251502e2318024a8130a349674185809a061404e5295a52a01b2a03c045005212144458889111a1fb47de87e7203602740368141280b060c08381e4a80702d487484f50ef646cc25c80e0a8031ffc477867ea7ff006c2e88416a04711cc81193b2a7fb10fc9fdc05b082d4fe62d085f6a7ef22e4400809ca7eb11bc022848527e749ec03753f1890a49ec87753ef884e020c93d8c0aa2bf00d40494fe3809610a47f1915f20e54fb63fc87ed25d94fae0b98257011d4fa60b487f6a7cf0c0416641c9829a0722489c06112254f960b19078a7c702cc08980e4a7c309c404f53938c824e4a9efd2f725d91a06448888911de22cc2a4854503061314056841b04d6176434053dd8aca4f6e2358486a7b30f041df86c6a55b11a495653d780720ff29eac1f727a716742f345f380c217cc20b525b805a222c444888d10ca21bc3f3925b07d94f462368486a60b11d49824d9b8c76366a9e7c24501114f3631c863f22e14f2e4918784a79310ac9a59358a78f097404a53c5873a0ab2606c14d0ad2137460653c3829202329e0c2470c76121c9dfcc450cad4ef6016842d07d54eee02a85a922294ee601883eaa76f111c7d55327886e0fda918c4dd11663ef42b491d70312010c918530590de3ef40289305013a131499353b588ca198429653b3809610329d8c24504e2402a9d7c57d09194eb6129808891db050447653ab84a643ca9d4c86b216619529d3c10109a54e9621b83f881f301ec20a80f921794e8e37f84bca7430684484539f8482024a9cec4e70afe49da990d3210115043e178810ea73703c43dd539985e61c429cbc029271d4e560b492a8a7271dfc33d4f6d808a46127a1cf6d083e3d0a9c8c03d07fd4e3e022846f25334a64036538d8092414a9c5c48f09514e264478482a1434284043538787be119a421c6110422210a9c2c04508de40048549366908b16744225383a4f601c29c0c06108294dfe1628839120a4b4a9bec0f909a94dee38988c312094de62168482a6ef4184162537586422aea9b9c47526094dc62378482a6df053c043536d95aa2b841f38aeea6d705d404a53698dca1c429afc51d0dfe1dc29a1c55107261e5a67bcceb19ee16d467c4ee382fe023a718c41709a931d612682491dc52d4e5a98c67a6be4d0a5a9cb53049a092c6334b539c6231d25a8cf2b1e02107c7aa4b4f82ee0daa5a6cb4b169a09246304b4d84962d2e5a58b59169e0c7c5a94b4b96962d441948b4c96970c9419a8b4aa6ab4d5478b842d1dcd4d5621184271de5217629b8896905720ac42e5117805a445c9b340db81b64d52079c0f701e600929b3c42d005a01b29a8c46f013d42ae02290ab013d4d3e345841697db4d3c9a88beca6cb05dc9b1c7670a5d4d860a0852ea6bf094c718535d911212129adc7ed111612129acc5b508560fb28e2c031238903f607e8024a6af17cc20d53558e0e0b4a718ce25049e38c29a1d34318c103ee07d802487eb0fd4094535388de0282051c05108ea028a9a8c42f08523b929a7c42b084a10c45f5534d88de12129a5d0a509094d2601983eaa68f121401992e8a68b08545e9534384a60944628521f8dce487a9a0c0310fb60faa99fc46909094cf6022806ea677018c20b5167805a459a47cc3d511f14ce62138c12a66f4cdc99c842918054ce678b9337884a10c45fa5335855649647e253339f7a3f12998c42b084a3b9a997cdf100fd4cb631c846d1091455602291550fd54cae0c184c50a954ca61298658a64f060c2ad40af820e02ba992c03500f54c8e0a892ed26433fe4285531fa5ea107c98ec88b10ca45e298dc4dd08d621f298cd09f25cd4c5e028840ca62b0e3c14a40ff81fe03d403d531380624a6a988cff70a2121060d48841003a029a987c035241d4c360bf930b84ae0252984c0130121435e86b808ca60f057c3bd530580a2102a981c0390876489a980c74b0a1d4bfe21f848ca5fb0fac97dc8ad0a150f0e08b8037076e0efc1e191a51be202cc8bd52f985123eea97bd09f090d454e8a98138a5eb107c93e52f382364bc616380dea5df18ec11f52ed805e054404352eb8096102a974d0a507d54b9e0188086a287450c1f752e583ee181c10d470d8dc61c32971c41f0846300a970c68b25bf) (ReplayFast.packedGroup 6 0xe441c187d6aaaf09444294929835224a2aaac7450cb1554e24d80249fa3091c7e854458c7223bc86490b3048e09cc8fd86590cfe19f415482ab28665164a2292e4aaa309ac967554f84e619faaa6d0b322914ac631c92b091f723ec729554ba65a2222a1ac6391116239c9e894350cfd552620f8c8ca86b1df4a1a554789da14b247dc41f11f6391aaa2c16704c1436e606874b21b5550e84b882ea89f051ca275541816a0584070544f894a459209dc4ed02754c56279944e91f723ec20e8061082e17c44898f1d92124c549674ca184e619f2604c41f1e5123ee47d841d2a823284a9d8bf3981210842178bf298133c742118c08994332842108c8aaa831074216842b083e2fec649953b80aa00d4a1fd115287e452a47dc41d2a7654440308417082a23ec62b553b883a10aca9d8061082e105447d8c5eaa7f0584a3c553daa2254ee21695398856304aa9bc67d117e20b2a9ac8bf11b154ce2158caca83713b4a0d4bbd89da2ef26a5c149029e352aa98c05500c21142a97cfaf087a17e20d5c05d035554b61ef844f128154ae173805f1e7d4ed6030890903363cfa6e5d3b50ce135166e5815502a235126e5cdcb029e353a97dc4a525f645e28a7c4930971209e0ca882709da057c3bd813b003202eca93831b1156453aa94c08d210a0faa719c2491c65549e145819f015901d603a8080aa4b11b42358f98aa474b3c145828900ea1104a90cfbb0101547e236846917fd5476234846b17f147fe0188fb3a4c6121270bce170ad6383a07dc075259e0a2ca7b91fe80eb4b3c145890900aa089407d8075082e10540808fb281f7089411392cf05160a2448483df28f6015491394fd0836174407d551b80aa00dca8cc44b00f9545e0a59164aa2b11b4240551388e64baaa88cf53085e300a8f9c4dd0c8247caa87c04b29bd3f7602a80371fb9543605381a51e7d542e20f8484aa1310ac242492582be0654492877aa31b13dc8c653db8ada4f6a852c3eb214a1222a83c4650ce1541644593dca837446c0b2941aaa074bdc043550188aa105aa7fc1a10155408e2ef9022a89f02d409f516ba89e122285dd0bb22d553f608082e8a9f70d9c096836ea9f31dbc0bb8f229df311dc77c422188420fb207dc055044201d407d54f78226205aa6ec031083e537499f54f5a14a4af2a79d09f283d500e0ac940287571e7c1d543a985ee0ea247dc03511f551de83a94769bdb11bc6f6539388ee4e4a97ac46925e9445e21691168fbb10c43ee4b1b96364e42a78c46d2569519e1799466a8df1ba4a37536f80664dba9e1c0292785366e1238d9aa673109499c52f3806e4bca8c0c3d52301167e1ed859ea11b00cc84653e3806e4f8aa2cc37728b14c5e23a93168e530de439453d58c0e4f529b2c58d26c94b4e17992d2976306645d850b98c0e42e26cccd9907d953be0d68391015941a61aa9068a9db1f2484954eb807a0fe2168c70105a13dce37b8f72a9d3239c33f54e787da5396852934c847f190411f54e3960a2b3c3d58b06a9c3537424254df884241caa6ed0a507d935262768d48a9b70e9415554d98ede52d2a6bc42b07da535685292c0a9a710ac96054d189fa1952a67c4dd0a8d533602d8ecaa9971ce432654c9806e045c85643b7832e0edc0f354c7887e150aa62c5a10c3a3eb28dcc03123724bb29dcc571090d23b69dc88ed25cd530e1ea9086a98300f404740c98216032288dc165223552fe21d8faaa97b11147d554bb89d64812a5cc04b26cd4c7698e927ca96f11a421393b2a96b13b40b5852ca447051c91154b382ba0c5c0cb8136a11752cc03d908b00f952ce02c80571f76088404054b1833213cc0ae8138a95f097404954ad8ad2420e26e93229d9700dc7654feb80a211d48418feaa957445498a914aa9530c4438c54a784a6507c84f943691af177c46b54a58072111c7ee40f9806a016c21f80f8a4a322247de888b1fda09c492893e09be701146f940d181a2009228ac51508cd4af623592bca91b11aca4654a3808a475a48ac7e1122a1d3a90bc253119947ae233885187c22142436c42f042a21b47b450c582d213b40488013002e47aa403c573085a00b4252810b028e43143f48807242d52860b09078a77f4efc041549f8df21c526f3c3dd0956144c6f34b1d80522c745c193aca93b0f5c26e84711091526e27b80ab21ba51e2a4cc5510f2921fe214887ea92f16b41fb529389e64a4aa4ac4430b8e0feaa49c4dd0a1d4e26285846b1fee4e22a48c4792461523e01c843b07f149fe237927f24f952362b68482a7ef062423c856909ba4fdaa45c46f24f9522623c809ca47b00ec0474fc184e23f049f0486da47a21b2a43c49309a1521602a911500721114246948383aa01eaa40c4dd23e551fe2129072a8fb10a4839547b80aa401aa33d46720c2487aa3cc0b5026d51de3cb9055070e0daaa3ac6f1058551ce29b939aa8e30bec387546f867a0b02a36c2fd26d1512e1bc944a9f933f24915546b80d20872a34c6ed0585130e31784c2a8cf1b9c16054658e020b3aa31c5210b354e663739398a8c31bd438a545f8e021dcaa2ec7250629516e1c88796a8b31e84a2bc7210f0951560ce81a322f54556237891ba2aa406a1d5c72106ee20dc41c87df123e216448d8785075615a43a7540188f65002a29c24d1ccd216e370885aa8a3)) (q (ReplayFast.packedGroup 6 0x105c6fe95d98bb211b46505445a68207140188e67275a1fb444595d12ba65114aebd3d11cd1511601893ad0fe6574c3f6888b27b610b423f94451cd15756aa895b2aba7107c20e89131c8d4d060e28e670062094c7d993ab0e7e4d049d687ed111612242808563093e11ac73191e71cc157460e280311cce4eb43f7902b26b23992ae7c16520f14d8e0be936296a30f945a855cd8c723ffa46bc5b511ad088601885b50441235e018842111ad4a4644c810d252104ee0af813aa603129426e930091570f040ae81e486970e041a588aaab9705443a190d6ab93108c6054f6f97e62fe447c44e589ca1f82465c8cb1edd56de9e78fb723e95596ab287f2aa3f0e940e641cb8ade0e940e54bff85fa1c4a5fcc5b51cb1232e2108f208c7f18fc27288488a6718e404487f30fd61fb4477932d111619ec299848689c71bf42ea427580624eb43f6888b0fe623bc85987eb04a60f54a8f8bff090e18e499691fb0cb21c8c2db85b109f62fdcadb8bf90a66138c6f7867b013609d446593d2ab6f136c0d0943504d656dc00c959ca01340249d655b388da56caae3c46d23fd498e931933eab8b21bca5b53cd82ee14ba31ec63d2799570e31186c2ab834d6c92f4fa188d63e82adfc577091156f603084172b774b3c1048f1cab73002491540b7816e12e2adbc1a1015956d601a8bcaab6718e433e41c5838a316446ec8dd1d8956c60b6808eab5f18ec6cc55ad814e006406f82ff03c156aead38bcaab5313542b055a7806a3b12ad2cc450901568e02a828f05223eec03d55a184a21d2c32e559f91164af2a90c417121217c40cf819b25d708a4a904233809600b403792eb081a52e407782328f7b1ef414c559d832a4c1aacdc1fd045956661c183c8838b071472955978c725202acac4931f52037aac9c3d510de128c42455918c7211cc4244c658c7211cc43e4805805a042c8bc84a5028e201247dc7d5079908f68648c64838f0e1c3cb41c5838e23ec0e2823cab1f1594240931b1115563601693c8ab1748dc44555558c76092caaa41c5838a387a9b0c5731d454c468bc84a5028e4c444344dc98bea106a0e2c1c51b69226e2528df48f7737d43a58dc8838b2f2c0e28e670f7642dc73047bb805a222c448888d10ca432447787e7277a3da41f686ef0b623984ac890970c76091c8938e691cca1a7c73542338f76228c85c41c59796399c0e2948d0912158c1198e63272a127c9de886b2166139cac4873f1abe05ec29542339cc6042c2739395093e4ef4ac7886b028242ccac6852a83df126c07380e1060608ca0e2ce671116425c7f68865111a1f9c449881b03de07145e5888b10ca4ef424f909707aa562439f95931abe562c73141c597964ef424f95890e7e07120f7cbcb1cce222c43293bd093e425c27c83d52b121cfc9b081ef1ab65654273918a83df00b4445886507da16c49de86ef111a1f9c44888ef219211a40f7889aab2b356cac58e4aab27139c8c58d5ea6c3222c43293bd093e224c40d888d0fce3fb484b810b238601c4004804326c14f1612893c4ab2311b40f741c58216470c0388009245a09ac15281c51f4d563e01688052779562e235958aab1b1cfcac4558ba12e18ecac4887d0e7e136c8c5489b88d2012c44d55898c76091c32c53618c76091c916865904d60a9439f80ad038b060c0e581c50ac64d82ac2cca10bb2105aac1c39d18c949562739254910b22149c555698c7219628c5c17b0a5931961398243055517962ce918b0bc908f66378c3d195e071c47d8b9d005a319411e8c62a6cf233c4854c658ce6071c47d8b9d005a098c31d82471b36366454a8c5f2ad2188434f8c5518ca0184484841b0aee2a6c58bc54f0b3108f623692c1111622444468865219223bc3f393bd07da1bbc2d881ef8c7221949de8fed212e0f541238273245a08f4650887d0cb250cc15581ef00121c941b8849126ce026c0848b16aaff14f443e55698b6216dc01683d5010611a49f9888b1112425c432887d10de19649de84910e464ecc468c09b119642e244dc02d01064fcc4458889111a496c108886510de1f9c1f583ed27664bac8e186ef1f4a4e2c44d88d0838f071c7294d939ea2364c9118f4e838f23ecab48c591cce071c6da521b85ca486aabed0b30cb954ee801922ca8cf16d46dd52e5866a519a577cfed2455071e70f83e52afa4844ac28aef020e44548a5953b04d601dc0e34aefa91a12142348f26838f060c300803500ce224444990c91036025c0e3957f2b06023c313955f0b2609045778a810c4218b4a1985b715e22bcc9729587a0d61c3a0e3c1410306071c0b4955eab0b0f94abe803500aa50b2ac1c7f702fe38b2ac0d06b043555fe1d28577039555f6225953aaaf700cc9e4557982360ba2abbc17f04c155d62ef8ca0aae7190433e50f5890a43d41544fd582f2023a059c037022602cc070405380a63f52137c243278909b6136826f162d55c60b1813c88131034204867b00a64cb4393853b1fa955be829881d043555b607a82e8812f094404b556b90de41ca082c11301660412ab4c8fb18b2452c01a92270882399c70f826b1cca371e2da863b048e371c0018d98aacf2244ab2c8ef1941558e31c8d98aac342cc7e84dc7a3ea371c916555f8ada4352aaecc4523e9556e1c48294994319046504ec388da18e47618fa6aab3) (q (ReplayFast.packedGroup 6 0x3e9445194729cff0e2c0d74cc7828605246634d4b8d761ae472e8ed32c56397a5fdcd4b1da52fe6a3d8e6897cf00c4af14bd781f6546a5c0c43f28252dcea458b5da13e4c4a59ed2d719d9244e0a4814b17cd20ae8e6882a91f3446c5de91cf27c523366c38ec72c023cba415c82b1cc906e604487ed11161fac7de846f2bf240040dc9370836711bc4458889111a1fb47de87e7203640040d991c88d7f1fb4ae843af8efa1fd43d287a715e50a1e215841f085a2fea0cfc287083a067c1d786bf0d7a150c7e3824d228642147bf46bf919a0ebc143841d0d7e0474b1795f28d7f0ebc143819f0d7e1af4b1146bf875e2334143962f2a210ebe4668287083a0f541d791b11fba548c35d9627049a5674489863929021fac8638d5d083e361a1d7c6b9050e067c35d8bd7085a397a143c8cd10560a1ca3d824d075e1afc47c43af9ede0eba47cc24d1056233487982868d7f2334126828728f620ac018847d11f239fa143c6bf0d521afc35388cd033e1afc126882b051a4b3c1f2844f0ce602640d8864f02523f1c5ae8b73053e0ae415d8b3d050e2e02415c6a30d7d0ebe0cf86bd1d090a1e1b981f505ea0a1c41583ae8d7f39a412686bf1edd23e647c80310a662fe235fc6bb049a571c729419f919a067c35f95af051a51ecb1255af919a449446686bf033e56bcb12d2cf2bf556be20e95fb05124e8448480612702105c0cd91988d7f1afc354824d033e00c473f8f6f80622b0eb0395628d7f067c4668ac31ede107435f951d823a57ca35fcf6f1586067c3cd88cd0c9e2fcc967828d0d7d3dbe1268ac3033e23347b790f3a8f643ca7b7c24d1586067c466951d051a4b3c7b7551d833e2b0c12690f380622fe4ab18e5c9587067c466962f2c4a093456188cd28f6067c0188e7f9cfe56ba561c8cd033e58bc1268ac32c4a00c460b828d259e53fca8e8fb2958700c41f2806723fe11548798089152a0aec3f68ac311161eb4244562f883a10ac2168c091826047603a811d276958ae3a29568ac4b00c4b0fc24d0a655336ad9845f91de2244960419f8d76067cb1288cd299a117c489c8cd1226586ca3d962a92271074a9189132c3d5336a66961b2362589aa66d3a12a465332b16c6a31cd1589635d819f119a5894acec41d119a0154a91822700fa004cace562b9eae58a620f8f2cab3b58a4ace8f4eac53107cace8f24ac4f3d4420f8f26ac4b577cb0d561f9eae10b460b561ba5c60f949aa8bf4abbf065448454cd9ea210b4608419f8d761a8c466819f2a4639a446691b10bd2398caef94cd1ca5577e3bf8639119a015444888ef0cfe09ac0ca80ac833f09340cf88cd2bbe586c2f491ff1ca5586e15794feabbf23345afc2af259d067e734824d07ca067c2268a94833f18e43cd88cd27422424967819f04d61e5caef877f1df22d7c47382b50c5a425c5ad8b6f0f5655a2aefd5c71cad53362b58480919b577c35488cca287588c20e8f8d0842369ca668f2e919b23348a1961b1f260934b0f56239f1a10bc60c561f9f8e588a842d0c7210a42328a1d5df0d52450aaffcf7908423c92afdd5fb2bfe10845fa55ff982657ee21784231e51499e933865ca287587cb0d824d2bf6450cb12544588f611e47c25143883a589caff8639288a3cb402d8ecb2c0e450c6d255ff8e8657fab13c743182e499cab45625abf6577cb108e60ac4718e49338656ac4310742a14e7f8b6a39fab0fd61b2bf658762178e64ac371aecaef561988f22122b0bc7eb1f7a58568b68e6888bf11dc22f56138e8655a2b08cf8d18324b5c79755df9ca657ec2158e652bf610b420f95df1c8e4b5c5e5560f83063002aefce531cd2093401895df19e155f6abe87f2ac1b3fdc287441980b6106222fc7430c720f542b384dd2902117c46c83e72c11582e2c5852aac1318e432a5295808a4a52afdd5fb049a581c47c450989ba1422b03c5b51cc9552eaa592c0abf71aecafd560588ba1422b01c4e72609580631c8745029e435aaffc03121c157f67f6823aabf709346788e53006257c2afcd0fb17064722afbc88b212e55a2afac42b1ca5233646686b91cca10ac35e8e5298133024af9cf532bcb108478b48cd8d7a1ae4466824d006257940188f532be311bc7d955ef8b6a558aaf6c03108de4f2473255eb80b6112aaf4d28521f5579e12690fa91fb11ec02287eb0fde3ef43f3809d013e23f403652678062499a466c24d0d72233469955df8502577aaf2c63b1bb5578e23d95e1850223fe47f8088abbf11bcaeec0890fe61fac4148fbd2bb94ba69748484abbb56e404f55d78882504a821c1172085491e24f924691fb03b41bd828311f9574e3f6886511d957461268088a28700c40a884a52202431c22e87f11fee1fbc8159142aa5300c4292852b093e0504a94554789da05ac295544588423e2aa1fc037286b0154a1f53e382ca551a8f3c57d23cd07160e28e1ea6834b5c713453388da3eca059c4d10daa124c05993e302de0b3a23fce5925ae39120e2c1c51ca509d68649582838b071401883d5288a57443009341083a10b420f95d31cce094c9d682750fda222c72395d700c2105c23f85d91cd214cc731427580624eb43f687eb07aa46c40d08c1704ea3e9c236932d04d6136ca1a55db848a3ecaa22c1c50062574473393ad0fe623bc9a0841d083e51146ee80611226) (ReplayFast.packedGroup 6 0x50a49dd8423105631629ddc075179521fe025847310fd4db63a58edea2c33da48b0950ea6071d0cb04517b84ae059c04a4841908236d2806c2fb04312c2e3a58510908340348bd8075024238e462c8d5f00ea2f2c08592e31cc212ec9118147094a398c585816710814b8e98690c4a2f7100403a917b25c61aecafd517b80ea2fbc77984290d763bfa806c075201a45ec4158dd4a2f737542118bbea01b01d4806882b17de49e46bf500d80ea38e42118bca980b469c8a14bf98b5a406240bc16120650ac6a42943c80eb01d45fc4225a06600dc03d80d729d501d602a8075102e08946024075a01a0ac403a94851c713f5629a867a85630ac403a95791c710ac67298fd500ea015471c8039015210942ef847300aa4034a93826b05123eec8bd807903360ac40f485632a2a22444779572a01b4db49878075201a38fc80f82af2295403680693031c8e4db4806901f04823f5431c803508e6177c8a593bb04d6107433e88e711d23fb443994a49fab3f54732551d8ba207c48cb841aa9ef168c32686d10b9d4db603a936d287a38e29b6cc5926da01d4a7b951d08da551cabcd3031c8d551e03a8db11ab238fc85f87ed0d66222c72195238aee121aa8ece3726063912a7bcfd51ca639946da88f311161fb485f8d5ea6db4034a1e936d049a3162a1ec039088a50d29b6d00d26063f5402a8e6526da50f462c54a584760024839543da6060154a1e80a8a8f710942368fb300024cfe99f927520e550f6135943d287f1094723543d88da50f4ae08d5aa87b177ca66536d98ae36cc6ae8e45005e050c04687f311de18e423985df23da19f297cc24d18a547ae9ed8efca1e7095471450cf849238a2806c0751c713f5603a8055294a38e27a2c02f1ab13d0e62291fa9e7f095c7ea4817902e53dc08d8f3e9b9713f41f44075a29601d4157915e9b27107c2158f4496d732342108cac9097136c425407580ea31625b4d30f18b12d56a0a8080965f2da4597860b16d501d65aa86b500e9301688a914b0512301203ac07516a9099e1248e2c80eb01d41f282670d5e577c2254bfb8efe2bda03ac07516a903ee01887ed10ca021c1f683eb0282372a03ad21104ce0f9403a80fb0d5e112a03acdb500ea3d0c6c98f430b2636d48a5828b00ea51ecaaf86b30f2e2fec57b8d691ad61dfc6b14f439e86233435985989e873d0c6da914b05160a24133807507ca0154a3d8e332c763f74b1e80fb006e112c113807929ee55e27eec46d26b642fa7a1d2111b6a01d4018947b1ca602243f6888b291a433c7d94dcd8ed247aa44dc89b1a992d765ae92f49a9723bc33d426784ce37341128055014e066c6a54dcd84ce02048a5805525f12f5e09f813902ba0c6a133d14b0566099c03a882b00620f94a3d8bd71b6a399c7328e5314f62fec6b494d70c221acca1e4bfba17e1fb444592c11cd12d5603a8fc6919b1dbcaa3426780ea43ca08ec6af1ccd01d620e811d287e107413386b5023a1aec8a58289222a51ec5aa8421119a01d49c093fd01ea17e436d84d30a9e1232466cf2b1bba3cb44668d870b6a18e40a190b496ab099c5a6c6bb1cc9099eafa82671cc92c5e31c90b484cf1abc133452f8aee39aa133c41d044e02047ee811d1e86242407a812304ce0eec02a84172702452c35c82af0c362c5c29781a9208236d49b6876d8ada5892297c52f12111d6e3ad876c8a5f14bc07a8123060606a4a7d84d30daa1b643b88db302d6297c0a18d5c919b0934726452f849a396a133c41d00aa089c03e8017002602047ee811d010a51ec35788cd12124b3c9c08b51071e03d4091830906220c0c35c8b1704ce06043bb8b5484cf04744668909083a4e04a3d8055010a3f7411380810d5e2d4413380f502460c2435c8b17201a0c0c188807d002e14bc096812f17f606a45a6452f962e03d40d484d320821b5436c87730a5d352e02a8f3e97f71cb423387730da619325b2d2f701112d461269638919b1abc5a8841d1fba0474018947b049a1ae44668bfb011a1fcc8598d4a919b00c420f88cd2c512d5642082670f2e47a409a8b4d969a3b7c7698dcd16aa2d92332c6650a493d0e7298e7d883e391a08ec41d1cfa547473e819f1e861abc08e52f9aa4e4be208ec41d02393026604842b2bc95476300842b2a39047608e8c089e873d0ca918b509e87107408e8f429cfb10740cf86b50d76047472684211cf959265dd814b1799591e02291c2a493492409e5603894a3dea770c1990b0a079a476d6030afa1fac43188ec9c0b065c18b813a9b9f373c0a481551c09373e6e7814b1dc1591602d843f0829590e1f683eb1b9716b424f8dcaac830b9c16f8122a6df4dbc71652d588d24b52103c72f040e0ba2b1fc14f19d158f61248d74ac770924769563984923b6ab1bc0c307d558d602d843f1d9558ce9c38450ac6309647b7562f8aee3cbab12c5771f0d580e2be9602ac4745b47c2480985f201147e9809d03ea20223bac6f50ee9373676f85770ad63732afcc16f077e07aaaf9c46d1a7d2f9e3208be6901303b41bd8808abd71aec73e55e3816a056406f4dbb8d7636eaae3c6af28a556be1a780e6ab3b110420a551b822e00dc04095eb00f1504e8798e64a39f1dbc8a18f6f08ca127c87890a4a2871dbc33850f38d5e3f1e4158e669edf1dbc6e548a3a62e4dcc7fa8fc503f2))))) (q (q (q (ReplayFast.packedGroup 6 0x394c2fc8c58990b134c36c928a97d315b46554ba98ae615b465a45f980c211b485f87f30fda23bc4458485083a105c2ec95d48b4f169c2fc4ba789a604044844ba5885620aa5d1c4312c3d2e7e2188fdc913310c477f4895a79232b2420d61b10551c8e0a38c848bc719643a58e2c89cb02d488d816523963d32251c5ad0945014e0298db4881300a4299405380a6139440b84e500a610242f187230076483c420472388e60f5c03a904b00763cfc03a87230ae61204444889523e652845f44723a04e16be03a8bcc89cb102402980750e46139420e943d26723d9423980752a8e16bc44c85c71829226601f83fa8b5f01d41268b9f0fda222ca9344e58e46102402980750bc6226427285af17a24b0444588890fda21bc83980012c92021a5aec639096640642d691fb0caa095439f8ba31c59139603a8ba90bbe13945ae8ba4913301d45d388991a4e1abc5e94d27a5822eae44587ed049a2e7ea1b8bcc913301d444c86af1755226603a8473174e2e942b984811116226444a8b9e913301d444c4ba79eca189c80c4ba382fa14b25aec5732ae522163a383a10f651c8e2048075178a1024391943d00ea22145ae8bcc913319041eb931b27ca2e9a391c40900ea178c3918bc52c5211cc5d18899105600c41208bd329ba349c2d681410292473c5e1489988e647fca3d8bf0912f57bcae680012ad62362391c4090bc61abc39148858812551a391c723108301d45e9472380ea412c03a8b9d10562f122f1c4092879128e31c93be8813128c02988170946014c01d920f1e7e409c20484730bc6109c71f8e3b112a38a22f1c4091c6d128e02984731ca6109c2f18c59253e1f7425184e51ef1128e35784731ca63164213929f1cc2394c62c80530bc61c8c33984a28e4700a42138e670e4638b22f1ce530812178c3ee8efe8bc7102472986af0bc6320a391c2550a65178e01484272c3e3c022f0cd4b10e916be200923489cb100403a9234894705f425990190b8617245db91112339102602984a3081212a601d8f3e8813128c320842300a611cc1eb84e50fba102412c84a90e461abc73744a9805a05f43b7964310c640ac424888d09b643c49bc44098846102444b8b5d105639c2204c6410fba00b421180bd08e60f5c14f84f9081220ac956886510fa4ef41f684910dde12a4ae788991cee2314a4685bb11121674ae244098846535427c802d084602f49de83ed195e1bbc3ee8641005a108c23983d7258216c49f9888b11222224446887d11de1f9c2488409297212a42f1929089cb190423983d718ae16bc2728e548b5f128c62b84230b5e09643b780fb10e2543c3578e588b5f108c1f285af1056396a2d7c841194513962d7929c89471904211805308e60f5c27290270076483c44285e1094638ba2f0c641084611cc1eb85e1094749f44458889111a219443e886f0fce128a2f0c0bd0bc239c244ac24b227d221627280530076483c1f2962489cb139444a889716ba22141248e2e912f1904239872318b52256320847307ae3b4c62b963b27861fac3f7886f10921f9c81584a31ca91c8e211959324f9139627c84e518b2099c44245e184961c8a272c4f90c8200b4211804b00a602f423983d71da6315c0a4908725ce47143f587ef0dde21bc42487e72766544c248806d0bc24e2c084889509ca225a442c02d084602243f692ac8e4700b421183d72ac64b042db85b11116222484b886518ca21bcab493bd2a261c8c2488884871705a491284ed002604e409e838b22a1014e0298db49acb16b492240539ca655e48a38d6521b6014a8b0d31b2b3d014e03a8bd1176a57dc02994d2a1b71f747324d65a28e394cabc8d6522c218e403a8bc521b6488e0b490329acb109cb1c87dd1ac945869dd841f22c258e46b251479ca655e403a962b2b82451c91195f7978a45d45e95223a44635648ba8d66a447109c025847323861f9c446927d1c7645d4738514780ea57dc5da95f71ca6107cae0962b2af201d45e98bcd04b6488c0499147179d57de729962b2bee107c2398d6124fa1904ac9c88b1112564c44655f78096107c23991c30fce2234a8555c1ac56394cabc80750c72592cae0842721b5570603a95791ca658acafb8bb52c961804041888b111221bca5b85e1212e18e41eb8d611ab2407c91f824109be5702afbc0752c9618e4b1c90daa27f15cc3a595f70901436e03a8bc5179a407c1208257178644fc86d8bceac97592c5da863908e6020c4458889111a3584ac9c8650fce564ab25c41f08e658e498e8bccac57394c03a962b084e2f2ab15d3bb2af2394cb25962b0d5e359ab15d30d2582222c84b8169012a090435c8d572c5635aab25ce532c73012c8e187e7111a020ab14c41f084a2fc2b12c8411cb546ae12686568b5f1fac3f7886f10921f9c81584a280a719042ef8033083e11cc1eb888b11222224432923f11de21bc1f583ed092219eca6f91ab094e16bc393853b00a51026437863908e60f5c20455f5894648daaf2c76f01f557068fd86590e461ba43f088c10b7d144639f8510aaf3394c03a8bcb18b2109c6da92791abd52ee27494baa8fb012ca3e5573aa2a222c448888911de21bc8d584c508e60f5c320923f23e619ec26d8ba70efa06a42b0554780ea2e8aa93d41f181d52962e383f6a90b23bc9c9543d80ea300a420c8411c72) (ReplayFast.packedGroup 6 0x48c691893f70fd64b0a81cc49f2b812f462348bd112310756276803f0966446c81c81d5215940f6273903c91473ef443788a2a50711bc022928326f1596629b8ed6a34b44f48d25657851e0a4485d559187ae56427e0c00100063f02931c031083e498a8f5d1eb2469595601e8fdca4f7121493d91c8837300a40dc529988d2109c94c45cf8db6173ab29d1fb21322462b28c03d29294ca631c9328ac9f1b6c36984bcac9b403ca4f90c0ac9712ccb24c03f274948be2218f64970f11ec917477b885e2e1a05cc24d2bc1018e03180b9082a04043bd533ba67640fa6e5c5b50c720f5484b886510fa372cb04564388de4f2400092c8ac77094c726513d802644f2a41d11500aa520aa08d19501bd4c1698287eaa043504481096398bbe18e4239867cac5746046d156299a2a10846995561aac21fcab12c68d07221e4ab0fc4a51abd57de98e8294abcf581c73355dd9906093478054fd871e53f2acdce8d1d4612946b743a986ee0ea262fd59b18bd458e018916307dd5756629959b8b6a3182159c2b32b35573e40491c8a3f347e43fc5197a702018420b8909015204048cb92e0ab8b13b40b285268d1f1a3c10485a6ab83545c0a5920111620004ad7d1232535436e27b90daab3f52fc21d805b24ae537282fc14320be42faa5cd4b92969564e0b4825b298146be3b191aeaaf316b49c8530182a64c0285ac255029e42d2ab9c5a30b9d55c612982712bb94d8e323805b291e4d8c2498414aad713cc9c3556384ba3b8aaabcfbd1fd1554e943919caa8f016c20b94c500f920ce1398245255a0e944195539888a505a808c01100ca40441fd5527888a4eba47ec7eb1f7a43fc47e551f82ce2352817c179205d544e8a281a91132544602f955b0155543e31c9556a63f346c98f54f3848e09c4893954329b55376a5f912d291d5356484848d0a9e4e02a65c57d09ce1dbc0be852aa15f00a4046465ba15e196aa5cc17d016a56bc5de40b38166135a906c6f9241952de3e986250e2d4b963d592e4a94b0b04909821a858b0bc406282c4a913189480748d18b3a23429e6ce19049e38a207bc0f501ee029a7acd3cd1efe15947ac547b8f3a2b32a1ec3af15ed4f362b3856b1e9d4f0e7c38f510ae23dda9dfc6450b552bbe57787f8a767012c234842d24b654229c5c57109114d8e90294bea67310847f54d8589ce361298fc3dd25894c76054838f014d4c562ba951ea5730114a4447198df21c62956c245286d4a4695c94b6a5170e1c926c3810e7948d60308416a3d7176465051cfa582222c7d98fed2397000c7f051c588de3f4a8a8c76f2799451e21692c1250243fa89fc24517cd44760b993c6a1bb190c96250a180ea07127eec5c708720fea7dbc6132be13cc621884849e233f84139911d05513c3e467883c9bdb222c44487ed1f7a37b2784c04527c13ba62b98033263a129422c92fc9d8711a498f4ebd806a52ba737c17f2065396621396389a97090480f4cb58056303610a93f297ef109c8e14abb95762afc1948acc97d710747b04be984e24afa5f1c45d0a1d2f8601484311f652f467de8889283d2eae1248be6974f49343f54b5d88725292494c02f2141226627989289083097404745f981c20c0c07343fd80a617e472983fd1132323431c807510822e9c5ae8bf721be4f945f14b5d88da3d94273841d090a31145ae4ba7908211b47378ba71e492ea67db91fa908301d4420846d1cde4444ae78ee891330ff472985f900a6323403a8899178d21064208bea913311b4737802911322e9c72c8f30974f11b431c8f650966406420e85ad090a222c84b86550e7e4f8a44cd111005239647754895886232b235fc42d11310ff61fe86bf0bf11b5e2188f788d7f193c33986d689cb54e45f743fd87fa17e472986bf09ca22525d1c06107be2ea2272c07509ca19cc01f806107be02d401285d108362e9c0b18ba2974f2fa49e8888b220e317462d8c0d18a1225603a8b9d08da314c01688948d7f1afc5d5867300ea352c44587ed007e01841ef80b5004a174420d8ba7049a022a5d5c6bf00ea00a4272955f19692e9e0a0803f00ea2e8e0f784af174d139601f84b309c91afe03a86bf17452ea69c093ff2aa52e967d4841a97472f445d28bc48d7f11b4737802922221afc5d18f088d7f444403080750d7e12b422a91eb2702105c44884d30bb223bc0808ec28d7f44440148cb50ac615dc2b68f111e1e4d8c2188ebd04aa10221fed0870bf2394c35f8bab08723d945d480610872105c2ec9381007e4f4444888ef2b6609ac7d3810109a612bc30d83fc9757421c21c8f6500ea2f845d5914697c3018421c84170bb24e047b2803f00ea557c9e8888b11221fb4477901b2b66050413581ef1f4e12bc9d346d7a7ca06a498a8fdd1f4e1b5c86e46bf8bf2394c35f8c589227002c99646bf80ea1afc89f95cf22a2222c3f693e512262f828a8c46d2a4d44fe888846d1cde573c77d46bfa27e01d435f803117891afe35f914697c34b9c045825517c1451e03a8d4aa27f444401486bf23d54446216882aa1e316b424f83fca1b702d418c957096170534585508780c245127eec3df09e606a498a94cb08cd3cfea888e368bf3014c2fc8e469cdf53cc94e4e598d7e4f6a642cc852339352e9ed8c108bf317e46af4d2791161fb4af34cb5a7a21afe35f888a8bf3)) (q (ReplayFast.packedGroup 6 0x1b8c38940fd820603f2718c4931c615b1621892c0abaf11b49dc4227844e575aabbc49f2af14bae80f95772065088e0bf93c680af088c02c805725d5088e03d807d04463eea616c46f08da30b228ec51d09715b0e06b811e910f18e423d8886ad8318ec2ec846d0cf95afe7df92b8ad7b075c05355c9805a10bc8b687f90ff621943f395c907d954060309500a26316040d091308c2f51f42ef84290c2d5aee3038e649203240487d56b9885e3f1ab5bc281259149ae2d6926aad6b236445f9638a79700a49e58088ab93181c99e4ba9975243eaa12c27908f650929e5cb832b91244e337879d1401211e21693f4814311b446c88bf11c618647de8279122e3fa405082ab28660ddc489853f108e1c9c9e556b388da3ef413c89171fd2028415594330e420ddc489853f108e4f2a958c3d72561555e0289556ad6314143a750999fa242649f056af886e3d82b56c9532d571e944a756a99f724d42aa1c2711fa2550c15456a78fca1fb49e75271a4e23f42b52ca87150a180c54156a382e640cab50c46f24a21212b4fc46f28492b068198ac1203d5a762379570ad3700a47d94ac182e6098255ecabd063e2b02b4ccc45090d155e2ab839302021e5436c84d8ad2f433400884392266192c1fc83fb09263ce240ec42d005a01142378485259246dc9fa888903ea0be47de8b61013a20741bd80ed20a537362e58dccad2b10b48db55cf95e62bd43ce8af6aae7016403e4c69848e093463447db80621f6c1f754f38cbe55caa0ac73d10a12bae171822c95bb2b7457f840315d549ee3ce8a8a98870e0c15a83ce97db316c1228e208e4749ec621872318692c4e31d94f2850f2c4c1438beca78700d4047527ba4f636040a18dd6a4f7052c0a88d46819b00bc0665249849a36f28ffc14b02a2350a77ac38507063bd28dbc46f24f543ce2308024a0db514c62c4b2396463992835c4630ce103360a892ed236e0332806c42d23fd3c2e29c837f28ad25d64ba80249deb01540564ed5a0d632fe17d81f5043531d617d8b6098e731d465f8c7304a231f2758c6010bf62c8a6e4c1df11f532ee48e872898e3557c6fa4b9b9dbe3b5c2b58ed296933d649e14a6980ca372206ac0d5282929860fa900d05f61b9483640b988f618e405c432f9e0243cc629432d94be29841968a6886570cbc560832b15450cbe1a0832f15212d1e2a0939a968b317c6434b3f967e23dc76d4b3f8e8e1d147854b13850e2c4c77684271de92c8e59f8b230c0a184c3078b4896472c8c304860d168d2c8e5a2861517352c862b88ed4963f492409b4b158a0e141450b4b13850e2fc2588cb1116262c7c2a08b22962714e429b8b2096232c4c5888535162917be02f80a6841b017c14480ac83ff08342f785f52a31036606c824f04aa3ac206ccc7104a232ea068c0d901a107ee0ff81faa3cb00b423c91e52302021c3f787e70fd63ef401495cea34b1094479927526e544f626e85652d0d301e040913d180e4692a7ad4f522f106ce01481b2a1631a3414a469188ca158485886910722160c3c955af8c96119a458d5af116151fe7a192c08ccb4a1c3329390a69f01849a792cea77f014421293bf28fd5a4e7df91d6ad231ac476d48ed89ce23b28d4c02d235243eab47c46f24a2121ab46c189170d07ee0fd8024ad171ccc3c84f6f82fa3dbaa61c4e70ec64e74295849f0282530ab44c3d523e55a1e2529322ad0b11b4a0f568383fa0a6aae6c43717e9378e0188de32b995a06217882aa4e715cc939927cacff1e341c7855cacfb2424053805d09ad59ee7108bf3179940861409020acf312a4716567187be0f742284dd9ace237622d2c5a503e159de2a791fc8cb7441c84b865aa8cf0f94a3396711c2159d62ba856f1eed59ce36d86d3097159c66de85b51b6159beafd8efeacdb1af43bb441189360094208810309ad049e0338126acd7184c7324b7782f22dda8efc31b016a13dc8f4422b85c60b74115486d805a21b26e6c3dd2472477a333d2390cce46725b3cff525024b52404c7570cc237322c2c80900d9157e2c281a1035602ac2af8b6709a932060148c81262d59a6321919caccf00fc1ee8445297a0fe43819239095e477a918c479029648c2b32c03f240a0fea73fc03f1fb92ef688d8bbd02ca018c73f54fd80024f22a56c171232240629dfd27526994a667a193d0a47b4a1c9c8521f80964a6283dc5eb277d2de625294ac892f125c24a813c96ef097491e4b678db213bcb12855c8abf156c2af84f12c492d8e30892e496c307d4150821887630c04a3243ad83fa53f216bc3b105ae0eb2401c8031db61d0c76a48038e8a200a595c33d065a2dda594c6e720f6487a593cb2716c22ca42a08b66964f2d8c593853516552d8e29b853916c50c86190833906622de2628cb5118a1598e16f82e7024d5986a46928123ad597e8eb965da5024f6a6bbc0390876016c03f4bf3842a399244bc14b028635da35fc421112d139635f84e4850f0a1c5f9555f8362557aa97c2092a5d2c6e0b08b1aa47f0f5c91f491788f6245a81ec581207952de18594b6a06f02d481b42c58de60b1224ec4ef09393d160188f44820b015c08254858022489275dc4751d7546461ee91908d0311dc340525b885e496a90cc46524314466123911890eb51f42ef948510e9596e3998466a5874ff401a86231701) (q (ReplayFast.packedGroup 6 0x5c561f183dd2e295aa673583e307ba0ad4b8a972a990f0f7c35783e30d3a17dc2e98c872e6e28ecb5486b507ba0f7c15c89a50c265cd62258a0cad53005c35785d307be0f8c34e85f7190e5cdc90789bf07ba5cd2643c3dd1d7e1ad41ee8017241e0a1e64383dd07be0924b9c80752d52113c14389b4ae730f74b998935055e24e2b9bc69d2e4d5cd68678c52ae673c4c1408d0eae5f0f7471b45d384b21abc735846307c60f741ef869d0eb217dc33885d30dee5cbc15e972b1cca5c9e1ee83df2e4e177c71a572bae562912b98c9c10c1226fab97c3dd07be1ad400b801d2e5e107403e8286ae5f096423187590ce20f741f185d30dee0f7c34e85f70d6a112c4cd8a0f141a182c732572d93321eac4d3572b94861eac4fe572993e6283c3d58a10ae4f0f7472057258052109c87d87ed1d754a2e231846106164a2c1e541cf88c200840e7813eae4727843d389e8a797085412293caa4b7012c92d51d583124752b8ec2452e395c8623a85c0ae3f13444a2571da2fe3f0ab8dc60b129d5c6623094410ac15c5e80b80792ce142ae01490aaae2b1bdc2e956a9803a5aa2b89c01701255c4638382d4ae1f147c06b84ba93635c3c4d8833d13dd5c3e193832913855c3606a893aae17005c0498359012108ce00b94ae83170844109802d26960fac1f6805108de020c94892c91112223485c82771f7a21bc3f3823311a6062c8005709889625029a3c4a5268d5c1e1ef83dd08955c161ee83df2a5b0a1ca965703842a5b2ab80c5df12995bfe0118017003a008484e56fd82e60242b7dc3e307c21d6aad7c4f12b5d5be601b8161011d567602d959cadef0a049a956f589da476a821c581208530060ae8199180102de07180b701bd459e269956b09a930ee0229166985f0144a6f4897985e225c0a4814d028a30ea640c5df19011f2e3e587169e7f139479f55479d2a09c46885425aa8e0fea88cc47909ba4462804c253284a09e40009008ad275a4c85f52fd8056129421792fca26710e48995605a12e441c2b887432c0a449ab79c66f0f8e1dda831c47320c55bb618696ec8f6f1cac37a87b70ee55ac637087212d615bc61c281d1078d5b8606295d4ab0f0c1c15e9090a5a31e7439092d098eb184463a4d4586ae1f3c17f82b52b31312e0509568985f351444b8c2f02a6312a63dc7310ef130ce4eb87ab13a9225eac38897186631eaac3cd451881087eac3821eacd30e141c180aaaa6b1b9438954b786ea414a909c6e10f521c425b0c6ed0582484c5b0537f8fa6423a087c0ef021d44b6a758ed1ac9e44b22ebc5230bad301e01b8c069bdf076476842b7860e0adc1e3483d82164dfa41bc6f7296d16ee17a859d03ee1bc41608837107a232446288212172179c2dd82192dc218e423982a71bde54d432c535b89ce14aa452d35b01150b6e16d88a509952d06b2d8b40a3c3478405655d585e251a2ab8c6f12949477648292d29f73122c313844a9867051c0a68c328f030dcc0fa82f523b91b2e3a185712cd112b625687808b83094c13895710c76000c000823b1f724f822dec5bd0d9617025a2d5d5168952ae8a581fd29555bbe120915f20d92d6e01c83f896af2d5c5ad56998ae25a648a456ed83fa55b2b75c03127592d962378b64acd34eac97b54518b1a514292bd48f095612c4a5f805b087613ac92b86dca01f403ca4f83fea5ef4bdc9d655078072111c9db83f90b8617242558bb70eb614aa828cfbd0c7221240058fe8841717f4828820b015152ee3bf84770bc3177c2f0947ca8c7108c7e35405a976541a7dfc76f0ece1b022d5d3ad1f7e3fa200dc4e909d63ce41fb84b108ca2edc2f585ab0036105a5b8d40501392dbe5db84ab1bbe46725b6c0c705852d660ed946286cf0d9c5a58e8696af2db45ac879d16ad2db63d287a116d92d6e5b88b5b0f562dbaa5cc03f096652e2aa3d2392cd1376e21f9546965310846ed476b85e62ca23a8c7510eba21423acc7590ed62142434c8691fee21ac85981530e96143cb74c45d0ca946fe26e8743237d5b9e234842724f94e9e0b382572981448639691209bb718ec1238dda8aa7154c9d356e5887212ac1fb56e383f219e47d256e183ea0a9410c56df86e6216ab6ec46f013a4a04a4556a9855e02a29c4c56509ba4e22915c63908de093414088ff00060004b54922a971710dc5c55497893e525ab6dc25323f623644718fbd22463fa400093acab9345b43ff88ef0c820a0423d95c90cf906be0b284ed223640dc0d756d980b6110403f533f884a4cfab6bc0392a8d526e0858d748be711542f9534b88de10b49a55189a31206540ac949aadab3fd494088f2a493492461e53f5842a10c49fa4af18bbe2bc2b69c4ef08cd530e2bf94c2ada30854a11486d808a21b22fac2711b8d019603285f5082d5b3e2159216ad9b13ec9945565aaca4f3ab65c045267a42a47f456c984f2236447190b3014222fc30c8891122e0aac091c7a727a103ce079812290a718ec1258852a9bb147c28c85231b21379e2588de68b4352f42d094dca9ab110c1fd51cb848a472c9e75197807e0ffc24e8dcc971753548cb41b585ee06d45c54b47837a216a44ec6e5168e2274388471786161c5a42fc1c10a0a217c5c7556d871e55b2873c6f92951202e162880b021d07ee01c81fb21cd416e1b0905aad8f1bec18282d28207) (ReplayFast.packedGroup 6 0xacc0c78e6b073e08cc0ff830f0c3e189426387ad148a28fc2dd919513cd131e11989510566063c119830f0c4a187c735839b054a0bd40ff864f07c20f7c28e89cf146228bcb1281f70dd2167438f85b91182232482987e127aa03ac26384d514451476159818f0d2e0a941439343003a029c14b8938861f39ac11a89508537275452487af146908ce3ac83dd1d720a1c735839f04570f74746418f8466063c37a822b08c60f8c1ee801707c200847ef919521260c3c4aa8759164a26543ba84b9132e2674072831f018a35c20c7c23313664b2c735864f03fe0acc115851d046619bc1f189b307be1a5c7d7854d134e18c45078a43050e1d644cf84031452270451e83e1031e204441d8f6709aa27941709464831f39ac32781ff056608ac28e823307c626cc1ef86971f5e153452587a71466269c3188a0f06ee07f452186ad050e11841f088090eb2166c2c8899f036214c42018a2909aa153c07582e513160a6c04c818e8a9b0bdc3d28a41148e1b8c2ce937b0b7114763358232845708cc11582b303fe266431789ff0c9e0f8c1ee83e107be19ac318907f13f627cc4fe86e30b3a16e446189050206256c9be89f708063b9a081c2fd0205132e37f851c846726cc11582b303fe193c73583e307be25f4b83862f0d2e18a4318907f2e525cac11989ff122627ec5008cff28b61ba42ce87a9130214c42dc89f91182153482289f7080603c426542339cd60acc4be862f2e0e08cc4e489a594961e845244233850e26cc4be82b30d2e08ca4cfc3dd07be3a241cf8eb692fb26cc11582b303fe193c73583e307be26644d4972d2e4e1eb434989a1134a1a5c31686252686516c4cd89a312fa14c42a686e90b3a267c2dc840301e2230482284ca936708ac15982871cd60f7400e89b31332264caa389a92e4e1eb44d0869726864c92aa3ce6b050e0acc11589b31332551c1ee866f0eb22644a238e2906622652aa3c99313320f7400e972d134e1ebc3d289a11356034c34b9325815a270a3bac46307c61cc45928774922727fc4898a0293931eac3d2866f149926ce11582b31cd626cc99287590c5e2722992c9b30eb208ac15982871cd60f7400e86970c5e270c0568cff264a29243d787a5146a4d0c52653259cd627543d587a12686292a67fce6b140227fc3ce87a914064d0c4fc49b384560acc1438e6b07ba26cc34b862f139217ec4e1d547050209cc67f49b39cd60a1c159822b1366005c3378092936711841ee802104be270c3179707136627043d787a51376271449580d3027d08d63d5894e84570acc1438933060e08d4b83973107920f34318801d04be08ac3fb81d926495cc61598933046a5c1cb97c46100420d64b8bc34902795c1e314906a846b24cc18382b3050e08d43ac83c8846b0a1c00e8383070e0e141c080ad07c60f741ef86970cde41fc11a89bf138a26b433c9546a0fb01e42264e8b8f5227e24eac7ab0f5a28ca2fdc01d01510ace0ff83dd1dfd08ce1c890a683ff0a1c1f183df0c0208ccb8b81ff0cde17ec74582b30c22183c506907d133517ee1f183dd07be290c4e085f720fa1a2c4d389d505423862159c1ff0cde08cc300828707c60f7c745861105661d642fd8c338d1217da2fdc3dd002e30cc4df42b39cd65cbc3d287a32e0e17ec4d28a310566122ca0e86c685670c1c15945fb87c60f7c2fd875920530b7c814572f87c60f7c523907d13555c1e1f183df13fa41f44cc4e8b8cd639ac1f183df147617dc2fd86890eb20b7c1718a4107921e944fd41ffae2e08cc3008e6b07c60f741ef972f041e5cc42fb85fb0d161a2434d8e8b2e0e174c22783dd0046005c00e81feae0f184c30a8a3c9d170f7c30083e3050e08ccb8b972f2e6217dc34d868b07ba19b4b9989d513820a847448e8b084a5c1c507573387be18041f182332e2e5cbcb9885f70d361a2473583dd0c2a112c2e957319cd60f741ef8a43148a184430a87a9147628347dc8a30ae5f5c5c11986011cd625341f183df0bee0f8c1ef907d0d12269c4d4879d13555c5e30083e307be5c5c2fd82df0e395c9e4d487a113555c5e119894cae13153426856a98e562142760c9c10c0626f2119c2331d82252c301894ea79b118cac3830718861a52760c4c31d81413e502860514313b06119860107ba0f7c760866f209e181c305860d147a282ca4f844b0c0e28643068a0b147e11841ee848b145e14942808e3aa09f180400b801d13461814301899b2e2e269a760c2330c020a1c1ee906b1d824f344d18603134e23d48278759132a0c2c4cc83311c514f3630083dd0c0e182c51e904f061627ec1538e189d8326f430389908467180411997152e3508d649c82351279321e3ce894e84670f741ef82331c6930ce04989c3a79a314a119c60104661a6cb97842507ba0f7cb8445d3941e28443ce8a1284673dcc335866d0bb218041438e6b0d8e174c4e18c871d8208cc12296a8939330cc4e44c878486270e1ee83df1d2a177c74445d3ae62270c4e089b50f52122c4dd4287802e1abc2e9869d0d6a321c9079727050d5cb6b9689a8ae375c6c49956a987ba0f7c63f85df19113b061ee83df1d6e177c760428787ba0a1c75f4c87990e19ac35a83df0d5e0f8c34e85f707ba0074b5489d32e6e5cd40549732ae6f39ac7b982bd2e555cd61ee83df134a5c5452186152e69)))) (q (q (ReplayFast.packedGroup 6 0x231c0abc407106d031e0a08e6b0f5a055c0c7840713c2031c50b418f87ba12ea0abc3dd074d034e73583dd031e08cc0a080d304560d3c11e8503118e3c040ab8a4d0e8636041d3c4bb0ee5055e0c780d31cd6140c3f086f707ba3c041198141047a0d3c230802107be1e841bb89e7147e0bb4199852112ca06f40608d471afa51d441f8839101e21641d38139032a055cb908cc88a43034c281834f13ce08f411983dd21ce148450f4527898e280c500879f13f1140e06986f50466050423080211a26214211ec34f01a608cc0a08017004208f2115c34f01a608cc0a08017004208ac11ec0e721ce037a115c22b0a4e140c4ee8a0101a608cc0a0818f1cd60f8c1ee83e1118e2cfc1b48e930df227d4283823c8a4f034c37a96a88a07034c1198141031e11841ee801700420d3c29390e70a5a039c3db82330282005c1a7802101a6149c87380e708c214b41ee89e7143e031c6c08503080e28d2293c52704660504069834f002e008406f88c7031e0f743dbc7b71e01231e23083dd07c214b437c84be8f6f39ac3a1823306760d3c0a0822b031e0f7447b88c706de1c8c6eb8257074a3a3a293c23302820d3c00b802101be08ac1ee896513ce06f406083331ae2351c41d8368869f4654069c02104660504230813d04660504115818f1cd60f7400b80210a4e138c47088370e620d3c9af80e701a628744f280c706661edcb7d8d7091c339ac115852709c608cc0a0818f07ba005c01089ff14061e745008731069e4d7c4ee80e70a4227d2271c4e311c1149e1158e6b07c60f8474990551226149c14d89ff1d162802293c2330282063c23083dd002e00841a786ff01ce149c3bb8353011e52c4391491384660504203c461004204f42038138906f26943d587a514990cbe37f83dd07c212e2069ce6b07ba0f843d2832f046605040c783dd002e034c3bb88370ee6231c0488722918f08cc0a08461004204f441dd4b120a920de0c783dd1b061ddc119814108c2005c010813d062e0d4c0478723186a52c412692c71389034e11981411cd611841ee85272df6034c6b883a106660c8c6a389e913b6160482a40d382821184010877301a604e23b9ca21018e27a21a7c7010e620d3c3b947b7943a063c119814107ba005c01087710e0227940738521818e356211ec0c71b0108ce119892f047a1484a23817d2d8d148611e87e1046624bc0c78e6b129e1eac4a88e6b0a420d84380907109c508f6119892f031e39ac1ee823d0f6e3c0441b8a490e8a20ea41bc8370f6f39ac3f0892f0466148429183e307c21d6c1ee8e2907424aac6d846138d423992271c4e314721e9451944e38f5e1e9c525423d847a24bc11985210fc2063c73586f507c60f741f0875b10a21edc39897231c520c7c4f687a713e108f627185ad0fc239ac48989e705da1bc44ad8a11098626a411e86130c3e29140fb859d0b7e231c3ef882305820e7c10c495b8466256c3168e6492b71184300949f11821492489ce6b031e0f747808745046624bc1ee883b82d638a2271c7e1046624bc0c78e6b09c620ea3bac6290251138e1f183dd0a421dd42718a2f0f5e28f23bac3e307c21bdc51787a70eea290241dc83b129523061ee83df0c5a122c225483b831e1bdc4a788379cd61f843d589508fc308ac49f42338fc208ca11ac2351cd5202e1f083df2e111f86735818f07ba3c043a18e3a846724bc4a8818f0eee0d8c1ee8233031e1ddc1b197128f831be425c46f787c60f7437b85d48eeb1d6c3db454d9cd611841ee801707c200844bc852d0f5625dc87391950df2074a197c6ff097d08ce2a6823284570cbc39e832f031e1dd41e68461004208aca1c97168eeb0f7478082bb0a991cf600b970b0126154615d83cc865f063c2a89713065e0efc115c93507ba08aa197c5512e26063c1ee832e8bff03b440545fb812209922a8c5510576063c1304551831e0aecb8582628a9b4be449a44078aa24152197c32f12690c3e1f183df18650a1eb8d894c847b26a4508966b147d08ce1ee8e3e845731a478041d381be12fa0c7c1d30d3608cc0c7820f07ba005c00e83df03ff5464a9641d38466074c11581ff07ba3c4c11e8d0f04f224e211ec01d0152074e0ff83dd04660c3c115818f041e0a1c1c1823d052a0b7c1e781d317e62fc20e9c017222a074c884423d850e0a5a119c2330d2e0a1c11e42338466153434b830f050e17fc2fd8383080e310a2ffce6b0bfe1a2c39e877514721e7451a47758f461ea4526473d9492292c3cf8a328d170074b5e45ff803a4a340e3423d87ba1a2a119c54d0d5a1a5c187822b0466063c10782871cd611841f183dd07be19ac71b8e410eb220248148e291c7617fc31a841d29e208f4448454d8d2e0c3c115828707ba0c2c2a6866f0eb256642fd8e291386090c4d6454d861e0c2c1438461004215341e485b9870a0e0409f454d8b72214437d831d031e187c31686ad03fe254449d8941129a07dc2a645b9861e20dc231867106161a5c143846107ba00742dc83490e7a42440e3928d0d170a5c4e189388b730c2c23184610f8249341e4454d87ba0f7c17786ed1c6a38dc21394a48a3b0f8c1ef868b1f5d0c3e119893e856707dc837422b850e08aa119c3dd050e3a341198e6b05660c3a263c4c7149a1e9c51a44c78f5a1e8451c430f92a21e844a942b38efa) (ReplayFast.packedGroup 6 0x24cc49a8939127626c45b041b781a60f7400b801d07be424403e81b7047a586c4a0423d870e1aa40e38793275e40720dbc21901a5063e069818f036e08d61d388c10433252c4a083e71285063e063818f1eea25020c7c0c706160e9c20e818f04320e9c063808d00fe034c23184610a0627a437c823528290866063808d1cd611840118017003a00841c3909107960aec8358093213a24ec4a5893506aa194c924852b0aea39c20c7c41d018e0c2c0468c43074e01fc0698219093e0f9c28189d1070e4244ac3818f07960aec4d18a3b063a26f4177860d16c1086620e80c70616023462183a700fe034c10c90e70a0628644e683872122561c0c783cb0576267450d831d136e0bbc3038b608433031c185808d188601fc10c871726fe214411e86012516259c4ac8955063a42441778b610576255a10cc41d0df2086211ec2f1018e0c2c0468c43074e01fc38b937f10a2180430f928b063a24cc11e8a4113a242445b082bb137908f617880692ae207460fa81f713a5023606381d10119077603f895283a3077414d408d847a01fc23083e107be02341728387070a0e0411583b5147227c44c7855d0df613644f48a2d06525962046c2db047a0c2c1e481d12e5e02320e8c46102ee14aa046c23d2e260e9c83580d3003a0c140a081d903a20d540b780a720da26ec4d789bd12ae25fc37680ed061e26dc062850107ce0f7c62d8031011a1fac437885d19a24dcc6c4430f87ba0f8437c84c0860b01fc11e83a720d60c148ca836c860b5c4c010906d1076271216dc3bf047a01fc2308021074e0aec8359713288e0b6c0e88305125604fa182c9c513d20cf462842db85b624ac4e2897b0682314216dc461004204f2063c0c7127d08f6063893f1cd6253c3d48023002e0074010909d1cd61ea411e81410537118401081d7027108f6b7f81dd125d01fe03f8951190e39aa11ac2ff07020d1c1e5422b88c611841c09414821f0f741f0888281d7005c00e83df00fa57ea03fc22b1eea0e9c03f8a3f04560c2c0698a1107ce1c6450f407f874e08ac185877d1cd6118c1ef879f01d628bc4609195141601fc0ef90171886510430f89d10d2a289411e8a3a80ff0e9c4f188c1141606dc50c8017003a00844b180e5018a4094317807f134601a45dc40eb84563dd4735879f04560c2c075810f046a1c6450b423584560c2c3be83df036e08d40ef90171886510430f941d139a285450d823d8cf2100c7274235836e08664af8017003a130c4ce807f00d22f2a087ca09036e2812075ce6b0f3e08ac06983e107be0f9c50490250c02187c3178a0d133607dc8ca89df05de043c50384d5288259dc075895d13060b141bf8fce821f0bbc0fb8e6b0f3e034c1f38a090dd21c8424782350fbe208c08782c10432257418e829f1b9108d62ce86ce821f0bc406983e70fbe2034a3796e1021e26d418e81b10aa108ae3be80c701a639ac29381b713ea0e9c46089fb07ce27ca063c0d31cd60e54063877d0f42149c41b88c1036e0e9c5088a1f07ce28fa063c0c712a1074e30d830e836f0f7400b83e10042439c37c871905360c140e9418f8c3e0c3a077c62d293d031e73583e307be1eb40638235036e03bc4b984c70d2658941d38a310da21cdc517908f13da26841a7832505ea07dc303862d1412063c873896100d255c44f0830501ba0b4a077c1b7018e08d40698507074e230428e850310160e44346962526861e5c368871f0e6e14c4a54908f045608f41ba82db133a286c4af80ef14290b6e1f389a31476258c51280ef85ea07dc077840305b508ae4cd8a051416257450389eb141a0bd40fb86eb01de123c1b88844836f031c11a80d3036e101c2838521045623041d385028457034c405934304561b4438f94a911820e9c339854d133628145058a070d121bac24788d114191536344855707ce27444d18a3b12c62894152860d0a99155e4e6899d1436257c8278a15054a153603480ef0f0114860698f730c66140c11586d1211d140e5098a4107ce2882203ce6b0f5a0f7c26389cf0aae288c2618e6b098e26841a782f503ea0a94300861f0c4a18b45188a2f1412063c20190e727a62584469882328d506de11a8e6b0f5a06dc26389cf130e130c4d08407069f0d3c1d38a2e880f0a94300862d1412063c873896101da01a43c0434f93420c3cb5d8a30836f08d426180c7046a141c1a783a70672230406981b70c02187c20389d113460bd45b0919513c5101e3748653080e0f9c281450787ba0f8437c829b0a9a12e2203c99b1396101c5064503939a267450d840785460bd40fa859d103d06de1a78235074e23040698017003a0f7c80b88f5293e01fc0db95fb0672284c4cd89cb13be0c3c17a8b610c0e28320dbca191312258c4f181b70bfd0e9e3129714869f031c11a80d307ba008c00b83e1003a008446083a70a9a25a44b7834f12ea0f9c3e08970874f08d446089410536034c49a894307ce252c1a7c66d0ded0a6e1ee83e10a3e1f0211ec98907ce2612119c3511255055e0538296818f39ac0a080c702ae050400b80210466439c8ca80e68467050400b8021282108ae1c99498818f031c0a08e6b02af055c14d418f81a6285c31283e7145d031e0638141118e063c1158b150a0e101c510422b8282231c6ce40c7818e465411a40c7828239ac23080c70a56)) (q (ReplayFast.packedGroup 6 0xf8c1ef907f00fe03ac03b848b0fa216242c78583129e2534118894085fb0cd4a34423187ba005c1ef86091f023bfc7948f791bf259bc201840527ee0d64b14413d89aa04042ae4077827a01fc07586b1018e0b641bc823100fe04f417e82cf00ee03ac35880c705b20dcc131807f0d625bbc49a4373860e5c2c57583c685fb01dc075807f0d4a1ac4063820f07ba005c1ef8df91bfa37746ea8dfb11ae1afc9cf8c48846301fc3cd83e307be41fc4a6893f125a0c1c3e987c504620e044a7895303fa0bf4388872106e624e21bcc13d00ee03ac03f86a5018e0f8c1ef907f072a0b3c1ef8df91bfa5c046ee413d81d61234063850681b30bcc9bb939880ef03ac24680c707be0f7406c807708a1036616c8379060e01fc1e080d902790ee61f083df0202136209ec461004204fcb78813c81b301fc1bc83c10772036418d4373923a0dca06cc2d901d601fc1bc83c101b21f143e986b1018e0f8c1ef907f07ba005c1f086d10b9a3b141d684d104ca289c51489b9144a180c63943ad88c206642ae40d9818e01fc07586b106f21f4c1c083b90d4a0b6485380d887030f8c1ee86df0dc21ba42e68a3c81b301fc07586b108c20de43e284c50ab20b641f183df20fe11f40d883070fa60f041c08ed7002e3b1406c829c87030e044b3853512c10e061d6807f0f360e04481890d123e22ec1e58a311472273c3908372879701fc3cd85350a6e15ec4c785052de225ea1d6ca4b0a6a28ca1c0c2fd0e210de607580c705b21234b3881eb00fe1ac4ad3815d2dde0a7612f893481d7031c1ef83dd08960a7406383e307be41fc3be846307ba005c00e83df129a2504b82807b06f25bb434a89390cf203ac7898eef084a3bda1bcc94d0efa0f741f083df12625c647d48945080615047758f1b08563cea1b9c67925b50a7603f8379070201fc06383e307be41fc16c83ad12a61efc3e1829d059e0f2c49f807f0f360f740118017003a00841ef894d1282253c84e893905ee1b8430481bb03820dcc750870f126224bc1ce8903109e04b4a2e893c87970f741ef83ca859f008c00b801d00420b3a1e5c077089d0eb61c08953018e0f741ef844b053a01fc3df8017003a0eb403d894f127e24e4b6f831d06760cd4b86892e875b031cb82438185b2007405481fd0796254a167c93f213a070c49640c7818e2544167807f06f31f144a942cf818e254403f869f0f360de41c086290c020f8c1ef907f05b21c841679683129a252c49c96e30cf244dc96d42cf92a201fc35582d9059d0de606383070c5218bc30083e307be41fc046879b0faa1f144a98379148a292451f89ef146a1c3448188c9123e5b8c394944b13ae14d44c683ad14550de6300862f0c52031c183808d0faa1f144a9879b0e420f8c1ef907f0046005c00e8021129a253c4a5893d213a0de438689031192247cb71878506aa24e429a8931075a2512167c01d01524c74853869f0d42071406940c7802e031c35582cf012614868368934891f57dc14b42cf927e254406386ab0f3618bc16c894f0c5e123c31486310c020f8c1ef907f05ee4b94387890b118a25344a5893b0b3a0c042df82190e0e0b4c167902f04c5141e03b967085b30b644a8807f0a070f7400b83df0d721acc35e82b9126a024caee87751812252c7e38b4485b30f7400b801d07be254403f86b90a0507d603f879b07c60f7c16c81f503ee131c49c894d12a63ebc33992cc880f0f741ef844d12824d5420345038d7a07fa159c70b12660a7c1f183df0d4e1af42fb9705129a0a1c03382b2898f0f8c1ef81f503ee24e4349894c891f0f8c1ee86df0dd21b842ea8a3c880f586c5f743fd88ca4aba1acc35928690f2e1c890b0879301d4a5543b582ee51421c3c6f316d90e161f096d285e30bc4840437580b610521b6c4452b990d66a41848c86730ce4595410f805e043a1aac79f1e150d3e17e9534868f00ecaa0433f8dea1f2a194c44516b50c1624c855285df0e1c3de407f8e7e01fa16dc0291d750a6e01488fc847b10c49ae42138426210a08cc1192b5908ae01795ca83bb15fc6c241d3828e3ba2064c02b019106de2369522831f06c41fe410f84aa5802081c4770c7d03ae6c988ca81830f5c632408d92a201fe735818f00fe008c00b801d0042253c3d4909c80ff031c04680eb061203041ef848b07ba112c39e8601083a01fc06989532122504c62c40eb8182122c063808d07ba005c00e83df03ba561c83e40c1818e0234230802101820c1c15e85b9079d03060c780c7011a040c0ee89331282034c00b801d01820c24848807d07be03ac35d961a8183074c4a786e105f6185408781f5036e42441e682ff125a4b7438982a1120a20e418e893b126a57541ac80c1125d06de14f92dd1259043e370810f053e0ad44ac89d303ee4b72087c61521220f3417f831d021e41944e3410fa1220b7c1c390b08207063c063808d00fe034c73581b71496140c52085d313561b8411e8c4313b207d408189e90e0e043c1158967079e0a7c96e41038c1e0f7408189672e1e25ec19f88bc8207183c08180691da908f65208a4b0c1e26ac1848967020601a4b35890b0c6a208428e8cbf13b106de0c780c7011a0f8c1ef81b705be3ac411e80c7011a063c1e6831d036e0f8c1ef82df1d620bfc4a788bd127508f606382ff05d60aec15a83bb1256) (q (ReplayFast.packedGroup 6 0x108c8f240eb80ee07441b1906681bb0374075429d86ee240c48f808d0f09087603f829d127e08744a4429d80ee1bd4149421f86c6241a06cc0d9043e0a4e1198948843f39ac10f80770f8e253a10fc0d900ee087c735823501b2087c735829300ee0a7415d8c3f1d0e1d4412a8dc485770914620875104a237ea10fc70b043d0a4e03b81d100fe0b3c06b82d1129224fc3cd807705ee06ec4a1893b26d224c43728905025a20e449e831f058602f40c083630eca148206cc0770dea03644a789491cd601fc3d7893e81b3074406c80770e0224ea06cc0770ec2060437a894f017a1e6c36f80d8850f01fc49f421f80fe01dcb5484e283a307440118021002e007484e821f046639ac03b823587c60f843aa423380fe24fc03b87a704635aa44a9421f80fe24fc03b87610dea39ac10ec7af129d074603b8461004248a203fc1d100fe01dc1f183e112861bfc36e84610042344a10dc07707ba0f8426541f5865e01da06bc0d70dfe03aa0e8c07700fe0f741f089430dfe148c25c40eb87ba0f8429184c080ff01fc03b80eb03a20bba0efc6f5129d074633980770e56083c1f183e10d121b744a686fd0dea1c04b8d894b129e24ec85c936725a503ae4a9807707c60f7407586fd0cd61752075c49f01d607444a481f3129e034c03f83dd07be252c10c86110916077c49c81f52dc62534310844a83eb077c49c849f01d607cc4a7807f1296184403b88d31192208c4818c75069e24d449682bb06b637220efc49f01d607cc4a7807f129618443728077056a0e0c6a281df127624b4162906117fd07ce11a80d283a3034c73580770f46253c1d3833f0c5a0862075c7cf00ed02361c0823080ff127c499807f00ee0bbc4a982bd0f9e3d8c0468e6b01a6253c10c87a30c62252424586c680ff24cc03b83e307be41fc3e78f63279a39ac4a780eb00fe5aa2075c953283a1e8c149868b129103567198c62811b18a433586c080ff01dc38086fd1ec60f8c1ef907f05de3dac9658673063a5c2c1ae835b0eb241b44df89af135a25a44de8ec105e607e41c38f0f1f4901de06a8077002e007403f807d011a18b44a7408d81d601dc00b801d00fe01f404683dd07be112c352815681d701dc00b801d00fe01f404681f31299035603b8017003a01fc03e808d12a21e6c03382d90dc203541bc82fb01d6180410f40eb81d60f741ef844b0d4a07420f9c3e307ba0f7c31085f70d4a112a0e8c3df07c617dc1ee8ea70c161844a068a3a81ab01dc06a8932836b428467841579cca39a42ef8e4681d70f741ef86ab0d62112a06ac2fb01d60354385808d072a1f5c2638077054a24e428e828700fe019c0118021002e007484e89512b02484a075c70b011a24fc07586010d560cf404640eb80ee005c00e807f011a1c2c03e83e307ba0f7c22586a50bee0a1c046807f05f62544370879b00ce51c4481890b123e20840fa821a81ab01dc00b801d00fe023403e83dd07be1f542458fb90896180434f862101d60de449f808d12a20bec03b8017003a01fc03c82a7129624d41a48b63125e24ec1af80d481d701dc49989510dc202343cd807f00ce0b6417d94711216208410e81f301d6074203fc08d080a01fc03b82d90046005c00e80210f3624cc4a8837d127214744a681b50fa21efc3e986f7213a254c49f894b05ea1ba4187892308ae42e4339823306760c940ab892e84670c3c49088e510721c8442f8233125d0c3e1aa840728b108ce3a78fb509f2250c18780bd01ba51a449d41b580fe01dc499895106fa24e41dc879b080a008c00b801d0042253c17d86e10e1e2414486890f11ca22ec82c833d127e08cc497833b036a24c41c78349213a432c3eb81c10a0a1d3c2bc871f0a621e621a4c33b0f361b84387890f20b2241447283dd07c21f0c4a9872106ee4b445c6874f168e250c0a3892d0ed6220c49d423380ee24cc03f8405077225441be8939067a24fc3cd894f0dc20bec3878903123e0b6400e823312921f0c4a9872106ee1e0c3398349064a055e49e812d02ad0d264a487c312a60df449c851d129a1e6c37082fb0e1e240c48f872106ee1e0c33a945902820a9c49a890f20b2241447283dd07a62e343a7874d09ba520446c8889115247ec9ed850b0b5a2d8c24f893b06be3b4c35b848b04323afa119c077126601fc20283b912a20df449c833d127e0a9c49a879b129e1b8417d870f120a239416c856321961f5c1a482330ac624fc4a7893d0e4a0dc47da885b01d6486c4a181b1059e0b7cb614349863a0c94495893c867b1e6c4a789510dc201dc49982fb0e1e240c48f82d90046005c00e80210f8a1f544a9909d06aa24c41c08729127a0d2449a846306820c7419e892f2de20bfc49d44638e421b8417d870f120a23948328fb52d6224ec4a19069125d0d2600b834886fb1e6c0118017003a0084152893f0f8a1f543e98953213a253c1be82fb0dc21c44481891f06aa515c203c38112610ee620283e307be18041dc9705129a1a942fb4349869204b42fd4405811a1aac3589704879713ec424407f85b20f8c1ee83df12a201fc20386b70d621a942fb894d07723a647488bdd084659c44a043b980ee24cc303971b0dee252a1c0c5310a6a0ee44a2437980ee24ca0efc1df1fb10dce01891f0846314e449840eb803a123a063c2730502340203bc951018e) (ReplayFast.packedGroup 6 0x109c44687e72386205c6af455182c2061e05a9037080d0616a148d5880ef11a46da841f1cc215cc76192f5111622244328fbd10de06146da8e61030e01da28ecbb300a6306a0c3c6a325ea22343f3888910de222c4328ec30ae611a41eb847d0a3a014c74095f517a901de20f846900ee15cc76192f5111622244328fbd10de15440c2c0512cc25b747e28185262e4dcc0c1818703f2155c5da92a3179d155e016921f277a21349cd455190ca11f40e2851d975a3314016921f277a041c2a840778a3a19cc23e81c5083e2f347108cf3005a01da28ec47d038a14722a9c0132495140e28186af1cc9140e2a685028aa3127c1a345038a06398462c85511c7246d47324507806a386472094af0a0d15467328551083a109c8de8bee8aa336d4234927d111a1f9c4459107179639a470f8e390096470c5e8803d0b8e357c67883ff16ee127c716814d22ca528473145038a06153634b8e648a4f00cc6b045039cca149c2818ebd18b114767398e21069e33ca281cdb50a063164761851d0a7350a46b7451da5ea22448648e692b0638b2281cdb51d46147444890c90a0639ca293cdb50a7215345bb85268a9b11f41f2844d083e36d4654857315aa1aac2cd45399cc23b0c6af45279c3e36d423e83e5089a39842b9841f0d56166c1e68b7f0a430e7458c451d883e4b047be45158216487a288c2050049141eac18e288a0b560c6744503ab0638ba27dc03108563eca1d3c051074d0c5631c805108d20f5c96092c92b1e222c444828501823ef443784df1fea102c07883150319138e1ef888a89b31374ac54017802e56ba265c017231d132600b8b40898f005c89044c1802e14520fdc01703f5081e00b820681fb005c07e40f3802e03ca068c01701a1123e00b8ff28823005c2084467802e477a231c01723a5118600b90dc88b3005ca0d4457802e4682211c0170e59104e00b92c4881b005c3974407802e47a2202c0171fdd0fbe00b8fe687c7005c3424125802e04921f0c01708cd033e00b80ce804b005c01243dfa12e48dc7e8958909b616b439f83ff1bce36421eed613188a575a1e9c3930773155414943ad988a214a1d3c2810c82418a1c7d3e716a90e1e2128386869f11bc1a74387a4da214a1c0d21d25024b021bec27925910de60288469284d0dde0a984a50a150dc6121888b11123fb47de8fe100123fa21afc46926ba45ba1aac7470ae2503c9b8434f92324a04a854349802e44547f9812f0fed0cf626e85650a190cce12b8ee2865f33842b58ce4862b204445084c8861f139c8ab42ad873e0ab217ec14f20350bee9c8849f298219c40a0851085ef1d2c32c83452b4909fe9c5839f21ed09ee022846f111222347de87e7013e027499e91c904fe09ec0768dea85eb005c05a803f00490bce0ac94788403080430e905685df44bc7d542ed8c8a4674b3942bf8e060afa16cd64527fa52f419494c5208235da16bd35703e10b4601683ee859f4f7c22c9322858b127c9eb42c38f421e9458142bd88764d8cab542bba5025a32159c8f90ede4f8a14eccdd036d0a4e00b88672cb61e52143c431091103ae23480eb11e508d6b66932c84674d142da8bc484635ad48fd421da97a3b44194421b80c24b3c13596c10835086621b84152022104a0ffc42924f107d617682fc83e7094471441df8c725b2432b41d18ae63bea0e7c9c32b6507060a591d4831711a496a80eba4ea103206ec33b10bd0366016969481af4af4069d68911110236b018da280ff37ec0858da280ef062c9f940239abe39848c08c58804337e42b68f52803b1c941b88314802f0084011801d03e6007400b802300fe034a00ec21b0041005e1ee83df0042122c225844d00ce18c43008287129e250c04689330dca005c26382a520dd005e03b96a90e024b2c3be80210916008c1ee83df0896005c00e844d285a2d6431086310c023ee4143873f138e274c4e8899312d60ccc2dd408d850e008cb568e6a80ff086414380231cd65aac03b86fd0461008e01087cd00ed008603f893f0046005c00e8021213a023403b82330f5e077a046ce6b00ee02343a9875f10a1023603b801701ae024c048836308c2008c1f0801d00420f7c84e866f2de6087c4a7879b0f72036449d808d27321cc409689030bae24c42ae9045128651ccb8f40d981ae01dc00b80910126087c3dc895300fe24fc1b196f3129e1e6c33780230042007484e870105a203743bc892d12861c7c14e946c81af01dc06b80d90dea0a4c3e38e6a81b3008c0108017003a427403f893f053e01dc1f183dd129e1ebc73580d912761c0435986b90b9a252c28186e30565036603f893f129e0bdc3d79399121e41647d88861126224f4096892f03820ccc16b40d7843a39ac06c81d100ee1f1c3dc828701d6073c03f807708c20f84046812d03d2157406b8fa9129e254c4988943057a2512046c023002e0074010909d129e254c49e808d127632ec9cc41cf80ee0d841d840eb81b2087407581f51cd601dc3dc87c700fe08d40ff83ad0da21bf43ae82bb039d0af617b889c85770c6c8368389138226444de89b7102626b43088a60846b08d473541ff81b2087400b8e6b00ee1ee41ee801d07be0eb40e78c7b0d561ac40ff41cf83a203640d8814108c20f7400b801d00420f7c0e7813f00f206545e58cf118b238e47238e631cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38849878bcc86f3003c6da80512cc10c560289661267e39b42318e72846f02fc0428401001e01dc6da805108d25b7493e966103062244444888d116e3ef443787e71f8a4dcc2628051267e50a40758bf7046e4e9c71683151d024c3c5ea43158ae60c549878463179d0c5673b84f30ac21df43c588851d0508de028933f046e09c4713423784e238942318e2281d735a46b384631ac502fe0428401001e01dc6da942908d202fc0758381046e23cc4459097220e193c23483792af60c521bcd429176a35642dd84e2846f0144b3096d5030611a42ea957b0b9a3862075c0850802003c03b8051234a13146da96d503064cfcb30847d01d608dc73986311cd908de9d388f31116425c883868881d70214200800f00ee194c479888b212e441c6da86852066059c30640bf810a1004007807711e622343f3888b212e441c6da942908d25634b238d611ab21a142ae8d56801f056c00791bb017e01440759033046e569c5e94237a76638fa075c15b206646ec3008129285203ac11b815b206650a4234837907033584abd8e3a86f323cc445886508d20f5c1f49033062b11a45e285bb070e38b211bc8f3111a1f9c300846908fa1004033925b089e356492e8ad6817f003c05f80f182b646ec73340bf813202fc07883811ce503c605f81b1062a39a205fce610ce606c436780bf02b640cc71c40bfa2f253d40788862801f387cb50800f017e387a078cfbd10de03c205fc05106fa39a2007c15b0a9a192c370803d298209041bc8e252852118c1bd8e8700a211a41eb8e211aaa388c0a9802b0aca4af426e9389271e222c43e80bf257e08dc0074379842a0de2370c0670dc250a423186f908d2388470c8e2324b64af237cd3b3196a3562325c54d2b4e2fa45e0454d8a9a11a432584848def40d46da46eda85239646aa46eb82fe1fda372c215176908ce3008129053e113c11782328dc33c049d98bd28da3377c1f04515805615cc28a46cd8ae636d21bdc173108107e66b29270831b562c24240f19fea3f1498b937306f607e4078818d0d9a2042367d4291abd1a4e8bc917d10c51a2e8bc8cce8d131a14716417984ae05e4a6046858ae6155a33cc26122bd08ce56b8a7b042a08ca33ac47d080208bc2278e191b6a38a45e2839d042a2cdc47d8b3a8cb7136c1f04653ad423882271c57307ca089471685b509c517562e685d487d316d41f490970c76534491b464b91123ef48b78e248c7f2ebc0e28bd88c6713c41f045e38c72178a1c0c38119e5166e2cd83cd0c162b1a318c4f3114d1836b508e868aaf138cabb8b0a84eb09d444844e38e965ba42ab4461821630e2205c183223630c203bc07718b1062e2bb856d197901de03b8db5031611840da80511cc65984213840a836b18340da8e390c9e33c4271862f25d5138e01e84a309c511860da8e650d461182317d3bb19e1118623092eb1c71138e23483d71c3e138c041434facc2398a0dac1b50ce636d48138d5f069e102a310c4611ccd06d60da860c8c3b0f9423e9607089604a456b461589ce104c325817b095a4a9a0dac64f07ca11f481381b5083e0f946da847d089a04846af8a5702162f2a306ce650a331a5c73344a3a90a401a0c5c0771b6a062c28c8e691c724fa45e58e591abe4a9480c82410945146620f8e69070211f4327860d19e10d3e0198051083e470c08587e50fc6445c9c7886511464d220c5ce67024b01dc092818b069e146471c8e65236a2f2a28cc5192b261abc77f4519884e36d49118614869f488c720418b80ee04940c58e69069e14620c5cdb509f23994355818a8c2b014470c8919204e1fec9308d588c1b014c0e24125824a399a305c5211d5a0e8474340f3806a48cc813805522960a5485382df040603cc03c41259cca1aac09245ff85be081a2dfc0331abd14665e5930f1c3d0496092840ba7d22f2a092ce6509f236d423e84270096062c2df8599024a171c357928f081609047348e6b2b7e224444690c90fce470c6aa827329b5102e01e93912982457428c8664824b11a423e8125081516fe27383e11c72171c91e418b9cd615dc0c542b79dea0ada281c5770ada3e8a205ce411c8638f4adf86410efe2244477954f1c31062e025842708d200b496a818b243e222c444810b10ca21bc9de83ed08161bbc44f41259c82014c67540778a0631646da80771cc2399c2df81251cca111c2e685730af238b49d38e1e8af318ec1258578824b16fc7338e61024a01da2ebc0750ba71fdcaa2915e824b36d42b9846908fa399422393b7024a16b42e98ce7274e407c71682410c7615e22e9c573278116fe7338db51cc201dc2df85d30bad17ee44588891fda3ef49778ff50626583a2ebce3900a215cc20f8ec325ea2d9cb30888b0306441c2ea85bb1c5a155c26d92a11abd17566aa92a31c45174e6da85cd8ae65a3a2dfc47d036913661eb84690ae6136424341b5836a38e22ddc25702ce4f0a112c0510ae638fc20f8ec316ce0616b3081830309049622394eb276e00d402a8f1f00f60894100812515ce164c0d590bc8b7333e48508e3e80ef01dc732458387ca581c094844f15ad15ee445849f2af2196a2bcc74b007a53ac1fd849f0b5a2e84585455d82ce40ca0c2cd67254639da03bcdb51cc201dc0c28bca8aaf1d2c88f4185adce012c213888d0fce470c0c296e70096) (ReplayFast.packedGroup 6 0x514c932405380a60f7c1f4800f277e1a7473443e987d20f7c007842508d2398c733945311e63ecc4528003028217ea1f4c00f07be4efc0298e6907d2102634e8e6687d311a41eb88f32daa18ec8d2957f11150f7e31780539c3e003c5f48053001e23cc44587ed255a36d45e5912519e1014e70f8e61001e23cc4458fed0fda11a41eb91cb048a4f3c734925f24c6022c0138d5f1c7205047b2901907be4644733400f801e014c62c43cb89d60f821afcfbb2099014e029835f083e504a1c0ccf500ea2f3a1bcc5af19e50d7e71c835f00a639941c083790d460e1e9158e6887033994029829f2b8e5c921bccbcb236a399a1afc0531cca571c1af862f081258b21afc4270c5d0c5603a8cf082e305c41e19042858b15c45b240539c3e003c62c805308d2107c01895da85434c6ca82405380a6387a06ec8cd1d0d014e0298e3881071fb47f691ca80a7399407580831cd2014c06e426f8ae6052ca8140dd88d2399c8da8bcb084e00a4aed40539cca014c06e8cf1179608de01c844700aa3eac314807c81bb18e4129846900a2246413c96530ff21ffca008ded0fda425c06090c9090e022cab48727055650cc3cf86e901b908ce3a58be321bd020e70f80eb010608cc71c402180423e02119ce6504661a5c11b8039088e4edc1fc85c90b862dba11bcbcb00a6399a119c469046605148da8db51cc2529c73342339796014c28c4083810633c20a2c039088e568a04dc63b07964122029c469084e00a402940839cca020c04d8e39236a399c0a28e1e8137020c0078c83001e46d465793b7001e026c637408381d6020c11986971c4908ce5e0824d2e49020e075814501061a5c5e942258ae2121c44596992c0a07e62d682c4836b13bc79c93b6810700a4213846927de020c7d9888905424cca0a2c4690b8103ae0078c5880ef5a84627405384a63eca007c0eb08fa07e43fb8145036a003c112805323761472029c053080202140fc8145276601da112c00f00a6100404281f9028a01dc3fb8051267e4ecc60b400f844a003c07581f9094606d434e8cf8844b100404281f9028a01dc2128db500a2598407581b50d3a08da029c05303f305a400741b5a852021423484010fee051403b80532af656345da4053880202140a2807703f206d4075800f08fa33ac25180531c8106d6112800e828b03ac00781f9285204968828013261a13b48a940eb824a10940078085080203ac695807681d70494213904b084a03aa092c00f27d208cc0da9429010a1004092831511ba36d403b8d5517824ecc9018e94824b08cc0da800f02d250a4042847d080200f481a8db504de193cab181251d0e180409084531aaa05145e0810b161109be0da8e2508fa10040078233010a40d403b8601248a16b46da8169298209040da86ed11e63d0c5ef4233801e4fa400784ed091e07e40da826f08fa18fc11986ed1b6908ce13781b511ba340a0dac00f27d207e40da826f001e05a42769429010a11f4200823306be01dc30086c70ec614ac2968563093e122444687e706f219d4a57802706862fba1bcc4690b7e4ba21afc8dd19e10d260b484ed119a14ac33490c3245108ce0fc808508fa100418a88dd046601da0dac00f27d207e4137800f09da11f4200831511ba123c11981b4862b33c4137c35f1c3d08de00786211ced089627696d5030604e4009922483f3488c007c0850802003c2128077017e107c71c418d89ba1594a0793dc813701442d684692131003e730818d0136003ca14808508d210040fc8db500ee49f4445886504da01d411b41f991ba33ac9a38cc4831b026c007818d285211a423e81f904de16e4ad38db524fa222c4488fed10ca4324136915f069209041128507267e45e40048fe11aa909be0fc942908fa193c479888b10ca09b446e9211038a36d426c8e3c84db1a2c67541f9a85211a40fc88dd1b6a49f411bc2370a2a3b0c5e24237976a496c6ac41f999d64ecc5d6418d810a100403b88dd001e33c204dc09b01d600f40079429031a36d40fc8237261e01d467c4237a852483c6b3851517a507e62349429001e03ac04d818d1b6a49f444591070ae600f423e81f9046e09b4908915f0fee050413786010802164c33683ff093e593c8b285f715e239e2137c60108fa1b0a136d429031a36d4234927d03f208dc44888ef19ce55d467d423799e2457c3fb83492a8907e62349429031a36d493e889111de07e411b8bc12aea2f5211bc7dd0a2a35a20fcc469285206346da927d1116441c01e81f917a62ed4231848f028e2f3c27a84f722ca481489541f988d250a40c68db524fa2244864888b220e15cc28a8d671aaa1b94247864309ea13dc902826f05f609746ab418d91ba569c6628cf9175a45d465a8ce6813703ac479888b212e003c05f8db50ae6441c2ab809b02134e9c716409b8c9e026c2eb8cf08137100405f8db50136180423e81f91781026e479888d0fce222c7f6846907ae4a443768215181a01c42ee8003021204340c69271245a09b427084df0b66026a075c085080201dc05fc15b2065003e0428401001e36d403b80bf046e03ac18a8e7081d7014499f942901d608967208ec31ad103ae028933f08d249f4445886500a25984a14822508c603ac8bc8e3c846f08dc05f80850802003c03b8db5285239c46b083791cda118c7398feb2406)) (q (ReplayFast.packedGroup 6 0x8c117825d16ee190c244888b04da2fcc34c8239150109b643291071aaa45e470c85b305f5063634b85dd031a39240118bc71cca10c4715869d1c360d545f9827f0d3239420c6c463031908e62b885731b81063634b802304da0a1c5d68bcd179e15945e1854723b6136c34e8bc127ba222c883818d0a9a407c5da8377178906369ee88891f7a2244864888b1fda11ac120827127c20aac004823906460c940c64287804609b45e180230a8e2f345e791db27ba222c883828711ba2eec0a69165093e481c9c8428780462f34732854727ba222c43291db178a10ac8bc84f5176909b634b826d0a8e407c2a38e650862008c120825b050e38bc710967b1cda11ac2fd8db711ba33cc02294268bf70e742b690f8850f151c12d82870482387c2fd93dd1cc517ee5f9889121920aa413886990e010ab61388cf4850f151c46e82ad04b6399470f8bf3050d0ab62b290d2850f09042fd828684db3994011869d04da38ec7178e212cf639b42359509112243241218699055a39d2136c6e10a8e1a74732843123b6136c385854d04d91c2e37080230d3a08bc73291db09b61c343858bf30e1e38a41218a728e1f10c4016870f0aca398a387d0a5094a355c34c824304fe35aa385ce191c461594385470d8a8e476c01184f48dc3008c34e8e6504821b8471d8e212cf639b401693f508d633cc2fd95088dc31b8434e8e650862476c26d870d04db1c3c01687110aca4af4385888b27ea219413647119c464fd467a470f9ab23864675802b27e91c2e743870b1aa91c36a1485468e03339c674870119f91c2e0a992fc8e032fcc15646fd8a8e00f4a5746fb9b52042c70046e582164e0a1f4c3e925790cf666d833c8dc3476c34b802308aa4e04182890889eb058427a45f3a1aa159463844f580c217cc27a84f3016a00ec8d990f3040a2e922f9c5f32319151e2a38e5286270c4c600431f951e2a4418f8a928ceb115453d465388d6398a2fdc89121925544154454780462f2c62c85dd1c8e1a742a386971cca33c49f88e1e8a8f1a5c7328547259e09ac8058e1e8a8f091470f4545808a10b401491a91f6e464a27dc4c50a89070602281c080471a1427d802285af29a416b44fba5ae015427d4511805e356a27dd1150152476c182935725c2106a20ad2d70ce9008e0118e52839359cc0f84023804633c2032c5731a5d008e34296f50d0a4b5c32986e50c8601949c384db261e016c23186e103923e540c4856d00464dc420e8415098a151a011c6e500ca118c34292d70ca607247ca856d1d7a190c9c38035261e016c01188891f7a22cc28841c98d0a194c96b84631f021b942b9868500ca4c3c27d865325ae3af4370805b031217eca45841d27f6524440a88a90392513c3458d788bf717ec44446e1a5ae3a9a329c6e508de13ec342864300ca4e1c01a930f00b6008c75e84632a1222247de88b30ca639b42b685108ca713ec372846f00ca1a14321938709b63af42319509111210ac2b985fb1dae053432986991cf517ee372857311663ef403284631d7a1a143219387006a4c3c02d80230a23164c28844fb8d0a019427d86e11a1913ee34296f509f5151e2a388b9100217ea27dc0651d7a008c34280650df61b84321938709b6016c23184fb083a10542628e3d08de151c45a888f283e38ea27dc06508c6008c34286fb0dc24c3c37e8893103638ec71e8e2909f638622a3c46f031215b42a346fda9165234783451188de136c321818926a61524135877d0d321a5430583cd165a04cc28846e1806a1b8421d94248dc3190c9c3930f25ae016ca47843b092a1b8420a46fb8c864e1c6d89207297d019634296f519e2019437286851cc24b5c62c8b730df310ac73246ed806e16fa032c0651c711a2e01b868a80cb1a1496b843b00ca1a748ad8fdb20ed1b960118db48d1708142df45fb84e24d4a27dc5730bf50dee2bb856d1e810d5670d82431c55041662a82491c5503fe01b80ff0209065e9988c091dd9008e01180350fee05041bd8d2b0c861a1496b93870d16136c34c8e531cca38e42158e611c5a33c41aa8e6a8047394c34296f50045064e6aa824f1aad008e27d86850dca1bb496b802302ba00dc08b94032bc6532405a91b3032e064c163914f14d20ba227dcc590d0a1b9467892d71c721a742378e651c3e38b412784fa8047399421580228ddb1b9471c46e9860a106a372c6e52dea1a12372c68b0d091b8603290411aee08b417084d28d9f159426e8de127b91a2ea5f948f0876016c20a85c5057e3b2c1e846898bba3c5a342c5dd1c8d19d621d915b20ee01947ed466988d611bc68c43e99116441c1f446538e8e503c95a464b89da123a1d8c3b101c518fe27683fb07ee004c29192288c6700bc6ae4631a2fe4f3a310c19505e50f0e1e181e08c1b10848c045fb831207222eec00f1ca5175e1178a728bab14745ce45bf816a00922d9d20707c116be1178a788ac30234780452d8a5a2f222a6c03b012514b65f98e1c8a3b2fcc6274519ac9e4e42284c23527a1141e7fc823289df164c53244e384a6229226cc2491f6512d612291ce8933052424c44a38296050c6d54499828635ea227d5f70151109e12284fa884b12d48f743e98aca14221efc6470c6503ae320954e80a71264268400f81d6003c0298029181a1f7473483df0d3a387a1efc053001e) (q (ReplayFast.packedGroup 6 0x3c033860125ae1a7cb0888690f15140623780311cce094c28048aba9a634da283cfc30fda222c73494d31cc9138e0aa874b285e138c28348a7a2763b6c1298c7689c700c493393ab07ce138a280c50125ed228e1288e5a914300dc08b96d88d931b2401186c68f9f1fcc3e787ea902707140118812913f3d5c89f8d228e7b1cf472d460589ba11d4028825302aa3fec045880d0fe61fac29b90b310de103cad0860526e51406b03850124cd227631980871caa05446ae445d88de003c2b893df1ab50d169f6891885ef0bdc1a2845d281e120244dc5711081223e01c800f191e0f7444795a3192d223e007822508de308a442c863218e127c3f993d7216616b48a44883aa925a82434c0310d95219e9d4908c90c705443a190c704561fc422e960c90c313747eb88d92b111d3e3a78d9690bf32cc01191b11a723ab43dc8f9290bb008c00788511e59216ea1f8e6490b310ac69948539e0610ac7c5485188da12d2426c00f23623452423c253001e3b3cb5993288a13094c1ea8fc30fe61fac3f887ed21663fdc44585091b4a3b740a884a5046521160cc88aa9087003c797450f8e5a345a0fcc74b285e055486f87f30fe2116c22e90b31fee138c28795a1083a07e20fbc1f71e6d1f7e8bb8f2082bb0f042c3819902ba079a1b9c5b506e51c462da87108677045c3ef424f84f2093c3fc87ff212e4324994833b05551d4e7af8e9d1e32349423a87529083003c792483f8aca137420f92fa907b003c64b483b801e393a1bac43b291e52fc2e58375097917de9fc85f72c9e0ffa41bc05508825482411c7b91e05208623795f2903f1ee4697481d88d6159440ad3df1abd204e20e95bd18111ee613c847b0c82091404188ff0ff21ee2408ce7b1ad644f473a480f9116534a1b4d31929a50b4e1698368901b2e9c045480b8fb23a6a3fac2810b350d7e0b68117180d07ee0078c6a816705bc08b80b5016652cc97981fb1be23d6c1af47e1a6823a9a3efc16f03d51f766e18bdb021635ba3ecc00f1d2d1ea623587a88fab10b46f947d3821635fa39ac73511151f4620e85d924691f3e86488ef1f7a07da3e6c25324bd1f2e1298c528f8b00b442342bb8ada0aea3e1c5632d1d1f060e28cf08f7f003c67647bda1322364004953a85770aec9e847b980023fa23dbd68f1a151ece38b92d71a211ebe2158f788f5353f4b2f4795a60222b48bc4791801e31fa389c7131231070623c81c08ca31fac3f896191fee1944a49478b801e3caa3c2cf89086230520e0c02903811e0e0078e468f035a3c68a4775801e15947924773801e32323b5d1fd2cf90cf619e92bc86eb124c1ba4765848a508226bc4dd0c764464005961881cf126caca80e68167135c17080b285df00e4a75964f05dd173e36a85ce8ea71d4c64e474f8e9e30da3b0c3d708e213748894415a91e52fc20a83f08ebf3bd46f7475d8d1e106a3acd3371ea5080682b82012ae51d4e2e08d248e9f1d3c66647519a4607dc7ab474f88f217023a6c56321051cf61298c568e6f129443491788e6b0024afe472f9a6211bc2e08caa8e5b11bc2e0472b801e324468c8eeb04a600c4b1395f08e4b10e42f6933b22651c861e882be86ff22441bf88888e3f09e4ad94717806a1104913437f9896432447796b283ef094c31c827908f65b6c8048fe9122e24645c394330cfa07dc9ea804d06fe1f62389c801110d1c4601882532afa4eb2387c25110a6238c30c910c8a0314043ed470d80361c2eaa98b5c8e0352fc1f8948e8dfb17bc85d46e784e6091404191348dcb052437246e3805a1b8a372c03105391b8e21694e08d035a2c3c8873507c113ee030877f08d615ac44484fb0d0222cc13585d91f4e4cac20d43818702388a370c08311cd13ee030856b08ee1dfc44888890d0223bc45985d91df2106c22e84fa8683003c71a433786820cdc3d9469d885a428a34cc08311151a5eb5f90fa8d13008c7344669808a0a049a8466591be0f82325c1d31b0d06d627881b4824b056c09245e188e61782086c6e70219190e2818e168bf711a433442f18de60bc21e9c3e30d4a1a341e980aa8bbb16d440e45a1848e550a109c6e304250436086883c88cb1194332459b8856590a2cbc0232335006e21c801a83f701640fd43f187e25b5a2bac5a127f915a6a338dd88abf581c71c454da742157a2a3c1db010113d69398db486ef3b5c76986cf1d910d560d095a8832f065c6048ee48673226c6ea432d8fea0ebca1e87af16090c861908ed286570cac196431f850e0c7a161d4e3058651ec5654331951249ec543432787260a4a190c3211db10c8e36c84d2864310ac75c42fb875e538a143c287064e4dd2143cab906622afa13fcabb157a0c9419a8ab8831b063464e8153186d06360aa814f1b29051e0a38b4b06722dec1938b7c828f0e541908b4a8047063434496f50d2e008c0c68c0304fe39940c685470d32397c5bb8d5d1caa476c26d911d1b66051c2ba92fd0dfa38da13fc18d23b613cc72b827f19de11e4022869d1c3a3b4c011852d0486509a13fc18d0a8e476c2798e571caa1a7446e8db30ad21a642cd426d808a11e499e90a9013d08e627683e0831b192c34b80231796151c0c6911d0d3a399434c8b77004610c411c967b1ac239d46db85770dca122211cc4630a8e063434c911d0b2e08e473284310d3a) (ReplayFast.packedGroup 6 0x15c36480af1762003cb518f2b0e5e1dd4007878083f3495c1da41f78ece141a0eccfd7031b1faca2141158c6618c2050c4ed2339015e892805700e6028408a4073815e46d496b8072822b02bc02b81150d8605561ba808ba97e171408b808b1aed0456057815500af015c3ec80571d3501ce05786c300e635dc08a818d0c3652fa0c6c43b00b61064718948e82ab008c96b959e814302bc21d8fab291e0fc4057948f095612c492b924e81173eb487240738c5252fa02bc0af082a02bc0aa91b5088e01cc3628e5300ae022c6958dd31f56319c2d68501001e34746658d1f1846053c58b408b815e055403991b50d8a394c02b8ac106dd015e3cd8447236a003c02b8d2b1f56229c2d68e4d0116003c64b80a123f5022eb6d8e4e80af003c8da84470072022c81990311ec253ac1c781410c521724312849f07a202042a380570ef207643eb878d071a09fc1bb408b801e229c3c58ec7001e323400781f9084e3cdc0fb80010116093c7f44073815e05548da84470d3e0634039845d044a34ac7d58c670a0216b434f80af236a003c68e8c2304663482112d1b50eee140422391b5044a40cc7b08d350c52210c3c380810a8e226c1cf81d917091176039818d02aa02bc8188dd306df1404112d1b5184e003c68e81f91a2d01ce0c681550d3e02bc8da8073088e003c1b782251a56229c7638fab0b5a34ac3b9800f1ca23cac119c00f0e8a197447191230f9a356a112c0af236a01cc34f836f001e111c1198edf1db62c846b98ec927be08946a58c7684671a7c05791b5001e08cc7958447236a094456084e286df003c22391b52062374c453836f088e374c8da9031001e229c271845d1e963cd49dc909f285d11762238dd3236a40c400788a70e5a138a119c00f1e4a07e4795418d9a4602bc0aa8447236a14240c68d2b1f5616b464d8c671da61a7c72d863301121fcc85985290cb906360aa818d0d3e02bc8da8ac1015e46d422e8c9c831b02bc2848ed3031a055422391b500720914119450982aa142476980af20621a7c653839f236a328c6e9870f193914260578155236a374c1228ed30d3e1422119c08b0fe23fdc3f990b31e9e08cc7aa4509a5262d247a78f551ffa3d42280c00f1a0905563c185010d861b240aa87630a0f16346a441559a4614042838f4f1da605543dc87de8a03140428495a70ee506360a09033031914262808507ab4e326a280c02300e61b2405782450a02003c28381d50f163b1c0078509029e1cb466545098b1a022c45287f3083a42cc7d585ad22061972283c00f0a0e34143968eda8a0f003c795800f03f2143a280c6c9015e14040ea80231eaa3b4c12280850a0e053c5d8874e8a0f163404587f32166440cac44501804602143a98ed30d9214047a98d231e2e2ec43028f508a03008c7aa423382aa5684878823289c7003c64c888f1929117676988a30eee328c134874b15450e6e3e787cc86df3b2476f82251db502be0578e1e824711ac7c240eb88d62082057c0af1a5603ac629912501d633ac07581231046008c780872d19d5048e71b80eb8d0a02bc695812301d63162091c05b2362071496788371212008c90d86c92b7616343b1841b09a60c14249852481d71174018806709c61404300836f0d564f3c3f987ed11de222c1cd8cfb19fa11b4373812301d50e6e01893cf0fd63ef43f990c9048a11bc138913f0eca4f8415594331d0a013c026839b2add0dbe28084e308ba00c434280af1a5641b413186c501121fcc859882906de141c2dc8cfb19d255a4373832525b1141e018913f2d3a3a021b7c58d088205dc9b283c10ece56749fd8493169e0dbc30f85eb0e0e3a4c3eb450189c611740188245279e1fb44458e650856534caf88cfa89c711740188685015e34ac01192d720da3994b67842b2be233e222ec68500b602bc122845d038a20dc48480230d9256ec2c687631026106c182952888bb1a1444f80310802008c72d95b708fd0b2612987da815f569c89280ae846b11bc9ee84dd20a22222057c0af190602bc6868235015e208a11ac0af1a1a02bc0118e530e5a3c02057c0af195208d405782c8884f3cd49d681f78fd63ef43f988ef219207dc79a4235846a00c4729800f015e008c96b8d172d3a3cd211ac0af046a0b2640f8f7c846b02bc72980230a0d02be62c8427015e1aac7298501046a15c41648cc5094a0b3a164c46f102908d62808e5310be2042057c4271ca600c41ea80af05924b5c69a8d3704a6022423687f30fd64bdc8598234859302bc3df8e52815f394c23784270a0202bc96b84410d8a11741e08d5f27be46e497685630aca16b425d84e32b3a4fec26684cf0c3e17c42f587550fae1e243c686dd05d20b2438444e39f0a1f3c7c1445d8a12399a057c031001e58ec22e8fc316ca1fcc3f587ef0ac6159485990c911de43f4728869f0c460544252872b09c6211c42280af2961138e007963b09c63932423c8471db51cae007872b1e79188e0078d5a884f394c28086230046109c42c9181199d109e2378427227e3e2a311ce53116a394c28086232d9e10acb154623806222b2280c5011cc1141e7bd96cf1cc9140662c8e53001e14042838e471142110431193fa8a0f008c12285068a03394c28086c30f06228422095c327f5140672988690a0222d669996cf1a6922b6b4e8f8890d3)))) (q (q (ReplayFast.packedGroup 6 0x107423684f90be6120c445910700c2011c63080e5093e12dc257850b234e196a072c03f21821694382966301c9011e17082df2a390036006855d0f0600340bc804708da02fc66f8573283e222c88390970aae341a023c0bf2852337c69a96551a0e34cc0238cce82f300343c1867303ee079421c8f6129d617242e181f902f2193c27c83d1097a193424a938683f307dc05f843929d6127c7b085ad09f207e421c8f610b8653ac3278673102e482cab541f98c7213e42f993d12532222c1209097298219540a0874b0d9e3b5a0f2c00d0aba1e0c00681f703ca11b40fc822883cb407c81882410c9e13e411a841d03c908d6960888b212e178a119c0e11c1507de0fb96551ccd07de05f846d22ea1e1411981f724f908ce0708e10845303846fc411d895e1272006c00d18b1026e8c690e8801b0034678802908da1904140826711fd00363c1809b023a0034613846d03f23122006c4010019047608e8c27046a1abc657411d813611b4014811d04de337a08ec11d0449026e3c184010452026c0068232846b225402296b6801b11b41268be10019026e11487830c02100462c800d8c7211b4014824d2ba243841ee87f30fd61fb43a48741216623bc414888b090e4f7404d800d07b60f6411d823f10aa220413e8923119e1ca42f3867a845304741148233995a038461342298c8204742368e6704b2089469984311e62222c44687ed0fce4bb40148cc52526436c01f8cf50542002c0368107215a127c86883e90c8a1714920422588da19a47de8e6511123cc210bd161195507ee0d080a7003206ac279889917ae24ac36c835483f3507c0fbc8891f7a19a20f2d12d1ec107368d385b2821339a408494090f0506d60858d8683475024007847d03c906663f6888b257a39e20c2c46b0aca533a084ce3919e239a423e80231cce042408a81558d463992084cc59017e04240cc93a708fa003c0aa8db5036a01140c294291b1d06160118edb1b1a053458d849f096e12bc90083ef1e7905560aa81cd2852354a0aac155030a50a46d2418588fa008c0d1847d00460114218818524fd05560aa942919a9066623e81991b6a145479681e580463caa0dacd1f004634720ccc199036a37f40e6c47d004637ea0dac02b007a11f42b9810b271e10c40da8f8b1fba3e3a0dac0230347054c7c441999a6e055623e80231a69054e21c8f610b8653ac8998725002e0afa084d3a7034611a4237846b0212054c0da814d02aa17ec0cc8cca836b338c6618ce1163612bc25b83ee82ab092c3a585730af2055421c8d3d19a60666279855082a711ac23784691a2a337c0a9824b0e9615cc2bc81550872066469e41a382121d2c1258db50d9a05342bc841d09ea15ec93e4199aad606646fe96971bf106660158573021615e420e8439271e34ca0adc15b03324c24887419da42a04fa0c8d47d24ea54520aecbe11dfd044618b811082ab10c417b40498c72437a023c10b0ae6054cb4284311112223444987e71036470c0388fcb039a002c0248047042e0e5c8f98190828b09345f04115849a11bc5f040e1a2da4a04b6240b38e760f82045c055056e1d7c03c407388824fec02d868a80af02bc02b808b236a111c03980b31f5617242e180e10d8a04543ec80af00ae022c03980b3236a111c7d585c90b8603843628e9b022b111c7d585c300720fe42558155028a3d940bb91b52d4604542fd800f033a0574611968f192905760ae8e4c833b158ca83415d8a224bda0aac1770eb63c8a08ad6a318ae04548da8f54822b111c7b28633236a5a8c39e8fab0b5a558404440e1976e0ed2059c08b00e602bc02b96a301c202cc0fd8c6c816703840458073015e015cb518773015e022c02b80e1016646c48da96a31946327461282470c760454653912711b2400c1898c46822b015c0ae80b281c3038408a808b00e61f6208ace1d01c302cc0458073015e46d411280e1011601cc78b40e1815e022c8da80b32362111c02b96a30e7a03840aa811501c302cc070805702de045c057808b088e46d401c86c50782161c0f2819d034608a4997855325e5038604580b300ae05bc08b80af088e00e40da81f70b9218a42a980e1095e1b420fbc0af276e022a0aac15d02a902ce057808b236a01cc11b81f701661f643df8841001e1e2c725800f046a393a059c08b00e607dc0578237236a015cb5180b318da328c6458c9d193e309465283d709ba1c4a059c0af011608dc70e80af011646d40fb80731c8a02cc691889d0fd6555c3f58fbd0fe623bc86487511ee102ce057808b00ae01cc22380b283ef022c039878301161a7c057814500e646d402b96a303ee022c34f80af028a01cc22391b50c02015c74d96a30e7a02cc0aa811508fd07de6538c6d1946322c64e8c9f184a1d0c1eb847510c105566668d291a4a2214696408b815e015cb5186c91ca6055404581f90ee5022e04581551ca602bc02b96a30ee60dd405780572d46394c0aa959f0ee5022e05781f72b3e008c04541f79ca602bc02b96a30ee6055672980570d9202bc0aa81f703f21f620fbc0af046605540fb86c31ca60dd43ec423382aa02bc0fb86c31ca6022c3ec41558d92015c0578e53001e05540fc8e4682ab07dc36180af02aa394c0fb86c310b62172112c78b0e5a21320fbc0af00ae1b2401181f72b3e202c8928e530046) (ReplayFast.packedGroup 6 0x2f2a010caef013d006e0858d5e801b006c00680211c7102b601d95b08043488c730401b8042003c773801b28120452010c01b022a3164006815d00420a340a28db5051a003c42082d7015a060c79382ed1b0d02b627682d7001e02b400c8011008604e46c394dd248646120a2c00f03523c9423e80ad00224c7c1fc83ff0c4e114a010c01b0626006c08a800d18b2057417082f50ca60a347d3818312220b5c0a2847d1bf200841148da085eb24442f986d71a4e1222170c28d049f06a47d3415d88fa50243518453200e004414786a3281221041fc83fb096212ac82b8ddf05c1045608a8d0d0036316408a847d00463c04351824d08de05720dcc63b049a49a208ac01b001a316423e8023022a06e469a86a3047e00a466f95d10fda222cadf86a71a7106e623e86a3022a0bd401181b90f0a093c6fd41b988de1a8c0a2804508de06e420e8f651bf23684b4990bf02863e043f691551116060ca9191291f1906e66fc824d0371045608a831388fa05560118e66822b1a8c17a831302aa04541268be108d634c2189c58102aa10c423e802319e200a423795f1280e0efc5a842f588fa008c7bd86d700520934af88d2e85c30a447f8828d233a1a5435383b885af12cc27681652972474211bd55518f1010603084e7099a0f84322868f1f4e153c11b840502561094020940a857f115415bd3b5246a4e0417082df2331006e00d8e38846b10c4127421b808a11b401492c1236e22240838fbd23b2078a07ad0cf0c82578200dc78301ea0034730801b0436316473395df046a048c15b86b30c8508d62368235056f11f405080290d66166495481412a05028694380a0854311b47d0421b84360a8414e8f8f056e0afc7c48b9f1b450afe273919d29ee406215bd3a11b790a8614e8cae846f139c11b429d89ce4674943864509ce018496789090d1e106c11bc4cd0a9e115c3b4852484371c341509005195e1ae47c780291bf6368c7c881430539006e730801b18b20b5c10d82bf049a36fc87d87ed11160754a468e788437193c9da890905c20adc10d824d1cf211ac11b421ba702107422f821a85db15b411442d7a74239a415fc64f08fa11b40c7924917c237e215bc3051909006e32782a10036467431b8439246a176415b8e690052193c23e846d031e492487090fb0fe61fb4477888b0cf64f443cf86b91bfd0ade658847d031e3122150c439246a17ac00d919d27024e849da82e1064619320fdc7f30fda23bc44595b30fa24b0207ac78319e2003407a81fb1cc239a427382250e16399a127c1b3269908fe2188d32846f2f847c540f5801a03d40fdccf1070e31620eac4311f1503d60ea8e6701ea1abc075847d03f608fc0a08c59005208da11fc76f04b21acc2cc824e83f71dbc12c83bf169e536418c84b10956481460240f58d5e07ec12c80eb08fa1b5c242888b11121fb47de901b028208fc2c985f30d6651dc57b82a101ea048452d86fb0efe128c70340f595ee00fc05a964d075e573c1d9835706962c7c06f80f528f10a867cd8e09294634ea11fc47d0d662d241df86b3047d07ee6148cb901c232da0eace6718b2398435781d503f608d6359823483f707ec25982b283ab1abc01480eb08fa057c27691af03aa158c5cd92ab1a9212ac3ab92050c7e107426c41d583aa07ee01480eb2a06121c44587ed21f658f40fd963e84fb0cdc7164267a34e19c2127d4050a5508fe075847d0dae1644697804516e24e5a11bd01b2a061fb44458f31004108d63b68dc10ad636e2103c4b32b8907ee0148b65044a03520f8c389040907be0308909259e3c7498e81a5025617fa0bcd4b103f5040627d81b681cf07c42d28518811f018417a82d7007a0584047817903de039c1708101096e0d34a9f41f9a03e40bc13041e5ab76106a084d21b00c20a5416f8209021104ce01e8133025604bc012919d0ba2197c20d903f272104ce01e94af011e07e433180250266467209bc03d295e058409b419b80c24b3c484931d03363c74add82df0213106c24d820681cb188417a82032ab500360068e1e80932364824400d979638e40848783001a01245af901e809338e4084800d0f06039402440b38e7202ca0c2d0870f0503963c1800d210e1e0c00695df01ca11f40c78909030606146fb40e588fa1e0c00695df09f2164c2f9867301ca048452d807f09f211f4aef85f30b260184a8683bb158e24240d28183259e4c7418e86730d5e08d444581e508364b7c35986d32c9e1e5c38a8ae115ee0ea457941e589f217cc23e8593128e11b433984d3060a1b5436c8493233a1e64570863715ee21f41d484fd15e62bd43e3871481cb24240b181a503c90126072847d031e577c02441e580c241e417a81792702106c21c85d0830b4f74448888911de22cc10d84c5030901267168049189107362e581cc81cb03940f24235ad8a36846568df90ae608a6085905e83cb577c27c8897030211f448481a903c9081618d87390cc907e600f85d10dd2101a0fbc3df232e0bb486841e58be613ba0bcc03f03de12bc26940e5807e577c33984f901ca050409b8fdd1db6373c0a68c4c826f41e405a806105ea00fc2e8841b03de12bc26982e5034a119c09b40e580c20bd40728439040a48d2072c061228a018417a867327fe107423695df016a13e42f9848311161fb480d867327fe)) (q (ReplayFast.packedGroup 6 0x20f423e8023008236d435786b3085a0f9423e8cb3195615ac6568191056d035e020847d004600b421680d70d5e1acc17a80e10c86383c2358fb30dc64ba4a8182490b5a127c0a096311ba1038623e80230082035c35786b305ea10b423e83e50b3211549c092c11212222c18295d281af0104357847d07ca312401182be8083035c21680e129860104007847d004658bc07593790d3a222c12095e5020903ae0078bfc81c3003c646804188fa008c1f286af0081035e273847d0046035c6da8ecd22621604a7f81ab21121494145939d0531035e9d08db4818700340708e66802f33c400b80c301a6003406b9027085a00b4075810b2c8e4e3c3f2856310ca0fac24f939481d7011421696611ac5035e06180d3001a36d41f290310249005e678800d01a6030c00b80eb04b64a946da81692186443c0c19283270a158c08583492ad6188a00bc00d01a6030c06b818f04ae03ac7348161002e139c016842d02f618542b1857f271e12b4083918b28be038a0c7c00d01a6030c07580d3001a4a940b0cdb50036036206bc0d71ccd03ae94b930d02ea40f42c080951e46127c120873f277a21ac43290b301d6058467d956919f105860ba8f23207a131c16b81dc81d700b423787d48187034c006842d08fa058462c8fc72826008c075818f018606640d18ce3291a15b444590a30fda090497380fb02921dbc68441a3885a3f1ca09819908fa008c075802d29a6222c448900d25d21fb445b8241093e4b9c35980fb0ede068c0e988f9198d074e6728cd70efe0cda0d9c4550b322b520d1c56d065d066623e802301d610b46708d3f29a6222c80687ed04824b9c07d81490ede3b5a061c47d004600b42168045047a4004a72818307d61acc0cc966109da446c0d186431aa6030c9cb41a3885a11f4a69888b0b32574a0ccc47d004606647078fa3036656fa0ccc601046a08ca0c7c47d085a3f1c01180eb031e40342428241111622443f680fb116e4b9c67a8fc708fa008c69b8fc70d661dbc69c856b0efe09f20c7c42d2826063c23e8fc7004603ac11e9001238a18041f284551cd21514120860108fa008c016842d07aa535ca698199111622243e2858d01f6184483a9461172214fc33b9618831f10b4a09818f1f8d06662a28241085a534c44580fb2ba6146c10d418f8c0211f401183e508aa3e142a282410c0200b421694d729a6222c3e286b301f61844a308ada82c3034c006802d085a11f462c8fc72826008ca618161031e06646718d410aee45ac8528cd5093e0aca0ccc42d09ce11b4a69900d11160904ae980fb0cc213020c7c47d0046139c2c095d3111622aa0b0c42d28263f1c23e802308de08f4b0a40f1804632c2070d11118b1035e236842d258222247de802d279201143e280d92592400407682f9050a0a0c7e640d381e20c4c0d18313001e0384078800d085a11f40c78317044a034c6da85e903a649f444480d7241e00ec17696891b15035e00780d71e91034e069825b012a2424967828907ca11f417040d3862e063c21682a102c2034c18c416187ca0582069c19903a649f40698dac82c34b3c144806102c2543206bc00f01ae3cf218bc00f062e3922191c167278d0c5e967828912120f9423e8e7104b60254170c12f07c21abc2d39500831f10b41f2847d062e063c17043199b5e201c70a418fa7424a340c7844d09760044568920f0ac10c5e0078e491ce64b3c144826b07ca0f5423e846d1ef61abca8086410bb2169c42583e0862703c40068313085a502423e86a30c9e160a189c0e122f6003407080f1044a398421683e5062620ec03092cf2a1a0a240b081c99ad2201c6df416180c200ec0b080b50bf207242df4313a5820eb471642ed801e36d40e98d8e85c3003c21694a1035224243258db4844b038446e80f0831f4a3400894ff051606840b681190df903c667880f1031e0c4a0cccd5129ea38320c7c00d1cc203840cc818f085a357c7ae8db4831f0034070846f005a4f240ad802d085a063c7314199a0620664237802d27920114216834f031e36e20ccc46f005a10b49518183270a400408387f9248e0d1a078c0f119e104e60e98cce81e300340708e6101e204e421681991bfa074c6d24139844a00340708e6101e210b40cc81392056223413dd48b1b6904e6300802d085a45e409c8d42833350a4070418f84f64af2078c0f11cd211bc016842d07aa4b04aa592e90dc6222c27e90970bba55a2070c47d001a038462c842d00463f1a09cc27b29150386070818f001a10b462c8e6105c20bb409c883b210e06640a58dbe83330664973430fa16e36fa17ac3e508fa0afa176c139085a11b494f8db482731e0c357813885c30b84730413987ca11f409c42e19f1e10b4236929f1bf6003caef8f2a856f115464693a1056d03860708e688187030c49440e188da0034016842d07aa3164a0994d311164ba43f692e701c213fc8cf40e1885a504c0708d2e831f00348888773001a0b848888cb108fa063caef8c3c85c300348888c2d196200b421683d50c724b0462d8c1d29c24ba444585dd212e21f427e865885af104c3248175207a16047919219098e1334187429d899a4862114d4ad1ec9057601e8fdd25d50516866843900220fe498f8724801b003470f4041aa0211542e88041270104e69d082be822b1c3414e400d801a) (q (ReplayFast.packedGroup 6 0x3432084c0d90f06005c00680050c9e00f421c83fb0b92170c1fc829f03f203c61e884bd0c9a12541f040ed8f06001400b800d01b2042407688250fe642cc129802908fa39a439290ed028a16b432b845b25ee1a7c5a440ed81da03c2084c017001a03b400280d901e2094c7348109219a004421c841307f618dc935410984a600a4084869f1cc20b1473541099a5e1b2c34f8d3881e3005c0068005104a1fac7de90ff19e103b607680d9122239a2076c00500c2005c006882523da07ea002c0050f05035627983e081431a3c1f04005800a2f2a023c6e10221005610a8186800b399c23e8017001a0a7c002804700460a5c06c801517e6028200ac29f08fa008c14b860108723f742e38b5d002a5b94258907b0dba469c3ab86ab0ce209046788271008a2aacb4f806901a9011e23e802301b2011cb2a803d295e00147328017001a38b47348cf101cf090cb6840d5955e294c2de80db21ce230c55391dd156501be1398d36808f0014023806f002e003423e802317e60a7c14b80a1845e29d41388cf080df005c006847d00461aac6da8e6b18b239844198e68808f11f400b800d053e0014011829701b2011c5f9822f14ea01bc9ec8a7905460284076817b28460752050c0f1184d01be14f829714ea097c539827301a9011e73f8b5d093e1aac7358c591cc2357c2b882ce800b0014733400b853e41b41318bf30bad001606c8115000a11f4011800b008e02849c84047807a59545d181692321002e7309655002e003414f822f17e611f401184f90016164c2f9806f008e04840c78b0e808f11f40119655007a2e8c20e80612582224447795d90836126c01280e7008e0b9c171820302664782037c00b2caa04da005c03d0335001608a80d9023a001400b800d053e08bc5f9847d00460184005818b259e4c74ade8f1d02120b7cb31803f07e6536416683c7149e29f412f820514ee0c7c0628a73032631e2005c47d0046005c006800b00de075414f952517da5a6c65c400b802e0034005806f8142005c006829f00c201bc20d80a908fa008c90d84d309d203942c686c681cb2024292406f845211f400b800d053e4b3c011868f25be404c10486d30b2e0a54aad825f05ba0e0c3b7817705a5002e236829f17da1b5cb4d8c5a800b048c08e811501b2005c006846d09f20a7c1178bf303160394037800b0c8212d4002821680df10c444a881d1f01002e2368bf32582222444687e700de002c25a91f318b9062e23e85930be62a02072c47d0046005c0068061053e0394967411d81b210e423e8017001a0a7c01195bc822b045406c9655002e003408e847d00460a7c730841308ca15fc363411d81b20454b2a8017001a2fcc9d0847d0046062c0ea830f1122432408e82a904d6093a08ed65517e611f401181d527420c3c44687e700e2222c88382412982050408e818f803636fa08ec4f903ee465c08e84b709b648e424f916904cd062e06c8017001a0454967965517e609ac80f846d0482199c5f590f4822b036409181151cc2005c00692cf0316222c0418c58831713e41ef847d0046018414f95d725824f4420e8563246a4e0410484cd052a3734b3294ef07060fdc90693a30fae39aa088c46d022212d20c3c02b2d9505ee01495f101d903c6022889506fa32c2076c029047e14cc69b40d99c72005e5e58187002e10b4b5080f1001e3cac0168017030e4fd40788f8901e205ec0168017030e3e3c9a593bd085a0fb437793f5008a11bc2f687c501b2121410888890bca3ef456c9351200218b413b80ed04262bf209cccdf027234ba0c3c01701e211f414f87c082f72f2c23e8017053e03c40e2914719e1046605380110231044620e91ea81e303c45e5410589ce0f8432283df02ea16048d7829d07f903c6091846d01e210b401692e9093e536400b818b02f503c623e8023020a3df4082818708fa008c0788b77223a0722078c0f1020b061c00b802d085a193c23692c10dc64ba44458891111a23bc3f3818f02222ddc88e86ef07aa35842508db7021609cc0824191853e2fb20c7c18702222ddc216802d08da587c974411182223162082c77b0209061e00b81870317090c71640f1822203c20c3c17b024503c623e80f082f7005c016842d0c9e0f5423692c10dc64ba44458891219223bc377864102f6124443e417b84e63284154860702090586122853282230444091c47d0d11044600b842d10a1041631e887d0cfe19f4393859d22e10406a0980fb101d03ae08882f281c313b40b2818681af504cae9880e81a70da4a09404185364b9a00bce1f01a6005c97180408187581c32e4041802e034c006802d085a11f406180230082035c00780e10bd21acc1bd9379111622443f6886511de22dc1f583ed093e16b407592e7217e05040a4963111f235ca075c00f06f611f40118c91192e32643bf86af1926536463b83a10f6a180c9c940e181ae010423e802301c21acc35780eb0a06048c23e8023085a1a749bc8241111603ec3f6876f25ce116424c40eb885a03ac08086e5036e3b5c44582592bc903ae016842d01d6222ca4694d31f3d03ae3f6886525ce0fac1f681410292127c2d696311dbd038606b81b1008211f421683e50d5e1acc0c581b281af010406b8db501c210b423e80230bd20f94242900d1116090407d876f104d038623e802301ae) (ReplayFast.packedGroup 6 0x27600b847d000a02bc01b81170139030e00b847d000a02bc056800d09ce53e42c081711e8a030c37c80d6818711bc00b80f4815b061c6da407796d20036733800508fa04dc8508cf1000a1e0c00681372bda4b5c1c34073828601cc6af400d815a11f4002805718b201dc06180f31b6a003c08890a1001a4f6c4448115000a11f485083d523e633ca088c00f0221045659e8cfa8223005c0028ceb0e2e38d2079cc59015a03ca061c00d08de02b40028077001e030c9ed88891f7a036492893411c3503660c496f681870014056847d01d900360068e62815b316403b8005006a089c3c14077801a04dc62c8e65015a11acb038077000a11f485081530ada1ea49e08ce6815b399403b847d000a428467a859b055a388a03bce65015a001423e90a1018601dc06c96791a861ea466240d9885600cc9ac902b111a523495e8df5000a00d41998e2c80ef030c056811101b250a42158d6102da01da088c42b017a00cc3ca935920562234a46814d01b34fa400240c3885602b4002829f006a030c76b8333095239b46b191792056223400280670702522c6dc40c3815a03646b19027018639b206cc5b50856001423e90a10066539c67a40ad9cca02b406c8005006a4fac6958d5f1c5a10ac3ca8e6081b339942da842b000a00d49f58ed71a560364056c08f057202b206ccd630e6e39b2047c017000a11f4a8d40778e960cf2006c11508fa01dc00680d9038a00140998145022215cc0ae805b25ae110420b85d90b9a023c69b415d801e173468a41118266051408a847d00ee003406c81c5000a044402d92d70882105c2ec8d2f1efa091c0ae4111801e04440c241458266045423e8077001a03640e293610fb2340c002844100b6105c2ec86010fc24f4444888ef050256ca099c11502a503660028169242211f40028057028a005c0c580d902f6016c22084170bb25a3c3d9808f88da023a06cc005002e3084099846f25ae1f2c24380d91911062e23e800500ae051400b800f1d12016c96b8441082e3a542ec93d1112223bc0e74185ad42345a0bdc00f002e1eda006c115001a01dc37c8e611cca054c2b98e1f2aba12220a9c47d01da0012006c115002e00340c28cea801b005c237800d02a505367018d4f0b6a00cc31d824b1b3104560028c59006a0454113813700ee061c6da818b0d9a39f4002817b000a1d2c0a693110c465be412082f68317001401a82271081061e62c95a70009045609b8c5900ee045473080c3000a05ee2dd8e2c818700140bd96f90e96090400280671cca10ac06190b3112209ec317416d829a350a08ac137000a316401a93eb02da38b40bd8005006a4fac00b847d06be0454225417b8df2581c39b8d5e82db316409b807702da001401a8115012609040bd411580b600d408a417b8f5e581c31d85271b3105b609b80770f5e18720b4c0171df5051600b90ea826f005c71c4115822e05b404ed455078501de04e807701e7001437580f2801b157c00640f38cf2001204bc0171a1901de04e809708fa04740e280f3184e001496b953300ed03ce0078c6b1106308a04ec00527d2001404b811d0ee64b5c62f9533000a01d4613846f29c212140008033013a222204bc115028a316423e809701e60714002803509ce389c41d83e10c6e34dc2378247026e11049fd85eb0c9a108ca18826102fe1f0c2954137802e581c429926e81e7005c7814097812e1bac0024097812e1e0c70f8db501e611f43e040f384f2166c00280351cca11049fd85d902ba0904a184097802e001404b81370e2e11049fd85d902a607cc0798d0d02bb11b413c871f11e223bc30c880111220aac5c381bb090d03ce00b8dd4812f001409b815301e6005c0f9815d1a1a005c002847d04f205a420e832127f6025c2ec882d117e1c7a0b4c46d002e4b04a3f90f5299a224430390c9012e3afa0aec0170ad2077c66c4153802e38620a2c005028a316401a8332828b00149f48cb1000a01d40a28e2d184e092c140815311b208dc35c8cb2828b047400280752a6605a40ae85b5028a30aa0b4cc7d0fea307a0aec24b28fd02767de840b01390516125814482a73ef480195b926a10516140863925821cd49644137802e0d02099c0170f21048e2c09288823b005c6414115800a34ac62c4111883e3c92084c5c11b8503b602b8db4802f03b400280170f064b5c73240ed8f06001400b847d00461804acf4017801e005c72340d987ba0dfa047d56727a1005e3808004801b09c43de8fd0800b2f2c0478017001a0364002864f0015023e3c1808f01da03642728017001a5a84002408f811e0444076c0ed0862005c006808f000a5a8467840ed81b2023c0768017001a0014b508d3281db023c06c80ed008a08fa076c08f083a3d842d680d9047e001400b800d08de4262047c08f022a10c400b800d042a036414f847d045e19d2047c0ed0dee023a076c115002e00340478431042a001407681091c5a20bc41890c904a2425c3f3889100e21214085845b0cae2fe46af40ed9cde023e00b800d053e00143278ac11b6a398408a8017001a10c410a80ed023a042c6af94a1011d04769c190b6822b03647324109802e003400293c51c5903b6002864f01b2005c006847d053e1b0a06cc0d901da316206cc0d90f06042400b800d053e0572084c7830212054c06c4111802e))))) (q (q (q (ReplayFast.packedGroup 6 0x61a0ccc57d09ce4504a154169a85205a20cbd42901aa06149c894eb088653da0c9c4130d064ff20c7c8ed1d65062e96b8574830f12343528594830b593c90540778fee00ec961843f00b601da0bdc03d292a02720a4c03f292903f601e94952d5e10dc9d2821927fe12bc07e8dcd09a502e613c8245120100860a482550e8a435a000c47b050202e41268003000200820bcc281017209340018fc9286d05d68c6938682e3450c2128f6e812f10dc9d2809707f505b68d182d50e0e4e420b4d30f0d76003a0b0c1732615057613c8639122e1964a1982ab171e215ca2c4153a10e05e20a6c0670fb9051614f8c6682730b7ca9540238d36008a09bc41d275d04ce2118770824b172c25b90c0823b1aec10e4115abf2079c088c107030600a494a40c78306446a006c039088a422a002c00d18b200149f48bcb01a61aec70f90ff0ffe432413c86b71cd60e9415582470d5a399a036c02d085e5c0a002ccf1020a01b47328005179638e470f8bf3005a10bcb65406f979638e44368e1e80db04140028673006a034c0368e651c72387c99c8e46800b19cc9f4800500de399470f8bcb1c8e10a47f54005845e19cc0028297018e29d2082d223261a50a41c54101828e3b7a07ac27912323d1cb1c40738afa4d6a036d64527fa10fc9ff93af08210036730800d1b69005ea5e861b27f90036006841d0a86034a006c017001a31640698cf126d609040ba8091004e162c23d807304f22f2c02290ff0ff61f9c036810703c607ac0c1839524b10016002852c818f001406340f3800a3b4a076c0051ea90366002843481af001421940d3800a394a057c0051cad028e0028e5e811f00146ae408b800a3972006cd2b001a309ca638d2b191a112435686bb275e1adc6958c6f195e32ac65982790c723be447388e911e20304439880126e614f4051407780f64ffc06740179cc2005c6da406fad5e00f410c8437274a1c0c9ff84ab01fa134ca798412802f005c62c96211cca34ac037822f26d6441481a858b00e6022c2a18077004e090456183f5268a2a0c67b96cb17a5022e695936b048240d45e296d11a1901ce818808e80df40c40454017800a3d3c0028de900de40c400b406f800a005c7a9800519de0014695807302ea02bca9e80d71de63a6c03794c0815f001469580730a5a02bc06980d901da5b2c0158d5c81db00143398d6d020a00ac74f80c704d903660028d2b1791035e0028bc8815f00142298759000a08bc29680050ce602ba069c6730d8501ce14f8072818754e416c40af852e031c59a40ad806a457c15c8b80813b5abc10c803d274a025eb278720811f387c045d035024901de27688091a9101ce0028073252e3872039ce65000a4dac1209105004e34ac81a8ef31eaa54f4af7406f84825b42032c0051e9d011e0028e9a802f001464d400f888a0bba006c005193634ac6f4400580ee0014056800d008e1e0a006c07319e1001600b847d001a0014007807500ae035c0478c59006a457c3fb9211295e022c6da955f0b26019456386ab0a41019600287f7028201d490880170e2e3a5c7518ea5107e14e2007c07300de034c032846d002e00140618d03001e4f4468a889100b61104477958480df01cc006800501a601bc061809d006a558c6818d071a6209d49ed406f800a005c06c844100b6105c2ec800d01a6030c05784e708da01cc23e8023013a00d4ab183e10c6e01bc04b8d0681b3003c0398d1481a701cc002847d0186015c66f40c3801a01cc002930f184d025ea9b9582802f01dc05680d3001e11f400b8097018611b405684b501a5025e04b80d3006202b4039885902c1034e06b80ad01a611f4002829f00ae0034011801701b2316401a921122be1fdc2c9955f295e022c563839d06422b540f7844a81b3035c05680d3012e11b4039800d00ca216404e84811122432406c8b770a09036604b807310b2035c056847d000a0a7c02b813881af00149f48c5881a702b423e8005053e03b204bc0ad011e1a6404b80ad011e003c00b847d2582030e0238196811f030c056829f02a6023c23e800500ae003400b811d006a025c908915f0fee164ca57808b158e0e7471440c3800a4fa408e40ad815a387a057c0731a0502b60028073062902760398c26812f01cc04b408f802e0742039c07700e611bc0478137006209bc04e8e6080e70274047846f001a00140398c59006a3984a0f8371295e38b2039c0731c3d0276039809d0f72387a04ec08f015a027415d8e62813b01cc0478e232cba0272056c005001a139c62c803507c2198ca18409d811e0364711407380e601de23e8689001901ce047807300ee11bc09b803104de3982039c13700ee00c4047846f0f0602742978b652a06050c00280ad00e63992056c241001a10ac080876f01c2357a04ec6b3001901de03b8004811f36d4047800d002e11f400286af015d023e23e800d004639a400280ad08de027404781370062030c21592e9093e3984a64961e8187005c23e8005015e003ca09841d032e1ebc7c0805b09ba159476596871b41023e09b846f0062005c23e8005015e0034732842b29ae534c97480d32be216b4445849f028209043f680fb2c62023c9b78d5e811f001408b83b1011d027605680c3026e00c400b847d000a02bc2378e650f0610ac02d92e901a6050404e961f1cc1) (ReplayFast.packedGroup 6 0x3bfc13c877f0186035c56f8b050c1e2bea06bc1c728b641d45548ab50f562aca061c6b10d5a50ec35a94170d3619ac0618ab5156e2acc3d581c71551030e34d8099052d025e35886ad28761ad4a0b869b0e0252f419493f90cd6521c04b82331d2e3ab4753877f0bbe2b745808afd0f56071c5644097a97a4fe413c8e6b02ae2ac457e8aff28b61e74580404f81a6003434d8e68801b0034069404da56e1f5a006c04f010a003402681e1182e3c0c22295390652030c04b8f85093e521c79685431d563df4129815109ba2b4c99085371019013e0f08c151e021114027400d83c219cc0068c151e02111406180d71e563aa42a1891927da3dea006c04d03c200345f7839b17b60424221836d2042304a084c5430211003631c8673005e00340878543023a52f406185ad2db608cc7518e97293a05440c6411d87363a32087c449087e111411a8ee701ea3a32006c6390d7a0034782824d04563beca6386bb1dce408477f404d83c21074106804d012e035c006810f0d76157a087c0d7012e1af40068f05021e38b41df8639049a0a0411586571df6236409188bf1df23bf2006c639017a0474a5e85ad001a381485a8e2c81af3c0405e8039211604742c5815f076d025e04b86a91f1d025e0428f03297a00e42d6908b012e162c7998141076d025e04280c31e5a54e47c2802f1efa054426e8228809b083420e81e1005e150c026804f010a3df47558f03275a54e43f584d71f09013e2a18f7b1e0254e4194848d1f06127c3a6404d83c210741068543009a3dec7808ea9012e0d14795404d83c200bc0268ea31d1a08cc0a8809709ba08a474b404d84f24eb412985ab0fe61fac027804d00a243247de80d728660aac5c394b710f108ce74695391d49083620e85430212083460a839b17b5042660786bd041a305431c81091831083660a8085182d03760a780dc83c307841068232846b3e241cd8ea6846744fc70f420d833e034c35a8e6683c30f940198e6881e75a4407940eb832a08348c48159077e03ac0f0422786a22262001c215044e000c788422784e608541548f111062002484d41c183823982110c0851ccd073604284088383398c6da81c11795062e327880326da3dfa0b7c1cd1b8502160b780850c9e0884836826301a6062c350822f14e607e61138e1e831705bc110864f01a607dc0c58e472e42387a0efcdb523ae398a024c4dd0091073675195c11d4905be32781f702de034c62c86a91581072635081de82df034c62c81f7007a193c0e486a9039a36d47308e1f162639ac35b816e839b1a840fc800e839307dc32786a925d505be0fb8b1302de07241fd86a50b5a07347c641c9883a07243528f8c84530f5c23a81d8826304c413f41f79c7200ce0118e6703ee034c01986a100624eb43f990b323ea39920fbc033006207dc1108ea70c760934ae887f321663ffa113cbf3179501267eb8743009108960118dfa80673164a1480328433200410c42218d52034a10dc47500a2470210cc3d521b100ce0118032822304440f34217808a0854a1340339c7200cc73342139876127c95541cb9d5237ec7c181cb1f2107ee6e1886d1bf107de35080d28067034c01981f710da184a0e5c10b0312528c3fe81ca83ef034c3548e1e83b7107498290be80672f2c0198e38832718ec084c24d045500ce0c9803301a604243548d872e3a35ba0d1cda3033e3532084c0d30066064c35481db02123cac74b8ddd04a61a8479492170b6a107484285431e49042635481f70d52068c08481fb2dd6094c3f7902b04421a843528f791f1a129443141fb9d461834109410988ea04242a1841d11d9068e35481a32e3a0f54751959b1d4a05440fd41a388ea00c40d1814109da0424b05873f03b9084e3508ea683f746e497684dd0ca1076e0c98e470066034c35481db03ef5c7475441db8286068e8e386a12e3a3a9a019c19301a61aa40198da30d4235bc6d08d87084217d2019c0d303261a8435481a300663dec7548f891e561084349403381a6064c0ed86a10d52068c0fb81fb0066569c6ee403380662ca4ad38df883f7569c6e141f78066457c12087f702821a840fb84a509761a9410f81fb15c61d0c7978b291f1907ee7568743244222bc859904683ef1a8475195ff0bea3de20edc6a918de32bc3508b6b0bea32b20d1c6a927d230e49f48caf191a31bc01986a1165232b20c9cbcb1c72399c0fb80d30d524b5c0c994c7034635bc6d08d9d0e221d0c3528da68347581c70f8e61094a0b220c9cd5f25ae581c0fb80d30d5204a40fd92d70326068c0ed8dc283474b5cb03814327fa10fc2468a670a2e068a0fdce612372357a0fbc0d3179631640f9c1b701f1076eb7587f3216617048fa84791f0105be3528c18822b0efc0b78114839308540e441b7806a1fdc0db81db25fd072612381c883bf00e422281df043a045c765808100b208b418095e283df162c0ea41e380ae531c04b41df888a150a04bc0392c6a025cb2241dd8c76093487041d5a556346c11c4111822207aa0e4c2710391074e868964883a309148c141cf8052209410a8b832679073610a85a083930aa4417882d10623fb47de87e71f824cf20e2c03f086e59241fd84af039906ee27683e1084a0aca0dbc43f22b106ceb2780f083471a0c9c34145853e09940a28a92833740e41944187886e)) (q (ReplayFast.packedGroup 6 0x50c00484790312246c017400980122f2c00680d51c720114087961d2309003606986ad01a6027c21e8017021e042c08187eb0fde3ef43f39647024600349d78f8521fe3a92006c0d50176003400480bd0242005c25d8a59094a0f9cacd808d2db63df2091c6bb01a5040e85f810e81b3399c73596131cc1035606a8e63005e0114b49810e81ab034c04f8437275e043c017810b01a602f4004800d0242035406e8e650d5a036206ec60101ae08bc52740d5813e005c05e80d301ba180435a8103264e061406a4103a9ee035206ecb4d01a5036600b810f005e050ca299617215d00be0048bca802f02147338463001a034c004809f03ee10dc0c380850d4a4ebc0e6802303963052004c09f01a600240fb92d7004615d2004ce6901a6002435d86ad0245002600b80d3013e10fc9d780d9021e00bc85f87eb1f7a1fcc47790b307aa034c04f93fd002e13e40a185d9001a579c8b184a7094239a423d8e651cc6399c0ef8de3020618e4b04800904aa19ec06e877f1229036673480d30d6a043c85f87eb1f7a398cb468e1e805f027c06982d91c71005e087809f01a639a401780d9002e38e206cce61217e448c1ea8601013e019c20091812372036443d81371cce221c2d885b709be138444041378d5a034a017ce6908f6034c04f93fd0bb204dc73091b92bce1ad401795651c3d04de05e80d3013e055409b8efa82ab0dd42ba413781a6027c0879645098a10fc9188e391cc60af42ba4123813e034c0008ea9227e02ec00b8574822300046fd40b988f602e46e1409f813e043e0068db4813f034c00680bd0222043c091809f026e010c028836d1e4e2fd40c494bd00721aec100807d0b523ca43158a6d14de18245384137ad26398c091c12301a604dc7b680d3021e048c088952702aa034c35a818d80023052091c0d3021e044405e8123013e1aec35a821d181d027e0aa847b008a06348fc809e831b0a040aa412382aa048c06981550222000435a8f2a824700bc091415f8c7209547f241558222034c0a7c6a91cd104ee35d8f8a821f043c0fb8f03021e04ec0aa802f029d0556069805109da5a4c77e857d03b64eba0a7c1231df504ee0878ee682474acc94d411d80023aa2088ce1f1c8e050c8bb410f821e047474b811d021e42fc3f58fbd07ca00cc028969302224874759411181a60f9401990bf0fd621bc0878111023a0144b4981231f7a3fd40c184e70afa50ac2ad8ea712da1adc0ce412380a2537c210818e823b044485f87eb10de0f9401980d3023a0144b49812329be10844768f84823b044485f87eb1f7a0f9401980d31e5a04ec08e8f2682771ad409b8fc68247034ca09841d275e034c35d8f808223034c08881231f8e1aecaff95e72371048e85f87eb1f7a391c08783e5006648747554111822242fc3f58fbd243a043c06986b51d2d047614092528223043c1f2803301a61ad4755410f84e242fc3f58fbd1f8a0f94019913f1e5903762ed859e8083022c0428154801b034c0068001001a004e0428e68801b004c7308041001a4bb43f58fbd01ba3e0c011962281bb003497687eb1f7a043c23c80dd1e123aa206ec479004645b406e410f801a4bb43f58fbd0d521ad48b68f8e82134ec47c440bb83ee3c0408e8f02809f10bc7c440159f06067c77e4013801a010400a80130306021c3fc87ed0b16013c46682fd1c59013e0278e66802b162c0ea81f68027013c02080150b1602f46a4815f255604ec98386ff22e61cc400980bb093612fc1fd8109240a3e0a084c7311622053c08488cd06a6514c5934109a40a3b6a043d001257211ec7c2404f8b16352439f802f03b90106a0b8015802a013c22180411f1202140008f8a809f013c02081f71e0200047814015809e010420e800d0916021c0e78015021207dc78a4109801a122c043841d005e085499e87e50fda4bb400a81cf00823dec0f78f8e818718e4a5d4087809e0104006808702123aa4042802f1d463aac0a880c28213013c71c86a90212010420e84370d7a043c7be8f8f03263e4a087c10f00190426020841d001a05040a8814f1c5a0efc0888ee108f611e47cc80851f2d021e3008041001a021c0a0814f02121aa4716841d077e04440919444821335247548e87010a3efa043c0410212021c75480851d55021e02786a91e061aa420e800d005e10dc7968475010e1fb40af8df28213010420e800d021210dc087cc8100023caa084c04f0082000478040c3810e1fac437947d1d1a10dc74b404f8082107400683e500663f1c061858b009e0424ae491cd1d690426109800c809f10747e383e50066013c084843d1d563e3cb908f2c82130f940198f8a809f030c20e8fc708f6013c13c8235083a3f1c21e8ea91d2e0b6c06084db2ba5030e20e8fc723020f940198f7d08f6013c13c8ea28083010406181f71cd1030e020841d086e110c35a800d0186391c23a80d718161f8c7de802301bb3c2475540d7842a387a061c0231f150106020843708860034732916d0ff621cca3e8e46809f00bc7e990ab0ff21fb4432963725cd010620e804f0c020104a098e388083013c300800d1c72460489f8ea30b160374020404f801a1ad40278eff002a3a32027d5c9227e3a9a006c1e101a62f2c00684451c7100360698bcb001a1ac4a0b804f0d36078435a86ad2876025c7468efd1e0a) (q (ReplayFast.packedGroup 6 0x1ffc84b90c911de023c0ae4017801e36d4a8788d91f7a43fc00b404fab4e056c6084017ab560102007c0d300122d3470f400981a6010427c805b0c9e021400b847500a2015c02780091baa003c26e81971bed003e02d801700ae11d4028864f009e00246ea86010082034c27c887f177e50a4007405780a211d402080d300da015c037841d0852505c0318bef1dfa1fdc0a0817300b23ae202bc041017e015a037c077008201448398871212e021c3a58e2d02c25a8c03740878c721804b0486590482407c2af4077ab4e0102036c04100a211d420084210012569c32780412062023425284f907ca12ec2da860108a204a45c4400988420024a6f401780b60214020806d00ee40c400b8f2d1b0e3b9c31c85b510ce44043a58241010e3b1a00bc04101a606dc00b806e811f0904716808782e6025200bc0d3008240c432784f902c238b435e8777011e13e425d864f0c0204a42af874b172638e43278017094a023203bc06d00b6193c300804101a613e40278ddd1baa18e42da80771a9a03e44338bbf0f7645ec0fd4077a8520102036c05b010a180402080d309f2018c6ee94290139018e05f804080b7016c0318e6680b7016c733806d0bbe0e9c2108e3880db177c2008db501a601048ba803d0ce6180427c809920625bf42fb901f052e090470f82792da21ac4336866f297a2dd45f287471831016e33986010082034c27c805b00da01dc818817b1c8d01de6ee80fd013901b6339804101a6021c71c806d012e37745df807703e5025e036804101a6023e5e581b71c8d021e06986b51c3d016e33986010082034c27c8f2b1bf606dc8188c15013a12ec2b08f0100da3aa40b086bd0252579c3bb8f9110062e4a02cc5df09ba18e43a59591018222a443888e70a1a3f542074017802e40b47b4402f909221f449388e7005d011645488d92606525c8df404180023162019c6391df100be33d86030f61005e2da9608802b09c4121839d266900362108c2f0013372c438400181a6000435a800d002e00243dc8d6e801b00cc0178001002e00347518245227e5b4477d81491ef10036019801722da1fe43f6800d002a4a749498040806700345e5402f80020034004802f03762ee2017c02f001a0054000803329960382019c001002e00246b782452da21ab46d0402f8d6a00060068033005e03b460a8ea900023c04b5c95ea800300bc0068001002a03b42be8009040e368a019c01708f600340048279008a094c4808bb9008a005cb6d85ad0002406400b847b04f2094c480829f001a2fbc01996ea808b003460a80ed0212011400b8001245e44fc78040458012368a000c00d00020054004802f2526368a020c017001a02e45df4033802e00343e78bda8003003400b818d002e00cc0008f7a8067005c0888017250a4a72017c001002f010473486a9001a39a404280170046305200bce6900821a84042806302123aa2006c017001a053c020400d81a619cc00b800d006e0a0401794bd0b5a376c35d80331cca391ca2982311ccd00be0178e3880671ad400b402f802e034c35a945317cd005e00b83e5006600bc045913f008d00be70f8059008a005c01883e5006609149e7971d04e21fcc3f58f2d10523ef402d96352c8a37f4929802f1f0a08ec26784cd0c6e459a02cd13f002d011600b83e5006600246d2913f1add00be0f686ec802f00bc0208017005e018c02b8009008a023202bc1f71e05013e6fd80851bf9011619484af002652f419487031f1e0fbc7c1402f802e002401787b91d4a011c7468d6f1b864534751966702f23aa2017c0170012015c119802f009e4024b6d820f0b5a52f46bf9635022e0114040404f9e0254e47c14045888a11247808ee701ea3bfa017c009005e3bf46bf94172c6a1ab420e8ee71fd63bfa00bc0090a62034c00b8e8d1ade1114a5e8329229a16b424f8ea302de13740f18ecb1d2e521c07f8059008a3aac02780971d51013e0228eab001235bcac888d92606057c7568e2d0b1e0f1419d4045810a1a6c754401781a6005c02287b9010e013a046cda5010a368a043c063039239a2031c0231cd1013e6fe8085044901160fb8822805f111404b401781a6005c0228085004600ba022c0091e063694194914d093e57047be402f80123c040cd8da31e0245347bd4017ad1a1fe43f680d300120914a1b8d5f1c724534730401597960054af48016802b514c00b8015001a19cc0178e3902924a3c05786ab01463d642c8868117f500be01780151c7100be00b80d31cc600a4022847b0ce60024017841d086e39940ab8e4728fa3f8c10d887703121fa44008584805f005c0068f65038200fc1fd85c51eca034c0928673038a026c0c180870ff2398472384dd247d00567318015002e398423d8641043245b200ac3e5002e002404c802f1b3e1ee4752804f002a518c7e38f27083a2ef2027c02f002e1ee475286b5015d00be00b87b9005e06240638009011e35bc35a81a2805f003400b8673010e1fe434b802f1c5a013c0698697048219cc04387f900c61dbc07d86b50d5a5132031c47b1236050404c811d28c63f1c20e80011e56018c0d7404f90ca090423d808d0b16027c84a819f022a1aec027409f8b16454424f81710b5a0b42046c3e5008e067c076876f01f61abc79f402f9756005e7348023044100366af8009821e) (ReplayFast.packedGroup 6 0x1ccc1e540218052009a007c0d30d7a1aa400086b500ea2f2c010802f03620654aef80bb015609ac0078f911f263cbc31c84292045003e00086b5036202ecaef88dd001e01d45e580eb00663ddc7c18cab0326367a019c0331f1e21d4795403380660f5c23880c31efa012465840339e4a32340c98d86805f000401086bb001e017435a802f00c2242496782b5055e00cc269841b270254bc34786d307c204cc097813506d60cac716402f8002003c01086bb0d6a01d45e5802f1f0e3e347c88f931efe3cbc26e887e805f000435d81390bfa003c0108595005e37dc7c28f811e4e59d4578402f801e00842ca86bb01e21e5c0178df91f1659d45fd402f80021aec09c85fd001e00842ca80f10f2e1ad40178dfb1f1e3cacb3a8086805f0004007876b0d7604e42fe80210b2a03c43cb8075179601dc7968f2501f200ba03bc00100ba04e4078807517961ad400786bb05d200842ca879701863df42b3874315ea1ddca3083bb065900ce36a86d90db619340ba402180021aec09c82390b4e18dc082892501e2003c3cb86b500ea2f2c07a802100ee02940198cab1f025a0477e40a5800201d45e58f8b19625a047814033800201d407d8df9195a3bfc2b78033014903ee00080751796030c07e9681189203ec64640fd800201d46ea8ee701f715bc019c033246901de7c48f831bf63e3c780877f0ade10bc03b402180021ad400786bb020a08e431b81390b4e03d403a8bcb171600847c48f831f1e52ec79540218002003c35d8b8b0ed61ad44928105047218dc09c85a701ea03c43cb80751796008407c8df71e4e3e0421485df24062b646cf848b040d0086000807517963e2c6588f2d1bfa00a40ff80211b4a52e471640f980021dfc5c580f91bf23ca42b78aed1602100c03b40f980022e2c0618e4681eb000403a8bcb1f0e3e347c88f9319665a047828b8b0ed63cbc2ef85e110fe14ec574405d800201740d280a6814713dc05140f180020a2c0d380aa817757ac00080f11b76065405d8ff1027502ee000800f00ea2f2c46e95df0d7632b47948f81005203ac1eb847309ba02ec6d040f18d763de2076c5c7045d039e71d96071ce102ce00d8a548107020c0004019803213cc34383e080333794000400f81a6000406c81a901560a3435a8001035213cc00c813f00ba01841f080b3001e135434840d9a28a000206ad0870001003e36c800e819737e46cd8dfa818f371c73b40c184a62ea205ec43f179502ee0a881d881731bd438d40af8db61b4c25f40ada63a10340544085810a06540ac81192cad021631088db032a5442019c77f08ee018448492cf0d76060c135808511d600ca052d5fb1055028e32383e0810f1dfc043409f88c6544a04ec205034e0e24055409b81360002004c4e70012005c00784d503320b943c9409b81a615340d08587274206aca7f809b2cfe0e4489c409b834217bca7f809b052a1af4069409ba51a0064148815281334b9c5c1877a812f50a4078408f8d5a2e2a046c2e700ba113a043c5df172d00be3bf863908ee13e426e85670e8628dc5cc802f20ba2e52042c5490a96136c262875d2c65020e0d488992a3e07c4055404f8f2606b4027407795ee122c56f406f89ba5644022404d82ee162c3608fbf076a49541e084eb091a01bc02681e680df05dc7ba81eb202e40549b2406d80ce0482032c2df089d018e069803d000245d402b831d0122407c40b88dd02da19bc18e86630d6246741e6813080b70294227812b0406009202cc3910525015e1918e2c80a34adc3cc804f872202aa020c06103c900d646e800080571ab45f940279162545a001c245000500060008cf0801b00ac01a4005800a3a8c0008378800b303c020800d000233cc03280271cca015414f867322964c7414a820905624ff4002402780aa18e414f867301a6452c22483c92b7a09ac03e8f1f004e1adc62d8e491cea077404186e708e61e84a744041981e00340278e7101a6010402a829f0ce6452c98e829504124ff40288a9f1cca177c72440518cda19cc14f914b00aa4c7414a820927fa0b7c1e486b11cca39242ef8a8515f2184438e8afc809f034c3568e7080830004697400d981e09048af8190801300341f040059e4a1afc77d4001800a021400040059cce008c000c0090002026473080051cd100d608580ca802b18e42f0400d87fa004c2ac4009801202147338023001339a400a8e1f001a00240d8804109f250a49879175024212ec6af8bcb1c72042cb0f8a58801b0054733847b0082034c27c8e1f22f638b43a58035015a05a435d8e471c720034732403581a60104a148009036213e45e58121003659b452e40158082034c02780151c7200f401a9651295e39940738e2c806b43fc3fc909708f6034c27c8e67048e085c73286b701b1005600a8bcb053e174c02040158012034c0208bcb006a52bca1481f31c8e0054716404f8ce609e41f28099053e0a5c02084f9285212ecb0f8aac802f1b642788013027a1562009c4f10e660f82007c6db0c9a0e12004c009001e04dc733400980123992007c013008236d4007804f00a2005cada96fc802f36d40078017009e014423d80090082034c27c8be51db2457c0db86b704823b1c0c592b080a309e414f863908f6021404c90ff0ff221f414b8936809f005c00780411b6a137402790ff0ff2)))) (q (q (ReplayFast.packedGroup 6 0x16c000405180a20002020c00f00820002027c04f000104ae007844f0001027e007809f000104963b580008247089c000411d801e182a08cc00f214d045eb348000822b236c0004111acfa0002087c00f1d5904264928000820b003cacd40f781ee0002081d31d00010406007955a81ff4f9400040fdaa62000207dd0c5000103e6967800081df003ca1c40eb851e000206ec8d50001036e00786c0808f003c02340d7801e3a32060c00f1d5d02fe00782948177003c1e340ad801e0f32055c00f079d02a6007825e814f003c1304097801e09a2047c00f0459015602a80008113003c712407f8156000203ac0a7000101be054800080c70654000406180c20002024c04918b2018c00585c71ccd018e350806300722f2c00585ad018239a2031c00f00c61adc7564065801e388a031c00f00c61a84755406380c6003c00585c71d51018e007804918de18e4221800b0b5a018c0328f65002a01bc3f990b3235501be00790bf1aa901960078e2080c7003c00585c7002a00e45e585ad00c600a494d87f321664c0c7544063801e31bc024d0330886002c24685c90b8e53ac28f86a10b86025a00acdb5017e005200cc00f01ad0056000800f1b6a026c01c8bcb0032002c2d680150a860124031934f191a32ac6578c6f0ec232a2031c00f000201246da809b002a12342c7800b0a8600e45e580190d82186c91a8c8d195632bc6598cb100de32a2024c001001600e45e580190b5a171c047802300c639946468617196100562218e65001600e45e580190886018c21b841d0b5a00540118c8d009232c200ac0391796006400a8cae80c7003c2ea4015801e110c01c8bcb0032147400a4049a57651f200ac437088600e45e580191cca323401c8443018600046da80391796006404d8cab086e1dac53f848b150214d400a8a8b19621a9402c4045801e40cc80f80632a8900e622280388033003c005801907ae019473284430b8e01246e18ea901361adc2a18ea50d423ab47518eab2b2e0112024c00b00ca39942e384430b5a1a8435b80490a86399c129882501821fcc7c9954d1ef901260248dfa80cb00640e8800f003200a40328eab01ae3f8a032c00f001616b401181b91d51006603280191cc90196000800f0016171c22185ad0d42186c91a8e971e5a0304795405f800210dc9c08029001616b404487f3201642cc13586571f4e18dc18283e0803300043008b8b1c8d002e000800b08860fdc35b94d5002202a400c805f0002003c98e90a700e9017e000800f00ca1c62026c0b501bd002e000800f297a08bc00c8b8b009a002c2458f6107f60fdc01f805f293e2c8a02fcbcb0b1e1ac405d404d84160002005c019001652f42468443086e1ac4026803d0002003c358820b179608bc5f98e6515022a2cb529449293e405c812871d0e2a518453b8a7d149e29e417586df151203140fa8335075501360008681002e013a01ec00f1c3d0096188956c80170004007848d088652f411780190d8210dc1058bcb004a004401e931d014e41b4131804d1eea1f1c005944929f5002e102800a809b003c73280d7165e2ccc3018b30804b003c00c848d088652f411786c107fe0094130901f16a6013416e8205010e002e0078b5304c22f2ca248f750f8e002c1b3404da076021a012c001001e006424683ff088652f4117804d014e02a4227820305be009481d812b012203aa026c001001e0064246843708861b04a5e8bcb00be02b416e83bd052a02ac07780dd0aba41b413194fb0e0e036c0d9804d00fe2942077c001001e017c00c94bd091a110c05682dd052a02ac36083bd205e0b1c13180ef0f8e53ea077c00f04c641b41178086815b003c046822f0d8240ec17480ad01ba40bc075d06d04c6021a056c0012cd202b206ec00f1f7e1bfc0d940adaab21f5c1c980aa814b02b4000408d8002003c046409d8002017c0fe80a88033003ca5e86a1045e0062043ca9d14e62a843088e648033000400c8087014a1a845c586a5297a0004007876b05220a4c5e5809d1cca035c5408a87151629fc3d185351f0d02760009017204a06540f44087800203bc05286a1003252f43528b8b013a037402c8023218212dc099849f2c9a2f2c075808701eb573cb3a8db4810f003c7568215010d03ae0078e6501d63ab46598f91163a3cba075c001001e0bec075833080b300041938059015503aeb34941881bb0004a5e8bcb0d4203bc0118b8b017701fc090800f17960374732409d8002003c05286a11716008c07794bd17964064090809d04c641b407a407f80fe02ec007814d1cca2c7407540f594a201fc007814d1cca03ac54d8a5f163a06fc624409d801e000480c80230d4a03bc35084ed047205ac04e83e30d0e0f341328b53015200441ff900f0a465c445ab810081df4e4481994dd001e000481980a50d4a407c05f943902824e4424f80192d5e3d8407783d300c6087c17d8f871f223cbc7bf8dff07ae11c490440f1801e07e2075c1b51bb9029635280a48187003c11740bb88c23122052c0010032122c1fd83f7002202a434383e10a26236c2ca4085801e021400040a1801e370a043ccc11f3e384c0108f9c80eb01d431a4077801e098a03ad31d21c500e6000803906b101260608dfc80670e740338601042a003c2d7402f80024e0491a92cf12120c1405040278f32) (ReplayFast.packedGroup 6 0x1e6c034836300f603742ca407b8006034c005879b00f6041419c83a5065a298c5639093037e295203dc00301a6002c25d8ae5158a1e9c570406980061e6c03480738b2a01b60368acf159a1e7c563406d80da2c1c3d68af680db1e843d38af480d300fc06e4053805e1e6c056806706b60c2c009805300061e6c2ca80f480c7097401d40538f3600bc07780dc805f034c0318aa5005e2a4c3d087a70f4a2a8c54d8aa11ec653b42458052805f018c552802f01a61e6c033804106120c2c0298aa10f46122c54d40638f36004e009805880a729445398a9500d201ca009c0130f1e1324346855500fd00be3cd809b005e0164552402f8006034c030809b00161df40318a9b005e014c78386a10efe3c32031c00301a6018404d800b00c62a843d28a9303ae04445358a990a823bf2031c00301a6122c54a80610136002c3cd84c3291229cc54e966b1c7a1a843bf8e4080a7000c06980610136002c2b38efc807f000c04d805280730d74056402f95362a943d187a70f3e2a84549833f1545000e01c816b0005002637991e28007000c01e802f00120424056807b023a0512004c063005e009c01c814101a6002462c8051007d018e01c816500c5019635b80d280c7002400d807a808b094c41a403f8d6e399201cc109001200fc03680e1007200fc004810901ee049c186830305be022c1b2803d000602bc5498a7304720a945468687020100e601f8009021201b48138038807f00fc031804514be019403dc1091b69019600480d3021206f40df8a931536045c2c48041015629cc18582ff00322a840868a8e80c72944022c003015d00fe0178039800601da017c0030075009e01c8e3880130424069800900aa040c03e805b0d4204ac08c80730096590200bc2030b7e5902004c0090b1201f400180db0d0e08e2004c07d04d60154081800b000600ec246807b083a0024092802700ee02bc54d8a99154a14d473280bf00c9002600180af0076104c00b868701020464004864d0132025c2d18086801f2a6c52881c31525000e01780d30d5a003c0538c590016024401f80031cc900fe01180d3001e1ab401780a718b200f47328f2d27960112017c0d30d5a00bc01f400f8212003a00ac037008d003e02a8023001e1dbc069807d020604ac08c88cd047252d421280b8801f023406980ad013e13b402a802300fa0214051800f07c2005408180e10102198c330809d00c60bec76f82cd0175029e11180fa805f122c01740858d5a021403e40919cca10bc06a408d8d62034a042c0810e39000603780752b6a0244000812f091d019e08b80aa8083045c0204061810a002c25d80611cce3984b0f811500ce015430080fd085e006403c8b3880c3193c0468e61007a00c408a806100aa20943f7902b1c8e442c042961e811b00d462c4043855243bc135804300dd019e3568e64809300ec62c40278d1a009a01dc0d3006b029c35080351b6a029c35b80a7009200f401a80c700760234008806f0102019c08180ab01660e9473540c78122059c063404980aa01f4ada805b02061a8408c8048814f039406595b5012205fc05340cb81ca409c01a8e67001600f4094806d01d2032c6ea40e980f200f45f98a4f1506581c3e940e5806a002ca148129014e039401e8bf300f203a407587d32bce2a0a075c4bb02520ce42b48b4281d301b452740d588523b9a053c0af014e024cada80d500790396ada81670121035e0058e3881ab2fcc03c8a72818f029c04940af807a091c733402180aa017c0524009882615f40058017001219343b38021015e479a061c24518b102fe0638efc817b017407582e8817702ec18d814680c7015403a8063017359042458072813302e481d91e681170c24093408185be0b7405f407d80aa01ba025c055006e01d403780492dda012a03dc0bd005d019e033811e80f3019c061404b80962f2a024c0491795011e0238bca80e702045e5407182262f2a02fc11b1795016e2248bca806f00dc5e5405580aa2f2a004c57d0011014e091818080a3026401e401380261a02001c0030079013e3bd803c80430084069401d864a0072025c05500f5012602a807c808f015403c40458116002c7814041860e02aa01fc02309da035402e80e5207e0102009c013009d00ce01980d68073002c06940338016011a010c17d0ece01ca00ac48f0255003e028873309ee0f82005c04518b20124005803901e1002e01e80491cca0084005803f0096003c38184ab1cce171422b400f807e008402994d90072002c0078015036204845e5805b015a017c019949a80b7162402d405f836204740568b0c80b713b493b4053807e012c733403f80a600847b2841d00722f2c014800b007e041c03887e50fda4eb473384b30b8a172c5db80e908ad00fe010803f09663d32029c0210016592c02983e10b46016c25980490b9e47dc8f384d080a7139c029405b8966592c00584cb23ce0492010ce6100722f2c00a802925361fc440c814b00be016c010801b262a1ac473540218016171400a8039179659240e9849f07be0084731405f8092399400a8039179600a472383430fca1fb494d8e6080b7399c01c8bcb001616b4ab088248097012c01c8bcb04a62c7402f8d86809700e45e588250fde1f9c129801500520124085806b0096399402f8e46801f003c0764001801e)) (q (ReplayFast.packedGroup 5 0x43243f3801100270aa4021826b01f20242008d5e72bb9003e35b8006801b000402d8055000200dc03e8007002200340098047001e033a009c055020601f4352811880230b1c0088015013a023a008c05500fa0344007c20300610036001800f000200dc03e800b005e06c405b805f006e0032007c001006e0b2c05a816300ba008406f400d80aa040c05e80168013052c02580230111001e0088e6a800300ac35b800f18b2004c000800300163bea000c003000200a47328019005e004c0198399073a0e8c00581b1001e1c8c94d87ef0fce43f43e98d7f00d6001c9c680c900120032009ce65001e00bc0008013085e006c4028c308037000c62d4013805e000401e802d002606f4b53804e8027006c028400f805e00f41ce80128003015400780010075003e01586b1015e0154015802f036200e40088003001e002c25d805500ea00bc0d88077152e29445508105037a51b41ce8a5f120624140c0812d109e20e4548801d05e22a8c1b08a8e801f015403a807d0056002c01781b1004a000cb6384bb005e0e540578077151e2a5c082839d14a2003c06287c929f635d2012d6410049005e02a81030256046400b804680735904018c6a5025500ae008802f021e0e74015801100823e1c018805501b100c60088039005e043c01f93130fde43f43f3814b00620e641ce83a31abe12940858057001a0a9c91d40578022043c98987ef21fa1f9c0a58031094a4214085800d019a001c05886f100d60b041088fce808300e4017803f16f200446b5403f8022000c73a40398022002c782402f80a636d2015c01318b1008e1b98e648027015c01d40118f36034c01780af0046004404280d3007e0044033807c80231e6c069802f015e004c008803f007a00ac01e80d3005e004401f8041010600e41d2800b00c21e6c057801300da1ab4b0e8ef0808300f43cd80d3005e02bc0098011007e01a4015c04100b200ac198406980061e6c0698013002200fc0394067802200bc3cd80af0046004c04080670585018e122803c8097107402540398142091461e4011802200bc061803c8023000c01780af0846014c120879b0126025402b80110072416c18e806f230e0a1a002c003000a0302030c033048a314a01fc003007d0166185806680a7000c029402f800600bc029c0d3007f018406b402f805e014c01f80830006018c3cd859500b201a4036403f805e00fc05440698006241a01fc053005e00fc07f806880b7016c0254069807e01a4001879b0b2a034c005832d00da1bd4849919506c60d4c0718497097101a63cd8058807f01a43cd807b007e016203dc0690f36037402c40698006) (q (ReplayFast.packedGroup 3 0x2d400780a5002a4bc40084005804e0024005800d007a4b9c3f990c900090036031800b80163162004c26b000201f2003c0550003001c03280090c9e012401e800900023992005c0090c9e00ea004ce67011a001a000c0010089001600082aa8007000c730400181a6001c358803b005e0004003800b00b600341ce86b100663164352800520da0022008c01f009a46cc8d6400f806e01c4010400d801a38b2005c02f000e003401e839d007a1adc35880f3006a31647328245003200f400588250fe61fbc86487e70025003600180070002002c017902f001a00f4007807917e61ac40948a83168a039c94e87f30fde) (ReplayFast.packedGroup 0 0x5028200040058053000a47fc001400180ba001c00080370b7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34347 : (runProg 6 (evenMask 217) (s34347,get4 s34347 0) p34347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h72 h77 h82 h85 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s34347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),Z4548,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z6855,Z1765,Z1765⟩,⟨Z2647,Z7474,Z2647,Z2647⟩⟩,⟨⟨(R Z192 u72 72),Z3665,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1164 21),(R (R Z4792 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6993,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R Z2831 u56 56),(R (R Z7564 u18 18) u82 82),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3854,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),(R (R Z4897 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z7110,Z2341,Z2341⟩,⟨(R u121 Z2979 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z723,Z4212,Z723,Z723⟩,⟨(R u91 Z1580 91),Z5711,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,Z7251,Z2465,Z2465⟩,⟨(R Z3232 u59 59),(R (R Z7823 u44 44) u108 108),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,Z4620,Z1021,Z1021⟩,⟨Z1821,Z6891,Z1821,Z1821⟩,⟨(R u120 Z2679 120),(R (R Z7506 u18 18) u82 82),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3719,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1202,(R (R Z4810 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2126,Z7012,Z2126,Z2126⟩,⟨(R u120 Z2891 120),Z7663,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z613 u108 108),Z3882,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1502,Z5171,Z1502,Z1502⟩,⟨Z2371,Z7144,Z2371,Z2371⟩,⟨(R u57 Z3106 57),Z7774,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z759,Z4288,Z759,Z759⟩,⟨Z1622,Z6723,Z1622,Z1622⟩,⟨(R u121 Z2516 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3268,Z7846,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3570,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1095,Z4692,Z1095,Z1095⟩,⟨Z1854,Z6935,Z1854,Z1854⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7529 u18 18) u82 82),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z471,Z3775,Z471,Z471⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R Z4847 u8 8) u72 72),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2168,Z7033,Z2168,Z2168⟩,⟨(R u120 Z2907 120),Z7695,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z671,(R (R Z4012 u8 8) u72 72),Z671,Z671⟩,⟨Z1520,Z5379,Z1520,Z1520⟩,⟨Z2401,Z7172,Z2401,Z2401⟩,⟨Z3166,Z7790,Z3166,Z3166⟩⟩,⟨⟨Z793,Z4360,Z793,Z793⟩,⟨Z1648,(R (R Z6794 u18 18) u82 82),Z1648,Z1648⟩,⟨(R Z2567 u18 18),(R (R Z7410 u18 18) u82 82),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4756 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1898 101),(R (R Z6956 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2781 120),(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z507,Z3816,Z507,Z507⟩,⟨(R u91 Z1381 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),Z7077,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2947 57),Z7720,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z702 77),Z4096,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1545,Z5481,Z1545,Z1545⟩,⟨(R Z2434 u103 103),(R (R Z7209 u18 18) u82 82),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3197,Z7806,Z3197,Z3197⟩⟩,⟨⟨(R Z824 u72 72),Z4444,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6829,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2606,Z7456,Z2606,Z2606⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3432,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z4564,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1786,Z6859,Z1786,Z1786⟩,⟨Z2655,Z7478,Z2655,Z2655⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3689,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1180,(R (R Z4797 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6999,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2837 120),Z7643,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z570,Z3861,Z570,Z570⟩,⟨(R u91 Z1426 91),Z4911,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2350 u38 38),Z7126,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2998,Z7755,Z2998,Z2998⟩⟩,⟨⟨Z733,Z4232,Z733,Z733⟩,⟨(R u91 Z1590 91),Z5755,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2475,Z7259,Z2475,Z2475⟩,⟨Z3240,(R (R Z7827 u44 44) u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1035,Z4640,Z1035,Z1035⟩,⟨Z1828,Z6895,Z1828,Z1828⟩,⟨(R u120 Z2686 120),(R (R Z7512 u18 18) u82 82),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3742,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4815 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2140 u44 44),(R (R Z7016 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 Z2895 120),(R (R Z7670 u44 44) u108 108),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z617 u108 108),Z3888,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1507,Z5215,Z1507,Z1507⟩,⟨Z2378,Z7149,Z2378,Z2378⟩,⟨(R u57 Z3118 57),(R (R Z7778 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u77 Z765 77),Z4308,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1628,Z6727,Z1628,Z1628⟩,⟨(R u121 Z2529 121),Z7278,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1103 21),Z4724,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1863,(R (R Z6939 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u101 Z2738 101),(R (R Z7533 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z480,Z3784,Z480,Z480⟩,⟨Z1346,(R (R Z4854 u8 8) u72 72),Z1346,Z1346⟩,⟨(R (R Z2193 u44 44) u59 59),Z7043,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u120 Z2911 120),Z7699,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z685,(R (R Z4024 u8 8) u72 72),Z685,Z685⟩,⟨Z1528,Z5409,Z1528,Z1528⟩,⟨Z2406,Z7193,Z2406,Z2406⟩,⟨Z3175,Z7794,Z3175,Z3175⟩⟩,⟨⟨(R Z801 u8 8),Z4380,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1654,(R (R Z6798 u18 18) u82 82),Z1654,Z1654⟩,⟨Z2581,(R (R Z7437 u44 44) u108 108),Z2581,Z2581⟩,Z3302⟩⟩,⟨⟨⟨Z161,Z3637,Z161,Z161⟩,⟨(R Z1147 u82 82),(R (R Z4766 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1959 37),Z6972,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2788,(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z511,Z3821,Z511,Z511⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4878 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2307 101),(R (R Z7084 u18 18) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2951 57),Z7735,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u77 Z706 77),Z4132,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1549,Z5494,Z1549,Z1549⟩,⟨Z2439,(R (R Z7213 u18 18) u82 82),Z2439,Z2439⟩,⟨Z3201,Z7810,Z3201,Z3201⟩⟩,⟨⟨(R Z828 u72 72),Z4468,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1733 u38 38),Z6834,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2619 u59 59),(R (R Z7461 u44 44) u108 108),(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,Z4584,Z995,Z995⟩,⟨Z1811,(R (R Z6864 u44 44) u108 108),Z1811,Z1811⟩,⟨Z2662,Z7483,Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3694,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1194,(R (R Z4801 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u57 Z2070 57),Z7004,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2847,Z7648,Z2847,Z2847⟩⟩,⟨⟨Z592,Z3866,Z592,Z592⟩,⟨(R u91 Z1430 91),Z5065,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2355 u38 38),Z7135,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7762,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R Z750 u13 13),Z4256,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u91 Z1597 91),Z5787,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2482 u108 108),Z7264,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3258 u123 123),(R (R Z7831 u44 44) u108 108),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1040,Z4656,Z1040,Z1040⟩,⟨Z1837,(R (R Z6903 u18 18) u82 82),Z1837,Z1837⟩,⟨(R u120 Z2692 120),(R (R Z7519 u18 18) u82 82),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3749,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1232,(R (R Z4821 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2160,(R (R Z7020 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u120 Z2899 120),Z7679,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u77 Z654 77),(R (R Z3984 u8 8) u72 72),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1511,Z5322,Z1511,Z1511⟩,⟨Z2382,(R (R Z7153 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u121 Z3138 121),Z7782,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,Z4324,Z777,Z777⟩,⟨Z1632,Z6739,Z1632,Z1632⟩,⟨Z2547,(R (R Z7401 u18 18) u82 82),Z2547,Z2547⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3599,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1110,(R (R Z4736 u8 8) u72 72),Z1110,Z1110⟩,⟨(R Z1868 u108 108),(R (R Z6948 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2758,(R (R Z7538 u18 18) u82 82),Z2758,Z2758⟩⟩,⟨⟨Z488,Z3791,Z488,Z488⟩,⟨(R Z1356 u89 89),(R (R Z4859 u8 8) u72 72),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7047,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z2931 121),Z7704,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z689,(R (R Z4044 u8 8) u72 72),Z689,Z689⟩,⟨Z1534,Z5443,Z1534,Z1534⟩,⟨Z2418,Z7199,Z2418,Z2418⟩,⟨Z3186,(R (R Z7798 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z806,Z4400,Z806,Z806⟩,⟨Z1658,(R (R Z6802 u18 18) u82 82),Z1658,Z1658⟩,⟨(R Z2590 u82 82),Z7442,(R Z2590 u82 82),(R Z2590 u82 82)⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3644,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1151 21),(R (R Z4781 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1969 37),Z6977,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2804 u102 102),(R (R Z7554 u18 18) u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u27 Z531 27),Z3825,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),(R (R Z4884 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2955 57),Z7740,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z710,Z4156,Z710,Z710⟩,⟨(R u27 Z1554 27),Z5508,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2449,Z7238,Z2449,Z2449⟩,⟨Z3205,Z7815,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z4512,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1752,Z6844,Z1752,Z1752⟩,⟨Z2630,Z7466,Z2630,Z2630⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1011 u18 18),Z4600,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1815,(R (R Z6868 u44 44) u108 108),Z1815,Z1815⟩,⟨(R Z2673 u56 56),(R (R Z7502 u18 18) u82 82),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z300,Z3712,Z300,Z300⟩,⟨(R Z1198 u85 85),(R (R Z4805 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2102 121),Z7008,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2887 120),Z7656,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z603,Z3875,Z603,Z603⟩,⟨(R u77 Z1483 77),Z5140,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2362,Z7140,Z2362,Z2362⟩,⟨(R (R Z3101 u108 108) u123 123),Z7770,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨(R u77 Z754 77),Z4272,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1614,Z5852,Z1614,Z1614⟩,⟨(R Z2486 u108 108),Z7269,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R Z3263 u123 123),Z7835,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4672,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1847,(R (R Z6910 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u37 Z2703 37),(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3757,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u120 Z1240 120),(R (R Z4826 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2164 u108 108),Z7025,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u120 Z2903 120),(R (R Z7690 u44 44) u108 108),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z3996 u8 8) u72 72),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1515,Z5373,Z1515,Z1515⟩,⟨Z2392,(R (R Z7157 u44 44) u108 108),Z2392,Z2392⟩,⟨(R u121 Z3149 121),Z7786,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z784,Z4340,Z784,Z784⟩,⟨Z1642,(R (R Z6757 u44 44) u108 108),Z1642,Z1642⟩,⟨Z2562,(R (R Z7406 u18 18) u82 82),Z2562,Z2562⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,(R (R Z4742 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1879 37),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7542 u18 18) u82 82),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z499,Z3810,Z499,Z499⟩,⟨(R u27 Z1371 27),(R (R Z4863 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2222 u123 123),Z7072,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2940 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z698 77),Z4068,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1540,Z5462,Z1540,Z1540⟩,⟨(R Z2429 u103 103),(R (R Z7205 u18 18) u82 82),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3193,(R (R Z7802 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨Z815,Z4420,Z815,Z815⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6819,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2594,Z7449,Z2594,Z2594⟩,Z3319⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3652,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1158,(R (R Z4788 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1973 37),(R (R Z6985 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,(R (R Z7559 u18 18) u82 82),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z548 91),Z3837,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),(R (R Z4889 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,(R (R Z7092 u18 18) u82 82),Z2329,Z2329⟩,⟨(R u121 Z2975 121),Z7747,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z714,Z4184,Z714,Z714⟩,⟨(R u27 Z1566 27),Z5596,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2458 u44 44),Z7244,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3209,(R (R Z7819 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u27 Z954 27),Z4528,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1760 u102 102),Z6851,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2642 u123 123),(R (R Z7470 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z973 91),Z4552,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1773,(R (R Z6856 u44 44) u108 108),Z1773,Z1773⟩,⟨Z2649,Z7475,Z2649,Z2649⟩⟩,⟨⟨(R Z193 u72 72),Z3666,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1167,(R (R Z4793 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6994 u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u120 Z2833 120),(R (R Z7565 u18 18) u82 82),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3858,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,(R (R Z7111 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u121 Z2980 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨(R u91 Z1584 91),Z5730,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2469,Z7254,Z2469,Z2469⟩,⟨(R Z3233 u59 59),(R (R Z7824 u44 44) u108 108),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,Z4624,Z1025,Z1025⟩,⟨Z1822,Z6892,Z1822,Z1822⟩,⟨(R u120 Z2680 120),(R (R Z7507 u18 18) u82 82),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R Z326 u5 5),Z3721,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1203,(R (R Z4811 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2134,Z7013,Z2134,Z2134⟩,⟨(R u120 Z2892 120),(R (R Z7667 u44 44) u108 108),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3883,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1503,Z5177,Z1503,Z1503⟩,⟨Z2374,(R (R Z7145 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u57 Z3111 57),Z7775,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z760,Z4292,Z760,Z760⟩,⟨Z1623,(R (R Z6724 u44 44) u108 108),Z1623,Z1623⟩,⟨(R u121 Z2519 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3270,Z7848,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨(R u21 Z1097 21),Z4700,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1856,Z6936,Z1856,Z1856⟩,⟨(R u101 Z2729 101),(R (R Z7530 u18 18) u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z472,Z3776,Z472,Z472⟩,⟨(R Z1330 u25 25),(R (R Z4849 u8 8) u72 72),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2169 u108 108),Z7038,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u120 Z2908 120),Z7696,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z682,(R (R Z4016 u8 8) u72 72),Z682,Z682⟩,⟨Z1524,Z5384,Z1524,Z1524⟩,⟨Z2402,(R (R Z7188 u18 18) u82 82),Z2402,Z2402⟩,⟨Z3172,Z7791,Z3172,Z3172⟩⟩,⟨⟨Z796,Z4364,Z796,Z796⟩,⟨Z1649,(R (R Z6795 u18 18) u82 82),Z1649,Z1649⟩,⟨Z2570,(R (R Z7427 u44 44) u108 108),Z2570,Z2570⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4757 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),(R (R Z6957 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2783 120),(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z508,Z3817,Z508,Z508⟩,⟨(R u91 Z1387 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2287 37),Z7080,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2948 57),Z7727,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 Z703 77),Z4100,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1546,Z5487,Z1546,Z1546⟩,⟨Z2435,(R (R Z7210 u18 18) u82 82),Z2435,Z2435⟩,⟨Z3198,Z7807,Z3198,Z3198⟩⟩,⟨⟨(R Z825 u72 72),Z4448,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6830,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2613,Z7458,Z2613,Z2613⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z982 91),Z4568,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1787,Z6860,Z1787,Z1787⟩,⟨Z2656,Z7479,Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3690,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1182,(R (R Z4798 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u120 Z2054 120),Z7001,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2839 120),Z7644,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z576,Z3862,Z576,Z576⟩,⟨(R u91 Z1427 91),Z4912,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2351 u38 38),Z7128,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3052,Z7756,Z3052,Z3052⟩⟩,⟨⟨Z742,Z4244,Z742,Z742⟩,⟨(R u91 Z1591 91),Z5774,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2476,Z7260,Z2476,Z2476⟩,⟨Z3245,(R (R Z7828 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1036 u82 82),Z4644,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1830,Z6897,Z1830,Z1830⟩,⟨Z2688,(R (R Z7513 u18 18) u82 82),Z2688,Z2688⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3743,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4816 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2148,(R (R Z7017 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u120 Z2896 120),(R (R Z7671 u44 44) u108 108),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u77 Z645 77),Z3891,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1508,Z5221,Z1508,Z1508⟩,⟨(R Z2379 u102 102),Z7150,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3132 121),(R (R Z7779 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z768,Z4312,Z768,Z768⟩,⟨Z1629,Z6728,Z1629,Z1629⟩,⟨Z2537,Z7281,Z2537,Z2537⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1104 21),Z4728,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1865 u108 108),Z6940,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u101 Z2740 101),(R (R Z7534 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z481,Z3786,Z481,Z481⟩,⟨Z1352,(R (R Z4856 u8 8) u72 72),Z1352,Z1352⟩,⟨(R (R Z2195 u44 44) u59 59),Z7044,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z2916 57),Z7700,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z686,(R (R Z4028 u8 8) u72 72),Z686,Z686⟩,⟨Z1530,Z5431,Z1530,Z1530⟩,⟨Z2407,Z7194,Z2407,Z2407⟩,⟨Z3178,Z7795,Z3178,Z3178⟩⟩,⟨⟨(R Z802 u8 8),Z4384,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1655,(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),Z1655,Z1655⟩,⟨Z2584,Z7438,Z2584,Z2584⟩,Z3303⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3639,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1148,(R (R Z4769 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1960 37),Z6973,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2790 120),(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z512,Z3822,Z512,Z512⟩,⟨Z1394,(R (R Z4881 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u101 Z2310 101),(R (R Z7085 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2952 57),Z7736,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 Z707 77),Z4136,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1550,Z5496,Z1550,Z1550⟩,⟨Z2443,(R (R Z7214 u18 18) u82 82),Z2443,Z2443⟩,⟨Z3202,Z7811,Z3202,Z3202⟩⟩,⟨⟨(R Z829 u72 72),Z4476,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1734 u38 38),Z6839,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2623,Z7462,Z2623,Z2623⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z4588,Z1006,Z1006⟩,⟨(R Z1812 u103 103),(R (R Z6865 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2663,Z7485,Z2663,Z2663⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3696,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1195 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2093 121),Z7005,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2850,Z7649,Z2850,Z2850⟩⟩,⟨⟨Z593,Z3868,Z593,Z593⟩,⟨Z1447,Z5066,Z1447,Z1447⟩,⟨Z2356,Z7137,Z2356,Z2356⟩,⟨(R (R Z3076 u44 44) u59 59),Z7764,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R u77 Z751 77),Z4260,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u91 Z1598 91),Z5805,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2483 u108 108),(R (R Z7265 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R Z3259 u123 123),(R (R Z7832 u44 44) u108 108),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u82 82),Z4664,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1840 u44 44),Z6906,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2693,(R (R Z7520 u18 18) u82 82),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z434 65),Z3750,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1234 120),(R (R Z4823 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2161,(R (R Z7021 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u120 Z2900 120),Z7680,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u77 Z657 77),(R (R Z3988 u8 8) u72 72),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1512,Z5324,Z1512,Z1512⟩,⟨Z2385,(R (R Z7154 u44 44) u108 108),Z2385,Z2385⟩,⟨(R u121 Z3142 121),Z7783,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z778,Z4328,Z778,Z778⟩,⟨Z1634,Z6745,Z1634,Z1634⟩,⟨Z2552,(R (R Z7403 u18 18) u82 82),Z2552,Z2552⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3602,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1111,(R (R Z4737 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1869 u108 108),(R (R Z6949 u18 18) u82 82),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2771,(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z496,Z3792,Z496,Z496⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z4860 u8 8) u72 72),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7049,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z2932 121),(R (R Z7705 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z690,(R (R Z4048 u8 8) u72 72),Z690,Z690⟩,⟨Z1535,Z5452,Z1535,Z1535⟩,⟨Z2421,Z7200,Z2421,Z2421⟩,⟨Z3187,(R (R Z7799 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z809,Z4404,Z809,Z809⟩,⟨Z1659,(R (R Z6803 u18 18) u82 82),Z1659,Z1659⟩,⟨(R Z2591 u82 82),Z7444,(R Z2591 u82 82),(R Z2591 u82 82)⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3645,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1152 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1970 37),Z6978,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,(R (R Z7555 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R Z7089 u18 18) u82 82),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u57 Z2956 57),(R (R Z7741 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z711,Z4164,Z711,Z711⟩,⟨(R u27 Z1558 27),Z5545,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2450,Z7239,Z2450,Z2450⟩,⟨Z3206,Z7816,Z3206,Z3206⟩⟩,⟨⟨Z936,Z4516,Z936,Z936⟩,⟨Z1753,Z6848,Z1753,Z1753⟩,⟨Z2632,Z7467,Z2632,Z2632⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3475,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1013 u18 18),Z4604,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1817 u103 103),Z6881,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2674 120),(R (R Z7503 u18 18) u82 82),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3713,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1199,(R (R Z4806 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u121 Z2106 121),(R (R Z7009 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2888 120),(R (R Z7660 u44 44) u108 108),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z605,Z3879,Z605,Z605⟩,⟨(R (R Z1495 u85 85) u89 89),Z5143,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2365,Z7141,Z2365,Z2365⟩,⟨(R (R Z3102 u108 108) u123 123),Z7771,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z755,Z4276,Z755,Z755⟩,⟨Z1615,Z5854,Z1615,Z1615⟩,⟨(R Z2487 u108 108),Z7271,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3264,Z7836,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4676,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1848,Z6911,Z1848,Z1848⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7525 u18 18) u82 82),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3762,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u120 Z1242 120),(R (R Z4827 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2165 u108 108),Z7028,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u120 Z2904 120),Z7691,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z4000 u8 8) u72 72),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1516,Z5375,Z1516,Z1516⟩,⟨Z2394,Z7162,Z2394,Z2394⟩,⟨(R u121 Z3150 121),Z7787,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z787,Z4344,Z787,Z787⟩,⟨Z1643,(R (R Z6779 u18 18) u82 82),Z1643,Z1643⟩,⟨(R Z2563 u18 18),(R (R Z7407 u18 18) u82 82),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,(R (R Z4744 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1880 37),(R (R Z6953 u18 18) u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),(R (R Z7543 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z501,Z3811,Z501,Z501⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4865 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2276,Z7073,Z2276,Z2276⟩,⟨(R u121 Z2942 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z699 77),Z4080,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1541,Z5463,Z1541,Z1541⟩,⟨(R Z2430 u103 103),(R (R Z7206 u18 18) u82 82),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3194,Z7803,Z3194,Z3194⟩⟩,⟨⟨Z816,Z4424,Z816,Z816⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6822 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2595,Z7453,Z2595,Z2595⟩,Z3322⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3656,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1160 21),(R (R Z4789 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1974 37),Z6986,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2827 u56 56),(R (R Z7560 u18 18) u82 82),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3839,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),(R (R Z4893 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2332,(R (R Z7093 u18 18) u82 82),Z2332,Z2332⟩,⟨(R u121 Z2976 121),(R (R Z7748 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z715,Z4188,Z715,Z715⟩,⟨(R u27 Z1570 27),Z5606,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2461 u44 44),Z7246,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3210,(R (R Z7820 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z964 91),Z4532,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1761 u102 102),Z6852,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2644 u123 123),(R (R Z7471 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z977 91),Z4556,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1775,Z6857,Z1775,Z1775⟩,⟨Z2650,Z7476,Z2650,Z2650⟩⟩,⟨⟨Z247,Z3668,Z247,Z247⟩,⟨Z1168,(R (R Z4794 u8 8) u72 72),Z1168,Z1168⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6995,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2834 120),(R (R Z7566 u18 18) u82 82),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z560,Z3859,Z560,Z560⟩,⟨(R u91 Z1424 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,Z7119,Z2345,Z2345⟩,⟨(R u121 Z2981 121),(R (R Z7753 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z729,Z4220,Z729,Z729⟩,⟨(R u91 Z1585 91),Z5736,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2470,Z7257,Z2470,Z2470⟩,⟨(R Z3234 u59 59),(R (R Z7825 u44 44) u108 108),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,Z4628,Z1032,Z1032⟩,⟨Z1824,Z6893,Z1824,Z1824⟩,⟨(R u120 Z2684 120),(R (R Z7509 u18 18) u82 82),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z343,Z3722,Z343,Z343⟩,⟨Z1206,(R (R Z4812 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2135,Z7014,Z2135,Z2135⟩,⟨(R u120 Z2893 120),(R (R Z7668 u44 44) u108 108),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z615 u108 108),Z3885,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1504,Z5211,Z1504,Z1504⟩,⟨(R Z2376 u102 102),Z7146,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3112 57),(R (R Z7776 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u77 Z761 77),Z4296,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1626,Z6725,Z1626,Z1626⟩,⟨(R u121 Z2523 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1098 21),Z4704,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1857,Z6937,Z1857,Z1857⟩,⟨(R u101 Z2732 101),(R (R Z7531 u18 18) u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z475,Z3780,Z475,Z475⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R Z4850 u8 8) u72 72),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨Z2170,(R (R Z7039 u18 18) u82 82),Z2170,Z2170⟩,⟨(R u120 Z2909 120),Z7697,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z683,(R (R Z4020 u8 8) u72 72),Z683,Z683⟩,⟨Z1526,Z5403,Z1526,Z1526⟩,⟨Z2403,Z7191,Z2403,Z2403⟩,⟨Z3173,Z7792,Z3173,Z3173⟩⟩,⟨⟨(R Z798 u8 8),Z4368,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1651,(R (R Z6796 u18 18) u82 82),Z1651,Z1651⟩,⟨Z2573,Z7431,Z2573,Z2573⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u85 85),(R (R Z4761 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z6958 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2784,(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z509,Z3818,Z509,Z509⟩,⟨(R u91 Z1388 91),(R (R Z4875 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2290 37),Z7081,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2949 57),Z7733,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 Z704 77),Z4116,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1547,Z5491,Z1547,Z1547⟩,⟨Z2437,(R (R Z7211 u18 18) u82 82),Z2437,Z2437⟩,⟨Z3199,Z7808,Z3199,Z3199⟩⟩,⟨⟨Z826,Z4460,Z826,Z826⟩,⟨Z1712,(R (R Z6832 u44 44) u108 108),Z1712,Z1712⟩,⟨(R Z2616 u59 59),Z7459,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3439,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,Z4572,Z985,Z985⟩,⟨Z1788,Z6862,Z1788,Z1788⟩,⟨Z2657,Z7480,Z2657,Z2657⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3691,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1184,(R (R Z4799 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7002 u44 44) u108 108),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u120 Z2841 120),(R (R Z7645 u44 44) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z582,Z3863,Z582,Z582⟩,⟨(R u91 Z1428 91),Z4941,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2353 u38 38),(R (R Z7130 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R (R Z3073 u44 44) u59 59),Z7757,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨(R Z747 u13 13),Z4248,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u91 Z1592 91),Z5776,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2477,Z7262,Z2477,Z2477⟩,⟨Z3247,(R (R Z7829 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u82 82),Z4648,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1831,Z6899,Z1831,Z1831⟩,⟨(R u120 Z2690 120),(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3746,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4817 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2150,(R (R Z7018 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u120 Z2897 120),(R (R Z7672 u44 44) u108 108),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u77 Z647 77),(R (R Z3976 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1509,Z5261,Z1509,Z1509⟩,⟨(R Z2380 u102 102),Z7151,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3136 121),(R (R Z7780 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z770,Z4316,Z770,Z770⟩,⟨Z1630,(R (R Z6734 u18 18) u82 82),Z1630,Z1630⟩,⟨Z2541,Z7284,Z2541,Z2541⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1105 21),Z4732,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1866 u108 108),Z6943,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2748 u85 85),(R (R Z7536 u18 18) u82 82),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z485,Z3787,Z485,Z485⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z4857 u8 8) u72 72),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2207,Z7045,Z2207,Z2207⟩,⟨(R u57 Z2926 57),Z7702,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z687,(R (R Z4032 u8 8) u72 72),Z687,Z687⟩,⟨Z1531,Z5432,Z1531,Z1531⟩,⟨Z2414,(R (R Z7195 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3180,Z7796,Z3180,Z3180⟩⟩,⟨⟨(R Z803 u8 8),Z4388,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1656,(R (R Z6800 u18 18) u82 82),Z1656,Z1656⟩,⟨Z2588,Z7439,Z2588,Z2588⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3641,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1149 21),(R (R Z4774 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1961 37),Z6974,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2792 120),(R (R Z7552 u18 18) u82 82),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3823,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 (R u77 Z2311 77) 101),(R (R Z7086 u18 18) u82 82),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u57 Z2953 57),Z7737,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z708,Z4148,Z708,Z708⟩,⟨Z1551,Z5506,Z1551,Z1551⟩,⟨Z2444,Z7230,Z2444,Z2444⟩,⟨Z3203,Z7812,Z3203,Z3203⟩⟩,⟨⟨Z830,Z4488,Z830,Z830⟩,⟨(R Z1735 u38 38),Z6840,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2626,Z7463,Z2626,Z2626⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,Z4592,Z1008,Z1008⟩,⟨(R Z1813 u103 103),(R (R Z6866 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2667,Z7486,Z2667,Z2667⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3707,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1196 u85 85),(R (R Z4803 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2096 121),Z7006,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2858 u103 103),Z7650,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z596,Z3873,Z596,Z596⟩,⟨(R (R Z1470 u13 13) u25 25),Z5072,(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨Z2358,(R (R Z7138 u44 44) u108 108),Z2358,Z2358⟩,⟨(R (R Z3099 u108 108) u123 123),Z7766,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R u77 Z752 77),Z4264,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1606,Z5842,Z1606,Z1606⟩,⟨(R Z2484 u108 108),Z7266,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R Z3260 u123 123),Z7833,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1044 21),Z4668,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1843 u44 44),Z6907,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2697,(R (R Z7522 u18 18) u82 82),Z2697,Z2697⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3754,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u120 Z1236 120),(R (R Z4824 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2162,Z7022,Z2162,Z2162⟩,⟨(R u120 Z2901 120),Z7685,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u77 Z660 77),(R (R Z3992 u8 8) u72 72),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1513,Z5330,Z1513,Z1513⟩,⟨Z2388,(R (R Z7155 u44 44) u108 108),Z2388,Z2388⟩,⟨(R u121 Z3143 121),Z7784,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z780,Z4332,Z780,Z780⟩,⟨Z1635,(R (R Z6750 u18 18) u82 82),Z1635,Z1635⟩,⟨Z2553,(R (R (R (R Z7404 u18 18) u44 44) u82 82) u108 108),Z2553,Z2553⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,(R (R Z4740 u8 8) u72 72),Z1115,Z1115⟩,⟨(R Z1870 u108 108),(R (R Z6950 u18 18) u82 82),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7540 u18 18) u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z497,Z3794,Z497,Z497⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z4861 u8 8) u72 72),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7051,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2933 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z691,Z4060,Z691,Z691⟩,⟨Z1538,Z5457,Z1538,Z1538⟩,⟨Z2424,(R (R Z7203 u18 18) u82 82),Z2424,Z2424⟩,⟨Z3188,(R (R Z7800 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z810,Z4412,Z810,Z810⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6804 u18 18) u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2592 u82 82),(R (R Z7446 u44 44) u108 108),(R Z2592 u82 82),(R Z2592 u82 82)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z183,Z3649,Z183,Z183⟩,⟨Z1155,(R (R Z4785 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u37 Z1971 37),Z6979,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2817,(R (R Z7556 u18 18) u82 82),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z544 91),Z3833,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R Z7090 u18 18) u82 82),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z2973 121),Z7744,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z712,Z4168,Z712,Z712⟩,⟨(R u27 Z1559 27),Z5579,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2451,(R (R Z7241 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3207,Z7817,Z3207,Z3207⟩⟩,⟨⟨(R u27 Z941 27),Z4520,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1754,(R (R Z6849 u44 44) u108 108),Z1754,Z1754⟩,⟨Z2639,(R (R Z7468 u44 44) u108 108),Z2639,Z2639⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1014,Z4612,Z1014,Z1014⟩,⟨Z1818,(R (R Z6887 u18 18) u82 82),Z1818,Z1818⟩,⟨Z2677,(R (R Z7504 u18 18) u82 82),Z2677,Z2677⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3716,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1200 u85 85),(R (R Z4807 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2112,Z7010,Z2112,Z2112⟩,⟨(R u120 Z2889 120),Z7661,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z608,Z3880,Z608,Z608⟩,⟨Z1500,Z5146,Z1500,Z1500⟩,⟨Z2367,Z7142,Z2367,Z2367⟩,⟨(R (R Z3103 u108 108) u123 123),Z7772,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z757,Z4280,Z757,Z757⟩,⟨Z1620,(R (R Z6717 u18 18) u82 82),Z1620,Z1620⟩,⟨(R u57 Z2490 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3265,Z7839,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3568,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4684,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1850,(R (R Z6932 u18 18) u82 82),Z1850,Z1850⟩,⟨(R u37 Z2712 37),(R (R Z7526 u18 18) u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨(R u120 Z1245 120),(R (R Z4836 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2166 u108 108),Z7030,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 Z2905 120),Z7692,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R Z4004 u8 8) u72 72),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1518,Z5376,Z1518,Z1518⟩,⟨Z2395,Z7163,Z2395,Z2395⟩,⟨Z3155,Z7788,Z3155,Z3155⟩⟩,⟨⟨Z789,Z4348,Z789,Z789⟩,⟨Z1645,Z6784,Z1645,Z1645⟩,⟨(R Z2564 u18 18),(R (R Z7408 u18 18) u82 82),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R (R Z4749 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1885 37),(R (R Z6954 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7544 u18 18) u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z504,Z3813,Z504,Z504⟩,⟨(R u91 Z1379 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z7074,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7716 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u77 Z700 77),Z4084,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1542,Z5467,Z1542,Z1542⟩,⟨(R Z2432 u103 103),(R (R Z7207 u18 18) u82 82),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3195,Z7804,Z3195,Z3195⟩⟩,⟨⟨Z819,Z4428,Z819,Z819⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6825,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2597,(R (R Z7454 u44 44) u108 108),Z2597,Z2597⟩,Z3326⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3661,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1161 21),(R (R Z4790 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2011,Z6988,Z2011,Z2011⟩,⟨(R Z2829 u56 56),(R (R Z7561 u18 18) u82 82),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3840,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),(R (R Z4895 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2335,(R (R Z7094 u18 18) u82 82),Z2335,Z2335⟩,⟨(R u121 Z2977 121),(R (R Z7749 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z716,Z4192,Z716,Z716⟩,⟨(R u27 Z1571 27),Z5661,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2463,Z7248,Z2463,Z2463⟩,⟨Z3211,(R (R Z7821 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z967 91),Z4536,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,Z6853,Z1762,Z1762⟩,⟨(R Z2645 u123 123),(R (R Z7472 u44 44) u108 108),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),Z4560,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1782,Z6858,Z1782,Z1782⟩,⟨Z2651,Z7477,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3670,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1173,(R (R Z4796 u8 8) u72 72),Z1173,Z1173⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6997,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2836 120),(R (R Z7636 u44 44) u108 108),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨(R u91 Z1425 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,(R (R Z7121 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u121 Z2982 121),Z7754,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z732,Z4228,Z732,Z732⟩,⟨(R u91 Z1586 91),Z5745,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2471,(R (R Z7258 u44 44) u108 108),Z2471,Z2471⟩,⟨(R Z3236 u59 59),(R (R Z7826 u44 44) u108 108),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z1034,Z4632,Z1034,Z1034⟩,⟨Z1825,(R (R Z6894 u44 44) u108 108),Z1825,Z1825⟩,⟨(R u120 Z2685 120),(R (R Z7510 u18 18) u82 82),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3724,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1212,(R (R Z4813 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2137,Z7015,Z2137,Z2137⟩,⟨(R u120 Z2894 120),(R (R Z7669 u44 44) u108 108),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z616 u108 108),Z3887,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1505,Z5214,Z1505,Z1505⟩,⟨(R Z2377 u102 102),Z7147,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z3117 57),(R (R Z7777 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u77 Z764 77),Z4304,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1627,Z6726,Z1627,Z1627⟩,⟨(R u121 Z2525 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1099 21),Z4708,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1860,Z6938,Z1860,Z1860⟩,⟨(R u101 Z2734 101),(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z478,Z3783,Z478,Z478⟩,⟨Z1345,(R (R Z4852 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2185,Z7042,Z2185,Z2185⟩,⟨(R u120 Z2910 120),(R (R Z7698 u44 44) u108 108),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z684,(R (R Z4023 u8 8) u72 72),Z684,Z684⟩,⟨Z1527,Z5405,Z1527,Z1527⟩,⟨Z2404,Z7192,Z2404,Z2404⟩,⟨Z3174,Z7793,Z3174,Z3174⟩⟩,⟨⟨(R Z799 u8 8),Z4372,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1653,(R (R Z6797 u18 18) u82 82),Z1653,Z1653⟩,⟨Z2579,Z7435,Z2579,Z2579⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4762 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6971,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2786,(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z510,Z3820,Z510,Z510⟩,⟨(R u91 Z1390 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),(R (R Z7083 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2950 57),(R (R Z7734 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u77 Z705 77),Z4120,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1548,Z5493,Z1548,Z1548⟩,⟨Z2438,(R (R Z7212 u18 18) u82 82),Z2438,Z2438⟩,⟨Z3200,Z7809,Z3200,Z3200⟩⟩,⟨⟨(R Z827 u72 72),Z4464,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1726,Z6833,Z1726,Z1726⟩,⟨(R Z2618 u59 59),Z7460,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3456,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z989,Z4580,Z989,Z989⟩,⟨Z1791,(R (R Z6863 u44 44) u108 108),Z1791,Z1791⟩,⟨Z2661,Z7481,Z2661,Z2661⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3692,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1193,(R (R Z4800 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u57 Z2067 57),Z7003,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2845,Z7646,Z2845,Z2845⟩⟩,⟨⟨(R Z588 u44 44),Z3864,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1429 91),Z4945,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2354 u38 38),Z7133,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3074 u59 59),Z7759,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z749,Z4252,Z749,Z749⟩,⟨(R u91 Z1596 91),Z5780,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2481,Z7263,Z2481,Z2481⟩,⟨Z3257,(R (R Z7830 u44 44) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u82 82),Z4652,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1834,Z6902,Z1834,Z1834⟩,⟨(R u120 Z2691 120),(R (R Z7516 u18 18) u82 82),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z406,Z3747,Z406,Z406⟩,⟨(R u120 Z1231 120),(R (R Z4820 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2152,(R (R Z7019 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u120 Z2898 120),Z7676,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u77 Z648 77),(R (R Z3980 u8 8) u72 72),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1510,Z5321,Z1510,Z1510⟩,⟨(R Z2381 u102 102),(R (R Z7152 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3137 121),(R (R Z7781 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z775,Z4320,Z775,Z775⟩,⟨Z1631,Z6736,Z1631,Z1631⟩,⟨Z2544,Z7290,Z2544,Z2544⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1109,(R (R Z4735 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1867,(R (R Z6947 u18 18) u82 82),Z1867,Z1867⟩,⟨Z2753,(R (R Z7537 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨Z486,Z3789,Z486,Z486⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z4858 u8 8) u72 72),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2214,(R (R Z7046 u44 44) u108 108),Z2214,Z2214⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7703,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z688,(R (R Z4040 u8 8) u72 72),Z688,Z688⟩,⟨Z1533,Z5441,Z1533,Z1533⟩,⟨Z2415,Z7196,Z2415,Z2415⟩,⟨Z3181,(R (R Z7797 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z804,Z4396,Z804,Z804⟩,⟨Z1657,(R (R Z6801 u18 18) u82 82),Z1657,Z1657⟩,⟨(R Z2589 u82 82),Z7441,(R Z2589 u82 82),(R Z2589 u82 82)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3642,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1150 21),(R (R Z4779 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1962 37),(R (R Z6975 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2794 120),(R (R Z7553 u18 18) u82 82),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3824,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R (R Z7087 u18 18) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2954 57),Z7739,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z709,Z4152,Z709,Z709⟩,⟨Z1552,Z5507,Z1552,Z1552⟩,⟨Z2445,(R (R Z7231 u44 44) u108 108),Z2445,Z2445⟩,⟨Z3204,Z7813,Z3204,Z3204⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4508,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1737 u38 38),(R (R Z6841 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2627,Z7465,Z2627,Z2627⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,Z4596,Z1009,Z1009⟩,⟨(R Z1814 u103 103),(R (R Z6867 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2670 u56 56),Z7488,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3708,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1197 u85 85),(R (R Z4804 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2100 121),Z7007,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2886 120),(R (R Z7653 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z602,Z3874,Z602,Z602⟩,⟨(R u77 Z1476 77),Z5091,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2359,Z7139,Z2359,Z2359⟩,⟨(R Z3100 u123 123),(R (R Z7769 u44 44) u108 108),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u77 Z753 77),Z4268,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1609,Z5846,Z1609,Z1609⟩,⟨Z2485,Z7267,Z2485,Z2485⟩,⟨(R Z3262 u123 123),Z7834,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1055 21),Z4671,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1845,Z6909,Z1845,Z1845⟩,⟨Z2700,(R (R Z7523 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1238,(R (R Z4825 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2163,Z7023,Z2163,Z2163⟩,⟨(R u120 Z2902 120),Z7688,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z3995 u8 8) u72 72),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1514,Z5363,Z1514,Z1514⟩,⟨Z2389,(R (R Z7156 u44 44) u108 108),Z2389,Z2389⟩,⟨(R u121 Z3144 121),Z7785,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z783,Z4336,Z783,Z783⟩,⟨Z1640,Z6756,Z1640,Z1640⟩,⟨Z2558,(R (R Z7405 u18 18) u82 82),Z2558,Z2558⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,(R (R Z4741 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1878 37),(R (R Z6951 u18 18) u82 82),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7541 u18 18) u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z498,Z3799,Z498,Z498⟩,⟨(R u27 Z1363 27),(R (R Z4862 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7071,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2939 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z692 u13 13),Z4064,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1539,Z5461,Z1539,Z1539⟩,⟨Z2427,(R (R Z7204 u18 18) u82 82),Z2427,Z2427⟩,⟨Z3192,(R (R Z7801 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z813,Z4416,Z813,Z813⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6805 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2593 u82 82),Z7447,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3313⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,⟨Z1156,(R (R Z4786 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u37 Z1972 37),Z6983,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2821,(R (R Z7558 u18 18) u82 82),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z546 91),Z3835,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R Z7091 u18 18) u82 82),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z2974 121),Z7746,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z713,Z4180,Z713,Z713⟩,⟨(R u27 Z1560 27),Z5587,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2455,Z7242,Z2455,Z2455⟩,⟨Z3208,(R (R Z7818 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u27 Z945 27),Z4524,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1759 u102 102),Z6850,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2641 u123 123),(R (R Z7469 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1015 u18 18),Z4616,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1819,Z6890,Z1819,Z1819⟩,⟨(R u120 Z2678 120),(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3718,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1201,(R (R Z4808 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2117,Z7011,Z2117,Z2117⟩,⟨(R u120 Z2890 120),Z7662,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,⟨Z1501,Z5165,Z1501,Z1501⟩,⟨Z2368,Z7143,Z2368,Z2368⟩,⟨Z3105,Z7773,Z3105,Z3105⟩⟩,⟨⟨Z758,Z4284,Z758,Z758⟩,⟨Z1621,Z6720,Z1621,Z1621⟩,⟨Z2511,(R (R Z7273 u44 44) u108 108),Z2511,Z2511⟩,⟨Z3267,Z7845,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4688,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1851,Z6934,Z1851,Z1851⟩,⟨(R u37 Z2714 37),(R (R Z7528 u18 18) u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z463,Z3765,Z463,Z463⟩,⟨Z1307,(R (R Z4838 u8 8) u72 72),Z1307,Z1307⟩,⟨(R Z2167 u108 108),Z7031,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u120 Z2906 120),Z7693,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R (R Z4008 u8 8) u72 72),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1519,Z5377,Z1519,Z1519⟩,⟨Z2398,Z7165,Z2398,Z2398⟩,⟨Z3158,Z7789,Z3158,Z3158⟩⟩,⟨⟨Z790,Z4352,Z790,Z790⟩,⟨Z1646,(R (R Z6786 u44 44) u108 108),Z1646,Z1646⟩,⟨(R Z2565 u18 18),(R (R Z7409 u18 18) u82 82),(R Z2565 u18 18),(R Z2565 u18 18)⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4753 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6955 u18 18) u82 82),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2780 120),(R (R Z7545 u18 18) u82 82),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z506,Z3814,Z506,Z506⟩,⟨(R u91 Z1380 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),(R (R Z7075 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2946,(R (R Z7717 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u77 Z701 77),Z4088,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨Z1543,Z5472,Z1543,Z1543⟩,⟨(R Z2433 u103 103),(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3196,Z7805,Z3196,Z3196⟩⟩,⟨⟨Z822,Z4432,Z822,Z822⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6827,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2600,Z7455,Z2600,Z2600⟩,Z3339⟩⟩,⟨⟨⟨Z191,Z3663,Z191,Z191⟩,⟨(R u21 Z1162 21),(R (R Z4791 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2016,Z6992,Z2016,Z2016⟩,⟨(R Z2830 u56 56),(R (R Z7562 u18 18) u82 82),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3841,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2336,Z7108,Z2336,Z2336⟩,⟨(R u121 Z2978 121),(R (R Z7750 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z717,Z4196,Z717,Z717⟩,⟨(R u27 Z1572 27),Z5710,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2464,(R (R Z7250 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3219,(R (R Z7822 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z970 91),Z4544,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1763 u102 102),Z6854,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2646 u123 123),(R (R Z7473 u44 44) u108 108),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34347 ok34347)
