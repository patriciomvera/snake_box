import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s21882 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 139652339056726) (lf 1204359) (lf 1204359)) (node (lf 62126769446957) (lf 8559928838321111941132) (lf 62126769446957) (lf 62126769446957)) (node (lf 12839492374438441861148) (lf 8707863089876363362336) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719085)) (node (node (lf 1269787) (lf 900825489059872796) (lf 1269787) (lf 1269787)) (node (lf 137451571470490) (lf 7305757406889440149516) (lf 137451571470490) (lf 137451571470490)) (node (lf 130307766132901) (lf 140753058660456) (lf 130307766132901) (lf 130307766132901)) (lf 9482770506746634698944)) (node (node (lf 53330676293661) (lf 9297969755648862617644) (lf 53330676293661) (lf 53330676293661)) (node (lf 96716463925156082222497824) (lf 8117459183229922230286) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 13429788193594314358828) (lf 3211615)) (node (node (lf 128104447402149) (lf 9150593983432754987092) (lf 128104447402149) (lf 128104447402149)) (node (lf 1941725) (lf 108864805060676) (lf 1941725) (lf 1941725)) (lf 141303419314353) (lf 94569274638376))) (node (node (node (lf 13355901063) (lf 139654620758136) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475564880044) (lf 130851279847436) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 140202699579551) (lf 8707655926492527198244) (lf 140202699579551) (lf 140202699579551)) (lf 141304358887647)) (node (node (lf 51129505521691) (lf 8855446047466539712540) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221912093) (lf 8560226075896518934540) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777095) (lf 8781587024572645507120) (lf 131407277777095) (lf 131407277777095)) (lf 3162395)) (node (node (lf 8265006124671624773784) (lf 9298276000423524368428) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695665) (lf 108861986488346) (lf 141300197695665) (lf 141300197695665)) (lf 62129856897071) (lf 3285391)) (node (node (lf 8560118005452542083208) (lf 9298276037806919712880) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1513271053890756686) (lf 129757136912476) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389599349) (lf 13423181868))) (node (node (node (lf 1171471) (lf 6346436651858344083484) (lf 1171471) (lf 1171471)) (node (lf 1564823) (lf 8707583855704349605900) (lf 1564823) (lf 1564823)) (node (lf 6510321697) (lf 129754184122416) (lf 6510321697) (lf 6510321697)) (lf 70927023808625)) (node (node (lf 990895282853224602) (lf 9150539910550412492830) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472885) (lf 87970459942926) (lf 139101174472885) (lf 139101174472885)) (node (lf 66528037642341) (lf 8560226106682844512324) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 99517413531813) (lf 9298023806540972556346) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 114360215797796) (lf 1630279) (lf 1630279)) (lf 62129856946281) (lf 3383707)) (node (node (lf 130304007577765) (lf 84671522357256) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497220) (lf 9445453626350655242266) (lf 134154714497220) (lf 134154714497220)) (lf 16443547829) (lf 13423247412))) (node (node (node (lf 10671546515) (lf 9297933718055750565916) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 114358605185036) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005126304) (lf 140750776959046) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 116061638510497148659695712)) (node (node (lf 122606352326799) (lf 8265105207707556298792) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575611) (lf 6936696425724523053070) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803273) (lf 9445777909713082318918) (lf 136905372803273) (lf 136905372803273)) (lf 3162443)) (node (node (lf 11745419427) (lf 1080980472224153684) (lf 11745419427) (lf 11745419427)) (node (lf 936859236700815496) (lf 108863462883376) (lf 936859236700815496) (lf 936859236700815496)) (lf 70926084153393) (lf 116558702215196)) (node (node (lf 131403384938639) (lf 8191345235418162102280) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885273) (lf 90170691190816) (lf 8120885273) (lf 8120885273)) (lf 17114833147) (lf 139650862661696)))) (node (node (node (node (lf 106505) (lf 136354475212896) (lf 106505) (lf 106505)) (node (lf 11216124835161333661736) (lf 87970325725196) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1135030266232471708) (lf 9445795903220870905888) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139104127525053)) (node (node (lf 87421711769747) (lf 9298023790048298139676) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026797) (lf 8781496932788888633356) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706081079461) (lf 7674728336952530599984) (lf 134706081079461) (lf 134706081079461)) (lf 3547567)) (node (node (lf 88521357631641) (lf 8265006130714777223212) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228420168508112928) (lf 8707854072781503954958) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 16980517101) (lf 3514795)) (node (node (lf 101716705222821) (lf 9150593984532266614870) (lf 101716705222821) (lf 101716705222821)) (node (lf 6376005711) (lf 130855037943876) (lf 6376005711) (lf 6376005711)) (lf 9445818464106941382832) (lf 13423149096))) (node (node (node (lf 92919001325703) (lf 8264843990133075312664) (lf 92919001325703) (lf 92919001325703)) (node (lf 1387172460931514421) (lf 6493947545257412608012) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1144037465621446814) (lf 8191237164420267802660) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 140204578824383)) (node (node (lf 33537319477261) (lf 8855464061865049227292) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810925) (lf 8560280119092047478796) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143297191) (lf 8781641067768174051376) (lf 131407143297191) (lf 131407143297191)) (lf 3326241)) (node (node (lf 11208532131) (lf 1008916279371497518) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 140747824168986) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 110620845065368920025317422) (lf 3408249)) (node (node (lf 33538393350181) (lf 5903588682303826657288) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079633) (lf 130856782774366) (lf 16175079633) (lf 16175079633)) (lf 8389566565) (lf 126455380754476))) (node (node (node (lf 10604372102) (lf 7822176177757792567324) (lf 10604372102) (lf 10604372102)) (node (lf 4362543157) (lf 6493992581253686394892) (lf 4362543157) (lf 4362543157)) (node (lf 8657838161) (lf 120958896275516) (lf 8657838161) (lf 8657838161)) (lf 70927023743041)) (node (node (lf 1302559) (lf 8264979106917989695528) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 103363622961166) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13282160193960349040680) (lf 8560280149878373056580) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375425)) (node (node (lf 810742502202319010) (lf 1080973874617516096) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127008023060679) (lf 1540156) (lf 127008023060679) (lf 127008023060679)) (lf 70926084202601) (lf 85772107743256)) (node (node (lf 130304812884133) (lf 8117288043145546956808) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376054855) (lf 8191147086930162090010) (lf 6376054855) (lf 6376054855)) (lf 13872528070710125199416) (lf 105565599039546))) (node (node (node (lf 14429642887) (lf 9150368772665060474908) (lf 14429642887) (lf 14429642887)) (node (lf 9150449853405299277976) (lf 129751768203276) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789603) (lf 140751448047696) (lf 15369789603) (lf 15369789603)) (lf 141304359002305)) (node (node (lf 122608365592731) (lf 9150593959243499175976) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 8707583856803861233678) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579047833768) (lf 8781695128555888640080) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211601)) (node (node (lf 15503515783) (lf 1135030264822464608) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249731208) (lf 129754184122416) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 141303419363565) (lf 126454307012636)) (node (node (lf 1071961176731410574) (lf 8781650052977196253192) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120967193) (lf 127554087092256) (lf 8120967193) (lf 8120967193)) (lf 2072701) (lf 15436677222)))) (node (node (node (node (lf 565285) (lf 131956697071716) (lf 565285) (lf 565285)) (node (lf 132504104607919) (lf 103363488743436) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701855) (lf 108862657576996) (lf 69825498701855) (lf 69825498701855)) (lf 9335178535360133824700)) (node (node (lf 837756402579759250) (lf 1080973872201596956) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064504349) (lf 8117459182130410602508) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074085041039229092) (lf 7674737344151785357360) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260685)) (node (node (lf 123705863954585) (lf 9371810775139363586092) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 8707908115977032499214) (lf 141300197744801) (lf 141300197744801)) (lf 139104127590573) (lf 3228009)) (node (node (lf 128105521160357) (lf 9372026976508780085344) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731143) (lf 140750776959046) (lf 7449731143) (lf 7449731143)) (lf 2056437) (lf 131952670539816))) (node (node (node (lf 92369178402950) (lf 7896161310237346398232) (lf 92369178402950) (lf 92369178402950)) (node (lf 103366442524836) (lf 8191048000041778364428) (lf 103366442524836) (lf 103366442524836)) (node (lf 53332690051153) (lf 8707854084876131860516) (lf 53332690051153) (lf 53332690051153)) (lf 1153061709118423230)) (node (node (lf 10478164998020239958042) (lf 9150666010240467468316) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557187741) (lf 8707863078881247084556) (lf 106115557187741) (lf 106115557187741)) (node (lf 1071984270166769830) (lf 8560172059089269456956) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3457325)) (node (node (lf 29140078370853) (lf 9297996781644673400884) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602263833815416992) (lf 120957017227296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 140203907735727) (lf 3539321)) (node (node (lf 59927477755949) (lf 9445363544462503018504) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295916691) (lf 140753058660456) (lf 14295916691) (lf 14295916691)) (lf 16980582645) (lf 102266258800686))) (node (node (node (lf 10403111059) (lf 8855193845887406506012) (lf 10403111059) (lf 10403111059)) (node (lf 8120705081) (lf 8191093036038052151308) (lf 8120705081) (lf 8120705081)) (node (lf 123710025212113) (lf 122058944790596) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590849)) (node (node (lf 52228882915343) (lf 1008916278968844328) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 122055320911886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608659625) (lf 9445777908613570691140) (lf 128108608659625) (lf 128108608659625)) (lf 3547567)) (node (node (lf 1026919682631073957) (lf 9298167925027583557696) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117661167575174) (lf 1802332) (lf 117661167575174) (lf 117661167575174)) (lf 70926084202545) (lf 86871887822876)) (node (node (lf 8707709976289488437388) (lf 140746616209416) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122060220809366) (lf 8191237158922709663770) (lf 122060220809366) (lf 122060220809366)) (lf 1153058410180968632) (lf 131953878499386))) (node (node (node (lf 88520954929289) (lf 900818891990007836) (lf 88520954929289) (lf 88520954929289)) (node (lf 11585104751533025091610) (lf 7305703363693911605260) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 59930430971973) (lf 130856648556636) (lf 59930430971973) (lf 59930430971973)) (lf 141304358772929)) (node (node (lf 8191075032088930599054) (lf 9150611973642008690728) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 107761669537806) (lf 17114325167) (lf 17114325167)) (node (lf 62129722712165) (lf 8781650099156684619868) (lf 62129722712165) (lf 62129722712165)) (lf 3342673)) (node (node (lf 57727649128485) (lf 1080990367828803686) (lf 57727649128485) (lf 57727649128485)) (node (lf 181426532859982) (lf 108864268189756) (lf 181426532859982) (lf 181426532859982)) (lf 132507192074417) (lf 139648446742556)) (node (node (lf 26941189365801) (lf 78074720927756) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376087579) (lf 8117414157129253093408) (lf 6376087579) (lf 6376087579)) (lf 68726792364093) (lf 17047289982)))) (node (node (node (node (lf 13355786375) (lf 136355548954736) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607913) (lf 120955675049996) (lf 132504104607913) (lf 132504104607913)) (node (lf 105785658228184424664121374) (lf 127554355527716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14093889002893577404478)) (node (node (lf 102265185853586) (lf 8412670146501176623132) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570860061) (lf 8781541968785162420236) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 8707755012281399296048) (lf 1892455) (lf 1892455)) (lf 3211535)) (node (node (lf 123708011454621) (lf 8855446056262632734764) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557105825) (lf 87971265249306) (lf 106115557105825) (lf 106115557105825)) (lf 1957999) (lf 3244397)) (node (node (lf 128104984289417) (lf 8855473108646722584676) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712209) (lf 130855843250256) (lf 1712209) (lf 1712209)) (lf 2056403) (lf 95669054717996))) (node (node (node (lf 109962438312073) (lf 8265105198911463276568) (lf 109962438312073) (lf 109962438312073)) (node (lf 1564857) (lf 6936696424625011425292) (lf 1564857) (lf 1564857)) (node (lf 70925010329681) (lf 114361021104176) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841401)) (node (node (lf 103914386186381) (lf 9372062967922403770396) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399599773) (lf 9445777877827245113356) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731273498665) (lf 8560280145480326545468) (lf 57731273498665) (lf 57731273498665)) (lf 3473717)) (node (node (lf 99517145063587) (lf 1008916279774150708) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369576645) (lf 96768029491236) (lf 15369576645) (lf 15369576645)) (lf 139654084812974) (lf 3391869)) (node (node (lf 59927477723149) (lf 120955406614536) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820741) (lf 6936696432321592819738) (lf 6241820741) (lf 6241820741)) (lf 16980549861) (lf 131953073193006))) (node (node (node (lf 10268893331) (lf 7084324429206577840156) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 96766418878476) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490593) (lf 120959567364166) (lf 141302345490593) (lf 141302345490593)) (lf 70926621089889)) (node (node (lf 122606352326811) (lf 1117002670025932840) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 140747018862606) (lf 8523358271) (lf 8523358271)) (node (lf 128108608430249) (lf 8707854103567829532742) (lf 128108608430249) (lf 128108608430249)) (lf 3162439)) (node (node (lf 11342766243) (lf 9372026958916594040896) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147913) (lf 1949806) (lf 128106595147913) (lf 128106595147913)) (lf 70926084186193) (lf 98966515908636)) (node (node (lf 131403519221927) (lf 8781496930589865377800) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120885333) (lf 8560280126788628873242) (lf 8120885333) (lf 8120885333)) (lf 8523849851) (lf 123158187999296))) (node (node (node (lf 101165808427158) (lf 7084387479601361141788) (lf 101165808427158) (lf 101165808427158)) (node (lf 138001528610971) (lf 8560081960708442816524) (lf 138001528610971) (lf 138001528610971)) (node (lf 107598678076773038304280612) (lf 130856782774366) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141303419248833)) (node (node (lf 8191210140077751713934) (lf 9298275998224501112872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221944865) (lf 8117360104038119899150) (lf 35738221944865) (lf 35738221944865)) (node (lf 68726792429613) (lf 8781713150650979549278) (lf 68726792429613) (lf 68726792429613)) (lf 3244381)) (node (node (lf 89464347826474012186542088) (lf 8265105231896812109908) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1712269) (lf 127555966140476) (lf 1712269) (lf 1712269)) (lf 141303419347177) (lf 123155906297886)) (node (node (lf 62125695688745) (lf 6493893502061884063756) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057693) (lf 8191345248612301635616) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792886373586534460) (lf 136353669906516))))) (node (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (node (lf 62126769446953) (lf 8707502790911056789516) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441811996) (lf 9445732852826087604256) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719037)) (node (node (lf 32437673631771) (lf 8265006121918684200988) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705688218) (lf 8117414146134136815628) (lf 137451705688218) (lf 137451705688218)) (node (lf 134705812644037) (lf 130857722298476) (lf 134705812644037) (lf 134705812644037)) (lf 9482770504547611443392)) (node (node (lf 10625756950164884652056) (lf 7084387488397454164012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241712) (lf 8191246159524894654478) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139104396091621) (lf 3277151)) (node (node (lf 97318121824393) (lf 9298167936022699835476) (lf 97318121824393) (lf 97318121824393)) (node (lf 1810573) (lf 114362363281476) (lf 1810573) (lf 1810573)) (lf 9445818464107210014928) (lf 95668786282536))) (node (node (node (lf 13356032135) (lf 139654889193596) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564880040) (lf 140746884644876) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139653010940118) (lf 8707709969688055742500) (lf 139653010940118) (lf 139653010940118)) (lf 141304358887615)) (node (node (lf 33537051025421) (lf 9150593952646429409308) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311917) (lf 8781587004781436207116) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407277777063) (lf 8191345257408394657840) (lf 131407277777063) (lf 131407277777063)) (lf 3195163)) (node (node (lf 1008911880453079196) (lf 9372062976718496792620) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695649) (lf 120956614574106) (lf 141300197695649) (lf 141300197695649)) (lf 69826572574767) (lf 3309935)) (node (node (lf 8560118009301034123400) (lf 9372063014101892137072) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1513271053890756686) (lf 140752253354076) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8121131109) (lf 116559775957036))) (node (node (node (lf 148439304486927) (lf 6420223628153316507676) (lf 148439304486927) (lf 148439304486927)) (node (lf 1368215) (lf 8781370831999322030092) (lf 1368215) (lf 1368215)) (node (lf 70925010313297) (lf 130853695766576) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808609)) (node (node (lf 8117414157133615939724) (lf 8412724190796216795166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472877) (lf 90169483231246) (lf 139101174472877) (lf 139101174472877)) (node (lf 62129454227497) (lf 8781587035567761784900) (lf 62129454227497) (lf 62129454227497)) (lf 3473723)) (node (node (lf 125905692598437) (lf 9150539925943575281722) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468229559387799623) (lf 127554355527716) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 70926084202605) (lf 3408255)) (node (node (lf 103915728511117) (lf 6493947543058389352456) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653364932) (lf 122056126218266) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443416757) (lf 123157382692916))) (node (node (node (lf 14429642899) (lf 7084333436405832597532) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 120955675049996) (lf 12416524441) (lf 12416524441)) (node (lf 1153045214430625952) (lf 120960238452816) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 116061638510497148122693696)) (node (node (lf 122608365609119) (lf 9150548923247225389096) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575599) (lf 8117288046444081840142) (lf 12953575599) (lf 12953575599)) (node (lf 132506789159081) (lf 8191345275000580702288) (lf 132506789159081) (lf 132506789159081)) (lf 3195211)) (node (node (lf 15503515811) (lf 1026943873765376096) (lf 15503515811) (lf 15503515811)) (node (lf 8560226109437932765320) (lf 114361021104176) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129454063665) (lf 117658213859356)) (node (node (lf 131404458745999) (lf 8781641045777941495816) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967253) (lf 108862389141536) (lf 8120967253) (lf 8120967253)) (lf 16980598971) (lf 14228717652)))) (node (node (node (node (lf 565257) (lf 138553498501216) (lf 565257) (lf 565257)) (node (lf 132503030849709) (lf 90169349013516) (lf 132503030849709) (lf 132503030849709)) (node (lf 1826911) (lf 96768029491236) (lf 1826911) (lf 1826911)) (lf 9445872513900345131228)) (node (node (lf 102815008792731) (lf 954873082634993692) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026781) (lf 8191237151226128269324) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307497435301) (lf 8117450194722365145136) (lf 130307497435301) (lf 130307497435301)) (lf 3227913)) (node (node (lf 106113677910173) (lf 8855301941074556616748) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421857) (lf 8781641049076476379150) (lf 106115691421857) (lf 106115691421857)) (lf 139104396091565) (lf 3391845)) (node (node (lf 97318121808009) (lf 8855464099248444571744) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449747535) (lf 140750642741316) (lf 7449747535) (lf 7449747535)) (lf 9445818463007429755056) (lf 123156577386536))) (node (node (node (lf 110511187370119) (lf 9150287705672744402968) (lf 110511187370119) (lf 110511187370119)) (node (lf 1387172460663054372) (lf 6936669403027247153164) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 139652943757470) (lf 8781532974780047196196) (lf 139652943757470) (lf 139652943757470)) (lf 140203773386943)) (node (node (lf 51129505521677) (lf 9150611967044938924060) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810909) (lf 8707854071681992327180) (lf 68723570810909) (lf 68723570810909)) (node (lf 1071984270166999238) (lf 8781650074967428808752) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3424553)) (node (node (lf 15235063971) (lf 1080973873409556526) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 90170691190816) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 110621361578709332567638062) (lf 3424633)) (node (node (lf 26941055082509) (lf 6051162634893771505672) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353737) (lf 140752387571806) (lf 132506252353737) (lf 132506252353737)) (lf 8389566549) (lf 131952938975276))) (node (node (node (lf 11678113926) (lf 8264898035527627112476) (lf 11678113926) (lf 11678113926)) (node (lf 8120639541) (lf 6936714439023520940044) (lf 8120639541) (lf 8120639541)) (node (lf 6510223393) (lf 127555966140476) (lf 6510223393) (lf 6510223393)) (lf 70927023611969)) (node (node (lf 18144022454287) (lf 8265006128515753967656) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401697948) (lf 107761669537806) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13282196226605860028456) (lf 8707854102468317904964) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3408193)) (node (node (lf 1026915284316102818) (lf 8412724209487914467392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 118210990497927) (lf 1605700) (lf 118210990497927) (lf 118210990497927)) (lf 62129856913489) (lf 94568200896536)) (node (node (lf 130303739076749) (lf 7305649318299359805448) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631495) (lf 8117414153830718210074) (lf 122609976631495) (lf 122609976631495)) (lf 141303956283625) (lf 13423296570))) (node (node (node (lf 7895918115861830975622) (lf 9297942725255005323292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 130851279847436) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 122060555403356) (lf 15504007331) (lf 15504007331)) (lf 141304358969569)) (node (node (lf 122606218043535) (lf 9298167911833444024360) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 8781370833098833657870) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052578913616040) (lf 9445777915210640457808) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244369)) (node (node (lf 8486285992611741450374) (lf 1144037464077221984) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 130853695766576) (lf 745551) (lf 745551)) (lf 132507192107185) (lf 131951865233436)) (node (node (lf 8781505959783715618958) (lf 9445732839631948070920) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1549291054145634328) (lf 7674638256163890004000) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70926889492573) (lf 16107765872)))) (node (node (node (node (lf 9597689991) (lf 136354743648356) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766697) (lf 107761535320076) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825364451359) (lf 114360215797796) (lf 69825364451359) (lf 69825364451359)) (lf 9445872510601273245884)) (node (node (lf 86871888846994) (lf 1117002669220626460) (lf 86871888846994) (lf 86871888846994)) (node (lf 68723570860085) (lf 8191246158425383026700) (lf 68723570860085) (lf 68723570860085)) (node (lf 8707908163813707907236) (lf 8117459201921619902512) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293453)) (node (node (lf 123708011454623) (lf 1008916279237279788) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 9445777878926756741134) (lf 106115557171377) (lf 106115557171377)) (lf 15906676909) (lf 3309929)) (node (node (lf 128104447385737) (lf 9298276029010826690656) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302181903) (lf 120960238452816) (lf 5302181903) (lf 5302181903)) (lf 2007267) (lf 136350717116456))) (node (node (node (lf 109961364447366) (lf 8265096191712208519192) (lf 109961364447366) (lf 109961364447366)) (node (lf 1098981675520925860) (lf 8559982881516640485388) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 70925010329693) (lf 8781641061171104284708) (lf 70925010329693) (lf 70925010329693)) (lf 1153061708313116862)) (node (node (lf 88521223397517) (lf 9298239962830412316700) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472891) (lf 8781650055176219508748) (lf 139101174472891) (lf 139101174472891)) (node (lf 1908841) (lf 8781532987974186729532) (lf 1908841) (lf 1908841)) (lf 3244337)) (node (node (lf 55528357437477) (lf 8265006135112823734324) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 127554087092256) (lf 1613893) (lf 1613893)) (lf 140203773452463) (lf 3187075)) (node (node (lf 59926672416781) (lf 78074452492296) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 130857722298476) (lf 14430134419) (lf 14430134419)) (lf 16712114405) (lf 105564793733166))) (node (node (node (lf 14161207443) (lf 9150341751067296202780) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 8707601870102859120652) (lf 8120639529) (lf 8120639529)) (node (lf 123710025212065) (lf 127556503011396) (lf 123710025212065) (lf 123710025212065)) (lf 70926889525345)) (node (node (lf 88521357615255) (lf 1026930677478359080) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 127552879132686) (lf 1564735) (lf 1564735)) (node (lf 132506789404873) (lf 8781713136357328388164) (lf 132506789404873) (lf 132506789404873)) (lf 3195205)) (node (node (lf 3154452519) (lf 9371954901322555981888) (lf 3154452519) (lf 3154452519)) (node (lf 126457260597382) (lf 1818718) (lf 126457260597382) (lf 126457260597382)) (lf 62129856716849) (lf 92369446043676)) (node (node (lf 1433647) (lf 8117360100739585015816) (lf 1433647) (lf 1433647)) (node (lf 118211594469526) (lf 9445615755937240875034) (lf 118211594469526) (lf 118211594469526)) (lf 140754200461496) (lf 136351925076026))) (node (node (node (lf 101715631349897) (lf 8264952078723155656732) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559963) (lf 7674638245168773726220) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930430971941) (lf 140752253354076) (lf 59930430971941) (lf 59930430971941)) (lf 141304224751841)) (node (node (lf 8191210140627843104918) (lf 8855473075661373751336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 114358739402766) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930667) (lf 9445732885811436437596) (lf 68727060930667) (lf 68727060930667)) (lf 3227993)) (node (node (lf 57728186064937) (lf 1117019164847833190) (lf 57728186064937) (lf 57728186064937)) (node (lf 1712325) (lf 114361826410556) (lf 1712325) (lf 1712325)) (lf 141303419363537) (lf 13423067166)) (node (node (lf 35737416622125) (lf 5903597691702104670220) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810525) (lf 8191201133424225517600) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419772) (lf 123159530176596)))) (node (node (node (node (lf 10134610055) (lf 138554572243056) (lf 10134610055) (lf 10134610055)) (node (lf 864788446912544936) (lf 122055186694156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 140202833862871) (lf 129753378816036) (lf 140202833862871) (lf 140202833862871)) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 9445624755439914237964) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029942616135) (lf 8117504237917893689392) (lf 61029942616135) (lf 61029942616135)) (lf 3244303)) (node (node (lf 123708011454617) (lf 9150593961442522431532) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728433) (lf 1261594) (lf 141300197728433) (lf 141300197728433)) (lf 69826572574827) (lf 3260781)) (node (node (lf 128105521160329) (lf 9150621013826612281444) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513271053890756686) (lf 140751448047696) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859795) (lf 98967589650476))) (node (node (node (lf 1155085) (lf 9150548914451132366872) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 8117288045344570212364) (lf 1515687) (lf 1515687)) (node (lf 53332689952801) (lf 120958090969136) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841393)) (node (node (lf 121506572230797) (lf 9372080982320913285148) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 8781713105571002810380) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642343) (lf 8781695117560772362300) (lf 66528037642343) (lf 66528037642343)) (lf 3506485)) (node (node (lf 125905424130211) (lf 9298167918430513791028) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377215173) (lf 103365099356196) (lf 125908377215173) (lf 125908377215173)) (lf 1144046262788341934) (lf 3416479)) (node (node (lf 11068532865974057410596) (lf 122054918258696) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1098999269653364932) (lf 8117288053041151606810) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549845) (lf 138550143057966))) (node (node (node (lf 10671562903) (lf 900814493943431196) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 103363488743436) (lf 16711622837) (lf 16711622837)) (node (lf 141302345474209) (lf 122059079008326) (lf 141302345474209) (lf 141302345474209)) (lf 70926621089857)) (node (node (lf 88521357582479) (lf 7896161319033439420456) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341807) (lf 6936669404126758780942) (lf 4228341807) (lf 4228341807)) (node (lf 132506789388489) (lf 9445723866517553774662) (lf 132506789388489) (lf 132506789388489)) (lf 3211591)) (node (node (lf 11745435815) (lf 9298276011418640646208) (lf 11745435815) (lf 11745435815)) (node (lf 114912455598217) (lf 2097280) (lf 114912455598217) (lf 114912455598217)) (lf 70926084186161) (lf 102265050841116)) (node (node (lf 105015240155279) (lf 7674728314962298044424) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167513) (lf 8781641055673546145818) (lf 5839167513) (lf 5839167513)) (lf 8389615675) (lf 131954281152576))) (node (node (node (lf 101165338640520) (lf 900822190524940316) (lf 101165338640520) (lf 101165338640520)) (node (lf 104466222637210) (lf 8707655913298387664908) (lf 104466222637210) (lf 104466222637210)) (node (lf 128108474425541) (lf 140752387571806) (lf 128108474425541) (lf 128108474425541)) (lf 9482770506747171700960)) (node (node (lf 1318945) (lf 9372080988917983051816) (lf 1318945) (lf 1318945)) (node (lf 70922862567473) (lf 8560136005003482988558) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314408036) (lf 8781713156148537688168) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277149)) (node (node (lf 89464347826477860678582280) (lf 8412679184486756958292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1810629) (lf 129754989428796) (lf 1810629) (lf 1810629)) (lf 132507057856721) (lf 136350046027806)) (node (node (lf 62126769446959) (lf 7305550241306580729868) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718556701) (lf 8707854082677108604960) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768237) (lf 138552693194836))))) (node (node (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795126824) (lf 8781289767206029213708) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15101305045) (lf 9445777888822361391136) (lf 15101305045) (lf 15101305045)) (lf 141304224653501)) (node (node (lf 1270064574955225115) (lf 8855301932278463594524) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1548349) (lf 8560136003903971360780) (lf 1548349) (lf 1548349)) (node (lf 134705812644005) (lf 8707709976285125509168) (lf 134705812644005) (lf 134705812644005)) (lf 9482761497348356702400)) (node (node (lf 10625756967207516225560) (lf 9297996777246626889772) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268288241696) (lf 9445669792535699652622) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16175177957) (lf 3318163)) (node (node (lf 128104984289447) (lf 8855464092651374805076) (lf 128104984289447) (lf 128104984289447)) (node (lf 1941645) (lf 127556503011396) (lf 1941645) (lf 1941645)) (lf 8892402629997261095088) (lf 98967321215016))) (node (node (node (lf 1122313) (lf 6346382606463792283672) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863656) (lf 5903651734897633214476) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123160269340830) (lf 7674728330355460833316) (lf 123160269340830) (lf 123160269340830)) (lf 141304358756543)) (node (node (lf 51129237069837) (lf 9298167905236374257692) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 9445669791436188024844) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108608413863) (lf 8560280138883256778800) (lf 128108608413863) (lf 128108608413863)) (lf 3490077)) (node (node (lf 1008911880453079192) (lf 9372080991117006307372) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197630113) (lf 127553684439066) (lf 141300197630113) (lf 141300197630113)) (lf 69826438324271) (lf 3482023)) (node (node (lf 8560118009301034107016) (lf 9372081028500401651824) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 184725470445649) (lf 127558247841886) (lf 184725470445649) (lf 184725470445649)) (lf 8121131093) (lf 123156845821996))) (node (node (node (lf 148439304617999) (lf 7084306414808068325404) (lf 148439304617999) (lf 148439304617999)) (node (lf 104465954029718) (lf 9445453618654073847820) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332555735073) (lf 107764756545596) (lf 53332555735073) (lf 53332555735073)) (lf 70927023808577)) (node (node (lf 990895282651873420) (lf 8264916056523206393896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100905971869) (lf 1163278) (lf 139100905971869) (lf 139100905971869)) (node (lf 66527500738601) (lf 9445669822222513602628) (lf 66527500738601) (lf 66527500738601)) (lf 3522875)) (node (node (lf 125906229469349) (lf 9298167921729048674362) (lf 125906229469349) (lf 125906229469349)) (node (lf 179226167328839) (lf 129753378816036) (lf 179226167328839) (lf 179226167328839)) (lf 62129856946257) (lf 3539327)) (node (node (lf 130304812916909) (lf 9445426594857286320136) (lf 130304812916909) (lf 130304812916909)) (node (lf 134155184283844) (lf 127553684439066) (lf 134155184283844) (lf 134155184283844)) (lf 9298276040562678857908) (lf 131953475846196))) (node (node (node (lf 10671546503) (lf 8264925057125391384604) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 122055186694156) (lf 16711622825) (lf 16711622825)) (node (lf 6913040483) (lf 127557308317776) (lf 6913040483) (lf 6913040483)) (lf 141304359002361)) (node (node (lf 122606218076311) (lf 8412724196293774934056) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575583) (lf 8191075022739054264334) (lf 12953575583) (lf 12953575583)) (node (lf 136904835670185) (lf 9445723872015111913552) (lf 136904835670185) (lf 136904835670185)) (lf 3260747)) (node (node (lf 11745419399) (lf 1080987069293920352) (lf 11745419399) (lf 11745419399)) (node (lf 1044945627757707400) (lf 120958090969136) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 70926083956785) (lf 123155772080156)) (node (node (lf 855780697969049742) (lf 9445723832432693313544) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510256153) (lf 120957017227296) (lf 6510256153) (lf 6510256153)) (lf 17114816699) (lf 15034024032)))) (node (node (node (node (lf 303117) (lf 139653010145376) (lf 303117) (lf 303117)) (node (lf 106114751783081) (lf 1146892) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825498701911) (lf 103365099356196) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345000124)) (node (node (lf 102814874558611) (lf 1008916278163537948) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723839311931) (lf 8781532961585907662860) (lf 68723839311931) (lf 68723839311931)) (node (lf 134705543946405) (lf 8560172052492199690288) (lf 134705543946405) (lf 134705543946405)) (lf 3178765)) (node (node (lf 123705863954589) (lf 9150449846254446313516) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 9445723835731228196878) (lf 106115691323553) (lf 106115691323553)) (lf 16175177901) (lf 3457381)) (node (node (lf 128104984289445) (lf 9150666047623862812768) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465167) (lf 120959567364166) (lf 5436465167) (lf 5436465167)) (lf 1007733) (lf 125355600674856))) (node (node (node (lf 110512261111943) (lf 900818891721572376) (lf 110512261111943) (lf 110512261111943)) (node (lf 103916265447589) (lf 7674539165976971395084) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843297) (lf 8117459195324550135844) (lf 1843297) (lf 1843297)) (lf 1153061709118554334)) (node (node (lf 51131384602653) (lf 8855473069064303984668) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570745373) (lf 8781641047976964751372) (lf 68723570745373) (lf 68723570745373)) (node (lf 1071984270166999206) (lf 7305793462074738245692) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457321)) (node (node (lf 124255955353763) (lf 7084387492795500675124) (lf 124255955353763) (lf 124255955353763)) (node (lf 9445602264933595480224) (lf 1310752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 140203907735783) (lf 3449251)) (node (node (lf 59926672416805) (lf 6936606350433440595976) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429430984) (lf 129757942218856) (lf 131956429430984) (lf 131956429430984)) (lf 8389566517) (lf 136350985551916))) (node (node (node (lf 11678236815) (lf 8412471988117571960860) (lf 11678236815) (lf 11678236815)) (node (lf 4362543145) (lf 7305649320498383061004) (lf 4362543145) (lf 4362543145)) (node (lf 8657838113) (lf 129754989428796) (lf 8657838113) (lf 8657838113)) (lf 70926889590897)) (node (node (lf 52229017165851) (lf 9150449844055423057960) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401632412) (lf 108861181181966) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132506789404901) (lf 8781641078763290329156) (lf 132506789404901) (lf 132506789404901)) (lf 3440961)) (node (node (lf 1026919682362613922) (lf 8855446067257749012544) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 127007083520135) (lf 1622086) (lf 127007083520135) (lf 127007083520135)) (lf 62129856913457) (lf 13423018008)) (node (node (lf 1062952877965025420) (lf 96766150443016) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 118211661586583) (lf 8560136011600552755226) (lf 118211661586583) (lf 118211661586583)) (lf 141303956185273) (lf 116560715481146))) (node (node (node (lf 1253401) (lf 6862999529118679597084) (lf 1253401) (lf 1253401)) (node (lf 1414164371881811994) (lf 140746884644876) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 126459139874978) (lf 127558113624156) (lf 126459139874978) (lf 126459139874978)) (lf 141304358969537)) (node (node (lf 122608365592719) (lf 8486529186987256873000) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 90169483231246) (lf 17114325179) (lf 17114325179)) (node (lf 7449976939) (lf 9445804936808404729936) (lf 7449976939) (lf 7449976939)) (lf 3260753)) (node (node (lf 1384489) (lf 1080989268317175908) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 140749300564016) (lf 876623) (lf 876623)) (lf 141303419363561) (lf 136349911810076)) (node (node (lf 1071961176664227982) (lf 8781713103371979554824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 8117360113933724549152) (lf 6376104027) (lf 6376104027)) (lf 70926889492541) (lf 16644636792)))) (node (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (node (lf 132503030833321) (lf 108861046964236) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825364418591) (lf 120957285662756) (lf 69825364418591) (lf 69825364418591)) (lf 2089087)) (node (node (lf 102265185861787) (lf 1135017067730141212) (lf 102265185861787) (lf 102265185861787)) (node (lf 33539064438813) (lf 8560181039900245147660) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003056068993060733092) (lf 8191246178216592326704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326221)) (node (node (lf 106113677893785) (lf 8412724198492798189612) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171361) (lf 8781713106670514438158) (lf 106115557171361) (lf 106115557171361)) (lf 16980484269) (lf 3178861)) (node (node (lf 101716705222793) (lf 9372063005305799114848) (lf 101716705222793) (lf 101716705222793)) (node (lf 6375989263) (lf 127557308317776) (lf 6375989263) (lf 6375989263)) (lf 2007251) (lf 138549740404776))) (node (node (node (lf 109962438189190) (lf 8412670144302153367576) (lf 109962438189190) (lf 109962438189190)) (node (lf 134153036562613) (lf 9445426597056309575692) (lf 134153036562613) (lf 134153036562613)) (node (lf 6510338129) (lf 103365904662576) (lf 6510338129) (lf 6510338129)) (lf 1148555359906676926)) (node (node (lf 103914654638235) (lf 9372026939125384740892) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665309) (lf 9445732841830971326476) (lf 103916399665309) (lf 103916399665309)) (node (lf 62129454243941) (lf 9445615774628938547260) (lf 62129454243941) (lf 62129454243941)) (lf 3309873)) (node (node (lf 55528894341157) (lf 9298023803242437673012) (lf 55528894341157) (lf 55528894341157)) (node (lf 178127595274309) (lf 129753110380576) (lf 178127595274309) (lf 178127595274309)) (lf 139654084813030) (lf 3219847)) (node (node (lf 33538124849165) (lf 84671522357256) (lf 33538124849165) (lf 33538124849165)) (node (lf 117661972979858) (lf 140753327095916) (lf 117661972979858) (lf 117661972979858)) (lf 16712114389) (lf 13423198254))) (node (node (node (lf 14161240211) (lf 6641602571436743295004) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 8781388846397831544844) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490641) (lf 130855037943876) (lf 141302345490641) (lf 141302345490641)) (lf 70926889525313)) (node (node (lf 88521357615247) (lf 1035937876733116456) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 129751902421006) (lf 4362592315) (lf 4362592315)) (node (lf 132506789404841) (lf 9445804930211334963268) (lf 132506789404841) (lf 132506789404841)) (lf 3227973)) (node (node (lf 6912548903) (lf 9150666030031676768320) (lf 6912548903) (lf 6912548903)) (node (lf 126458200121478) (lf 1900648) (lf 126458200121478) (lf 126458200121478)) (lf 62129722695761) (lf 94568469331996)) (node (node (lf 61026184060943) (lf 8781442887394336833544) (lf 61026184060943) (lf 61026184060943)) (node (lf 122060220711062) (lf 8117504225823265783834) (lf 122060220711062) (lf 122060220711062)) (lf 136905574121656) (lf 138550948364346))) (node (node (node (lf 828750302635278472) (lf 8855247889082935050268) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001528627387) (lf 8117360102938608271372) (lf 138001528627387) (lf 138001528627387)) (node (lf 64328745918533) (lf 127558247841886) (lf 64328745918533) (lf 64328745918533)) (lf 141304224751809)) (node (node (lf 8191210140627843104910) (lf 9150620980841263448104) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9371810785588751483038) (lf 127552879132686) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 68726792478821) (lf 8707908158857985982556) (lf 68726792478821) (lf 68726792478821)) (lf 3178845)) (node (node (lf 57727649128457) (lf 1117024662405972080) (lf 57727649128457) (lf 57727649128457)) (node (lf 1810641) (lf 120958896275516) (lf 1810641) (lf 1810641)) (lf 141303419363505) (lf 116558836432926)) (node (node (lf 62125695688749) (lf 6051171644292049518604) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725987057749) (lf 8560136014899087638560) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658288700) (lf 125358553464916)))) (node (node (node (node (lf 11208351879) (lf 139654083887216) (lf 11208351879) (lf 11208351879)) (node (lf 8855301943827497320616) (lf 127552744914956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123710025162911) (lf 140748495257636) (lf 123710025162911) (lf 123710025162911)) (lf 141304358985967)) (node (node (lf 18143888236557) (lf 8265105201110486532124) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977629) (lf 8117504218126684389388) (lf 35738221977629) (lf 35738221977629)) (node (lf 13208364209916567371814) (lf 8191291214212866113584) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3293455)) (node (node (lf 864779649745649816) (lf 9298167914032467279916) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197728417) (lf 96767358402586) (lf 141300197728417) (lf 141300197728417)) (lf 62129856929839) (lf 3309933)) (node (node (lf 8560118009301034123428) (lf 9150666049822886068324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 184724396580942) (lf 122060555403356) (lf 184724396580942) (lf 184724396580942)) (lf 137455329886418) (lf 102266124582956))) (node (node (node (lf 147337511141389) (lf 8855446045267516456984) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515671) (lf 8191075021639542636556) (lf 1515671) (lf 1515671)) (node (lf 6510321745) (lf 122057602613296) (lf 6510321745) (lf 6510321745)) (lf 70927023841377)) (node (node (lf 103914654638221) (lf 7822176178857304195102) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557138605) (lf 9445804899425009385484) (lf 106115557138605) (lf 106115557138605)) (node (lf 62129454243881) (lf 8117459212916736180292) (lf 62129454243881) (lf 62129454243881)) (lf 3522869)) (node (node (lf 99517413499043) (lf 9150620987438333214772) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369674949) (lf 107763145932836) (lf 15369674949) (lf 15369674949)) (lf 139654017630382) (lf 3441021)) (node (node (lf 103915728511141) (lf 127552476479496) (lf 103915728511141) (lf 103915728511141)) (node (lf 120960574963908) (lf 8560009910810986151962) (lf 120960574963908) (lf 120960574963908)) (lf 16980549813) (lf 102266661453876))) (node (node (node (lf 10268893319) (lf 8264916049926136627228) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 107761535320076) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564942032) (lf 127556637229126) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926620958785)) (node (node (lf 122606352326807) (lf 8265096200508301541416) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 7231817309306648477710) (lf 4228341791) (lf 4228341791)) (node (lf 136904835899593) (lf 9445732873716808532038) (lf 136904835899593) (lf 136904835899593)) (lf 3227975)) (node (node (lf 11342766215) (lf 9372062987713613070400) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 103365904662576) (lf 128106595131529) (lf 128106595131529)) (lf 62129722499121) (lf 105563585773596)) (node (node (lf 131404458762415) (lf 8560172030501967134728) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967255) (lf 9445723842328297963546) (lf 8120967255) (lf 8120967255)) (lf 8523833435) (lf 136352327729216))) (node (node (node (lf 828750302635278472) (lf 8264979100320919928860) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 137451705696443) (lf 8781442889593360089100) (lf 137451705696443) (lf 137451705696443)) (node (lf 130307497681061) (lf 129757942218856) (lf 130307497681061) (lf 130307497681061)) (lf 9482770506747171700928)) (node (node (lf 35736342749213) (lf 6862999537914772619308) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567457) (lf 8117450176030667472910) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429734148749317144620) (lf 9445804950002544263272) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342685)) (node (node (lf 97318121824421) (lf 9150548947436481200212) (lf 97318121824421) (lf 97318121824421)) (node (lf 1941701) (lf 130854501072956) (lf 1941701) (lf 1941701)) (lf 132507057856689) (lf 138549069316126)) (node (node (lf 35737416605737) (lf 8117206980551277395980) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492374438441861204) (lf 8781641058972081029152) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768189) (lf 123159664394326))))) (node (node (node (node (node (lf 10872832134) (lf 131956428636256) (lf 10872832134) (lf 10872832134)) (node (lf 11216124835161333678124) (lf 84671790792716) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 139103322218709) (lf 8781713116566119088160) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527037)) (node (node (lf 1270064576834273307) (lf 9150449837458353291292) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 35738222026805) (lf 8707709956493916209164) (lf 35738222026805) (lf 35738222026805)) (node (lf 128108474179749) (lf 7305793455477668479024) (lf 128108474179749) (lf 128108474179749)) (lf 3318163)) (node (node (lf 10625756967207516209176) (lf 900825490133614636) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268019740704) (lf 8191345238716696985614) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 132507057823917) (lf 3342687)) (node (node (lf 128104447402121) (lf 8855446079352376918102) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 129755526299716) (lf 5436465223) (lf 5436465223)) (lf 9445818464107209818288) (lf 105564391079976))) (node (node (node (lf 145138219417609) (lf 7895909108658213191704) (lf 145138219417609) (lf 145138219417609)) (node (lf 11363716799950966136868) (lf 84671790792716) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 139653010940062) (lf 8117450188125295378468) (lf 139653010940062) (lf 139653010940062)) (lf 140204578824415)) (node (node (lf 51131384569883) (lf 9371954881531346681884) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661785629) (lf 8191345237617185357836) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407143526599) (lf 8707854091473201627184) (lf 131407143526599) (lf 131407143526599)) (lf 3277089)) (node (node (lf 1008911880453062808) (lf 8855301942174068244526) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7121298999747529801888) (lf 129752707727386) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69826438291503) (lf 3252619)) (node (node (lf 1417261) (lf 9372081032898448162936) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 129757271130206) (lf 16174948553) (lf 16174948553)) (lf 8121131061) (lf 125355869110316))) (node (node (node (lf 1216014783430770703) (lf 900812294920142876) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515577) (lf 90169349013516) (lf 1515577) (lf 1515577)) (node (lf 70925010313249) (lf 108864268189756) (lf 70925010313249) (lf 70925010313249)) (lf 70927023743073)) (node (node (lf 990895282853224588) (lf 7822257249148155150376) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 7084401006900703232156) (lf 96766553096206) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66528037642281) (lf 8191345268403510935620) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)) (node (node (lf 125906229502117) (lf 1008916280579457088) (lf 125906229502117) (lf 125906229502117)) (node (lf 179227241070663) (lf 1441840) (lf 179227241070663) (lf 179227241070663)) (lf 62129856946225) (lf 3309953)) (node (node (lf 103915460010125) (lf 6936696422425988169736) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 8117360110635189665818) (lf 1761367) (lf 1761367)) (lf 8658034793) (lf 138550545711156))) (node (node (node (lf 14429708439) (lf 8855220867485170778140) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 127552744914956) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 130855843250256) (lf 15504023779) (lf 15504023779)) (lf 141304359002337)) (node (node (lf 122606218076303) (lf 8855446054063609479208) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 8560009904213916385294) (lf 17114341567) (lf 17114341567)) (node (lf 9150666052579048063144) (lf 9445732879214366670928) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178833)) (node (node (lf 15503581351) (lf 1117015866312949856) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747592) (lf 127555160834096) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507192107241) (lf 125354795368476)) (node (node (lf 1071953480082833550) (lf 8707863076682223829000) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120868889) (lf 122056528871456) (lf 8120868889) (lf 8120868889)) (lf 139654890217658) (lf 15302459492)))) (node (node (node (node (lf 565261) (lf 126459138850916) (lf 565261) (lf 565261)) (node (lf 132503030849705) (lf 96766418878476) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332690001951) (lf 107763145932836) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513899808129212)) (node (node (lf 102815008776339) (lf 1026930676673052700) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 9445615748240659480588) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229124) (lf 8781532981377116962864) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195149)) (node (node (lf 106113677910169) (lf 9298023798844391161900) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744817) (lf 8707863079980758712334) (lf 141300197744817) (lf 141300197744817)) (lf 16980484325) (lf 3408231)) (node (node (lf 101716168319113) (lf 9298240000213807661152) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 129755660517446) (lf 6375989319) (lf 6375989319)) (lf 1007715) (lf 126455112319016))) (node (node (node (lf 110512261243017) (lf 9150395792063801491480) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702859460773) (lf 8117261023746805940236) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510338141) (lf 8707755005684329529380) (lf 6510338141) (lf 6510338141)) (lf 1153061709118554302)) (node (node (lf 51131384569869) (lf 9150620974244193681436) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 9445723834631716569100) (lf 106115557187765) (lf 106115557187765)) (node (lf 1044962122311188646) (lf 8117450201319434911804) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3522857)) (node (node (lf 1351717) (lf 8264979113515059462196) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 103364830920736) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 132507192058031) (lf 3473785)) (node (node (lf 33538393350157) (lf 8781280757807751200776) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 130857453863016) (lf 14430150867) (lf 14430150867)) (lf 7852564533) (lf 138550008840236))) (node (node (node (lf 95668115988614) (lf 8486258964412544385052) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362543129) (lf 8117306059743079727116) (lf 4362543129) (lf 4362543129)) (node (lf 70925010214945) (lf 108864805060676) (lf 70925010214945) (lf 70925010214945)) (lf 70926889590881)) (node (node (lf 52229017165839) (lf 9371810772940340330536) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298010295745849426076) (lf 120955809267726) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608659657) (lf 9445723865418042146884) (lf 128108608659657) (lf 128108608659657)) (lf 3522881)) (node (node (lf 1026919682631049378) (lf 9150593972437638709312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 1704016) (lf 127008023044231) (lf 127008023044231)) (lf 70926084202577) (lf 123155503644696)) (node (node (lf 1062952877763625100) (lf 120955406614536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609976533143) (lf 7305793443383040573466) (lf 122609976533143) (lf 122609976533143)) (lf 140754200461544) (lf 123157785346106))) (node (node (node (lf 2214797321) (lf 7084360458003596869660) (lf 2214797321) (lf 2214797321)) (node (lf 1414197357364871227) (lf 7231916387398939181068) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1876069) (lf 129757136912476) (lf 1876069) (lf 1876069)) (lf 141304358904001)) (node (node (lf 7010483411371519295630) (lf 8855464068462118993960) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 103363622961166) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 8560289170271767347292) (lf 1941613) (lf 1941613)) (lf 3293521)) (node (node (lf 26940786647049) (lf 1117018065336205412) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 107764756545596) (lf 876635) (lf 876635)) (lf 132507192074449) (lf 138548935098396)) (node (node (lf 1450033) (lf 9445804897225986129928) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 8560081971703559094304) (lf 6241869851) (lf 6241869851)) (lf 70926889361469) (lf 16913072252)))) (node (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607917) (lf 114358605185036) (lf 132504104607917) (lf 132504104607917)) (node (lf 105784551419033653416149022) (lf 122056797306916) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023726687)) (node (node (lf 102265051635858) (lf 8265096193911231774748) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723570860077) (lf 8707754992490189996044) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041038983332) (lf 8560181059691454447664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162383)) (node (node (lf 123705863938201) (lf 8486511174787770613804) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197728441) (lf 9445795893325266255886) (lf 141300197728441) (lf 141300197728441)) (lf 1135039063399366828) (lf 3195245)) (node (node (lf 128105521225897) (lf 9372081019704308629600) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449731087) (lf 129756331606096) (lf 7449731087) (lf 7449731087)) (lf 2056419) (lf 139649252048936))) (node (node (node (lf 900812294652502150) (lf 9150539907251877609496) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134152768102564) (lf 87970325725196) (lf 134152768102564) (lf 134152768102564)) (node (lf 8657838175) (lf 107763951239216) (lf 8657838175) (lf 8657838175)) (lf 2105473)) (node (node (lf 121506840682651) (lf 9298275991627431346204) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021045) (lf 8707908114877520871436) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 8117459208518689669180) (lf 66527500755045) (lf 66527500755045)) (lf 3391797)) (node (node (lf 95119098552483) (lf 954873084245606452) (lf 95119098552483) (lf 95119098552483)) (node (lf 14295834821) (lf 1343524) (lf 14295834821) (lf 14295834821)) (lf 131957436235950) (lf 3375485)) (node (node (lf 59926403915789) (lf 1114120) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 140753461313646) (lf 1744981) (lf 1744981)) (lf 16712114357) (lf 123156980039726))) (node (node (node (lf 115459056910483) (lf 6862963500321660567580) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416622761) (lf 9445471633052583362572) (lf 12416622761) (lf 12416622761)) (node (lf 123710025113761) (lf 140750642741316) (lf 123710025113761) (lf 123710025113761)) (lf 70926889394241)) (node (node (lf 105014166282395) (lf 1080973873006903336) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 130851414065166) (lf 4362592303) (lf 4362592303)) (node (lf 136904835915945) (lf 9445669823322025230406) (lf 136904835915945) (lf 136904835915945)) (lf 3260741)) (node (node (lf 6912598055) (lf 9298239982621621616704) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 1933420) (lf 110514274869385) (lf 110514274869385)) (lf 62129722695729) (lf 95667980976156)) (node (node (lf 97318524477583) (lf 7231970428395444469768) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272597) (lf 8191345245313766752282) (lf 6510272597) (lf 6510272597)) (lf 140754200363192) (lf 13423345728))) (node (node (node (lf 87971199107208) (lf 9297969746852769595420) (lf 87971199107208) (lf 87971199107208)) (node (lf 138001394393243) (lf 8191147079233580695564) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162274341) (lf 129757271130206) (lf 59930162274341) (lf 59930162274341)) (lf 141303956250817)) (node (node (lf 8191210140627843072142) (lf 9150666016837537234984) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 140747018862606) (lf 1581121) (lf 1581121)) (node (lf 68727060930605) (lf 9445777921807710224476) (lf 68727060930605) (lf 68727060930605)) (lf 3195229)) (node (node (lf 89462576903014139050622984) (lf 1135039060915486832) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1941713) (lf 122058407919676) (lf 1941713) (lf 1941713)) (lf 132507191877809) (lf 117658348077086)) (node (node (lf 35737416622121) (lf 78074720927756) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555767837) (lf 8117450185926272122912) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792889672121417788) (lf 131955623329876)))) (node (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (node (lf 1080961229026328744) (lf 129751768203276) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 140202833862815) (lf 7305703376888051138596) (lf 140202833862815) (lf 140202833862815)) (lf 141304358985951)) (node (node (lf 33537319477275) (lf 8412724189696705167388) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 8191291194421656813580) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108608643271) (lf 8707800048277673082928) (lf 128108608643271) (lf 128108608643271)) (lf 3326223)) (node (node (lf 1008894837821505688) (lf 9298239971626505338924) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115288670369) (lf 103364428267546) (lf 106115288670369) (lf 106115288670369)) (lf 69826572574823) (lf 3162479)) (node (node (lf 8560081976655523119240) (lf 9150666050922397696102) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 184725470322766) (lf 127558113624156) (lf 184725470322766) (lf 184725470322766)) (lf 2007157) (lf 105564659515436))) (node (node (node (lf 11544002701) (lf 9150593950447406153752) (lf 11544002701) (lf 11544002701)) (node (lf 1564839) (lf 8560009903114404757516) (lf 1564839) (lf 1564839)) (node (lf 8657838173) (lf 127555160834096) (lf 8657838173) (lf 8657838173)) (lf 70927023841345)) (node (node (lf 990879889489084556) (lf 8264898036627138740254) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557138589) (lf 84671925010446) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500754985) (lf 9445624786226239815748) (lf 66527500754985) (lf 66527500754985)) (lf 3359035)) (node (node (lf 125906229436579) (lf 8265006138411358617658) (lf 125906229436579) (lf 125906229436579)) (node (lf 125358554284229) (lf 108862657576996) (lf 125358554284229) (lf 125358554284229)) (lf 1974385) (lf 3539325)) (node (node (lf 97318390243469) (lf 129751499767816) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184283858) (lf 8781370839695903424538) (lf 134155184283858) (lf 134155184283858)) (lf 16443547861) (lf 105565196386356))) (node (node (node (lf 14429659287) (lf 8855211860285916020764) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 108861046964236) (lf 12953526425) (lf 12953526425)) (node (lf 1013431976714698912) (lf 129755660517446) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70926084087873)) (node (node (lf 105014166282383) (lf 9150539916047970631720) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 6493974567954688507918) (lf 8523341883) (lf 8523341883)) (node (lf 136904835899561) (lf 8707908146763358076998) (lf 136904835899561) (lf 136904835899561)) (lf 3260743)) (node (node (lf 15503532199) (lf 9372081002112122585152) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747652) (lf 107763951239216) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 70926084153425) (lf 13423050780)) (node (node (lf 131403519221903) (lf 8781541966586139164680) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510272537) (lf 8781713113267584204826) (lf 6510272537) (lf 6510272537)) (lf 8523833403) (lf 138551351017536))) (node (node (node (lf 101165808427144) (lf 9297996768450533867548) (lf 101165808427144) (lf 101165808427144)) (node (lf 1126004373065261210) (lf 7231970430594467725324) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 125909316706469) (lf 130857453863016) (lf 125909316706469) (lf 125909316706469)) (lf 9482770506747171569856)) (node (node (lf 53330676293663) (lf 7084360466799689891884) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862469153) (lf 8781532962685419290638) (lf 70922862469153) (lf 70922862469153)) (lf 13429788193594314407980) (lf 3162463)) (node (node (lf 92919941079177) (lf 8855446078252865290324) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613965) (lf 140750105870396) (lf 1613965) (lf 1613965)) (lf 141303419347121) (lf 139648580960286)) (node (node (lf 62125695672361) (lf 8190993956846249820172) (lf 62125695672361) (lf 62125695672361)) (node (lf 12839366271999406669852) (lf 9445723845626832846880) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180221) (lf 136353804124246))))))
set_option maxRecDepth 524288 in
private def p21882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb42138de100991c6e0d8816f1c022d341c981ef06da382c52289a90192039c0618dd7065a183c38d888909fe0bec6d28bc0948b0db44f98da115c526a66de89a9139311546d649a986da29144e48da1135129160d881ef065a183c38d8009148a0bec575c1cd121d1c6e2f685f117fd05be7008b4d02de382c1c9839106f2032438d8c07162a2aec0738bde8e3703241b681b115d62efc073871b14092efe0d8836d177e17c427f871d0e0a1a4c01e8a20977f2ab43508bda95d703241b68aeb17fa039c2f88bbf1b4a13fa5efc6a117bd05be700837902dd2c2e17c820682df382c5a6839107260db40b78a05162a1c6e6d08b0a82df38045a6839102de2aec1c88373001e334a0b7ce0b169a0e440b781b106da0dac27f8d090e36290c55687210df6374a0b7c1b11b7a0e440f7836d0be22ff455689e305f200f434987050e3a1ad427e8207041211bc0e9816d02de013c6f28c329c170dd47004d0986da3422704ca17015e2e4a703c123023e097c1944e0584be00c26e2cdc509fd380e001814a9b77000c0a446a1813e0dac0d78dbb0d421a32700cb4d070e2d3a6ffc6210ae6377c6ed853501ba059c6cf4dfd88820ffa6fdc05b1b3537e61ff8df78dee1ba238bc7170e6a1ba2359c6950d8e1bc46cb402782ea009a345c25f00df0c9c120807a804f0be403782090d661c9c34580269beb039c0614df384820c9a6f8c42300ce0f4a6f7c267048937b6009804a9bd7004c01a4de98de21aa636386a899b317bc66c4de79b3e09142e686849bcb000c0e6814a9bc70cb40e688589bc314c4485c1cd1215377e22c8dac9bbb18ac2134ddb8ae6376631085389baf15cc0e6885e9bab178c13e4dd3888210026e8c25f064d36961b58da49b9f15cc6e6c1cd0f55372e07080490002013422b8375084e0bc406280991b93179413e46a78e421a9a37bc7350ded371e22583a49b8b1c6c68f84009b87110c1d24dc1815a10026dfc449074936f600980489b7702a401e4db999ca1bba6dbc50d0a120b426dac01f1b4d36ce00f80489b6315d429c4bf788962fda6d7c0e1084d36b631084268c0710f44fe45fd8bfa180c2ce4dab80320d5c1a94da984ce00c26d3c0e10091369638a86a18e661a840424da3837a086a6d0c5f1037202bc684c4ff1a1200f26cfc31106460912673c43d08962fe2672c7050d69338e310867a886f10dc6718435087a33ca671c43719ca10bc6734437886e112421f8ce29b3b341c1a94d9b806a00cc13180789b33036c06f82449b2f11141d24d958e0a1c726c9c26300f9364603183d08d9b0bb43664d8f84ca068a6c6c259046903e611e823901f1362e36986e89b131a5436386f09b0f0bac13d4d8585ce0ca26c1c26109c2175a6c0c5910ba535fe34c8d7d8e6a1c5a6bdc2671a3535e6173866f065d35de02d80789aeb020c1384d73847a08e40774d71847201e26b7c2650ba135b61f880d1010935ae120832e9ad3046419646d38e6a1b4a3a0c3af07a51a6e36e87270d351b3e36786d10e7d1afe3a086be9acf0bbc0f246cb89aa057c25743018d960c026b1c2e31ac535961328d469ac7056c10681e49ac3137c2e84d5f85e214da6aec25d05ce086419446bd815e2de2344c6890d79356e2f0862c9ab30b0412a8d578b7a08d26aac0d116311ab639286ac8e5b28dc53180a1144d1cae396872a9aa71ab4392872e9aa3095411a40f58d6e1ca2078c0f1048203d26a7cb1f014a2dd26a6c5bd0c19352e2db825b0ba1352623384ae8d6f1cec35b46cd8bca18c2355c6cd0e5a1aaa6a3c5b10ba135160558b189a87170411b4d4185e218cc0ec82449a7f029404e8b309a7b17942ce4d05988206dc52c4c35837230d20f4c5e51a09079e0f3823f03d134ee1318d369a73016403d4d3780be01ea0b5c12902d5184e06b80d30489183e30985910c1d0a062f182809a6b017c1d783d0919f16cc41b45978b2e124224bc16308d612b2249c5910b320efa198c4930b26125a03fc3b9159d01de03f823d00ed0cb619882390659233646788cb0c862332699c2650b6a1752698c9531322196c4ca49a192aa268431f89a29a5f16fc247471385ce18c2190c26303450c3e190830f04891a1e34387128dab1c9c36a4d2d84ba068c695c23f0651238e13085d691c309942eb48df84ba098c09243c587a2090431843bd877a16541e2483f8b2216641dd483b80c2341a0d2c15f0961067e0cf823b034920de13285d4906720cc41b883b07ae20fa46ec2670bad236e13385d4907320e447188e907ae237a41cc83911c20f6446e483987ba0f8c46d4833906220e41ec883290630f741f188309a53059c693c467095934962d985ce9a47019c21082f307a216643184d218092012c01a803300ce0bbc1318d068d231a4468fc7210df534760ea80449a3716c42e94d19833200d268bc25f065d1b6639986d89a2b151c27e4d1385c607b2688c18b0069343e0c980348d2f1ccc34b4d0d80e20912685c7330d41342638e87050d25341e0af824484db0a241364d0585da0a0a4cfc13b000d23de12f811500f112d625a899f098623d225ac4b5097223da681c15f095920d61f183e907ba20d226cc15f09b20d242574d01896a119423c497b849204d414d8226906b20d44bd8cff80be0f420c2c197030a0912417c137000d093e124824f105d) (q (ReplayFast.packedGroup 6 0x156c2804a41885e0ffa51ec5eb0ab613fa51dcd3506a128c636b8030945f029401e4a2b8332088a512c129000d1d163628744940713fc1b7840088ff11fc246859c93df188434049ed80e2060a4f3c01906ae00d24f1c49b068d27660c580309393136c11249a983be012a4bdc3c9068920c606e82448e8f128429b46fd8dfa00c239dc6cf0be91ce600f804e8e6b1794176827c8e670754483472789da0754295472589420d4a0c1c183032a0912384c0131a411b461c3839e8d8f06c422842db87d220c2136c2db04d91b1636886c48d5f1b44357469f8d8e1a7a371c7350dc51a9638486a48e1b1c9438646b18e4a1ac238fc73b0e711c2e39d870a8d831cec36047058e0a1d1a388c7270e211bce39386f28dbb1c9c36e46e18e661b8237fc7330e3d1b9639986fe86e31b941b846e38dc60dc2370c6e106e1247e0598092920f0e4c02248fb8cee360a47cc3b31b21233e1328d608e4719bc6ae424f84a2093a390c5af12f5137e26f88ce8e071c84381471d8b8e206236dc3c906e20d1437187350db51c6e0eb824489071c14391447b88f6120c2ce46fd863e1b5e00a86d68df70c340ee82228daf005c12246b588a6109234ac6950d8e1bc41cf46a3836e3032350c19900711a3e2f88400887f064412243a9803a0784025419b83360912013cb4f004e0e1c0b743758e6a1a8a0b7c55d171d009e5a68393004e2b240138b4d075205bc04d80271c0210fc1bc809b0d1e0dd4308468f81ce1a82308c611147228ac0508a828c23184404e80ab179518465f880a5177111460d98a5a82df009c5a6838f02de2dda1d4c38f16ed0d9639a868e82df38041bc816e83df0bfc5bf416f804e38045a681ef02de03846de836508a2073452d87ab036631321b2c391151200244ec416f804e296c0138c4d036638040f7816f075237320b7ce0106e606cc5a680271c160d940f786b50c1e18440b780e701861dbc00786928c2306cc30846b59bae37d46d64693995e17ac65a436587222a241c88373001e32ca013cb4d07260e3c1b28ad11c020de401383651c022d341c98375159e02bc4f844578df61c8436b40279c020de45a6839306ca2b540138b4d06ca0e4c3494027969a0e4c1c88e01004e0d9456b845706ea37fc37e4693836227c41b6803d0d261c1438e84ff0bda2b621b2c0271c022d341c78365013610fc04d837906ea115406a86a18126187e000804888ab115455380a71461115605180af17ad10fe22b80e11b7a047c091825f08ae34dc21243659c02009c5a6838f06ca31dc1bc81b1071e0dd421f8dbd01aa03241b68a6506e6115463585738be213fa21fc1b1071e0e445d483750ae6187c4f0843f13d5187e0d8838f00122a9c55a843f887e1a822b9c573036218460f78dcc88ab36940078bd086cb38041bc8364875b23e4475864311f50d96700802703de0d940e68451075a11543d5445188ae03840b743ad83621eaa1b2c02701c236f45a6839106ca2aec00489ec86cb0d94700802706ea03846de8b4d072206c41d686a1087e110655e800913dd0eb6556800913c50e9e0e6891e86cb3804013836501c2115c213866f074d0d96700802706ea0384024801b003a01346de8457075a0dcc213842505e2187c1e983650b2a18446f343a79b96048a013cb4d07260e3c0138e0b074e2c1c5878ae5036202b422043a79c16009c7008b4d071e0e9c22880a9015a0de4553445197f202bc1bc8a3c874f38041bc8b4d071e009c7058e010d6a11440d88b4d071e009c7058e010d6a0be40f7871b065a1f6c1d381cd120d1c6e0d88b4d071e0e440138e0b1c021c6c0f78dce88831104350471b86da33c467c8da115651ad65fc8c0106f20db46d08a3c88a30be41c78ab108a206bc01e80130d26012c38281d30d6a081a13fc2eb04fd11461c78ab10012279a013ce01169a0e441c980271352114438d83790136242c4e480e701260254000805500a2013c1e981e30856189c13e49a986ea1c6c4d48ac1015a2b3a4e4c9c9015202b44fe49c995c602bc4f949a9813626a41bc890b921602a404f80ad145d26a60738095084e37746e4490b921602bc0538a24921728ec0518bba8e370de438d8bfd015e290a38dc0a9015a2ab237ec5730c4236b434086830b6218442cc8df08d430db41b585f11b89009e7008379004d15be3f087d90c861f720b7c04d0a62109a013c16f1c022d341c980271c1615bc5018b0915d206bc01e82f90d261a5438286c70d6a1bf410381d30d42376c58b46a186d617bc223c447080115be705802702de38042b782f908aa38040f786a101ce030c6eb8de28d4307bc4e4832d148a07bc4d4456f83de2fec52081af0ade039c0618dd7065a183c60482fb0bde22222b7ca41035e2fec0f789c9065a183c60482fb0bde2baa22ac1af14d1009e0b78e01169a0e4c0f781b10e360be470580270d4215bc5a68e0102de1c6c705802705f206c40f784550ae61884485842305ca0c9c03383d304c216542cc86110cf51a8606482f9036207bc07380c31bae0cb430788890bda17c455786a117b9009e17c81b1072607bc0138b0d08aa15be196860f0ade2baa586c4270c420cb430787df0adf17b42f88b0c804f0be40d881ef1b7a26a422a832d0c1e0be40d881ef12162bac2b785ed0be233dc01389e4948b0ea448549a99b5a) (ReplayFast.packedGroup 6 0x9bc3a2861881eb3a3c07a896e9d3b008c5124e9b871e25ea748c49507870df4248433d867a123c1c083c297e7017c03c4bb98bb23a4416c490b977203445f945f58bb617d2308c90b0c213a6615184f90be53a5e2d184c51d2b094c2e44e938cb62db2182c5a1098e1722128c2510b420a342ed83051d231b3c2f94e8f8b4e089a746c67504c2346a745c18b02953a262d885ce9d0f0bc43194d3b805e34ea184c65506113a1617485388a570e5c2954d8b9b160e82741c2570b82051411b425b8b6e096a740c563073d096e12d85d497770e4c5dd434b80d20d2c3a04d8584c219b46c2406f84be0454037491f8aa60e9230fc0d50c3e247a73fc16703d539f631280e3084d1a6e34d89e28e0f237447080388d3f1a7c3834e7b815600f2126c22d031e0522102c205049a081a73cc1af015e00f273bc6e70a7e1b4273ac43d0741138e01984e3006139ce22283a09ce31bac6e3423184b208c2295c52b008939be00c80349bef112c1cd44019bee1002736c4db066139ae2db8d8c8a571a74241852a9cd3000c24b83529ccf00641a944ab88ce12aa732c0bd038600fa731c05101a6024a730c0bd007d397e0bf812902911a46348803c9cbb062c1124e5b891211f42ce46c3821a36ca358c431074509b618e83190b1106ee0f9826d03761ac43614e5984b201ea161c2c30c1d395e1c585450741010e1c980429c3f0e2c1cf4bbb8d2e1b645dd80449a13052c0a8812b045e16721a2c013068902161f780a101090d166848dbc80871b6434b834500860f1c70f4e558902145a694c4cd1a51394e1a8805f1b3539461e5805507691be637c86d50669393e30285169c9b0c4c725c18904492f7e0108bde9c93016c2124e478146308a722c25f06550f4e02f83d29c871db43b083d90ec539061c58553073d38fe3b683e30ec938f61a38dcb073d2f5e04b8bd7012538ee002814c9c7310ec1ce4e3797f600c271ac2890f7d38ce1c983449c630e341ce4e2f896e1fa2716c4070b76182a715c35307a538a601784e306cd32161e882da98fb1f143ed82870fa1310615082a7052a24b247ec8fd11b22154143885891b323f4145829111fd23560dc8e2887bf0f7c46c84bb11a929ee63e81b91895240e250853703ca007c1e8835491fb215c47e829d120525ce0d78c35188106a64b98c85035125ce4b98c3514b125ce4b98a7a9c5306d460d49059c52243c4808287120938a67148903052623fa714c28d053e23f202ec05d00b2001a713c38d008935b63c684c7102132160d989729847342c6b64c218d7e09ba543c063000d294e2e1823692e725cc64281b5184125ce0d781ab184506a64b98a870352294a690c061000d05ee16b81f702a605ea525c38d008d262621a83a387120e8a4bec38d073d25e66c5833492e706cc0d681b1149525be2d38d2092db1a2439f48ad897e22b2419c6bf0e6d0f7e26384bd12e50f6e051803c85b720cc16d896d07be0f6c4c0496d92fa0f944c442db87ce0b6c1f0897891a7234c4b7896d098a25d24b7c4c3098e25ba469c8d711b213044694e2589da0e2c3704e238aba0e826d8c6211b6138863748dce9ba7374c1d04e1f8192109270ec3b907f9386e1f683890dc533e61f780a119f1386621e839c9c2f0bc42134e15816e024a709c0d9084938461ab8708961b2b94586417b849a05ea6c0c155097205e2355c6330c5a08e46c044e589ca20da256c16709590c1e1a48741048612ba0b0c00702c209120bdc17b0d560c1a707c50509b60ce42474e0d8006053a0f1c1e301be0132392c35900321c92699c4df1a660cfa705c6830d0216c441b4dff8bc2199c3054dfd803e012a16cc63f05b20c121e2c5910b2a106c1e24dfb858a36326fac38d073e375c0224df18bc218c26f3c56b0a6d14ee310853a9bcb278c2a58dcb0da13626221854f0735347e6c48dce86e30dc468f83fc9bc735640a84de1831a07041124ddb864a08926ebc69f0de1374e37086e695132a243734dcf888a0e726e6c6e707352ff62458bfc9b971b743754dc99bee100a6e2c3ef0dc536b612c80789b4b30cc075c0eb0091360e1c980429ac336f41778dec81db03b46de4d5d83aa011a5e8c09717a2024a384c01906a61c241a84d218496172268ac5e505da18ba686c0e71b7934266fd803299f30ee46fe4cf788ee32d2669c06707a932d62768d148337061c0cd4c33809230cc0254cb380262762657c0eb01da0912619c2ef0e3530360098d1098130ecc1e94c0787960ed2600c13f000d278e1c889e297fb07040a84bfb800605325fcc3cd07692f7e011824497b70e54067804297af0bac13e4bd185d6375203ec25900f92c5e2db8b16979716dc11a434387920d0a13fc5e304fd03860708dbc97830ea46cc8dbc86870e4424d8342977f05240a5848904692eee1a381d3093214da5d4c6dd0df11d1e2b38746962f096c2e94b15800a052a587c25b04691c3e1a3869b120d1c2e387870b08f12c360c18030961318042ce46fd83821bf231ac2ed0bca18d2583c6650c192bae1cb8d1c95d3170c6c6408787de021a37ec56b0316087c37d822503b21bf4572c0731a1929061e7806a8e070fb452046df882e1c0c36f4ae3837e00fa56bc19300612b461ab801900652aee3108422956b0914558c06100ca001a544c697008529166be8a438bd6))) (q (ReplayFast.packedGroup 6 0x32ac21e81e389a615140f143a9994633c45e38ca9086a0fc475541558c3e05542ae80e11e1e10f45e18c7909a6078e1c58dcc82ab187c1c181550aba26243738b2307e238946384155870603845ce4027804e2da44e683a903c6004c1c18dbd01b6055461d8f0f0aaa3bbc61f415581c230f2013cc7702aa26ec00f8027138135c66e58e9a9383187c2ae8da70dc7270421e83b907de0e6c3748d710dc5009e1c38011004d369e1c189b893770e0c2ae89bb1e1e273a4ddcda7137505562ae8f191e1e0e0c1d481e306662b940aa8f1b8022305278cc1e30752004c6de80db1dde004c0708dbd01b60ccc78a835f1b323c0c78bc011182d3c5600983a903c62b940194c77937e0ea40f18013070636f406480db18ee158c5d68eef95ca3bba63bcc7707123c54218839b0dce1b9420b83c9002603845c78d991e063bf263bc0e118ed3c561d481e306662b940aa89e9802230c24efc3311021272e1c5838913be36d44f44027804e272c789c1c71cc106c623881b10be2140276cc19b1db13c4624d84c89e1f0ee421e89890dd235c470d4f0d8dd62622785c5c104693c2657482350b7a1022783c435100d36666fe8db301be36640b081671e0b23e41aa415580263c0c0aa80311b6605fc6cc4f0380e63b3a780c2e306513bfe36c8e9a872313b41c886e29df719e41964ef385ce18ca05dc0bb1d513bae25483549dd3301c2ce4ea9801626da2b6c56d08c539c624c83529b0313b427f4a03836217c40568a029ae30dbc36986f709eb0cd427a83fc9aa7189c2f3470b8a660d5224ec005029d1196232870b093902ee05d8b4e8f0b04a40a644dd80f200c205dce71141a02ec3c244d387de3892267c43d07de3aa223ac3bd05b502ee05d8b2c82ab00cc56b835e817702ec5a3410580222ce2076c051000d02ee199855d1df203b426e8dc71dd635c40368dbd1bda0d140e9802f019212cc2ae80250dd21bbc37886d319ca1aa400880bb020a0e0c01f81551dd2117c26781a710061e2c26984e1040a11d440288091b02354c2e44eeb80b636f205dc09b019203cc08180bb1dd1137607683330aba3be400984e30706133e22f8eea81db0ccc2ae8ef9002603b407583451dde00bc2678387004e1374585c011167d137614284b3025e071c01f807911ee0964133815109b620643e287db05fe03d2267cb0b1de10556259846f099e137426d83350f22205440c815504a616942e48d5302f1041617f844f02092c2e2ae8ded03a60e7c3778ce516161ba43698345002603b40758eef005e0e0c779846f066a0ee45a84ef380f209640a881c716913bbe0cd80308f0b2cd47388a0d1dde2da477d80eb01da066c6de80c901d612cc00980311dfa04bc77980791dfe1594036825904ce112c1ce86f10d52041410182f90f2603d43c24eff870e2e3a77ec01116893bce6868ef29df70ccc77cc35f06893bde0c7817f04893bd602d8244961706c45854ef180222cda505c011141539c65068b47068a0d647388ef11a1a3bd267dc5530ac633ea77acb351de6158c5d64ef39b8e1ba459386f7070633e45d04ef19ce22cd4777c33308960e0c22f83bd17423bb61dc87f29ce30d141ac8e709dd7201c774c43b19cd39c6596855d1ce22d54238833507720e0c5a84e718daa39c26a2c005029115ce0d8857287ff0fbc05083fe887f060421f44a380a202620b5c4a302d533de6be8cf6809b076c02682e5044134fe69f8d4516453b9e0a88d5904493b9640788110976204a075c01b01d53b8e18c82d09dc3035404a4edf81522dd276ecb31015e2cba1ddc3af07753b6e0ed80df009d33c61c5838919e13b66572803893bf0e2c1c389de93d710c422189ea832f0c7c0cb822480cb15ac0324c038862110c6014d21832a06646fe81db03ae36cc3a280131d920d5424b8d209daf0d7c01a4ed58716152c1cd420f82a23834107804a9da715f472a4ed183123b2a6d2c0131b4933ce21d844f19e5039e07380489d9f063c01843a388760e8a766c36906a53b2e1168150846717041194a41859202d4141406583be29044d48539043e0884026806505e609746834ec980ce0912763c2c901160b42762c6ff0dcd34860098d2103053a6618f82249cfb185c40e4bb98c7e2ee2620c5a91d310946328825083770a240dd48d9988223626c4c3871b9d1c9e1c58d888a8f151c39340f5849603d26f3c4591cf90c16326830492f70e4c4bd43db83720f6a4b9c28512e530d60d98c348d4706e43514de18afa3782520c1df1bcd00860108a408c330b9430c4e8f84963a3a6fdc393068d377e06c8dde94a7096452948cf8b7a37ea3a0c05f0e8116ce2d988ce904720843f0865110453b0e18c82249d8308d40a841eb85c607aa75fc5950ba53af62258e309d77064c01c441787da105a291c5230831357e6af853489a3119c2688d029d73110c1d04eb7890e0cfa75ac555073d33de0d68cf69d6702d413980d7012127b6759803313da00d2759c017002a2b940c180389a3b036405a80928d370e4c34d8d1c9d63099c2e94d1986ba3462757ce6304893ab61c68e189c430e347104eab8a8a3aa67128dcc9d4f0e24218839c9c730e2471c4ea58e9e0f843fe4ea38b6a173a750c38b0a8a0e7a74fc38d1b9d39162aa86d08e8b004c4d44619821e3912202c405066e0ef216fc2df0bbe) (q (ReplayFast.packedGroup 6 0x35f4501446b82c611ac25743958196360a114c39507921b7c71940b1845202c435286ba90fb131c4b7487991fa236443c886d051221ba43cc29b051e21e2439c87d10e530366068c19129e19244ca4c198c8e197c4ae4c0d8cb61964320895297fb10dc3fe880907b21fca5f1c6390fbd21f614782a710f92e0e2a98aeb1bae0e9259ec04b05de012250bcb33173e02ac50e49c997f600da49ec14b04ae3bdc36b80ec91eb0ecc03180568f0f1e443c381fb0f05222617382e10bcd20961ab8da68f7f07040c6848102a11ea62e984e68e8b390438dcdd715d51c6606080268e231f3c3e1829310151bfe25d84c70f1d147e3f4851f0fe11b7637386971c4d00a601480068aff0ee41ff45438f7e1f2414987de810b02143738e9e810b342c042454191120a4c43c44d38f9e1f0c14387d889931d6c3ac82870eb912c62ea82da89370dec5a8448f9702003c50a4345942e09360078b82841711146e641db870a2d5a0cac0c1136e06541bf800b1695075e12c8f08832b28340608d98830706f479841038e4e1c5c2a140e7904a08c442a40c19eaa039c0608c0d06ae2d340ca80e7020603040c58cb316a6369412c8bfd16ad040e08180e7002634640c1419581ce004c68c81031d421bbc241854516aa126c2698dec83070d0c5aa410381ce0dcc5a740f39bd2040a060cf550026030476d81950e350306060837901ce38445a680c106fe0d040798ef88183060c06083451695060e1ad8a4701820d6c0c18e111425060e1ad8183142906de2e3898c830737b407981b704160d6c1a0874503ae12c40ed8a17143a126c0098a69091e03ac6d281830afe00c446e8259049a171c536435b801a2cda126c93d026223d2105cb4f01e609341ad820b1bd9123e1a18a1a841738443a281d70962287452f854b04150d6e5a7824d001a38440798b431bca2cfa1a1c54b0dba0d0a105c49b102a082c3d441b781e609341a2848f166e069c7088013036e299c2a0847306b61bfc0278a5f0716126c51b871102da132434386ef1bed1c460188f5104351bfe2a081b703a61bfc52f435b94c20d161ad8344891f0934079848f16862d042a08e110e222cfa36ec6dd1e191c463688dcb13c51bfe24d8f2c891f093427680f30dfe05b4690848f0a8211cc27e87190e2200347888a14891f03cc24746ff802600d41ab848f009611cc2a081d3169e32a438a8d950dfe1bbc05d8ed50936112c5f1448f801a299a126c0c11426083e0068b3c81e7004c68c80e7969603067788cb318322b8c1bc80c1021236f2060c9c91dbe0ccc0098ae3181a06fc1c180c1196636f402d8d61002606fc571874501e6022400386e3092e32cc02d818b181a3b7c199801306be23dc6bb8355044a096467f820f0b2a123a060c0e7049a03024e4c1991bd6004c0188ae31b7a016c6bb88f704b206fc4e481509eaf2b94018471b806201cc038871b1bd93d563a28b588aff15fc0d3830f04493d4e1dc8a18947f0e14506409f950a027c51f4edf870a30660078a0c93970b4476380be81b7036c4e541b5836a30626a7cd4f014602bc5914c3381563b7a0cac1950026012406d8c3298bf026404980b504f930ce0098c329823317c0db8c1099e7111467948d5853e2182351c6a311a93d4602d897184be01e246bc09901890f7e1ef897512e212fc46b4f4f8ed61d7432487709e9b34bc7a5c59b0781235646a8c4c9e930ee45d04f479e4a0522777c151162a3bba7a2c18902fa0912042c0cb010906d60da8c4a93032604326897e9af707046bd4f43870e0e727a0c16102ca091279fc0ab16e93cf65a880ab165935ee2be818d09023b9c76949eb843a07b611d81ec93cb35ec746812683db08e40f649e193d6278421c89e48c27184c04941c5838a3b0a79dc0e504891d363f683e70e993cd61ac83509da3033c6c145b985ce14e2234c1d91e6909361af8cb31b6637f402d81db00f2093411683131da211a424785910b723ce67638f3785060b22798c31b1e613af636a86eb1d793cd60ee8244830b025c02a859c82d7061410f401d803a05aa2b7c6150ade191432588089e670c942c08a2a97ab02bc0518bd49e6306342c082249e5f06f47684f2d8176120c3778ea09b470c646d14f2b8ae2087a4e7c00b139d3ca60db8b3686031adc18045438bd6150a793c1bd04393c962e08d8c9e4706345e442f581ae0bd2790c00106a13c7e5ef83cf06a91af635e8b9e9e3b11dc2388b429e3300640184eef856e025a755c1b916913a6e0578ba29cdf0dbc1fe4e258bda206a6c0c3b917192e4e2f58b928a87150c6c049d5863227526d3c0191a21048e09181269b3300244db412380b6048a678c29f0f3532ae276854509fd32a6276854509f931de5728126983708ec0f64bc986b239ba5e1cae5146127560de822493a712142de8150888f17ac22349cd87722cc24e5c0131e0603846cc4027801e009a4e1c0131a1d27061b487ea9377004c7818bc085670b841598dd48dc704ac0034529898a22a2269c1d301770e2c05d44cf84aa09121d4c1ab1835009e0138b4e82ab14c429984e6817713b42944027801602ec506802716ae05544e583a913aa151430f83831386133c4e943a996ae009c0aa83a90c3e272c2ae86e287530e0c5ab8027139e055607083830c3e05541d484d31e1e151462144d39792) (ReplayFast.packedGroup 6 0xcfc20a833714662a1405383f6882b003c00489dc87d3063427584e9028e0fa410f409f901a1ff420a8778813b027404f8a32813b02745e680a917790276051809d17e912d624084ea892b12543498b7a892b17bc2f68cca88d722cc45b86411175119e45b865911490fde445889507ea22320bec4b304b605f21eec3dd07ee213c25d885087ef131c45643dd90a622c425e88ae87570b941ee417d84b23c2c0be434b85ce133a0bec25900f609640be821704623a2c09484cf061a01e20bec3f704620d2c10f817d028e35b41d543f787560d2c10883e907ee131c203c4bf10290fde37f879087d30b8c0b384ce87c312f440b43dd812e03ba1d5c17d1b1a1704409434b8462062c03e8231028a08640be8259061a341c772417d84620d2c0be83ab061a34121d5c34b0462062c03e434b9b5a11bc182830d021e045404a834b07550f0e6a78a07014e28621a5c23104b204f410b834b099e05a41c98006875711bc1d582308777096403d8ae502523a2a1d5c30d04b2133c0948e8b00f50e4e11a859500ad0d9e74d8a22869b131448d434b91da12d44ce88ef13350ce61fd83f90fe50cde554800f19910c1e170827c860b096417082350b2209f2181c15d0eca0fd43b0415d8ede1fec1fb880a82b305740ac42d58da2372c71942b7819e0fb41c684450d321ba438080470a4639ca0d2c9e30a9620ca0d0c3930e1d067e0078a8482ef033c6ae402d8eda05dc3b385a312163a5c2e4876b0ea612cc25b875f0ed2057c15b82d5005a0d243b183e10e92098c01781a0805b057c0d286cb08d6164c01683ab0aee1d940ce819f07d2098c413402d9c520d9c3a4802d07c2001c031876285ab0b543a483e10ec60d2426c834b00c61b8a16ac2d50eca0f743b183490e810b5601783ab066e0da215bc76d0ec2390c1f3834909b21d242cd83d282ef1db415b82d50eb225bc259830302ee1d8472183e307ce1d943a4875f075634ec3a984bf0ed20d2419c835e82ef1d7c2df812f09661d6419d81770ed212fc3a98f4b02861d5419d812f0eb2169c69784ef0a061dbc1548e8f0d121cfc2fc83f3077905de19d8d2908ce1d5c1838d2f0ec6141c28183dd07c21d543b787650e920aa41d58e8f06d21ae4012802f0d5a1d4c0a981f102ed0c0e3b682d50eb225bc25983030ea612fc3af876908ce0c142df833b09290c163b682d50eb225bc1818753097e1da4233875f09660adc3b08e4307c60f9c1a487650e920f4c1d5859507860d7a181c76d056e0c0c3b08e4307ce1d2469d875e86071d7c19d85051cd90b561818e8305a905660ac80068607170415b876d028a1d4c18185c90b4216943b787610a061d7c26d833b1e990c0e2e082b70eda12fc3af876908ce383a16ac5c10ea60adc3b682d5096612fc3af876908ce125419d876107ce1d2412c823685ab17242d085a50ede1d84281875f067639b215bc76d0ed60d343a9830510fa131c3b787590b9216f42c685a50ec20adc52983ba856f0adc12c874907d21d7c3b2833b080e0ef215bc1470ea61dac3aa81ff0b7a356411a875d050a0adc3ad82d506063084364434d8eda3a0c3ac896f096612ec3af876902be35242338349069a1d8c72183e10b7e0cec3a4849504c600bc69c899e87771d241f483e10ebe1d943b1833b080e0eea485c5a309821722480c4451b92373a479c47708e633222cbc5910b2d23c649d828712a1100e1dc86f9080523be25e88f091db23b448088ef096e23ca480c4c5097e2662476c4c70976130447647b192162b8216bc2d505ae1ec21eac8f9000e0d3c03483d491ff360c6eb8f42906f0b9419448339b9625f214ec29d10660ab4153893490670a7448782ab11fd0a7615082a5053a2402415c83304e1209e41b802d1056001c1ee8063104d069626a81a48bef17dc2c685f89a0b095c122493192620a3c15482a710fd24c6682886d055a24c2682c297052a21da496c2a9052e24b2605cd051815269614482a3053624c24d0cc0d196626844d2895894b71a8c52d4bdb9c72375c5ed4d2197b6375c1d14a3b86ae006401b497392e628ea659c6151a4106063228cb2803b060400e4cfb8aba33ea601c4451805151e0de8e4c84a30b541284397872e151a0b5c47d02d5389e007820e98130704769430584a60c12031c063181136765ef8d9c989b14b421143f183ce24aa114c0d107e210d4114420b870e082c3994c358e6a10a2387c6210a7214d40e984990e1d27be1c689ee940710d450140bb8a8a02ea51dcc35189926a651d833e88db064c5e441df870a1c620b5c12b094e11b2026c1d51be9006e4d4801b03be15c4026816a9c2b166c2484d7f996a35fc3994df79abe07926f5c59b0b260efa6aec3971ab934a62978d289bd317ac2f88b7e875306cc1d44dcd8b8e25d2590c0a51641369e00080349863000c01a41ab835606cc6184da59ea6284a6cac2e305de04924d3c9a5134e26826b8cd211045269e4d289a69a4335c44d089a51a4135c632086490c76256a4d3c655134d269632d864513493486320863912ad269632889a49a1718f44a74cb38c72190c4a84ca9841a09747804c1981f2237a501cd71073927be21a839d11fb372c4bd48d98a7a14dc310858a8417154c34b820a8dbf00641a984d100691aee06c8e148d4b11644f744af888a157473986e90dee)))) (q (q (ReplayFast.packedGroup 6 0x3b620c3c033006a061c57243f7871a0e2c50243e3864a1a921ecc4c10fd90f5e00f8ecc875b23341d6863f0ca2195c4ca43d3840e18fc1cb41538b42054c31c86af0e623a521e0c7150d2e2baa19dc28701e908663c9878f096e1e320ebc7c7050e1f52041c7171c4501f62248b6c80eb20244058639101900ae72c84bd00fa01d415f82c104b236b41858d431d06020c0eb802b07ad075e2048e830b8200d419d83c107623002041c07d1b5a3a0c03a808304320eec00b8034810701d415f8dad097a0c6416081d70106057c5b242dd912e22741ec88a283af096403a82af057e36b4087830b00fa350c09f81d7097a0b74741883885bb1b5c1e9408380ea0af425e81d705ba01d403e81d7097a36b418e82591a8604fc741830b021e0afc15782c102be0f5c041845087af1b5c01a408380560f5c3ba87f70ff2020c3e643d787ae20243e788070ef2020e26d8083012a103a1ebc3d707c61ffc1e9c007012a23d216ec1ff05b90eee19d83bc8757101c40c43a99126211c263889086ef17ac4c743398672228c1dd88a086730ce445b865311610ce632c83f6835703040d5832e860b18e43cb421185c60844197430385ce19b4197426d9a7e1cb203ece5900ea0af403e8a5304b209c41364231981606b4523407d897a01f20d5c2e505c6013a03ec1d700ea0af416e8075057e0b040af807c82bb062c118407d83ae06ac03a82c10fca1fbc03e84f90672204a03ec15d00fa2e820ebc5b700ea09640eb41ab80ea09640d585b703af0c142e941ab835612f4181815d187609640eb433987c61fd2181c075057e0b040af41ab84b201ec03a8dad06160af401781ab0756133a0d5c075057a36b4730811b02ba01f415f82c105ba057c0d58302860b0c7403c4303955606b452742dd8f4a1eb41f187a282bb12f40ae42978752302a0aece5900ea0afc160840914a60af40ae827182fe0eaa0aec075043236b203ec25900ea057403e826d843201e2118ce03006908661858ae480fb057403a807d0616133a0aec25902ba075e03a831900f1057e19c830282bb057c03a82bd02ba0eac529415d80ea0b0415e851703ae0a5c15f838504b208fc11882af070208642b4832f021e0df404a815c846f2e8c0528a2282bb057411b826d0aee0ce45d1426d84da09c404187650c9e1dba138c7d50c9e1f3a136c7790c9e1df211bc76d0fa6020c3bd415d846e2c8c19c815d0eca193c3b6423797a6003c51a421980ea0b0415e825903ae01e428b837704d9075e03a825905820af428b823f0462057c2bc857b0ace0cbc08783ab14a60e0472c86d7006a0d6447d82370b2a16441e9862f08522ff20afc25902be09c4529415f80ea0b0415e851702be0e040eb8e59030e00bc14b8c6d0fda38bc3f341d780ea0af415f82590582145c11f82190462075c1814231823619e419741d780ea0b0415e8517043208fc12c81d7065e19e419c41d780ea0b0408d833880eb09640eb8075046209c60bf807a80eb356412c8bcb04e20b7418287d304b201d40eb823f064e046c18283e30f9d0b76138825900ea075c11f83270236164c1948637021e10341fd85ab0532176c2d3873d0e6e1cac35f82350b820b742cf83e3117e3a5c461459f80ea09640eb823f064e043c3bd42dd85ba35d2206c25900ea075c11f83270236202c206827195d21fec12c807503ae08fc193811b15d21fcc2c9825900ea075c11f83290c6e0c9c087830515d20fe42d288c112860b7404182990bb609c4362873f046a167c2d345a58b260fe412c807503ae08fc1948637064e043c08d830515d216842d285c9098a131c11a85950b8220d44c2866f084d172631b83f90b423a54394871f0f9a169e14c85f48b4b22f446382dd01060a642ed882b0be9164e735807503ae096411f8327022a046c574845188a21d92027c013009d15de3b283e30ec111462c9876084a72d742288b7a82f31dbc3b886390ed9054e129815302f1075e0eb807515d215dc196811b022a1d8458b8e3e8b270f8c3b6458d8c9e18f445c457784b2367c03c452382363bea1e1c8a3113e131442541d784b20f0c0eb4507886a339a0ebcae91ab20ce404d81d716a10ce604d833902b9140e5ae80af014e28a2207cbd90b8e2f72206c3e3103d027e04f840f0efe10343bb445588aa2dda208cb7f16ee10e45b9440f881e104440044e9809207920b2c2e302ca133a1c9c259072512f612c83c288d7008c775446788d6193431c88b487ef193c45943bb8c9a119a03ac25900f60fdc12c82350b2a015c2e08075046200ac03c830d077604f609e800687ef096403c8305021e045404a43e994662a140538aa88787046c03c43ab8252052a19bcd4f0786284214bc6771a95085e05180af17b101d603a8d8c833f067c658407580ea170410c821704b208c47018d1100f501d603a823082fb1d543ad82970edd027604e87d5052a1eba04ec2ad05321e7203acd8d0b6e05f403a83e911ee2b8c19b811b01390cde6c685b704b20fa403a817d07560c347a283371b4e01ea19bc17d1b1a16dc03a83e907560c342678a25060a36342de85b711ee2ba40be807507d20eac0878091061a133c00b8165066d0eae47b8ae3013b285c3af407582fa0c1412c83e911ee075c571811b00ea03040c58da70756024c04e875e866f2b8c7a2821f028e) (q (ReplayFast.packedGroup 6 0x82c52c42fd955a27f417e8a748cef0e146374195941a20cc1bf84ef073206540138b4a85f317c433b82f8906720d41c28832906b0e640ef8ea890670dfc5c342fd8aa61ccc6eb8dc683df07bc5b682fd16b920ae0768244888f0dbc22346ed902e2832353c6a70dd9209e6408c7f189631d405c86210126018c215481786fe205640a8b368ddb1bb46e7481580222d2a400cc511a1a2bc20e1c1c3017200fa2b6c38707320e7c3738bbb0ada010a17cc5f11b8107be17c81ee82970d740cc848702960cfc0a681bd15d11ff61ae848703261ff475d8c3117f609642cf46298c52179a3ffc62108bd1ff61ae8d0e8ff7300c5ff47f9839239523eac0531cb515f60c580c1038215f42408de1043e09c468947cd87720cd23cbc1d30a7e37d23c7cdb907411dfe21e8df91d591df661186e68ef717bc22184011c610d1e06883468d1f02bc34747798ab2370a095c14b02a204ac2e1859c8eef175434247758baa19ea1dbc3b7067d1d8e5b283b916bd0aae31f8645103d05de6eb8176854f0aac15387ae85230a4c148876e84671f443b582910f8905a612b81450465058e0b18169000d1d5e1788f408e9b0e1c71e47499022131440c46db87da1b6a33fc67f0d0912e648b8915097223123a0c29f044d13f605481b900790f0627683c109f91cfe23d80ba808f34840678046868f10c447f42a5870e3d0c6e5834682030a94080472182b614da380c00f14391a8e11e8df28be7003c50842278b5a089c4b685f28d27358c29c430183e60c0439046758bc216c4583465781b20cda2e9c11b1a2d16fe61c81d515e516d611e82430345166e17484e88b2f016c2fc43e38aea0f8a2abc01906a10e4e151892c84cf099c69b430384c20c0a0f0c059072500760f0801c8a8316c433a44f7847a3c7a19ec5bf067912461708255055e0ca215cc2b90e6911fe17185b8883f107c366447b95e21c0461b4409847634aa113c249044d0f1612e84f6877f0d9471043b18aba1472165c00f19a10a5e054851c84a70a1c5bf421597761b9a0e7c23d1ad506d600c8f34835323f44c441438a820a1c14f887e81cf01c403680e106e600040d48453022e044408d845906fe00d42cb837d02860cfc1d884931bd638b41df85c30b6a015c04a82ed04e60ba42158409036a340c29c83c51a22085407386a30ba6299a073c6ad16fe0a7442c88d501cd06d60cc819309aa074414b869316fe0a743aa4143800200d41be8e830b6606d402b88f50b2a166c2158dff0c560bb41658337028606640c981d1052e1d520a1c46f006a3a442c18d11028621e45bd825316ba12442ab885e836b025402a827905da09cc23f847b039e183c0da85d30d461ab45bf8e9b0c5f215446a88588ba7288c0e786ad14b6171c14e88b9116e18fc44341b5839e287430781b50d5a2ec2248cb7b16ba2a1457d85d3197506a6000837b06fa0dfc24880e31bba109c21282e705da0bc403188f50e760d4c01a86df067e37ac68186571456064c0e681a90f4112461be800100e201cc01a81871b3a3bdc0318e1300ae16542cd83b109220cfa2cbc00100e201cc01a8d070b2e10ac73380628b2f01c40398001006a341c22c837308362b944f681871dee056c3a0873f0c5e0cfc1be85968e830df446c473f884a10ac2298459092618ba39ec3bd07691cee05a80d901291cde3978bd68e6318a429c472f80aa396a396c0d309451b3e2408a1c856f157c5b640ad8d9e0adc05480ad143119d633a82d88e571d343f1471f96fe06bc5b647178f561e040fc87988b1f15dc5ae444d8b8e11344b344f983ba36c21e2c3c50b1614e223ccd7d0dee110c2f58e6f147904ce09984f90b52131474b872f0e521c3438f84790b1e310238ac2f70a7e080c3c346cf9dba282234fcbed087a2faa2fbc239047608f458642b78bee3cfc15b8a828bef3b7451c40ed802a03b225ec25f05c612f4122805f085513de171820d065d0c2615f8d5080bb13dc10083090d9e17da014c26300ba00a403d421384ba084c194469584ba084c1934135898204d407a4131898e04c407a451d8d2a00f228dcbdf06a90af612a82bd065102c62d682ab0161106629a81670a710ade0568a10808f0fb41c68445056e386c28e851b008e1a7c20c470f8ace14d2381cccb11e6309a380c1d518a90a5e118829714d11abe149885484630a5c11846ad8d5e1ab2041c4430106290a37fc98d131e19444a646e390161b2e40486510fb119fe296867e8d930c7435246c589da1b8235fc995132e19444a940f7847a08e407b46af8d5e243c31c890c8d5f191431f89208d5b2494488865112451a4e65989a712211a2612a825d029919de1b784fa8ccb08fc11c81a28caf135468145f985ca03da0aec38d1512386201cc18b02ba30c47a380388beb15c40cc86fb030d174e0d983c11969172630a85388b6f00641ac80368b57360c6eb8e448b4f0f2c1aa45a58ed608043ae4023804612a41a9439b9bf20e6a2d0c3ed0e060a941fe459f80ba01e22c9c2f30a7115ee2ff859c8af3117c23185691bb115de3a9876b04061d721fcc6651be10b6613085d0820304041fc873b05b1133e1778ab4897b0bbc77a42278b5a0a7c11344518b6a3ac2207c5b7161d10360458d8680d301a45434409875e38aa203c19917910fee1b7842f1c39061e0c38017002a) (ReplayFast.packedGroup 6 0x15a46ec862109fe059c1f7cd9503c90e6e1f7839a8b5316a45dc45ab94823b8a2d0c31d08b9160e2b486050d9116060e48eca8a770ccc04c4537802a003c00489da86830d0429c44fd814e28b2276c0cf1aa90f862da8d928757038c6ee435b88662a921a0c0c7068d0cce39a853885ab10bc2d042a58d5a07f44ad8d0b12b9071e3338df0834b37dc29b414b8756131c1f040cb90a22134260885281531e443c684c10f25011e00a8b4e807f0dec5cf4015802a00fa021c54f188500fe01f89b6802b002400a403f807e0d6c05c814b0a7500fe1a08015008e010c01f80a9165a1af4152809b16f227bc0518ba501962c92054c0a916f100fe1528043008e14ec2b680150aaa16ac16a80c9078e06945968015169200fc05786b516a106961bd8c3281fb347c27e40478086011c5aa4043854a010c1ad81c70171011e2b68015070e1554755851c80872cb429d82a516aa15b472286ef0e0a1ba46be86f70aaa1d3424c8df503a60b541e385ab01921b9c69081a501722d645a9842b0086011c1bd8615085a2d6c07e8b50854b0ccc05c41c7831606f476187971b4504060078b4a81732d1c29d80b906b60dec0e382a50ffa2d441c380150ada04041ae81b3014a020c5ac803f1636377c5ad42a58a7602e41ad84ed158902e62b680b91c8a2d5205cc56d0b020a9437386dd0db2074c6fd849909de0e6405c88d9007d0a961528b5301c22b122c0c53b038e0dec79e8014838f2d1c2b681c7002915b62b68b568aff02bc5ae456d86fa14ee5a5800f002914ae6a88e5c8a4f1e2c0fe87d889ff15a429a439183920e4227dc471077225e227ac9bb13ed052e68c835d0006052c35044ed86ba270a223c5d70e3903f62f586610cc612dc07e844709f512be2af8dbe88df26bc0608a04872315a4727435b86b60052103c45d100d081622d8f06802b0054506410189da06cc2a983870e6607546bf86990d3a14ac36e83651afa0e446728e23007a32ac2ee8207040a18f42d4810088a70d740098b3d030d10062b28eb8876f003461443b1801a30521b7c00d16710c260068b4285f300345a240838886388c374808308f2076e23783b6838f0e1c0d983b0802b0e0c00a40cb8d76114c06c809500c630d205ccb470e8a2d6201fc9ef16a500ee23087e4802f02cc571401596a2205c01d838707320d041bf8401004a00fc0df8ae3070a026c06580b901662cb400b84451b9e12cc37386d9170e0c244f18015176502e6200803f102e06fc571809b01820dfc01d83870682032c0e180b3165a005c2228dcf0966155437486f71afa02e423882f91592379400a8b7c8173030457883871b9e1b9c36c84b3088a06fc571809b0682278c00a8c54807f076c1bf881700760d0401f8b2d002e391406586e90da6082c1b78c37070e12bc05c81c686df391437386d90d2e155425980411da237d46fd81d3093211ec277839911b2314201fc81706fe032c5a580b3007e069c7898387169217c45a3855d073e1ba437b8d7d0da613fc0b2c36f02c910061bf8ea916950e5602a809886970fb421884010d610d1e39a80948667030456241c789de0e640e342ff80a63bda0efc4451659065e3be8ea68197032c1bf8b4a819700ec1a08197165a005c17f81df1646032c56780c1139d032e06585ab0ced077e17f803b0682065c00b8b2d070e0e645918b6500163a044dc86e703be1a5c1ca8ace86130c240ef838515a90c261c289be85ff065c1cc8b2d070e373c04286e90dee111417f81df0afe2afa17fc197165a0e1c6e7800b0dd21bdc67c89b4810b021458d42fd8b02376a0cbcb511636002c17f8ef107320d2c0df8ae3136e0bf40c5833307320d040cb8ed70006380c0a485c1061208943cb821a832f0fbc1c38347031614fc72e8197061a0454518434b85fe2d1c1f783870aba0d1e36886e90dee1b4c0b28dc485ff19dc17f834b00162b8c04d83851cca2dec0df8399137e2c9c0ef818b07de2b543bd8347176a2e9c22c8ddb008639da1a5c2ff070a2c9c1cc80271e262dec7a483ef014e1dfc56a42ff870a3bf2152c3871405085600589be841711c43e641958c56038c2154165887a0ee427a40478aea14ea00dc1ff0ec5005e37680470036283200ac18b0dce1bc434b86a9120e074c10d82f7020e01b44ec8003002a005c70181491a920d2c29e401b96aa05942b88b51165a006c10a8d8882cb2d4459681db0036059461f8085088a13bc28c8387073215742578bc51c46348437786e70e0a1a5c4838d8303a6032441386370bd60bfc2c585c90cc505965a3855d1a4215b45a9401b96a20e1c596820b003603045698ae30136062c0df84450ae2065411282f702ca276403686a7020d0596001801502ca052200dc37f054a006c4d9800b1595082e1bf820a85fb077c562420b83b613bc1cc8b4b004e2b120e3cc45004e2bba0cac193037e3caa00dc1bf0035011e376819505fa283459681c706fe13bc1cc8ad318da11145d7820b008e395c3738697120e360c0e980c9054a2d9c0df818b043e086c2c186790cde109c63a42a5970a002c4de41c7965a0dfc5628b5116b22d2c2228e570dce1a5c48381d30a8a1bbc382820b00160a9429389b703262d1c0df821b043e0bdc2c08b5b0bd6198a05cc0b9038e00fa17ec1950dda076c5338a69165a35ec17e89f114d6))) (q (ReplayFast.packedGroup 6 0x30c330856b01f20774186884f0a721cd409040f981ee0cdc330837d0442030c37e856b01f2051420786cf032f0da41d440f981ee198413d80f9066e088424480c30dfa0df40908325063e0b645ef84b107b9048607c80f7066e1984110848901861bf427f856b03820df443c819f0242062412585d106550486330856b038208740e98ac90dba21541c6842d073e157c5bf83e3157617ec1e58e5a81f303dc19b866106fa088424480c30dfa13fc0e0856b032e05146a88d8d046a087407c81d3024210b41b4885510f6216c1448880832f198406180f709fe07042b5833709f2077418685390e6a065a27cc0f70186088419b866109121bf427f81c106fa09ec27c8529063e0b645ef83dd0276141c7a243dd83820df42b5850f07ba119e49888610d5e215a1eecb7f033e157c1ee821f116214cc2334529866e065e43c8b7715922dd40cb8b1e89f303dc330827b01860704192887916ee030c19282210cc21bf427f856b03820df427c818902763d145ef850780d21b2227cc21d03a621542188b74844303dc06286610ad6070428b822109db16f46a88e4b1aad0a0631084590d05088611080f70cc215ac0e085170502030c37e837d1c1a05440c483370496351c195830d09633d1420ac3cf0d910cae43c8b7f06d20caa125c4f908b20c940918f44844303dc330856b0382145c14080c30dfa03ec1be80c5066e105411082d303ba0c3429c88790c4619d45bf824b0abe067a125c85f10ce22c443a88a9110a092c1804415866e03142078d570312032c20a8a1c86572244440865b1125088607b8337018a19842b581c10a2e0a0406186fd06fa05ac70681511e8a08846f88539041a21e47a78b7e844318042fd80f18b3a0f3436440cd981a34c44c686451299029e0538a348197032c06684c70a51033645884c31155030e07b84ff0cc207041be856b02d60c3c13d80cd091203c4061801903160ef41108bbf029235cc7928d510066087460088f50e16090a110c0050a1e354c77440c381ee030c308837d0f9903c633080cd01ee0c3c0e0837d01e2103c7928507104d03c613d80c30c22141c1de845f112e21744398b6f07722dd2066c4ff061e03dc2b586610382033407884b103123d141e784f7085614cc310832b044112c633081c10ad63b9c28b42438a6a0d2421540f18ad619840e08517061e0df46b980ef1aae090c0a8859303160da2066c56b0cc2070428b80c30c220df407884b10312355c3a8881716ee1ec427680cd15b512c6061861102a2103c2de8d8d0a0e12c2187c66103821e5a07bc56b0cc2070407b830f1bbe036402a84890a1e14ec028872f081e35443138d710a6a179c2158b7f011a0d241b388508a77036404980990e6a09f4213827902320d06426822480ab15ac398884f00a90c3e07b856b0cc2031c29d84890a1e1cdc31385e7061e0144047840f1aa2109c33e8462861f1984063853b0ad620cc33080f7068215ac063853b0e6e189c20c809301ca0914426850f015a0704112830f04c215ac40b876b0ede1db43268b7e8a7707042b58829106a01421c9c7fb120a0e4c49a828f12810d062b581dd01d20d0207bc66101ee14ec42788468d9f26f400486ce90a7214c0078b8a90ab2b2436e8e3085970b2c55c4853951e002c4d84851912a216c1518880909f07042b582390ffa355c0a28516908f15ac41980558382145c6ac8055044914ee07b856b0cc2014429d866101ee1cc40288847109b06245ef899e908f19842b580f70e6212242878051109a1bf40e0837d109e376c112811906d210dc4284839908e20e4553800f198d214649c8913055225a2427cb771bb608945bf82d9023210e41b4896512d219344b3473180a215ac0e0851702a2015429dc1dd01ae14ea02acf451baa1cb2028c56b0382001402880550292053c72d81891e8a11a4398484d81ee19842b581c110521cdc73180970e6a09e420c82451e8a3a62423c4390862333c0078aae9073110c5d540f78ad6198406380f7106620d60e085171052355c0c48b149067070424481451aa20892414cbd10a2d03de06380ad01ee205e33081c10eaa1e5c3ac82a9051e1dbc6ea875a8ffb15ac0ee88168ff70bdc4d289048f1b1f0c3d282a9051e202c6ea87ce8e9b1e843e082a9051e1fbc6ea87ca81ef13fc33081c106fa15ac5bb878d0ff61ff400c818b018e03dc20788271e4a096458a874c904f031c05684b1877a117c44b88a307ce20a207bc661031607040b58e5f02a205242448005012e024c39b80f705d616641228ec9067a016c25848178a720b9c10e47fd935a003c4eb47fb86fa00943f9c0ad018e1f361b4875e8f2f15ac0ee853905ce08823c6c43b08622fc22c9c56b0efa07742c9477d9d921dee5ef83508e9b30046ab851689ff13fc330473399e61fea382cb6d0b8e3292376c04716e109f639a8e8504f91b661b487e48853038c31584288da318e464046c986d20d42258c45f09610f5e29783d68d77069412183d108d51ad63cd879d050e1e7a353c41b06a11a8620d84608d3b201c3268808884310841aa469983de1d7233cc04716c119861c286608cef0e34561466f88d60912331c3e70fe50ade2b182b68cc328341be8e268c2b011c5a6419d947606742eec23d07a117260238a5e8b830e241c68b0289ff0704032416788b2) (q (ReplayFast.packedGroup 6 0x13f435a40f587b21d343f680f50f81105633285690cce1b0c1f1440d8cd20c8c20c81a2850f006c08f80c30ad2049c333867308320a1a1ecc7eb07b21f9a143c0550cca15a42da8d050bf618dc330816b04fa061419b851506fa21e43b4401b8186015400d422786921b2200dc56906fa14541de83690fc61fac3c4801b0f41059e6ac879282bb02a435e411f818617ec2b4863700aa198409780ad018e1d9c3b5811f0cca029c132825704ba1db43ac875d098203d4143827d0eb5047e2b4876b0ece1d4c2618b6703fe14543aa40c38ad20154330851706fa069c0ae8019006200cc0c7817f105e04dc0a08227137606941f48167024a047c18880c301da03120b3c5690cc2063c0bf81a507d2059c216840d023a026c062808d03ae0e72206c6710d250fa607c883a844f19840a0813702fe063c2b480ad018e0fa420684e50b2209f411386950cda0b8e1718538844f18dc330812f09de089a206c6850cf6188c34a43e98ad215e422f84cf0c42090a0aec6610ad2145c02a87d309fe05740a085b50cca0fa406284151b1e128a1f4c0c3024d05761be83690d12031427f80550fa619842b480230946103c5fd815d02160c44336846682bb15a402a87d309fe031401184a3081e0494064840d01aa075c5b98b5d07d20572251c6850cf6042c39a84a31b3d1a2627f87d306fa049c08f8311064619ae1b4859b80461df227fc0550cc215a428b837d06d2008c2cd81370282068c6c786890cfa1cd427f81d716e60fa45ae459b8ad20df402a87d306d2008c22c86610a2e069c3f9809b021a046436181a50d9e1fec207866b17f6075c2cd85388ff70da4469867d0a661fac1d487150fad1fce1b487cd066e1af473188d31b3e19ac08e853901f203540f247d386fa1fca3dec6810d0a188c6f747b18cc214543cacb1501311e4e28a8150872b05ac2ce827d07291e3e5b98b77069631223c6cc8b015e29ba35ec6bd14391ae635c8a728ed30da4438889110b6223c09a8892830b18042fd827d03090d36062856900aa19842868b1501321cd421384370a8616bc1a68bb08ea314340a8474991ea001a398c3bd0ec60ea444c889b098a2122394c1f310d21944435472196e62dfc22483a50dd20d9401e8a1084132dcc5ae8b7704120e243c7470d81ae1df2385cef706a2377447c46ff9d3a1b7604c873504fa14e413c81e48953398c1998e3b1dee03e425480948667024c04b8e9d1ace0cca368ce630126030c71d41fb8da207ec0fc88448da3210c10188628d9f10b41ce45f38e6a3a1413d439d96e62ddc1c4839d0dd20d9401e85f314fd194e37f86531326196c4a846bf96fe0d9c0658bb08d73003c64446538caa194c326894e897f2dcc5ae84110aca263a1f2c939126e0f944164143828621b443b828d10dd086610c84c5097e203a35bc7d3103e0a343ee42ab90460aac5f187dc8d5f047c41b81268c23047426c84911aa61672182c795060a1e4a2edc7530ece1db43b78771098a1b422dcc75b0eda1dbc128875c869b23141a689148a77247448d865112110f5e46488cb11d20944475404b87ae012a1e1c0190a75054e42588a51146229c1e1815310c914ee2968d2306a913661e583550a5a10aa179cd950ad219840b582f30e46042c29e842709b214ea27cc43709f114ee04f84370e222dda179c125081a0bcc29d45af8e3e29b22c9cb7316fe11242a1458d886e01d22b7c02108b9108629684208a77075c29d42918ede16343b240a396fe028c14845438d7e06044c9863f129d14ee5bf85298ade208a283c7d90f6e07cc3d244ff83ae067a27ec4fd051e38d227ec7bd05361f2227cc4f911e2251227cc4f9053e0a4c49f44f9925e0a3449944ed8fb61f7432087e0896303e404c84a984f209f2233c4e90a7104f609e8516882b08ec09480a7029902a60548749098e130c40943e98ac61faa1f1c41903ca14e2032c06516e50f76550800f1981075e2a181d7051a0a7c3de406580ca2dda10bc6850c3a2c22052c3e9042e2f340528cb8875329e40078c8c82bb2bec0ae8cb881ef03dc5b9435b848a0cae1b48022814f16d405381a285231d64148875a85df0c4478085b8844f1d643ad876f0eba050c2ed8226845703e4315824281f30bcc17785388187084c1918d9f014f341c39040a38146029c55740a3815e028c5ee40658d0a2d745bf856508721bfa016c76b0eb21d9c3ae85af049208ac35c86b70e1a1ca468087690952363c3b6865b00590156032866101f215ac06180c5106601520cbc36907bd030e0618b731c120194207866101f21bf41be856b065605140cb8b948657103c0e08517106a355c19b818901963192125c10b044903de5ea84fd1539019607c80c316e615ac33081c100ca0774186853905e61cd443c80c500a20262032c66101f207040618b730ad6019407b80c500a2213429d82251bb6046421b878c81ef19845b980f70a1e092a07bc50f038215ac195846701ee0cda195c73504f6023c20c884d1d32184a125c32b04960cda195c1c108ce09ec125c0510125019633080f90dfa070403280c316e615ac1be851700aa38340a88dd5018a3d1443c83251ac614e420a8df081f3031c07c4221953a0d6c54f40f981f219840e0856b09da20cc28b412183163c6207cc0ad0186205c5b940f780a2025a061c0f7018a) (ReplayFast.packedGroup 6 0x198409b8257831e03b477b816701f202520a1cb7f06ce132202cc1a70cc200b400c837d00360154018814d0252237407a8ae5015201cc35e83a917620bbc2bb8287057218ac21b8143073900b6016850900b1043e5bf83670eba1d6414d875480b3016402a8665014e08ec016801b021e031c062813d1b66095c46f428789da06be0d7865b0c922082140c74b0f5a0f9c3d1425783ca14e40e385e108360df462f83691e41043e02c80550cca00b46ea810e84a738245b941af9032191440e410f80b2015433280a704ae006c4708d2d021e0cdc3b5875d0eda1d643ad865b04a5043e02c80550cc219940538257005a145424e8bd0805b00b402a801b00b22384696810f018a06bc39a808d05561434133825702b2068a133cb7f043316bc0f7c79f19e21eba0d7c10f018a031c016853f00aa006c02c88e10cca34b42da86610a1a0df40d78099000a053c1958d04835f026c086808901b206bc0eb825702722f7c00341af96fe1044365878e821f00b402a801b00b22384696866109de05741558735021e0cdc34c85b882bb2dfc1b3815d0eba1dbc0a0829f0eb1043e087809482bb2dfc1b3811f8eba1dbc1518754821f1994330850d06fa025c002814f04ae19aa016c66100b2015433280a704ae099411d801b1a5a04bc27780cb03ae1cd429c8d7103ca0d9c00f80491b0e022c01640cb96e62d745bf856500df206c40c86510fb5016602a801b0cc20164065811f11ba14240ae806f021e148c703824105ce0b8401581af1c7602420aec6610036047c46e805500b2032c0ae80c5022e04240f78b1501321cd421382ab0b5e1e941338780830b1f3c3ec828d1015057608f866100aa006c02c80cb03de054458a840f044e0cdc04980970222036439a852906ce061208fc0590cc2047c0ae850b1bc5057608f866100aa006c02c80cb02ba0314085850d0431099e5b68bb102ea27845cd421982a22c54248809882bb047c33080550036016410c815d0ea20956207825506520b9c0d742198cc2015400d805905ca0ca412a8750835f0cdc2ed411f8cc2015400d8059023e031428481af03de054458a8e0306fa0264207873505562db41b483530a5e16bc3cf878103ee1e620d7c66100360164062850900aa032c086808b01b214340a8840f030a1adc13382ab0a5a09e410c8b67035e287213cc79f0ca21eba133c5af0f4e1e042628bb0830b2d745bf84110a4e14ea08fc0590a120154330801b00b2032c093811d023e103c0f78b15044e0cdc04b841f0309089e3ae87530ece1dbc3b687550ca204ca0f7c50d00b10616155812386ce2dfa08fc6610ea20162065c32d015a031c3ae87530ece07bc06585090ede0a7c3ac840f0eda19442628c0481972d744e3817517e9016600d805500b2032c08f806f021e046c12f82ef1c0d047e06580550036016409181091b660314330837d06d2047c12c8d390dfd059e13e85e504f2106412241238196015400d88dd01521af42bb875d0ed63a4c3b640cb80aa006c02c86610196048c062810b02ce0acc3d841678812145c0b382bd04aa0bba0b3ce3b17f6026413e85e505c2119a091c0cb00aa006c33081670cc20df409187cd066e05760498095092238ea091c05901f2044c19482610d7e057419c40cb80aa006c02c866101960314091813d0f26353428a85e30f29050e63e856507b904f607c80d901aa37c420c8d670a71048e06580c500aa006c02c866106fa0da408f840f11a62ec46b887350f96067c3f7828d0fad047e0118e3b17f60d4408f8db30db9047e06a8d671a4614e2065c0550036016408e812706fa117432b87cc80b30cb405680c70aee1d4c3b3876b0eba130c0f78bee8037198400d80590032032c131817f005e0d4402f8bf31b3e016400d85690cc2032c131802f00320d445f9805f1cce047c30085fb11b60a0413e88f91a0e03e446b85690cc205ac0c283370ebd047e2b485170d4a23e441740cb80b219841be801b0ad2015407a80710196367c0158784819701542b4801b0cc20df407a80cb018a045c08481230c0217ec1ca40cb8cc201642b4805500360df407a816b023e18040c288db066e15dc06583a8823f00642b486a5023e103c09e867d11f2188c2358ae4823f26ec25483370be615dc0a18b5c81eb02b406380f50aee1a8c4b840f5877a030e3b1876080b3006c2b4805500b2098c33280a680b301542b4801b0186047c0878311064636cc5ef80590cd20f8a02cc6610ad2030c188810f00de03d409e8059005503d6330851706fa1b4407a411f8cc201542b4801b0186047c06281170212048c4678792824715a43428681081e188c30e8e3b18bd047e330801b023e18046c68792823f01542b4801b01861a941be8123023e0da400088f906a1048e34281230f7a099c235411f8222024c07ac3370f99030e05680c70ece1a2c1f0876b0ea615dc2618b66803715a402a8661018618042fd801b06fa0064018803302fe0ef407a89bb034a0d240c78d5702d614540a7859d000a0ed207ac569018617ec330801b003200c40c78d5704fa180401984e500aa02b406380f50cd20b8c19340f58c6e04bc3b3876b0eba1db43ac875b09820cea00dc0c30ad218dc02a8661025e047c00d8665081a0a1c0628415024a03541be8515014e08ec1328257034a383411380f487b3))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c08c885300aa20e406341318832091409881130ba615ba098c3690261050e0a1805482fb206440e8639103504c65ef8351077a10dc69b83e511a225ac489896712ca25a431d8130815b0df41b4801b0cc2072416880b50592145c244828509de02b40f480fb0cfa175412387ef0fe21f5c3e085ad177102b6011801b0cc20724164838500920df436680ad0a7105ce6b88852815b072416482e905a202b436181e4815b0724056851682cf1f6440386491019031e12682208093198400d81c90a2e0e14063818902ce0c3c4268f4517be01440298061017e396c02482cf05a2179434941678cc2031c0c4801b0392145c09d837d01ea14e41b4815c81eb0c6416482ed0bca03d20aec1dd08d22f7c03483508287048c40e863d1035048e32c86471041047e4038809098e1e2a07ac3190b55031e1be83690cc2006c0e48d450ffa0e140e2822508be0c4c18d859b086e030c049826d1119030e05f82b1013102b621b8d250ca6214a047c1ff03ea1e0a02ac69d1015006e1c2801a80531ccc5cd401b8036141400d86610912023c02b801900aa00a46a8847f01ea02b457285131cbd02b63308019091600c409d8ef701da031419b83bd00d2390a014c01b0cc21224047805700aa00a4056405791b6006426f803080530064330848913763c0c11a80c300e200a40628109022e144c08f802f0e16267a014c0c300e2198400c80c7027600bc1a880290766048c02b40c78186198424480191e0608d42898e5f1a8a2b9425883370be615dc43c8b5c8187198400c8f03006205fc09d80c3018a03b44cf850f048a1cbc04686288187047407c8ab11ded02b6330808f0036122c02a80ad018e050c061818f0276167a061c3bd0aee030a0a1c0c7015a0064330803100660eec4cf812311ea390a091c13b04ad047e6a286fe8217006401b8351027601a477b40f5864e3744767406589f20192058c6850ffe19f2047c01b0a0a023a04ec09d02f9023e330801b0912015404780f5016211fc06380c51aa204f40858d451b66047c04c406b879a01aa058c0f5011e198400d848b00aa031428780b10246103c0a1808d0e5e179c30e86b702ba16bc0b3864d0cb61f7a0b3c7db0fa20a3440d415d84f2214a0a1c01b0246198402a808f018a031c600801f0286036437f414380aa198400d81231802007c2448235047208ec20780b1011e031428780c7023e026408684a3086e0612091c0b10036015404780c50a1e03d41c9808b011a36cc258811f8e6a0f8a058c66100360154047850f018e03d4245811b0d4a2ddc0588b5d16e6031c04d842d0d861b3c42a836903e61f5a058c66109162dcc1b484350fc9023e00d850f0cc203d400d8489011e354402a813d1a8a02c4087c10f054e1f1c156879a821f1d643aa82a90edd02c66a88b7316ba035405683370d7a03ec04080930ac6036408987c510361e445bb880702e610c405840d58eaa1dac0ff8752811f006c287801b02463c943308145081e015407a8143021e047c056811d066e035404783328287006c0918661028a103c02a80f50286043e330811b021e19f430e87368247015433080f50036122c287812316e62d740ae86bd0ac627020aec5a50ea9050e0a1815d05420a543e4415d8f3a0a2c3cf41438eb61d54144875c821f2dcc5ae8577014a158c087413d8cca09740534123853a07bc3ae829b0eb1046e5b98b5d16fe032c2b285b3021f1f6c3d581fd0f21035624480d51dc2143c73180930e6a059c002810f081e05146a88d710cfa2db409185af1082217c1018858821f0524132825d1ae219f409185af0c5e2dfa07ac513003502265b98b5d16fe10442b284bf131a016631c8990805b026439680d71ded006e01680190cc2006c02a84ef00b2043c207811b1aae08d42ca85c30a1a03d406380c501f604f409c800701da24f404680890286057408a8d69084e32120aec2ab16fe16bc35b879f0f5e09443ce41438a5a18ac782413d8cc200b402a801b00b2043c28680f5018e006408d8d57081e00c408a8109022e0d3207ac019023608d42ca8d57081e04f409c800701ea0cdc02b88f50eaa09041aa85af065214b415540f58272006408d8d57081e24f40a180f509220b9404a414387860d1a09ec0190236355c138840f00622c5409e833704aa089a09ec6131aee024a087c059005a198400d8055027a0544470810f018e03142848661029e00140a8818f0032050c0ae8115065222246b4830705e600ca0aec2ab04cd050e1e187350131043e2848661029e001413881510cc2063c087832d0e460ca444483070c260cdc0bc80a2821f14fc330810f01ea14c41e1873501220f6419b8b5d0e421ca43ae413d8a1a016207ac2ab02b9016601680190cc20df400d805500b2103c08d8d57046a145c2c8814101ea09f401880a9018e045c08a8bb10ca6032c35b86590c9e206a08dc18f04b200c207ac40f0032050401880a91b1a1af45d885bd0e6203d419c811b0aed0166016866106fa006c02a80590a2e053c0028143018e03144dd813d0dfd050e33081510a2e35945e883370be61d543b587670eb21db43ad84c1051e067a02cc661005a006c02a8059031e04dc1098143018a145407685d70196059c0eb4213865a0bbc109414385460cdc2f9876b0eba050c32d86551e9e1db433a876e8547) (q (ReplayFast.packedGroup 6 0xe440c2804902d6145c30385ff0b3a0f2c235842501f2057c053824501ca01da0afc0490cc2006c09e81c90a2e181c0b585ff0b3a0f2c1be815e8303006c09e804906fa060428483ab03760c540ca41bb97be067c21284210845067e1e7835a832b03ec33081c9050a13bc1238581045a237c706842106d21fc43f787e70b521f5a0c2cd4b11c205420c0c661003604f4024837d039205ac28b86070bfe16741e5846b084a10a406e824502bf08b470686c882bb1e940fa87b6827b198400d804b070a01241be81c90a0a143c0ae815f08fe04f40c0846b084a108c0ba86271a8a1cf472d407784da02fc03b41818cc2006c025813d08fe01240e483cf07960da472d80231aa60914158827704c209b403b415f8096143c2828661003601241be81c902be11ac212842301f2189c79c8175845a04fc55a415f8cc20f2c1b48e5b1aa617943408d2513422db43eb87eb04021e820aec6610036012c02480610c56189c72d83cb08d6109406e8245062a006c33080490096018431586271cb60f2c235842501ba09141168e130a1e072479b40618a0a106421385391b5e359a025c66100920e14030856b06fa006c0e4816b00960e4428b8f2f0c0e17fc2ce83cb08c6056e0ca805186d21dea025c38500c2006c287815b00960c6c231404b8ad619840e48225009605141688051017d056e330837d0ad607241b4815b0a72087c0a280f482b70c642b581c9044a151c09d815c80c3198400d8049061e15ac1be81c902d6018428b8f2f0c0e17fc5ef81598b3a0f2c36440618cc2006c024830f0ad607240b5848900c20c4c0ac815b0c4e167439783cb109a146c299821e82b7106479d842682b31984024801b02b20df413680bf0f990186330830f0ad60724112804b02763d140308069084905662b581c902d6056428b8f2f0c0e17fc2ce83cb08d61094214883082b315ac0e4816b0912143c0ac873b1a3a09dc397415982b21064213842301f2151c7644159863218ac31380f5050616740a282cd0796092c212413584da1d9203ac80d0f9e01d416f413196da021e2b18bb0809715ac33081c9061e0d02024c6610036072402485ff0a1e1424302804b05821c4c0a884190a72097410681a28097198400d81c90092181c2878605010e14241be8385009637c417881310cca023c05483a88263198400d81c90092181402587971be1012e024801b0c0a1174025408b962a380c1da840506a1021e6a58d6f02a1012e00d80490a1219841c2804b0c0a143c0e4808b1a8e021c0a882c51dde10dc078c0cd16da017442588a103fe2172045c01b0092142433083850c0a143c1be85811aca10dc0668852810324e44b38913026a2592025c0490a1214e420c801b0a1e17fc303837d0cc205ac79781dd17be03c4122404986fa198400d81c9009215a42b58505009608b4040808b0a5a0b9c38981310a3616642da83d0811701242b586610036012c04082af057e15a46a5822d0a0a0e140e48087162a025c22e82850a32163402e877105be1d6a040c0490ad2012c00d8661045a14142b5837d039204bc277808b0a6214b436682cd026219940d1851b02b223d404080b500521a840ad402980522d3c2278b2c82b71edc3ec87a503761f3a098ce031d99022e024856908ba022a07fceb31d5d022e02485690096352c1be83850115035648a894b03fa2392063c89f1096220c42e88a30266229202ac6ad0a860eb402a82a503fa0604327895e811714a4429406b8f161f643d2880b02662022025c0490a0a15ac1be8661003607240a8804b04ba0cac0d1404b8cc20124282801b039205442b482d1059209ac366804b00d61182025c0490ad61984282801b039205442b482c90d9a021c11d82d111c219947068385009602fc2948ec716da13a40148506810f19942da81a31a0e056c29e406b803602d404d80490ad2238429f8385085a0aac5cd83a50dd20dd40358ba28097006c33081c905a202d4024850502a238341be804b183101ae04389c5001228d202ac0d50866110c64e404986fa198400d81c902d6145c2448049045a051409f806b055e0afc23f8bdf000e022c06380ad0e260b642cc833d08ba0152047c08f0e2d01560af8ba300aa03546318565087227843c8817519dd035665184391935031e23f8bdf06361c4c2cc8d910d91022e20c85e70faa0912035c6610036072428b8049027e08b41be838500d6022c056c61d0c46396c5ef800700a60ecc337408b870a0df40248d4b08ba214c21b865280d701ac12d867c80d7352c035405d846e2ca2024c37d0092017433280a704ca098c1b483bd0e5501ae33e817280bb1984024801b0392145c1be816b1a8a02b402e847f0116031c18b861d1cb60da4035408f811e1e440f887b880ef03543b687530ed6131c5b3406b97be008c2cd824500ee01aa063c30308c20cbc0e7871304be166419e8c84811701741c280ad0cc2006c0e4851709120df4045845f062e072428b84890ee9022e23082d90286214a02ec385009202b4330801b0392351428b848906fa0a1416882c9017e09cc04582771b66396c1f186cd00ba117c3bb405d9b6608ec0d2845f048e18dc1de83b506921f943b987eb0fde1f5c3f187a101fe0fd402e40ad8cc2006c0e48d45070a012428b848906fa0a14056830b062a0c742e881310d9a) (ReplayFast.packedGroup 6 0x6c01a839108ba014202ac22f0c0e1712028c6610036000401a805100ae0e4421b805480af072405a8057027224f413980d70129015e05a81c9029e0b1c00282730126034c77b405580ae0144330800100320df402a8139000e23d41a8802f08e90156330801b006a0e440e4800100ea1bf402b8051137603ec138837d050a0ef4043802f15ca399c16980810cc2072414285170a5e0152043c019024a00cc6b382db0692348c29e40818a1202044b1407580ae0144330801b006a0e4400081c9010e02340178125024e0b1403a408d827200643a48350810f015c02886610002006c0e48035010e00bc733805d0a121f64404865b100d021e3308001006a006c0e4805713761bf407d827107220a141f78125024e01d415d87d90f4a1f0c40187b7049e0b5c18040758a2e0f0c2a1405d8a2e14b42a140578cc2014400d80350722238202ac9631272251c49482490602244a028c6610002006400d81c9006a09c4028830b1ead014633080350036072458a8581000209c402880b501fd0146330800106fa00d400d83bd072210dc22e81c902a2352c1178b150dfa39840b5805700aa17fc28482c50b3a357c07883b506920bc446983a900a207ec046805c80ab1984000803500360e4421b845d039205446a586fd01f613bc28c851700aa1b3429683d7010e1f64404880b10061b8c0994055886e11746a58e61050a015402e80c7056a01d202bc0010cc2006c0e4803500ad021e29d84b91761015e00c866104e23d5a025c01900462b9401b404984022db201ac6610912000400d85050a1e012402580350af2118c310841900ae1754058847f063612f40858243195e359a02bc0490002012c330801b0a0a143c01a846309120c5c02b80b0806b122400c81c902d600d423f808b022600cc0188243133e3bdc31387d4806b006401a8145133e0b241688117021a00cc121822b05fe34f201ac019006a00c4115811115ca090c20d846a80c3063c116831500e609a2025c0010092143c28286610912006c02580870baa018423f80ad19c60cba056c01b00020124330804b010e062c05640c3879e02fe029873c80c31984287838509120df40e4816b015a051403040ad803201e60188079079e3922043c66100360004024804b0032143c1c2848906fa07240b5818f045a3814030c2d105920ef44e580bf084e394469e404b8b061bf41d580611a4a189c72d83cb08d61094572817501ba3bdc122831504d1012600d80490096168422f404b8cc2122402585d50a0a012423f850f06fa03e4061832f0cf602b430e80868187198400d80010096012418d8437018203e424485d5070a0df41de81210b2e167c03c800500be030c049826d05b904863308121000103e633084890096006c00085d50a0a012423f850f06fa072437e831d086e01ee045807a81df05745b6408b80e200ac72f8ae480f70ef418e808b077a01ec3b180f901de263207cc561011b15945ca404b80920df400d831304c20c5c18a825f009501664c68059131d012e21b84610a1e14141c283bd00960234045c08b131a25fc077c3e7107902361de807b0ec615840db407b9302260a024c6610a1e1414244837d0092175403d845d0cfa02b430e8623010f0ef400281291cb62fe4122407b8cc2006c00080190a1e0e140e4807b010e05144cf82c905a2023405f40878cc21224024801b0baa14142878685086e194c0e4808716da0144045c1311735021e330801b0a0a0724112407b8cc21224024801b00021754282850f0d0a10dc32980190dfa2db403b899f11f20d441aa802f07d2049203bc1c900a2021c5cd40498002006433080491e06117a024c6610002143c28284890092015c3424051929a24640fe88e680931984000804900360724287822d059208e428283850d9a0f8c4dd89cb1b65012e3808b848093006c33085050a8d0006330801b00020e4403b804b014e0122025c661003600041c8807700a20126231866102d6006c0e480010096012403b808b01ca14241be839106d2008c0d1815b02a2380c1e7841d045e01ec308859d01d30ad46a940e58a2e181c2bd408b83920f2c23581a301150146330801b00020e4403b84630cc2006c0e4822d00a214241648db700023834025823b0b020c841be8391030a01dc024816b021a0da41de84d906a6171469e852f05562db414087d703e61ed2028c0010cc2006c0e4822d1c1a0df4024816b0a2e181c2ff815880031984245807700921414287800108fe03a4072805081d3006c03b8315062e118a000c5050cc2143c245807700920004072805101f218ac21540e58cc2122c20d83cb033e14e472d82e91aa50006287850500960124330801b039208e411680e50c4200047638db307c50006330801b039208b4287800105a20e1405f40e58002118c03b406f80de039432a865b103d03963ee864d0fbd000600d850f0cc2072411682d105921414244848b00ee01240b58583016a045c0868d2506d209a41de80e508560d4469e80010769039620d88f50a6a0d3c4cf40778096012400d8661027a0e440c08077014e0cbc1728ddc814f09742c04077830204f4330801b070a01241be81c900ee142405381bb1bba03a417580bf0599029e11e8239045a3834766852f0a5a37f42138ec701dd01de1c2804b0302198400d81c9027a))) (q (ReplayFast.packedGroup 6 0x1a2024c001003e00bc4718ef3009210240f5808f16da2d74058809d0922043a024c51708fa122c000802f063e0c345ef836906a612b410f402f803e000402d81c10092006403b80a7026e05040c7817f08ba019403d82eb024a00bc73383d506a1029e0008077004a07040f380fb086e117432987b70fb21e2c08f817a80f720ac13d40779a4a23846a58019029a125c2e785d706aa16542ee404980b6070400f804902822384065806f17622e6c15b806780ce206a024c05b038200040f3804900ee01bc0548b6d19d633f4589855303aa1ee203bc12f000213bc1be80770c6618b411c85910ba101de6a580768093016c0e08001003e04bc277848b028e012406581d71a2a01de1b4802880cf1f6c14f87c480b7016c28b8489003e046c0338d6f02d201bc10c40678a2e122403385cf00dd019e02d800116da079c047405b8a2e1224245801f0002397402d8d6f02d2214c6b886350726104422e865280b7397428b848908fa122c000821d1d0e12b402d82390ba235c40cb82ca80b7000428b821d1d0e3974244848b00f605ca00fc38100ee0724053801f00b6318405c8b9a80b7016c18581c9070a01dc053801f015a3bdc28b813b01da122416c80011de613bc058817900ce15b45a740b18232050a056c05b062a072403b80a7003e0c2c36b851709163b5a02dc1c900ee145c24484ef00b608e42e8806f00bd016e03b800109de18cc02d8d7100bf2e442b68b9a80b7072428b80498912173a00fc517000212ac244848b06c6017c3f787eb00921f5c16c8ef3003e016c28f801519d1012632a8048814f072428b800109560e14244848b063239741b180a70c6602b46b78172815b18cc18c80ad1ae20f7c16540ad86323c9c03dcc1b0ba101de1c283810392145c244848b015a01dc16c830b086e117403d86d880ef02b40e48517091211f424580010b9e10dc22e865316da1b6400c80771a063c144cf40ad8392145c244847d0916000418c8e5d014e18cc0348f270b9e0da42568d7107be2ec2053c3190a2e08e42e880a7043a3a0c07a8172814f08e412083191a8205ca034c13b0312340c7a280690a35019e0338b8c813f027c09188190c86207204fc80d1012190440340999a4a061204bc35d0be902561c385c0812313bc118408d8c6e1252043c45d02cd02060fc87b280f3103c71d8c7d00ea025c04c810d09a6197c32387e080eb0cdc0628f4e80d72c5c68d819102a1019e5908a1480c30cb412e802f0d5d017e1b187a080bb352c6a38bfb1b51016e3f587ed09761fa202bcbfb1e0501566a5835f11c223744e44053801e2a4201dce3b00750146538857f1925011e538800f190d000602380011699008654d871f004100ee0488336806b2a040078cac8043335c66d8a9b19c233745bf82b7004100a63f787c10fe21f5c2ec863f0e81008605783890a39007e3f787ed0fd6193466b8ce10ac62db200eca9b001e32fa000c66100020074250870f0bc2159c6af848102d6007c27b8621087e139c58b85b117f6169c2ce401f8ace12846af870f09021d1c0b58df1038e0fe43348155042e064421f83cd0a35007600085670cc212041c084a10e1e1fe439a8c091abe0e1400e84f70c4210fc2738b171b0a38ec5fd83551a4602640eb8337018a163a00ec0010ace19842408e5509421c3c6048d5f02d6008430e801d034a11ac47c8e9c803b128400f801d06aa23e441784e70b9a172c12283cd0b3900862508d5f0c6216642c886bb0942357c00f801d06aa240c47c823d105e1ea200dcf03177d00061c08661003600041be80350722008401484630076029c028818b065e0b9c172842680a307240a88b151ab20abc1de8d53180e342201dc6610722118c0b5803b0c560204028859d0796108a028c1c9045e181c16482eb084d00ee330839108c600ec0c781c904e20df40b58245079e13dc02886070bfe030c2ce4051989a145a01dc6610032160403c40298042198400d80350722000401282850a321184014803b014e06ac028818b078a073c19785f905a60b8417387cf0a7a20342ef826f0d821d0c30d809f06921f92028c0a7072207240a880511ab2084428b4051814e0e440e4812f02a22c546a58d59055e0afc1c28517012e15ac6bc826d02a500ee330801b006a0e44010802908c20004028805304820154404803b005e3a941e883af00ad00ee330801b006a0e44010802900750156029823904820084000801909b9014e0288661003600d41c880210052118400081c904e200641be816b09de1464029818b1dee01541aa805b0c0e17fc05f859c80b7145c02e852f0a0e2db202ac019025e017c0338033069213a4402880910061edc0ab84b70b461192029c0510cc2006c01a8391004200a42308001039209c400c858102a22c5412283850062016c02f835500a60b14049813480a7145c02e856b16da01ac06a40518cc2006c0e4803507220612010c6610002006c0e4803504e20e4400c837d02d61bf402883bd030a018402a808715ca091403a80dd00420014029814f01ca356415f8610810f18ac07180810b3a0f2c21540818bfe09d46a94075839209c40b58ae5048a0374010800500a6053c2ce811d0bfe03a2028c0510cc2000401a801b03920c2c1c888e30cc209c4572837d077a10dc22e80579012198c3a740518cc2) (q (ReplayFast.packedGroup 6 0x1c9457f408b86622044607847318a501ee03d8b5081131b6c279838f12f61b6c5d483fa810f00545c0408181b636ca03dcb4f16a61574787407980a62d2a034c0690d8901de54b800d185d01d600a8b8e80e70754495405380a62d5a034c39708263572029c37f169e014c034406f802a297a027c6df009d014e029806b802a2d3202fc3570032017a029c55d00a501a66cc8a0c80cf10d44b24065875e155a030c0af00c1017e1a88dab11f2058c03283af00be0cfa032ccff03390186348868e80bf165470a405d87da10bc2f883fc80b700641ae84d706a5015e78e89de80ab00641ab8e5315a1014e1ab87ea809f34d419f4047808e2942024ca8b004e27fa023c55d035a11dc1e0403b83aa02ea01bc3590e1100be1ac87ea805b005462d402b8d6639ea00dce6907a900165a98b4f0036001431b80010a9e00b43198ef31ab63a1c01580df0e721aac1b0897512ee19444a4402d805e006a015c6331d0e037c027401b80022d62002c38500360014014c00d14c1001631b8005182500860f387b880370e1431b80050036305c0068a648037006c0088020803718dc0028aed003618dc00280210052153c1c4843900561c6c1d0402b801e2922014c001002200a200dc38500362984007801b0c6e00140068c248037006c31b8005000200ac0168037151600445284037805e2a340088a548057006c31b8005000200b4015800f076d00ae015802f8a9e39f2015c00f005500b631b8ef30c5a356c7438a2b0b2201bc6b7822280570034615401b8c6e001400d80208053003c52a402194ba18dc002820e80370044007800b135500161c2800506fa0082002c381000a006c0148001006d00a6014802b0326346c58b80568057359402e4029890214442d98d471a96012200ecc0d019a007432e864b134500760668c0d12b2190c4aa401b8702001401481c9034e0074240801b00020df40f380611ab600ac04f81af050e10b408c81131ab20acc0298253007605b4016856504660822016cb5d04661e342a7805e8057079c6ad85b10c1a178c74680750e5a0bd421f802f005500a600e801b0002079c00284810002356c22e843700d6201c04f80ee803b006c0008005003a072428881e71ab600a402382870b623594306802f0bc600ae03c8b5c803b006c000801d000900a60f38060803b079c6ad802d003a1504014802a805b079c5ca8b9b005a1ee42df8b98803b079c00e802b80aa2db200ecd5b01320a1a00dc005000200ac3df801b1ab207042408609031a274c02d401b86fa001401581c1031a1efc0008d59043a07b46ab8001000a070401584810f7e356400d818d162a274c2be85ff00ca007403584e7096a127c1a4873d0b39019600a85371549006e01581c1090200040028d5b00d6006a015c3810055016e10e81ed1d8100ae1be8065005600142878c6900d20c7c0e080011ab60b2c03380731952016c3dc881d0716387c29286e70dc231cc1f68c7a80e705442de8ec080d3070472e89d1001229b2032c02b00c9019e2a58bb680cb070418c8e5d10a5016e55e800f19a9011e22e8541013d00ae002802b0002011a029c76d0ed619043b840478a8200de6ad8028805700140008d5b0382006c6b289eb1a8d006e21b845d019900161c0837d000a39540008c0903961fe401b802b00361bb40f3804700a6319c2a885bf0f71014e0f380150aca206c02987b8805739540008c0903ce072c3fc802b00b601865b68c6900ab110402a87b903aa2bda02dcef300b601842b285511546003c66140619de6206c40e863d040d016e5ae86b900b6017c2a7881b103a17bc30b8ca280bf003c53e405b83ce11ec64585ef0f7500de0028e5503961fe46048001006e006c37681e7008e0bec02d8c670aa216fc493405b85f6079c00a8565124e255c029c47b0bde014a02cc015188d011e35c8015008d00de0028e55000230240f381cb0ff200ac01b8b7f16da00bc0a0806718d201562a98440805f1e1c0178715010100de03786ab086e021a017c7db03ee1ee2015c359003206d40c98037096a01cc75f8cfe800b0e04002402198ae007e0078a6c8037318400a8c68800b0e14000801b1de6001400f802f0056117404f8020809336ec781402b800209846a5837d06520b84247802b002a1ae41ee80490a9a158467640498fa2206c14987c4805f000400d8ef3000a070428b848905b2070428b848b005200bc552800f198900be00a801c8053117404f401b870a001400f805b0052006a010cb6d004200546768ceb0d362c12014c513005100b62a48561194100a61be8d4b000204bc277802d1a2a01541b18028805b075c015cb73002a00d200dc06f09de017a002c385003e00040178ef311c6012400c800503823c0c21b845d0652022412082e100360504388401b806200ac388400580920064000801f005e238c28b86df1e061174002818b09a20184194835505c223e401680c4800b145c0008ef3003e006c0188005027e045430c808b01260b8402c80a28093000400f802f11c601240e08d2d00d2019405440699de6320405886bd02f1019602481c1005e007c69684090002079c4718ef30916349c032836907be1ed43f587e90a4233f2032c305016205e40a586bc80b30a4407b8455014a10e42af80588093145c23e802f003e00040248d2d061a) (ReplayFast.packedGroup 6 0x14c045807d0bd217ac02b809300320d5c2248091100d024e00a8c588107237404140918c6e1174353817c8107016c51d407d809a18dc00e8021010602444f3808d00f902460268637003a0084045805700a6156c00a88190b8e3172046c3570032023419f848d133e0d4430588f911ea178c39d408d8b76124c305408b86ba00a2041c04d0ab618dc30786c7074d014e0268b93009a18dc00e807d01060d7474480528107013431b801d004200a438380538ab6014c40c407d8ab6206a02bc8dd162e23846928e3680a7171c63240298326121c75b84eb162e11444e44021803a0dfc00e837b009a00a4010801d0c6e014c03e805714ea38444fc838d149215641d086e91afa02442f585590206140453e84730159015e010836e80a700a401080bf0052008400680c680532d8c010c01d06f6014c014804d0ab600740108a4f0bd6015c708835713ea0e3420086ef0906020c3928a550076126473340838c6e2d0c2e389751d1225da02bc015149900860298029009a007402b8e11035a156c01089fd071a11241d086e90dde35f467284830d0e020c5548725155a07541e98caa8107156c0b885c708e6132a010c357010600841fb838d0dd21c942578a0080af06b40298029009a007402b835d035a00545488a950ef211cc52286e880af014c014804d00ae0072010cd7d004211e202bc0151522040c02b8f151531014e00e837b001a305400e808b06ae38440268029001a014a045c0290103003400a8b3e80c70e341c489fe80af0054041838d13f5014e0d98677010500be21b845d12c900a60148b408043076c521401d803a2da400e8c37169e013400e80d9070618dc0108f130c1e01342ac8f131c4a2d72010c105003b00745c3801d169e01342b280d900423c4c5bd82fb070618dc789860f16f6206c3ed802f0bde11b467a88e30e3900be31b860f16f6005466c881a804300745a7804d01b20e0c2b28637014a027c4f483b900221fdc5a18ea30e39007606c804d003a2d3c1c186371e26183c2b2881b00a602042f6801908da32e47818446803b2d3c026856501b20e0c31b802f0042018c00c808b1b6a00dc21b845d06622cf402b898b017a3984381801d06ed022e0108af080c700bc2b283830c6e2bc400980e1086e117402b80bd1cc22cf46de8cd3130e00744c785eb197a0f24663401d8c6e27941618df10039015e31b808d0c1e263a010c5650082021c01087250115008623d8020805f159402b802f0139014e00a85650c6e183c040881b0bda32da026c04d06fe018c5c58b4f009a018c5b683850706024c789805281272e8c3078bb5010315746f4881a80e700545664063809a0e14031406783aa31c2031c06708b2038403180731596024c033804d00c60e0c1de80e1158e019c070804d08b20e0c5a78081002a2c02040c0d70aba2b52031c06708b2018c049807380e601341c18763077a2d3c3fb8b670aaa2da2039cb4f00ce01341c1845916a2034c2b1855d1759018e5a7804d0706019c22c806300e62d845af838d01021ba40d08b6516d639d42a28b6881031bdc3698b6916ca2c740b28dc480e70ef400a8b81002a05bc00a8d810fed0136026837d00e602ec5074073809a0df40338b4f009a0004070807314421d144f8407380ce01345a7800101c2003c5788745171101365a38b4f00ce03640268075176a0d5c00c8351079e36ac07080811bce39fc06d8ad519f601cc5d9404d969e036403380e1009a2b640338b4f01b2013406e80c301c2037e1bd8ace81870d5c6f3801906a20f3c6d5845901c2036c21e80c315a5037600a80e1159901365ad804d00d5036e252819b15ca28ea026c08116b2157402640d98202283206bc07f087a25fa06ac31506160912069c43d100d02ce1b6851c81270d645e481871cce189418884d70d05018e05980d900c6024a040c45906ae020401183ab15c902063928621003211641ab8a3b06a2008c70583cf1b3d016e02d8d3280c7018c2124067803e0e14033837d003d019e0808a0f003e0e04080801f068a019c00083bd1b4a28842a9896106b201ba033c101141e040452e83450202007c00080d301ae286c0338abd15720d0c54d80810022295a033c45b1442154c06a806681af36941de8a210aa6258406ac35f0102282a069c101068a007c00080d315661d144ff40d3803e04041a28001144210d45c189f6819b07541f840cb993e005464c40c7802a307a061c55512c9007e00f8b46817f0054538404f95a200641ab8725009e0d4205dc00f16bd02e600a8b60816b0fb47088c91085e1a3c77f86f48163155469040ad8e4a29e2028c01516ba324c02880798be20d2a00fc01f00f102a677b804a814f391c34683da803f007c5ab40a38876028a029c0111839007e0298383003d027600a8b0a803f009c00f800f13ed007e5a7801f0aba2d4c0078d21146d026600a89fa803f007c5a7855d00a608145a9407b832616da029c05300f62e1c03d8ba1004e01ec56a809d16a6026403d8bdb1669029600a8011185d028e0bb891e813b01ec10a8b530132009c03d8053013a028c03a846d15aa3c4c5bd843107120fb45d685631d02374c37486f707721dfc1fd82d50fee0a643ed883f060e1f42051c07b1df9027e1ac83bd1e921f8a04ec07b001e287a04ccb9700f701ec03c408f806e)))) (q (q (ReplayFast.packedGroup 6 0x2852014c00d001203040178f53143a155423883350daa1bac75a83a5071a180a011c001169500860008c36803b0004043401b82523a2c7928e5e801b284c000c06b00120e64000800500a9001e0028b2c80030024006882500360e64000801d000e0be2006c01b0732000403a8007801a001c00480c1003600843928af4804300240608073001b0024006882500d500360038009003600343928b54801b00340108b2d003a0e6400d8001002a30440144021803a006c0038009012e0c22006c0070012006c029806a800f00240608ac5009e00240358019003a0d5c1cc801b0966008c1a88dab094e001c0068033004206f40c5849b07e600ac24688db00da0e342aa80ab088a39cc37386f10d2e1aa4022810703a60bdc10e857508c611345ad404f8012006c0358357004600641a88dab094e001c596402b80ae016a006c04f0012006c0358357004600641a88dab094e001c2aa801d00ba00ac0068be080bb3ca400e404f86f60ec400e403f818201ca010c01d001203041cc801b000201ac1ab80190e4a008c1a88dab094e00fc0108a7b000e017c57d8ae700ba1114027405f80420074004801b00d61c941ab802300320d446d584a7000e00fc1c68b7900bb002400d872501fa2fa2010c555003a00fc0108b4880a70dec3928b9e807f002400d806b0e4a00fc02980090182037a029c05306f63122029c00900d600641ab801b06a2008c6d584a7000e00740dc838d0aaa0dec14b8be4800f00641ab8d1115a204b4003404f86d60182003c00701ce0f5200dc37b00d6006c004835700320e640028d1913da279c11f8dab1a4e340c6f5833e8037014c027800900320d5c6d5801b06a1013e027800880b700641ab89a880af0d5c00c835107960cfc249812a80a700241ab801906a20f3c6cd405193121bbc37384830d2e01a2026c43d009713ec1d24043871a0ee44804009801226da005c3ed086217c41dc8f0f00ba0dc427886f88013002c004403d87e60e64222869e803f0e6429f8559003d00a61df8e7a801300244db4021815e36840dc80b280132d2c004801d86fe2832002cb4f000a0134035400580520dec014837d000a00a4010837f169e014401e801d00de1614021804a807b01445a7802900420dfc002853f00a60064708835706fa017c2c2803d06a20f1c5318063143610c435886e70dca105c4f880d1144d014e014837f0b92014600280510b0a0df4014405180520dec5a38b4f00a20004002801d0052008429f8615008600f45ab8b5116a606cc35886e906ca28bc58d403d86ae00641a888f900b600f2028c0290042001400e8001009602045a7404b9b56129c296835700320d4418e805f08b20f2c21385fd0756166c33f8265009500f6759804a804300a41bd803d0052114c014800500ae001401e80e10052384429f800106fe00845ae80cb00a203840148c9b14e602d464e403d80ee0134029803c809b00a41be8725009900f60148005007a015e1be8584807b001400e802900ee0dfc0328b5d0a7e00046d5852d00fa015c0218083007a283a041c05b13cd00f65ae803d15f2329c5e380a7194500f64b98503007a0d9437486b1187901f60328b6280ef019433c4051802a014464a406580a600a430a802106fa01360148357000a16142c3804d147601c46d584cd01b60cfc0da8de71a6900860148615000a0004392801d1b5614b45a4837f00ae008402181cd06ae279c02d8337018a216a02dc18f06ae00641a888f900461c344cf833f00ca124c1e8824118bd015e6d5801906ae0d44011872506fe017c0e884591bbe0f3c21380c51bce367c0258d0500b621e413f867e80a70dec014404d89aa36aa021c35700320d441e78de7015100a65a38b4b0052003c017c383141900a606c80290c3e004c0028815070a3c4c7818bc10b0a138c4e1819300e237b426d802f167a0582017c1e11c7500a606c8385158a2d2c0148005005e0d645e484d51ccd00be5a880050a7e2d3c06c88151e260e341cf86e91afa2d5c5a481b116a900a65a7808701b20e145a78093000a14fc06c80291e2638045a78015073e1ba437b8d7d0da62e3c5b881650ae500a604e8b4e80431b1c4b98a68803b162c0008588800b00741be801d07020074026800500021d8c1de8c3900861fda002c029003a0e0400e8385009a008400e800501c200045ac810113e2286438d872680530df400e4021803a013400280e10002079c5798b9903aa15443dc401d80422da400e837b009a014c2b2801d00ae0dfc0108e1106ae18dc03b8029010601f40178dcd156d01f66e68b10805f0134010801d00ae0d5c029856506fe18dc03b80290106022c03e802e8117373467a408386ae020a03ec37f0aca11241c683a10dd20d941ab80771c2239e45bd807d019a320a03ec63706ae00a400c8351079e008c05480d5047218ac2eb8286805f0134029801d00ae18dc1ab8565005d01de17c8a6880af01dc02680530aca008400e86370116015c40c80150b8e337a03bc01d06fe014c010801500ed014e5cb802180420dfc00e4021803a0dec010801d009a18dc029808b00fa156402b808d0bd61c1440c408d809a18dc00e802100fa156440d860f012202344f34091809a18dc00e80210116015c029807d0ab2005440c85c7192d01f65b180538042007402686370ab6) (q (ReplayFast.packedGroup 5 0x3438c89f700422f6c00b40219412001c00d800d00120e6438c8a1b00c600940138021005227f4787854509ea11ba014c00908da066400080290a7e2864005808913aa00d2014cf0f03522a42013c009000e006c00683990e32286c010846d0132006c01080270ab2151429f800908da28540048199045228845118a070df63ccc192845b016e076463b4027801211b40d48a148043282c006401b8036001c0118b530732002438c8b5501622b1200dc007004628340108b55003600241cc8719004e00a41c18055166202c45674029870601545ce4027803600241cc87191e2e004459580b11585006e5aa8b531cca0e0c2aa801b15c6026c0138f0f16e9009e2aa807916a1006e5a983830aaa3c3c78d4017800e286a009c1bf0071001e00b802f0036004c0048007004e013c03581b5078e3bc403d806d088a15740158d96804f001c00b8399005e006c0098027089630ec05c8ac7001206d41e3810500f601b40158e9e800f00241cc8017000d00860048399000d004e1cc8009000a0004014843d007a004c010855d165a005401b8d611a1a36f45e780eb019202840cd80311b2e01b4079403d801210f42058001007a007400c872506b20d4c24c804b011e0004004880103c62b72025c001071a388c37784830076315201ec009087a000400a8c8700321c941ac8353191e126472b86ef09061cfa014c399001200140008c8b17ee005465e80190e4a0d6401b8353199a2bf424c8e571d8a00ea00dc0170732008c013802f0052013c00d8b550aba00f200dc01b16cd00f627d8d96805300f40148399001200145f4855d009900f61cc8009000a2f92014c399001200145f6803d15be2fbc105838d0aaa362a00dc4450aaa012a00bc02f0052008c029800916a2006c00b8043801211b40ef800107320ef402180590306118c776404380122cb4571809b018217c40218ac480372d4400d805580122b8c04d80c100aa111402b805b038602145698abf00fe0ffc22b820a80b700240608b7915923af41054057888a002406085f100862b4c238840280ab0024571809b0182273402a8b2f16662b040e18555087a0e341cd8b1880ab17c45998471087a100a022c00908da024a00bc1bf15c6062c732801700720114001c18b0006380c0a4848509b614aa029c00900a6101c04e802280a7008c0178f1b00020cc478e83bd07721fd2027c02f16a101162fb803100e2045c08a81090436109c21288f50ead006e00481bf15c6062c00083991cca00e41af801913b217dc08b81150212006c5e18e17043500ce0048407003900ae37586f307720faa014c00d002a00240148a0b1e46) (ReplayFast.packedGroup 3 0x2e1c1800c8007006c0018009080e00fa001c00d0036002c01980030706005c022400380220034004800b07062b8c04d81bf0036101c0cc80070732399417e80130006183c22e8ad7022a397410d853f0ae21384743859300f206a462c40178706010a008c00716a5002e004800d0036101c00380c1012a00cc00b80250012101c1c18e65002a0044616800b1675005e00484070059003600d8007000200241cc800d0e32005c002801f002a00844f989f9009227ec1d1872508da1ba45028cf713e90086003801b001a005c1cc8009000a0084012cbdb1659008600a800914ee2a4c392846d008e2aca00bc0090732))) (q (ReplayFast.packedGroup 2 0xc0028007003e01040068015001600445968013019e0e8c37386971496005c39280671e1e000200bc015003a3c3c62c401180120044051802d06b2002400c80a3071a31ac73986ef090639c401d4013802a002462d872518f100461cc8009000a2f9c1c68050801b000c5a340018002002423d8725189d) (q (ReplayFast.packedGroup 1 0x4041b9800080070de4000cb4f000628fc5ab80010007003c01140018002006c0018009006e2b12001c00100120e6400e871900e50006004801b0732) (ReplayFast.packedGroup 0 0x3141a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21882 : (runProg 6 (evenMask 217) (s21882,get4 s21882 0) p21882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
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
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h36 h38 h44 h72 h74 h85 h102 h103 h108
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have good : Claims4 f s21882 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4882 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1216,Z6897,Z1216,Z1216⟩,⟨(R Z2353 u38 38),Z7480,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3195⟩,⟨⟨Z618,(R Z5138 u36 36),Z618,Z618⟩,⟨(R (R Z1498 u85 85) u89 89),Z6983,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2580,(R (R Z7629 u21 21) u85 85),Z2580,Z2580⟩,Z3314⟩,⟨⟨Z793,Z5441,Z793,Z793⟩,⟨Z1627,Z7139,Z1627,Z1627⟩,(R Z2779 u38 38),Z3752⟩,⟨⟨Z1019,Z5799,Z1019,Z1019⟩,⟨(R u102 (R u101 Z1939 101) 102),(R (R Z7248 u10 10) u74 74),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,Z2903,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4902 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1251 u72 72),(R (R Z6915 u10 10) u74 74),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2427,Z7509,Z2427,Z2427⟩,Z3245⟩,⟨⟨Z675,Z5174,Z675,Z675⟩,⟨Z1514,Z7012,Z1514,Z1514⟩,⟨Z2626,Z7665,Z2626,Z2626⟩,Z3441⟩,⟨⟨Z826,Z5506,Z826,Z826⟩,⟨Z1650,(R (R Z7179 u10 10) u74 74),Z1650,Z1650⟩,Z2813,Z3823⟩,⟨⟨Z1039,Z5869,Z1039,Z1039⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7280 u10 10) u74 74),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2947 57),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z300,Z5073,Z300,Z300⟩,⟨(R u91 Z1388 91),Z6943,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2448 44),(R (R Z7575 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3269⟩,⟨⟨(R Z720 u74 74),Z5282,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1539,(R (R Z7038 u10 10) u74 74),Z1539,Z1539⟩,⟨Z2658,Z7744,Z2658,Z2658⟩,Z3591⟩,⟨⟨Z920,Z5661,Z920,Z920⟩,⟨Z1765,(R (R Z7207 u10 10) u74 74),Z1765,Z1765⟩,Z2860,Z3881⟩,⟨⟨Z1134,(R (R Z6766 u21 21) u85 85),Z1134,Z1134⟩,⟨(R (R Z2167 u74 74) u108 108),Z7306,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2981 121),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u91 Z550 91),Z5100,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2485,(R (R Z7604 u21 21) u85 85),Z2485,Z2485⟩,Z3285⟩,⟨⟨Z759,Z5390,Z759,Z759⟩,⟨(R u91 Z1580 91),Z7071,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2690,Z7793,Z2690,Z2690⟩,Z3661⟩,⟨⟨(R u91 Z973 91),(R Z5757 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1866 u108 108),(R (R Z7229 u10 10) u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2877,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z1193,Z6869,Z1193,Z1193⟩,⟨(R u44 Z2233 44),(R (R Z7398 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3132 121),(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R (R Z4886 u8 8) u72 72),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1227 u8 8),(R (R Z6902 u10 10) u74 74),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2378 u109 109),Z7487,(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3204⟩,⟨⟨Z645,Z5146,Z645,Z645⟩,⟨Z1502,Z6990,Z1502,Z1502⟩,⟨Z2585,Z7644,Z2585,Z2585⟩,Z3339⟩,⟨⟨Z804,Z5457,Z804,Z804⟩,⟨Z1632,Z7160,Z1632,Z1632⟩,(R u102 Z2793 102),Z3763⟩,⟨⟨Z1026,Z5820,Z1026,Z1026⟩,⟨(R u37 Z1960 37),(R (R Z7255 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2910,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z175,Z4914,Z175,Z175⟩,⟨(R (R Z1330 u10 10) u25 25),Z6920,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2433 u103 103),Z7526,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3252⟩,⟨⟨Z685,Z5179,Z685,Z685⟩,⟨Z1518,Z7023,Z1518,Z1518⟩,⟨Z2639,Z7676,Z2639,Z2639⟩,Z3475⟩,⟨⟨(R u65 Z859 65),(R Z5544 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1654,(R (R Z7187 u10 10) u74 74),Z1654,Z1654⟩,Z2829,Z3859⟩,⟨⟨Z1106,Z6716,Z1106,Z1106⟩,⟨(R u102 Z2051 102),(R (R Z7285 u10 10) u74 74),(R u102 Z2051 102),(R u102 Z2051 102)⟩,(R u57 Z2951 57),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5079,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u27 Z1395 27),Z6947,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2452 44),(R (R Z7582 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3273⟩,⟨⟨Z724,Z5356,Z724,Z724⟩,⟨Z1548,(R (R Z7042 u10 10) u74 74),Z1548,Z1548⟩,⟨(R Z2670 u36 36),Z7755,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3614⟩,⟨⟨(R Z930 u66 66),(R Z5713 u36 36),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1799,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z1799,Z1799⟩,Z2864,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1139,Z6787,Z1139,Z1139⟩,⟨(R u44 Z2175 44),Z7338,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z3074 u59 59),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z558 91),Z5112,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1446,(R (R Z6968 u21 21) u85 85),Z1446,Z1446⟩,⟨(R u121 Z2523 121),(R (R Z7611 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3294⟩,⟨⟨Z766,Z5400,Z766,Z766⟩,⟨(R u91 Z1590 91),Z7079,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2698,Z7813,Z2698,Z2698⟩,Z3690⟩,⟨⟨(R u91 Z982 91),(R Z5772 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1870 u108 108),(R (R Z7235 u10 10) u74 74),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2887,(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R Z1198 u85 85),Z6876,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2242 44),(R (R Z7419 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3158,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R (R Z4890 u8 8) u72 72),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1236,(R (R Z6906 u10 10) u74 74),Z1236,Z1236⟩,⟨Z2392,(R (R Z7492 u21 21) u85 85),Z2392,Z2392⟩,Z3209⟩,⟨⟨(R Z665 u69 69),(R Z5153 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1506,Z7003,Z1506,Z1506⟩,⟨Z2589,Z7652,Z2589,Z2589⟩,Z3376⟩,⟨⟨Z810,Z5463,Z810,Z810⟩,⟨Z1642,Z7167,Z1642,Z1642⟩,Z2797,Z3795⟩,⟨⟨Z1030,Z5849,Z1030,Z1030⟩,⟨(R u37 Z1970 37),(R (R Z7264 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2931 121),(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z5021,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6927,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2437,Z7554,Z2437,Z2437⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z694 u10 10),Z5187,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1529,Z7028,Z1529,Z1529⟩,⟨(R Z2645 u123 123),Z7693,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3531⟩,⟨⟨Z894,Z5596,Z894,Z894⟩,⟨Z1658,(R (R Z7196 u10 10) u74 74),Z1658,Z1658⟩,Z2841,Z3864⟩,⟨⟨Z1110,Z6730,Z1110,Z1110⟩,⟨(R u121 Z2100 121),(R (R Z7289 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2973 121),(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5084,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1401 27),Z6954,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2463,(R (R Z7592 u21 21) u85 85),Z2463,Z2463⟩,Z3277⟩,⟨⟨Z739,(R Z5375 u36 36),Z739,Z739⟩,⟨Z1552,(R (R Z7048 u10 10) u74 74),Z1552,Z1552⟩,⟨Z2677,Z7765,Z2677,Z2677⟩,Z3620⟩,⟨⟨(R Z935 u66 66),Z5736,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2868,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z1147,(R (R Z6817 u21 21) u85 85),Z1147,Z1147⟩,⟨(R (R Z2219 u108 108) u123 123),Z7357,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R Z3100 u123 123),(R (R Z4845 u8 8) u72 72)⟩⟩,⟨⟨⟨Z596,(R Z5117 u36 36),Z596,Z596⟩,⟨(R Z1470 u25 25),Z6973,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2553,(R (R Z7621 u21 21) u85 85),Z2553,Z2553⟩,Z3300⟩,⟨⟨Z772,Z5405,Z772,Z772⟩,⟨(R u91 Z1597 91),(R (R Z7097 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2754,Z7835,Z2754,Z2754⟩,Z3696⟩,⟨⟨Z1002,(R Z5779 u36 36),Z1002,Z1002⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7239 u10 10) u74 74),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,Z2892,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1202,(R (R Z6884 u10 10) u74 74),Z1202,Z1202⟩,⟨(R u37 Z2291 37),Z7438,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3178,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4898 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1245,(R (R Z6911 u10 10) u74 74),Z1245,Z1245⟩,⟨Z2406,(R (R Z7497 u21 21) u85 85),Z2406,Z2406⟩,(R Z3233 u59 59)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5159,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1510,Z7007,Z1510,Z1510⟩,⟨Z2594,Z7657,Z2594,Z2594⟩,Z3384⟩,⟨⟨Z819,Z5490,Z819,Z819⟩,⟨Z1646,(R (R Z7173 u10 10) u74 74),Z1646,Z1646⟩,Z2806,Z3813⟩,⟨⟨Z1034,Z5853,Z1034,Z1034⟩,⟨Z2011,(R (R Z7270 u10 10) u74 74),Z2011,Z2011⟩,(R u121 Z2940 121),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z5029,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u91 Z1379 91),Z6935,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2443,(R (R Z7570 u21 21) u85 85),Z2443,Z2443⟩,Z3265⟩,⟨⟨Z705,Z5191,Z705,Z705⟩,⟨Z1534,Z7033,Z1534,Z1534⟩,⟨Z2651,Z7719,Z2651,Z2651⟩,Z3568⟩,⟨⟨Z911,(R Z5610 u36 36),Z911,Z911⟩,⟨(R u102 Z1750 102),(R (R Z7203 u10 10) u74 74),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R Z2856 u103 103) u117 117),Z3874⟩,⟨⟨Z1115,(R (R Z6758 u10 10) u74 74),Z1115,Z1115⟩,⟨(R u44 Z2128 44),Z7296,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2977 121),(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z541 91),Z5091,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2471,(R (R Z7599 u21 21) u85 85),Z2471,Z2471⟩,Z3281⟩,⟨⟨Z754,(R Z5379 u36 36),Z754,Z754⟩,⟨(R u27 Z1560 27),(R (R Z7052 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2683,Z7784,Z2683,Z2683⟩,Z3642⟩,⟨⟨(R u91 Z964 91),Z5749,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1854,(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),Z1854,Z1854⟩,Z2873,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1181,Z6837,Z1181,Z1181⟩,⟨(R u44 Z2226 44),Z7384,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3106 57),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),Z5127,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1489,Z6978,Z1489,Z1489⟩,⟨Z2563,(R (R Z7625 u21 21) u85 85),Z2563,Z2563⟩,Z3310⟩,⟨⟨Z776,Z5415,Z776,Z776⟩,⟨Z1620,Z7112,Z1620,Z1620⟩,⟨Z2771,Z7846,Z2771,Z2771⟩,Z3745⟩,⟨⟨Z1013,Z5789,Z1013,Z1013⟩,⟨(R u102 (R u101 Z1935 101) 102),(R (R Z7244 u10 10) u74 74),(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,Z2896,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z1208,Z6889,Z1208,Z1208⟩,⟨Z2345,Z7474,Z2345,Z2345⟩,Z3184,(R (R Z4873 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4883 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1219,Z6898,Z1219,Z1219⟩,⟨(R Z2355 u38 38),Z7482,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3197⟩,⟨⟨Z621,Z5141,Z621,Z621⟩,⟨(R (R Z1499 u85 85) u89 89),Z6986,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2581,(R (R Z7630 u21 21) u85 85),Z2581,Z2581⟩,Z3315⟩,⟨⟨(R Z799 u8 8),Z5443,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1628,Z7140,Z1628,Z1628⟩,Z2790,Z3754⟩,⟨⟨Z1021,Z5800,Z1021,Z1021⟩,⟨(R u102 (R u101 Z1940 101) 102),(R (R Z7249 u10 10) u74 74),(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,Z2906,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4903 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1252 u72 72),(R (R Z6916 u10 10) u74 74),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7519,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3246⟩,⟨⟨Z679,Z5175,Z679,Z679⟩,⟨Z1515,Z7014,Z1515,Z1515⟩,⟨Z2627,Z7673,Z2627,Z2627⟩,Z3443⟩,⟨⟨(R Z827 u72 72),Z5507,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1651,(R (R Z7182 u10 10) u74 74),Z1651,Z1651⟩,Z2815,Z3824⟩,⟨⟨Z1040,Z5870,Z1040,Z1040⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7282 u10 10) u74 74),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u57 Z2948 57),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z5074,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1390 91),Z6944,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2449,(R (R Z7576 u21 21) u85 85),Z2449,Z2449⟩,Z3270⟩,⟨⟨Z721,Z5292,Z721,Z721⟩,⟨Z1541,(R (R Z7039 u10 10) u74 74),Z1541,Z1541⟩,⟨Z2660,Z7746,Z2660,Z2660⟩,Z3594⟩,⟨⟨Z922,Z5677,Z922,Z922⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7211 u10 10) u74 74),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2861,Z3882⟩,⟨⟨Z1135,Z6767,Z1135,Z1135⟩,⟨(R Z2168 u74 74),(R (R Z7327 u21 21) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2982 121),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z554 91),Z5104,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2487 u108 108),(R (R Z7606 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3288⟩,⟨⟨Z760,Z5394,Z760,Z760⟩,⟨(R u91 Z1584 91),Z7076,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2692,Z7803,Z2692,Z2692⟩,Z3663⟩,⟨⟨(R u91 Z977 91),(R Z5768 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1867,(R (R Z7230 u10 10) u74 74),Z1867,Z1867⟩,Z2878,(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z1194,Z6872,Z1194,Z1194⟩,⟨(R u44 Z2235 44),(R (R Z7414 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3138 121),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R (R Z4887 u8 8) u72 72),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1231,(R (R Z6903 u10 10) u74 74),Z1231,Z1231⟩,⟨Z2382,(R (R Z7489 u21 21) u85 85),Z2382,Z2382⟩,Z3205⟩,⟨⟨Z647,(R Z5148 u36 36),Z647,Z647⟩,⟨Z1503,Z6996,Z1503,Z1503⟩,⟨Z2586,Z7646,Z2586,Z2586⟩,Z3353⟩,⟨⟨Z806,Z5460,Z806,Z806⟩,⟨Z1635,Z7161,Z1635,Z1635⟩,Z2794,Z3776⟩,⟨⟨Z1027,Z5839,Z1027,Z1027⟩,⟨(R u37 Z1961 37),(R (R Z7256 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2911,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4918,Z176,Z176⟩,⟨(R (R Z1331 u10 10) u25 25),Z6921,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7529,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3257⟩,⟨⟨Z686,Z5180,Z686,Z686⟩,⟨Z1519,Z7024,Z1519,Z1519⟩,⟨(R Z2641 u123 123),Z7680,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3510⟩,⟨⟨(R u65 Z866 65),(R Z5547 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1655,(R (R Z7188 u10 10) u74 74),Z1655,Z1655⟩,Z2830,Z3860⟩,⟨⟨Z1107,Z6717,Z1107,Z1107⟩,⟨Z2054,(R (R Z7286 u10 10) u74 74),Z2054,Z2054⟩,(R u57 Z2952 57),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5081,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u27 Z1398 27),Z6948,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2453 44),(R (R Z7584 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3274⟩,⟨⟨Z726,Z5366,Z726,Z726⟩,⟨Z1549,(R (R Z7043 u10 10) u74 74),Z1549,Z1549⟩,⟨(R Z2673 u36 36),Z7756,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3615⟩,⟨⟨(R Z932 u66 66),Z5732,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1800,(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),Z1800,Z1800⟩,Z2865,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1140,Z6797,Z1140,Z1140⟩,⟨Z2207,Z7347,Z2207,Z2207⟩,Z3089,(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z560,Z5113,Z560,Z560⟩,⟨Z1447,(R (R Z6969 u21 21) u85 85),Z1447,Z1447⟩,⟨(R u121 Z2529 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3296⟩,⟨⟨Z768,Z5401,Z768,Z768⟩,⟨(R u91 Z1591 91),Z7080,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2699,Z7814,Z2699,Z2699⟩,Z3691⟩,⟨⟨Z985,(R Z5773 u36 36),Z985,Z985⟩,⟨(R u37 Z1879 37),(R (R Z7236 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2889,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z1199,Z6877,Z1199,Z1199⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7426,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3172,(R (R (R Z4864 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4891 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1238,(R (R Z6907 u10 10) u74 74),Z1238,Z1238⟩,⟨Z2398,(R (R Z7493 u21 21) u85 85),Z2398,Z2398⟩,Z3210⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5154 u36 36),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1507,Z7004,Z1507,Z1507⟩,⟨Z2590,Z7654,Z2590,Z2590⟩,Z3378⟩,⟨⟨Z813,(R Z5466 u36 36),Z813,Z813⟩,⟨Z1643,Z7169,Z1643,Z1643⟩,(R u102 Z2798 102),Z3799⟩,⟨⟨Z1031,Z5850,Z1031,Z1031⟩,⟨(R u37 Z1971 37),(R (R Z7266 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2932 121),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z5022,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R Z1355 u89 89),Z6928,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2438,Z7555,Z2438,Z2438⟩,(R Z3262 u123 123)⟩,⟨⟨Z699,Z5188,Z699,Z699⟩,⟨Z1530,Z7029,Z1530,Z1530⟩,⟨Z2647,Z7695,Z2647,Z2647⟩,Z3547⟩,⟨⟨Z896,Z5601,Z896,Z896⟩,⟨Z1712,(R (R Z7198 u10 10) u74 74),Z1712,Z1712⟩,Z2850,Z3866⟩,⟨⟨Z1111,(R (R Z6731 u10 10) u74 74),Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2974 121),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5085,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1403 27),Z6956,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2465,(R (R Z7593 u21 21) u85 85),Z2465,Z2465⟩,Z3278⟩,⟨⟨Z751,(R Z5376 u36 36),Z751,Z751⟩,⟨Z1553,(R (R Z7049 u10 10) u74 74),Z1553,Z1553⟩,⟨Z2679,Z7766,Z2679,Z2679⟩,Z3633⟩,⟨⟨(R u27 Z941 27),Z5737,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2869,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z1148,Z6823,Z1148,Z1148⟩,⟨(R (R Z2220 u108 108) u123 123),Z7361,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z3101 u108 108) u123 123),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨Z608,Z5120,Z608,Z608⟩,⟨Z1476,Z6974,Z1476,Z1476⟩,⟨Z2554,(R (R Z7622 u21 21) u85 85),Z2554,Z2554⟩,Z3302⟩,⟨⟨Z773,Z5408,Z773,Z773⟩,⟨(R u91 Z1598 91),(R (R Z7099 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2755,Z7836,Z2755,Z2755⟩,Z3727⟩,⟨⟨Z1007,(R Z5780 u36 36),Z1007,Z1007⟩,⟨(R u102 (R u101 Z1932 101) 102),(R (R Z7240 u10 10) u74 74),(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,Z2893,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨Z1203,Z6886,Z1203,Z1203⟩,⟨Z2329,Z7439,Z2329,Z2329⟩,Z3180,(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4899 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1248 u72 72),(R (R Z6912 u10 10) u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2414,(R (R Z7498 u21 21) u85 85),Z2414,Z2414⟩,(R Z3237 u59 59)⟩,⟨⟨Z671,Z5162,Z671,Z671⟩,⟨Z1511,Z7008,Z1511,Z1511⟩,⟨Z2600,Z7661,Z2600,Z2600⟩,Z3385⟩,⟨⟨Z822,Z5491,Z822,Z822⟩,⟨Z1647,(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),Z1647,Z1647⟩,Z2808,Z3814⟩,⟨⟨Z1035,Z5854,Z1035,Z1035⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7271 u10 10) u74 74),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2942 121),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5033,Z247,Z247⟩,⟨(R u91 Z1380 91),Z6940,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2444,(R (R Z7572 u21 21) u85 85),Z2444,Z2444⟩,Z3266⟩,⟨⟨Z706,Z5192,Z706,Z706⟩,⟨Z1536,Z7034,Z1536,Z1536⟩,⟨Z2652,Z7728,Z2652,Z2652⟩,Z3569⟩,⟨⟨Z913,Z5636,Z913,Z913⟩,⟨Z1752,(R (R Z7204 u10 10) u74 74),Z1752,Z1752⟩,(R Z2857 u103 103),Z3875⟩,⟨⟨(R Z1117 u21 21),(R (R Z6759 u10 10) u74 74),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z2164 u108 108),Z7301,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2978 121),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R Z5092 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),(R (R Z6960 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2477,(R (R Z7600 u21 21) u85 85),Z2477,Z2477⟩,Z3282⟩,⟨⟨Z755,Z5382,Z755,Z755⟩,⟨(R u27 Z1564 27),Z7057,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2685,Z7786,Z2685,Z2685⟩,Z3644⟩,⟨⟨(R u91 Z967 91),Z5750,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1857,(R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85),Z1857,Z1857⟩,Z2874,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z1182,Z6840,Z1182,Z1182⟩,⟨(R u44 Z2227 44),Z7386,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3112 57),(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z615 u74 74) u108 108),(R Z5128 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1494 u85 85) u89 89),Z6979,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2570,(R (R Z7626 u21 21) u85 85),Z2570,Z2570⟩,Z3311⟩,⟨⟨Z777,Z5417,Z777,Z777⟩,⟨Z1621,Z7124,Z1621,Z1621⟩,⟨(R Z2774 u38 38),Z7849,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3746⟩,⟨⟨Z1014,Z5790,Z1014,Z1014⟩,⟨(R u102 (R u101 Z1936 101) 102),(R (R Z7245 u10 10) u74 74),(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,Z2897,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z1210,Z6892,Z1210,Z1210⟩,⟨Z2348,Z7476,Z2348,Z2348⟩,Z3186,(R (R Z4874 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4884 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1224 u8 8),Z6899,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u102 Z2366 102),Z7485,(R u102 Z2366 102),(R u102 Z2366 102)⟩,Z3199⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5144,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1500,Z6988,Z1500,Z1500⟩,⟨Z2582,Z7640,Z2582,Z2582⟩,Z3316⟩,⟨⟨(R Z802 u8 8),Z5452,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1629,Z7151,Z1629,Z1629⟩,(R u102 Z2791 102),Z3756⟩,⟨⟨Z1022,Z5803,Z1022,Z1022⟩,⟨(R u102 (R u101 Z1941 101) 102),(R (R Z7253 u10 10) u74 74),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,Z2908,(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4906,Z141,Z141⟩,⟨(R Z1253 u72 72),Z6917,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7523,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3247⟩,⟨⟨Z680,Z5176,Z680,Z680⟩,⟨Z1516,Z7015,Z1516,Z1516⟩,⟨Z2630,Z7674,Z2630,Z2630⟩,Z3456⟩,⟨⟨(R Z828 u72 72),Z5508,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1652,(R (R Z7184 u10 10) u74 74),Z1652,Z1652⟩,Z2821,Z3830⟩,⟨⟨Z1041,Z5871,Z1041,Z1041⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7283 u10 10) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 Z2949 57),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z5077,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6945,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2450,(R (R Z7578 u21 21) u85 85),Z2450,Z2450⟩,Z3271⟩,⟨⟨(R Z722 u74 74),Z5320,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1545,(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),Z1545,Z1545⟩,⟨Z2662,Z7747,Z2662,Z2662⟩,Z3596⟩,⟨⟨Z924,Z5691,Z924,Z924⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R Z7212 u10 10) u74 74),(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,Z2862,Z3886⟩,⟨⟨Z1136,Z6778,Z1136,Z1136⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7328 u21 21) u85 85),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z2998,(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z555 91),Z5108,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R (R Z6966 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2490 57),(R (R Z7608 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3291⟩,⟨⟨Z763,Z5397,Z763,Z763⟩,⟨(R u91 Z1585 91),Z7077,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2693,Z7807,Z2693,Z2693⟩,Z3666⟩,⟨⟨(R u91 Z979 91),(R Z5770 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1868 u108 108),(R (R Z7232 u10 10) u74 74),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2879,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R Z1195 u85 85),Z6873,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2236 44),(R (R Z7417 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3144 121),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R (R Z4888 u8 8) u72 72),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1232,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1232,Z1232⟩,⟨Z2388,(R (R Z7490 u21 21) u85 85),Z2388,Z2388⟩,Z3207⟩,⟨⟨Z650,(R Z5150 u36 36),Z650,Z650⟩,⟨Z1504,Z6999,Z1504,Z1504⟩,⟨Z2587,Z7648,Z2587,Z2587⟩,Z3372⟩,⟨⟨Z807,Z5461,Z807,Z807⟩,⟨Z1640,Z7162,Z1640,Z1640⟩,(R u102 Z2795 102),Z3780⟩,⟨⟨Z1028,Z5847,Z1028,Z1028⟩,⟨(R u37 Z1962 37),(R (R Z7259 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2915 57),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R Z4981 u36 36),Z177,Z177⟩,⟨Z1344,Z6924,Z1344,Z1344⟩,⟨Z2435,Z7533,Z2435,Z2435⟩,(R Z3258 u123 123)⟩,⟨⟨Z687,Z5183,Z687,Z687⟩,⟨Z1520,Z7025,Z1520,Z1520⟩,⟨(R Z2642 u123 123),Z7688,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3512⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5587,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1656,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),Z1656,Z1656⟩,Z2837,Z3861⟩,⟨⟨Z1108,Z6720,Z1108,Z1108⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z7287 u10 10) u74 74),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,(R u57 Z2953 57),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5082,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u27 Z1399 27),Z6950,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2454 44),(R (R Z7585 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3275⟩,⟨⟨Z728,Z5370,Z728,Z728⟩,⟨Z1550,(R (R Z7044 u10 10) u74 74),Z1550,Z1550⟩,⟨Z2674,Z7757,Z2674,Z2674⟩,Z3616⟩,⟨⟨(R Z933 u66 66),Z5734,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1801,(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),Z1801,Z1801⟩,Z2866,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z1145 u85 85),(R (R Z6806 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2211,Z7349,Z2211,Z2211⟩,Z3096,(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨Z565,Z5115,Z565,Z565⟩,⟨(R (R Z1468 u21 21) u25 25),(R (R Z6970 u21 21) u85 85),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7619 u21 21) u85 85),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3297⟩,⟨⟨Z770,Z5403,Z770,Z770⟩,⟨(R u91 Z1592 91),(R (R Z7082 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2703 37),Z7817,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3692⟩,⟨⟨Z989,(R Z5775 u36 36),Z989,Z989⟩,⟨(R u37 Z1880 37),(R (R Z7237 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2890,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z1200 u85 85),Z6881,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2278 37),Z7428,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3173,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4894 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1240,(R (R Z6908 u10 10) u74 74),Z1240,Z1240⟩,⟨Z2401,(R (R Z7495 u21 21) u85 85),Z2401,Z2401⟩,Z3211⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5155 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1508,Z7005,Z1508,Z1508⟩,⟨Z2591,Z7655,Z2591,Z2591⟩,Z3380⟩,⟨⟨Z815,Z5488,Z815,Z815⟩,⟨Z1644,Z7170,Z1644,Z1644⟩,(R u102 Z2799 102),Z3810⟩,⟨⟨Z1032,Z5851,Z1032,Z1032⟩,⟨(R u37 Z1973 37),(R (R Z7268 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2933 121),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z5023,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6931,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u44 Z2440 44),(R (R Z7567 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R Z3263 u123 123)⟩,⟨⟨Z700,Z5189,Z700,Z700⟩,⟨Z1532,Z7030,Z1532,Z1532⟩,⟨Z2648,Z7696,Z2648,Z2648⟩,Z3550⟩,⟨⟨Z901,Z5606,Z901,Z901⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z7199 u10 10) u74 74),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R (R Z2853 u103 103) u117 117),Z3868⟩,⟨⟨Z1112,(R (R Z6748 u10 10) u74 74),Z1112,Z1112⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7291 u10 10) u74 74),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u121 Z2975 121),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5089,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1421 91),Z6957,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2469,(R (R Z7595 u21 21) u85 85),Z2469,Z2469⟩,Z3279⟩,⟨⟨Z752,(R Z5377 u36 36),Z752,Z752⟩,⟨(R u27 Z1554 27),(R (R Z7050 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2680,Z7768,Z2680,Z2680⟩,Z3635⟩,⟨⟨(R u27 Z945 27),Z5747,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2871,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z1158,Z6827,Z1158,Z1158⟩,⟨(R (R Z2221 u108 108) u123 123),Z7371,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z3102 u108 108) u123 123),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z612 u74 74),Z5123,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1477,Z6976,Z1477,Z1477⟩,⟨Z2558,(R (R Z7623 u21 21) u85 85),Z2558,Z2558⟩,Z3303⟩,⟨⟨Z774,Z5409,Z774,Z774⟩,⟨Z1603,(R (R Z7103 u21 21) u85 85),Z1603,Z1603⟩,⟨Z2758,Z7837,Z2758,Z2758⟩,Z3742⟩,⟨⟨Z1008,(R Z5783 u36 36),Z1008,Z1008⟩,⟨(R u102 (R u101 Z1933 101) 102),(R (R Z7242 u10 10) u74 74),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,Z2894,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z1205,Z6887,Z1205,Z1205⟩,⟨Z2341,Z7440,Z2341,Z2341⟩,Z3181,(R (R Z4870 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z4900 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1249,(R (R Z6913 u10 10) u74 74),Z1249,Z1249⟩,⟨Z2415,(R (R Z7500 u21 21) u85 85),Z2415,Z2415⟩,Z3239⟩,⟨⟨Z673,Z5165,Z673,Z673⟩,⟨Z1512,Z7010,Z1512,Z1512⟩,⟨(R Z2616 u59 59),Z7662,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3388⟩,⟨⟨(R Z824 u72 72),Z5492,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1648,(R (R Z7176 u10 10) u74 74),Z1648,Z1648⟩,Z2810,Z3816⟩,⟨⟨Z1037,Z5857,Z1037,Z1037⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7278 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5038,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z6941,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2446 44),(R (R Z7573 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3267⟩,⟨⟨Z711,Z5199,Z711,Z711⟩,⟨Z1537,Z7036,Z1537,Z1537⟩,⟨Z2654,Z7735,Z2654,Z2654⟩,Z3570⟩,⟨⟨Z914,Z5644,Z914,Z914⟩,⟨(R u102 Z1755 102),(R (R Z7205 u10 10) u74 74),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R (R Z2858 u103 103) u117 117),Z3876⟩,⟨⟨Z1132,(R (R Z6760 u10 10) u74 74),Z1132,Z1132⟩,⟨(R (R Z2165 u74 74) u108 108),Z7303,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2979 121),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z546 91),Z5095,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),(R (R Z6961 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2482 u108 108),(R (R Z7601 u21 21) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3283⟩,⟨⟨Z757,Z5383,Z757,Z757⟩,⟨(R u27 Z1565 27),Z7058,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2687,Z7790,Z2687,Z2687⟩,Z3645⟩,⟨⟨(R u91 Z970 91),Z5751,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1860,(R (R Z7227 u10 10) u74 74),Z1860,Z1860⟩,Z2875,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1183,Z6844,Z1183,Z1183⟩,⟨(R u44 Z2229 44),Z7387,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3117 57),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z616 u108 108),Z5131,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1495 u85 85) u89 89),Z6980,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2574,(R (R Z7627 u21 21) u85 85),Z2574,Z2574⟩,Z3312⟩,⟨⟨Z780,Z5431,Z780,Z780⟩,⟨Z1622,Z7131,Z1622,Z1622⟩,⟨(R Z2776 u38 38),Z7851,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3749⟩,⟨⟨Z1016,Z5793,Z1016,Z1016⟩,⟨(R u102 (R u101 Z1937 101) 102),(R (R Z7246 u10 10) u74 74),(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,Z2898,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z1212,Z6895,Z1212,Z1212⟩,⟨(R Z2350 u38 38),Z7477,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3188,(R (R Z4876 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R Z4885 u8 8) u72 72),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R Z1225 u8 8),(R (R Z6901 u10 10) u74 74),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2367,Z7486,Z2367,Z2367⟩,Z3202⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5145,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1501,Z6989,Z1501,Z1501⟩,⟨Z2583,Z7643,Z2583,Z2583⟩,Z3326⟩,⟨⟨(R Z803 u8 8),(R Z5454 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1631,Z7158,Z1631,Z1631⟩,Z2792,Z3757⟩,⟨⟨Z1025,Z5819,Z1025,Z1025⟩,⟨(R u37 Z1959 37),(R (R Z7254 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2909,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),Z4913,(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨(R Z1329 u25 25),(R (R Z6919 u21 21) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7525,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3251⟩,⟨⟨Z681,Z5177,Z681,Z681⟩,⟨Z1517,Z7022,Z1517,Z1517⟩,⟨Z2632,Z7675,Z2632,Z2632⟩,Z3472⟩,⟨⟨(R Z829 u72 72),Z5538,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1653,(R (R Z7185 u10 10) u74 74),Z1653,Z1653⟩,Z2824,Z3854⟩,⟨⟨Z1095,Z5872,Z1095,Z1095⟩,⟨(R u102 Z2049 102),(R (R Z7284 u10 10) u74 74),(R u102 Z2049 102),(R u102 Z2049 102)⟩,(R u57 Z2950 57),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z5078 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1394,(R (R Z6946 u21 21) u85 85),Z1394,Z1394⟩,⟨Z2451,(R (R Z7579 u21 21) u85 85),Z2451,Z2451⟩,Z3272⟩,⟨⟨(R Z723 u74 74),Z5354,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1547,(R (R Z7041 u10 10) u74 74),Z1547,Z1547⟩,⟨Z2665,Z7754,Z2665,Z2665⟩,Z3613⟩,⟨⟨Z927,(R Z5710 u36 36),Z927,Z927⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,Z2863,Z3891⟩,⟨⟨Z1138,Z6782,Z1138,Z1138⟩,⟨Z2170,Z7337,Z2170,Z2170⟩,(R u44 Z3069 44),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z557 91),Z5111,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),(R (R Z6967 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),(R (R Z7610 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3293⟩,⟨⟨Z765,Z5399,Z765,Z765⟩,⟨(R u91 Z1586 91),Z7078,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2695,Z7811,Z2695,Z2695⟩,Z3689⟩,⟨⟨(R u91 Z980 91),(R Z5771 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1869 u108 108),(R (R Z7234 u10 10) u74 74),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2886,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R Z1197 u85 85),Z6875,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2239 44),(R (R Z7418 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R (R Z3155 u109 109) u117 117),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R Z4889 u8 8) u72 72),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1234,(R (R Z6905 u10 10) u74 74),Z1234,Z1234⟩,⟨Z2389,(R (R Z7491 u21 21) u85 85),Z2389,Z2389⟩,Z3208⟩,⟨⟨Z656,(R Z5151 u36 36),Z656,Z656⟩,⟨Z1505,Z7000,Z1505,Z1505⟩,⟨Z2588,Z7650,Z2588,Z2588⟩,Z3373⟩,⟨⟨Z809,Z5462,Z809,Z809⟩,⟨Z1641,Z7164,Z1641,Z1641⟩,(R u102 Z2796 102),Z3786⟩,⟨⟨Z1029,Z5848,Z1029,Z1029⟩,⟨(R u37 Z1969 37),(R (R Z7262 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2923 57),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4988,Z187,Z187⟩,⟨Z1351,Z6926,Z1351,Z1351⟩,⟨(R u44 Z2436 44),Z7536,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3259 u123 123)⟩,⟨⟨Z691,Z5184,Z691,Z691⟩,⟨Z1527,Z7026,Z1527,Z1527⟩,⟨(R Z2644 u123 123),Z7691,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3515⟩,⟨⟨Z883,Z5591,Z883,Z883⟩,⟨Z1657,(R (R Z7191 u10 10) u74 74),Z1657,Z1657⟩,Z2839,Z3862⟩,⟨⟨Z1109,Z6729,Z1109,Z1109⟩,⟨(R u121 Z2093 121),(R (R Z7288 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2955 57),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z5083,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u27 Z1400 27),Z6953,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2455,(R (R Z7588 u21 21) u85 85),Z2455,Z2455⟩,Z3276⟩,⟨⟨Z733,Z5372,Z733,Z733⟩,⟨Z1551,(R (R Z7047 u10 10) u74 74),Z1551,Z1551⟩,⟨Z2676,Z7758,Z2676,Z2676⟩,Z3619⟩,⟨⟨(R Z934 u66 66),Z5735,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1811,(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),Z1811,Z1811⟩,Z2867,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R Z1146 u85 85),(R (R Z6812 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2214,Z7353,Z2214,Z2214⟩,(R (R Z3099 u108 108) u123 123),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u44 Z583 44),Z5116,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1469 u21 21) u25 25),Z6972,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2541,(R (R Z7620 u21 21) u85 85),Z2541,Z2541⟩,Z3299⟩,⟨⟨Z771,Z5404,Z771,Z771⟩,⟨(R u91 Z1596 91),(R (R Z7096 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,Z7833,Z2753,Z2753⟩,Z3694⟩,⟨⟨Z1001,(R Z5776 u36 36),Z1001,Z1001⟩,⟨(R u37 Z1885 37),(R (R Z7238 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2891,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1201,Z6883,Z1201,Z1201⟩,⟨(R u37 Z2285 37),Z7430,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3174,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4895 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1242,(R (R Z6909 u10 10) u74 74),Z1242,Z1242⟩,⟨Z2404,(R (R Z7496 u21 21) u85 85),Z2404,Z2404⟩,Z3219⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5158,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1509,Z7006,Z1509,Z1509⟩,⟨Z2593,Z7656,Z2593,Z2593⟩,Z3382⟩,⟨⟨Z816,Z5489,Z816,Z816⟩,⟨Z1645,Z7171,Z1645,Z1645⟩,(R Z2801 u117 117),Z3811⟩,⟨⟨Z1033,Z5852,Z1033,Z1033⟩,⟨(R u37 Z1974 37),(R (R Z7269 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2939 121),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5026,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6933 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u44 Z2441 44),(R (R Z7568 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3264⟩,⟨⟨Z701,Z5190,Z701,Z701⟩,⟨Z1533,Z7031,Z1533,Z1533⟩,⟨Z2649,Z7699,Z2649,Z2649⟩,Z3564⟩,⟨⟨Z910,(R Z5608 u36 36),Z910,Z910⟩,⟨(R u102 Z1749 102),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R (R Z2855 u103 103) u117 117),Z3873⟩,⟨⟨Z1114,(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),Z1114,Z1114⟩,⟨Z2117,(R (R Z7292 u10 10) u74 74),Z2117,Z2117⟩,(R u121 Z2976 121),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u89 89),Z5090,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1422 91),Z6958,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2470,(R (R Z7596 u21 21) u85 85),Z2470,Z2470⟩,Z3280⟩,⟨⟨Z753,(R Z5378 u36 36),Z753,Z753⟩,⟨(R u27 Z1558 27),(R (R Z7051 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2682,Z7775,Z2682,Z2682⟩,Z3637⟩,⟨⟨(R u27 Z954 27),Z5748,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1848,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z1848,Z1848⟩,Z2872,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z1180,Z6829,Z1180,Z1180⟩,⟨(R u44 Z2224 44),Z7383,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R (R Z3103 u108 108) u123 123),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z613 u74 74) u108 108),Z5125,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1483,Z6977,Z1483,Z1483⟩,⟨Z2560,(R (R Z7624 u21 21) u85 85),Z2560,Z2560⟩,Z3308⟩,⟨⟨Z775,Z5412,Z775,Z775⟩,⟨Z1606,(R (R Z7106 u21 21) u85 85),Z1606,Z1606⟩,⟨Z2768,Z7839,Z2768,Z2768⟩,Z3743⟩,⟨⟨Z1010,(R Z5784 u36 36),Z1010,Z1010⟩,⟨(R u102 (R u101 Z1934 101) 102),(R (R Z7243 u10 10) u74 74),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,Z2895,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z1206,(R (R Z6888 u21 21) u85 85),Z1206,Z1206⟩,⟨Z2342,Z7447,Z2342,Z2342⟩,Z3182,(R (R Z4872 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z4901 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1250 u72 72),(R (R Z6914 u10 10) u74 74),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2418,Z7503,Z2418,Z2418⟩,Z3240⟩,⟨⟨Z674,Z5172,Z674,Z674⟩,⟨Z1513,Z7011,Z1513,Z1513⟩,⟨Z2623,Z7664,Z2623,Z2623⟩,Z3390⟩,⟨⟨(R Z825 u72 72),Z5504,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1649,(R (R Z7177 u10 10) u74 74),Z1649,Z1649⟩,Z2811,Z3818⟩,⟨⟨Z1038,Z5863,Z1038,Z1038⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7279 u10 10) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2946,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z5039,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u91 Z1387 91),Z6942,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2447 44),(R (R Z7574 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3268⟩,⟨⟨(R Z719 u74 74),Z5201,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1538,(R (R Z7037 u10 10) u74 74),Z1538,Z1538⟩,⟨Z2656,Z7740,Z2656,Z2656⟩,Z3589⟩,⟨⟨Z918,Z5656,Z918,Z918⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7206 u10 10) u74 74),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2859,Z3879⟩,⟨⟨Z1133,(R (R Z6761 u10 10) u74 74),Z1133,Z1133⟩,⟨(R (R Z2166 u74 74) u108 108),Z7305,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2980 121),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u91 Z548 91),Z5098,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),(R (R Z6962 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2483 u108 108),(R (R Z7602 u21 21) u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3284⟩,⟨⟨Z758,Z5387,Z758,Z758⟩,⟨(R u27 Z1566 27),Z7070,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2688,Z7791,Z2688,Z2688⟩,Z3647⟩,⟨⟨(R u91 Z971 91),Z5752,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1865 u108 108),(R (R Z7228 u10 10) u74 74),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2876,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z1184,Z6854,Z1184,Z1184⟩,⟨(R u44 Z2230 44),Z7395,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3118 57),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z617 u74 74) u108 108),Z5136,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1496 u89 89),Z6982,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2577,(R (R Z7628 u21 21) u85 85),Z2577,Z2577⟩,Z3313⟩,⟨⟨Z787,Z5432,Z787,Z787⟩,⟨Z1626,Z7135,Z1626,Z1626⟩,(R Z2777 u38 38),Z3750⟩,⟨⟨Z1018,Z5798,Z1018,Z1018⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z7247 u10 10) u74 74),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,Z2900,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z1214,Z6896,Z1214,Z1214⟩,⟨(R Z2351 u38 38),Z7478,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3193,(R (R Z4880 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21882 ok21882)
