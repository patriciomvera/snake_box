import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s24212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648446742556) (lf 57349) (lf 57349)) (node (lf 89464347826477860678582308) (lf 76972793364488) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6375989263) (lf 129753110380576) (lf 6375989263) (lf 6375989263)) (lf 68726792364093)) (node (node (lf 9961593097067773902854) (lf 117661971955796) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11216124835161333678124) (lf 999920069864292360) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12913148743045081579550) (lf 129754989428796) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211529)) (node (node (lf 1286173) (lf 9150422829054728552500) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 76972793823244) (lf 12953526441) (lf 12953526441)) (node (lf 66528037642281) (lf 1062970465587101788) (lf 66528037642281) (lf 66528037642281)) (lf 3162443)) (node (node (lf 1297071879269629980) (lf 990876586591281178) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4362592287) (lf 78072305451022) (lf 4362592287) (lf 4362592287)) (lf 2056439) (lf 3441023))) (node (node (node (lf 1204363) (lf 117659019165736) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 10334978056) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804051) (lf 1062937480237973536) (lf 14832804051) (lf 14832804051)) (lf 9445872513900345131228)) (node (node (lf 12147990675) (lf 7084324427007554584600) (lf 12147990675) (lf 12147990675)) (node (lf 1482931) (lf 78074720927756) (lf 1482931) (lf 1482931)) (node (lf 2105567) (lf 130856782774366) (lf 2105567) (lf 2105567)) (lf 3326223)) (node (node (lf 12684861595) (lf 1117019159479058534) (lf 12684861595) (lf 12684861595)) (node (lf 1126004372998078618) (lf 8781713105571002810380) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 68727060930661) (lf 3277151)) (node (node (lf 15235063971) (lf 90167940284452) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 96767358402586) (lf 17114325151) (lf 17114325151)) (lf 8389566517) (lf 14362435670))) (node (node (node (lf 1543577607) (lf 138550008840236) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763625100) (lf 1062937480237678600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241869851) (lf 11006705700) (lf 6241869851) (lf 6241869851)) (lf 9408965512754617893054)) (node (node (lf 2080563219) (lf 864776897878818844) (lf 2080563219) (lf 2080563219)) (node (lf 466983) (lf 6051252709085342334988) (lf 466983) (lf 466983)) (node (lf 59930162520101) (lf 8707854091473201627184) (lf 59930162520101) (lf 59930162520101)) (lf 3440943)) (node (node (lf 52229017165851) (lf 103366105989128) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311917) (lf 8117288046444081840142) (lf 68723839311917) (lf 68723839311917)) (lf 69826572574823) (lf 3309933)) (node (node (lf 125905692598437) (lf 17180917811) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171361) (lf 8117414153830718210074) (lf 106115557171361) (lf 106115557171361)) (lf 2040055) (lf 1135012668542779456))) (node (node (node (lf 122891) (lf 105565599039546) (lf 122891) (lf 122891)) (node (lf 1071953480082833550) (lf 17180917768) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1567303803656110108) (lf 8781641061171104284708) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 17249067257)) (node (node (lf 1269787) (lf 1035920280788975656) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 103363488743436) (lf 2023575) (lf 2023575)) (node (lf 134156258156708) (lf 1062952873401057340) (lf 134156258156708) (lf 134156258156708)) (lf 3391803)) (node (node (lf 122608365592731) (lf 999897532962947084) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472885) (lf 9530310670) (lf 139101174472885) (lf 139101174472885)) (lf 62129856946225) (lf 3375481)) (node (node (lf 11745435815) (lf 140754065293380) (lf 11745435815) (lf 11745435815)) (node (lf 1459212463387459588) (lf 8781650062872800903194) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8523833403) (lf 125354526933016)))) (node (node (node (node (lf 286727) (lf 105563719991326) (lf 286727) (lf 286727)) (node (lf 96768366002340) (lf 693632409685573640) (lf 96768366002340) (lf 96768366002340)) (node (lf 14698586323) (lf 8117360113933724549152) (lf 14698586323) (lf 14698586323)) (lf 141304224768237)) (node (node (lf 86871016292486) (lf 136353804124246) (lf 86871016292486) (lf 86871016292486)) (node (lf 106114751783081) (lf 1153042459476590600) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070935) (lf 14898937924) (lf 14967070935) (lf 14967070935)) (lf 3326217)) (node (node (lf 33537051025421) (lf 1144013269855240244) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 8191345237617185357836) (lf 16711622825) (lf 16711622825)) (node (lf 1925227) (lf 1062971565098729566) (lf 1925227) (lf 1925227)) (lf 3293515)) (node (node (lf 10805829789) (lf 16577200160) (lf 10805829789) (lf 10805829789)) (node (lf 8523341883) (lf 8707854072781503954958) (lf 8523341883) (lf 8523341883)) (lf 2056419) (lf 3277185))) (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 999883785980035080) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967038163) (lf 8707854082677108604960) (lf 14967038163) (lf 14967038163)) (lf 9335178535360133824700)) (node (node (lf 14295474329) (lf 8486529178191163850776) (lf 14295474329) (lf 14295474329)) (node (lf 11363464596172608782372) (lf 8707502790911056789516) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 17248788641) (lf 17180917864) (lf 17248788641) (lf 17248788641)) (lf 3490077)) (node (node (lf 10805813389) (lf 9372081032898448162936) (lf 10805813389) (lf 10805813389)) (node (lf 35738222026781) (lf 6493947546356924235790) (lf 35738222026781) (lf 35738222026781)) (lf 13429788193594314407980) (lf 3375461)) (node (node (lf 55528357437477) (lf 12617932860) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221944865) (lf 122056126218266) (lf 35738221944865) (lf 35738221944865)) (lf 16712114405) (lf 17046790270))) (node (node (node (lf 11208351879) (lf 11677859886) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 846766893925957640) (lf 61026184060943) (lf 61026184060943)) (node (lf 16846135515) (lf 792723698934480932) (lf 16846135515) (lf 16846135515)) (lf 70927023841345)) (node (node (lf 10671546515) (lf 1116978477548830748) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 8117288045344570212364) (lf 1564857) (lf 1564857)) (node (lf 64328745918533) (lf 1062946276331290672) (lf 64328745918533) (lf 64328745918533)) (lf 3309873)) (node (node (lf 88521357615255) (lf 120958292295688) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810909) (lf 8781370833098833657870) (lf 68723570810909) (lf 68723570810909)) (lf 110621361578709332567834670) (lf 3285391)) (node (node (lf 125906229502117) (lf 1112518862144634928) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 999883785980379162) (lf 141300197695665) (lf 141300197695665)) (lf 2039929) (lf 138546787516483))) (node (node (node (lf 1269899) (lf 12483166266) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1062946276330831880) (lf 1450033) (lf 1450033)) (node (lf 14832853205) (lf 103365904662576) (lf 14832853205) (lf 14832853205)) (lf 17249050817)) (node (node (lf 85232590957988797898440714) (lf 6862999537914772619308) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639465) (lf 9396092940) (lf 3825639465) (lf 3825639465)) (node (lf 16040911075) (lf 1071977664975962180) (lf 16040911075) (lf 16040911075)) (lf 3350935)) (node (node (lf 8191075032088930599054) (lf 9529876494) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103915996946589) (lf 792711604306575374) (lf 103915996946589) (lf 103915996946589)) (lf 70926084186217) (lf 3473785)) (node (node (lf 11745419399) (lf 1062971565098647603) (lf 11745419399) (lf 11745419399)) (node (lf 1892487) (lf 9445804907121590779930) (lf 1892487) (lf 1892487)) (lf 16980598971) (lf 139648178307096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549069316126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 792711602964119560) (lf 1417261) (lf 1417261)) (node (lf 981902380739747986) (lf 8781442900588476366880) (lf 981902380739747986) (lf 981902380739747986)) (lf 141304224719037)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 1153043558988234760) (lf 105564995961004) (lf 105564995961004)) (node (lf 14967038111) (lf 17180917828) (lf 14967038111) (lf 14967038111)) (lf 3260685)) (node (node (lf 51129505521677) (lf 1135012667536048192) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751533025091634) (lf 9445723834631716569100) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16040960235) (lf 9445795937305731367006) (lf 16040960235) (lf 16040960235)) (lf 3178845)) (node (node (lf 10805813401) (lf 990879885126164512) (lf 10805813401) (lf 10805813401)) (node (lf 12953575599) (lf 1152999578523205646) (lf 12953575599) (lf 12953575599)) (lf 1859763) (lf 10604339230))) (node (node (node (lf 2483134469) (lf 98967589650476) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 1153006175592333320) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167513) (lf 9445732852826087604256) (lf 5839167513) (lf 5839167513)) (lf 115457138711704186634747966)) (node (node (lf 810733705035399300) (lf 6641602571436743295004) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 103916265447589) (lf 6936669403027247153164) (lf 103916265447589) (lf 103916265447589)) (node (lf 15504023779) (lf 846773491532791856) (lf 15504023779) (lf 15504023779)) (lf 3244321)) (node (node (lf 121508719763613) (lf 84670381506568) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 8191048001141289992206) (lf 68723570860085) (lf 68723570860085)) (lf 139104127639725) (lf 3424615)) (node (node (lf 88255274414891845003001860) (lf 14899634270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 70922862469153) (lf 140747824168986) (lf 70922862469153) (lf 70922862469153)) (lf 16980549845) (lf 1116978478823964700))) (node (node (node (lf 9740061028098481635332) (lf 105565196386356) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221927) (lf 11811553288) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967070875) (lf 8781442902787499622436) (lf 14967070875) (lf 14967070875)) (lf 70926889590897)) (node (node (lf 7895918115861830975622) (lf 7822284270745919422504) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 8781370831999322030092) (lf 1564851) (lf 1564851)) (node (lf 107598678058756990325784612) (lf 103361072889916) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3506485)) (node (node (lf 88521357582479) (lf 122053777408008) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187757) (lf 738668408778031118) (lf 106115557187757) (lf 106115557187757)) (lf 131407411994799) (lf 3441009)) (node (node (lf 8412490009117514285188) (lf 103361072824371) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595545760) (lf 1153006175592677402) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 140754200477940) (lf 85772107743256))) (node (node (node (lf 1206988891270258698) (lf 116561118134336) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 62125695688745) (lf 1062952873400696840) (lf 62125695688745) (lf 62125695688745)) (node (lf 16980353237) (lf 11812012080) (lf 16980353237) (lf 16980353237)) (lf 3227907)) (node (node (lf 102815008776339) (lf 9297996777246626889772) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 792710504794947596) (lf 4362543129) (lf 4362543129)) (node (lf 66527500755045) (lf 1071978764487606340) (lf 66527500755045) (lf 66527500755045)) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 78069889392654) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084401006900703232156) (lf 8707655914397899292686) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13577312605488510992432) (lf 3375485)) (node (node (lf 26940786663433) (lf 720652908340805640) (lf 26940786663433) (lf 26940786663433)) (node (lf 745539) (lf 8191093047033168429088) (lf 745539) (lf 745539)) (lf 16846250171) (lf 95667980976156)))) (node (node (node (node (lf 1335429) (lf 98967321215016) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 78072305008648) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995625029) (lf 8707709967489032486944) (lf 51132995625029) (lf 51132995625029)) (lf 139104664527069)) (node (node (lf 10403111059) (lf 17046683760) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 1071986461069115400) (lf 434227) (lf 434227)) (node (lf 140202699579551) (lf 130856648556636) (lf 140202699579551) (lf 140202699579551)) (lf 3211535)) (node (node (lf 10805813403) (lf 9150621013826612281444) (lf 10805813403) (lf 10805813403)) (node (lf 855787295844221082) (lf 9445732841830971326476) (lf 855787295844221082) (lf 855787295844221082)) (lf 16846282987) (lf 3293533)) (node (node (lf 2617548835) (lf 12013830180) (lf 2617548835) (lf 2617548835)) (node (lf 12819325087) (lf 720660609754202138) (lf 12819325087) (lf 12819325087)) (lf 8389599349) (lf 12080734260))) (node (node (node (lf 11074117765) (lf 117659287601196) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 87965493886984) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794139) (lf 103365099356196) (lf 1794139) (lf 1794139)) (lf 9445881521099734106334)) (node (node (lf 954862087519223940) (lf 7084360458003596869660) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12685058213) (lf 693631315408535564) (lf 12685058213) (lf 12685058213)) (node (lf 15772442787) (lf 1062946276330995760) (lf 15772442787) (lf 15772442787)) (lf 3391779)) (node (node (lf 121508719730829) (lf 1466376) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977645) (lf 87970459942926) (lf 35738221977645) (lf 35738221977645)) (lf 138554371817644) (lf 3178861)) (node (node (lf 99517413499043) (lf 16577822828) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744829) (lf 792718203792261146) (lf 141300197744829) (lf 141300197744829)) (lf 16443416757) (lf 1144001176099864606))) (node (node (node (lf 1188972293469052934) (lf 12080513076) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 131403384938639) (lf 14898937864) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 999889283538518052) (lf 1810525) (lf 1810525)) (lf 14167680482238421467248)) (node (node (lf 2214797321) (lf 9150539916047970631720) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 8117306059743079727116) (lf 1564823) (lf 1564823)) (node (lf 1099008066820260004) (lf 8707854098070271393852) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424567)) (node (node (lf 87421577519247) (lf 806232303625043980) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 103363622961166) (lf 139100906021037) (lf 139100906021037)) (lf 131407344877742) (lf 3391859)) (node (node (lf 2751782947) (lf 7986806852) (lf 2751782947) (lf 2751782947)) (node (lf 565315) (lf 8781641055673546145818) (lf 565315) (lf 565315)) (lf 140754200477880) (lf 102264782405656))) (node (node (node (lf 94567463469188) (lf 12885819456) (lf 94567463469188) (lf 94567463469188)) (node (lf 62126769446957) (lf 6979878920) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826911) (lf 12617023548) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 8043492070650799079562) (lf 9298023798844391161900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 846753700323491852) (lf 12953526453) (lf 12953526453)) (node (lf 66527500754985) (lf 1153052355081388100) (lf 66527500754985) (lf 66527500754985)) (lf 3227973)) (node (node (lf 35736342749209) (lf 78072305311758) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298010295745849426076) (lf 846754802251038734) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 2056437) (lf 3539325)) (node (node (lf 57727112224777) (lf 846753699786227720) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794187) (lf 10737975328) (lf 1794187) (lf 1794187)) (lf 70926889492573) (lf 125354795368476))))) (node (node (node (node (node (lf 155653) (lf 92369580261406) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 1062926485121237000) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731087) (lf 130852622024736) (lf 7449731087) (lf 7449731087)) (lf 114852675792889672658419804)) (node (node (lf 9961593105863866925062) (lf 14227996756) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124835161333661736) (lf 120953259130888) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12913288357382577635358) (lf 130854501072956) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3227913)) (node (node (lf 18143888236557) (lf 9297996781644673400884) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 1062926485121695756) (lf 12953526425) (lf 12953526425)) (node (lf 13282160193960349040680) (lf 1071977664976060508) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195211)) (node (node (lf 1297071879269629976) (lf 1112518860668239898) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8523358271) (lf 1062927584633323534) (lf 8523358271) (lf 8523358271)) (lf 2023651) (lf 3473791))) (node (node (node (lf 1335435) (lf 125355600674856) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 846761396367736840) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443482325) (lf 1071944679626932256) (lf 16443482325) (lf 16443482325)) (lf 9445872513900345131196)) (node (node (lf 14295670931) (lf 810731503327019032) (lf 14295670931) (lf 14295670931)) (node (lf 1532083) (lf 639588117464072204) (lf 1532083) (lf 1532083)) (node (lf 1826977) (lf 140752387571806) (lf 1826977) (lf 1826977)) (lf 3162395)) (node (node (lf 14832345243) (lf 1135043453861691504) (lf 14832345243) (lf 14832345243)) (node (lf 1548349) (lf 9445795892225754628108) (lf 1548349) (lf 1548349)) (lf 68727060930605) (lf 3318163)) (node (node (lf 1017911383462019235) (lf 11811577904) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 103364428267546) (lf 1581121) (lf 1581121)) (lf 7852564533) (lf 1138800))) (node (node (node (lf 2617319431) (lf 139649520484396) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1153009474127265800) (lf 1433647) (lf 1433647)) (node (lf 6376087579) (lf 129753378816036) (lf 6376087579) (lf 6376087579)) (lf 2105473)) (node (node (lf 10671562903) (lf 9150449837458353291292) (lf 10671562903) (lf 10671562903)) (node (lf 516135) (lf 87970325725196) (lf 516135) (lf 516135)) (node (lf 59930430971973) (lf 8781641067768174051376) (lf 59930430971973) (lf 59930430971973)) (lf 3178801)) (node (node (lf 52229017165839) (lf 103362079457288) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311901) (lf 8191075022739054264334) (lf 68723839311901) (lf 68723839311901)) (lf 62129856897071) (lf 3342701)) (node (node (lf 125906229469349) (lf 17181892736) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557105825) (lf 8707709964190497603610) (lf 106115557105825) (lf 106115557105825)) (lf 2089207) (lf 1026937269984591883))) (node (node (node (lf 221195) (lf 116560715481146) (lf 221195) (lf 221195)) (node (lf 1071961176731410574) (lf 990888681219162120) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1567320846287716380) (lf 9445723847825856102436) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 17249067201)) (node (node (lf 32437673631771) (lf 9150620980841263448104) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 9395798028) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1892455) (lf 999920069864292420) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 122606218043535) (lf 1062947927746248716) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557073053) (lf 129751902421006) (lf 106115557073053) (lf 106115557073053)) (lf 70926084202601) (lf 3408249)) (node (node (lf 15503532199) (lf 999920075568562268) (lf 15503532199) (lf 15503532199)) (node (lf 1459221259480481796) (lf 1153006175592972314) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17114833147) (lf 10201464856)))) (node (node (node (node (lf 548871) (lf 125354929586206) (lf 548871) (lf 548871)) (node (lf 101166412513444) (lf 720654007852449800) (lf 101166412513444) (lf 101166412513444)) (node (lf 14698602707) (lf 8191147090228696973344) (lf 14698602707) (lf 14698602707)) (lf 141304224768189)) (node (node (lf 95667109314694) (lf 138552827412566) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751766697) (lf 122052770775048) (lf 106114751766697) (lf 106114751766697)) (node (lf 17114587355) (lf 852036) (lf 17114587355) (lf 17114587355)) (lf 3178765)) (node (node (lf 51129237069837) (lf 9298023806540972556346) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 990868890815528972) (lf 16711622809) (lf 16711622809)) (node (lf 7449976939) (lf 1071978764487688286) (lf 7449976939) (lf 7449976939)) (lf 3342667)) (node (node (lf 106113677910169) (lf 846764694902824992) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243487) (lf 8781641049076476379150) (lf 4228243487) (lf 4228243487)) (lf 2056403) (lf 3309953))) (node (node (node (lf 872488965) (lf 138549740404776) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 84669374873608) (lf 103915728511117) (lf 103915728511117)) (node (lf 14967038103) (lf 9445723845626832846880) (lf 14967038103) (lf 14967038103)) (lf 9445872510601273245884)) (node (node (lf 12147957893) (lf 9371972893730832941080) (lf 12147957893) (lf 12147957893)) (node (lf 93091568025198314593337380) (lf 5903651734897633214476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2105505) (lf 130857722298476) (lf 2105505) (lf 2105505)) (lf 3440927)) (node (node (lf 12684894365) (lf 2023475) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311931) (lf 6936669404126758780942) (lf 68723839311931) (lf 68723839311931)) (lf 13429788191944845590572) (lf 3457381)) (node (node (lf 55528894308389) (lf 1466436) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567473) (lf 10335617050) (lf 70922862567473) (lf 70922862567473)) (lf 16712114389) (lf 954848892238331932))) (node (node (node (lf 1171591) (lf 138550143057966) (lf 1171591) (lf 1171591)) (node (lf 61026049777679) (lf 90164517175304) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832853147) (lf 8117360116132747804708) (lf 14832853147) (lf 14832853147)) (lf 70927023808625)) (node (node (lf 14429642899) (lf 1144000075715706908) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 8191075021639542636556) (lf 1515687) (lf 1515687)) (node (lf 64328745918501) (lf 1071953475720249392) (lf 64328745918501) (lf 64328745918501)) (lf 3326257)) (node (node (lf 88521357615247) (lf 120954265763848) (lf 88521357615247) (lf 88521357615247)) (node (lf 95507501207548606221221916) (lf 9445453619753585475598) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 110620845065368920025317422) (lf 3309935)) (node (node (lf 125906229436549) (lf 1112519961656279088) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197630113) (lf 84669375217690) (lf 141300197630113) (lf 141300197630113)) (lf 8658034793) (lf 1135043454868357240))) (node (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 103358656905224) (lf 26941189365801) (lf 26941189365801)) (node (lf 16980353243) (lf 11811717168) (lf 16980353243) (lf 16980353243)) (lf 17249018049)) (node (node (lf 85232590957989897410068490) (lf 7084360466799689891884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3825639449) (lf 129751768203276) (lf 3825639449) (lf 3825639449)) (node (lf 16040911015) (lf 1153042459476590660) (lf 16040911015) (lf 16040911015)) (lf 3375425)) (node (node (lf 8191210140627843104918) (lf 9530433550) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971885) (lf 8117360104038119899150) (lf 139100905971885) (lf 139100905971885)) (lf 62129722695729) (lf 3539321)) (node (node (lf 15503581351) (lf 140746079141939) (lf 15503581351) (lf 15503581351)) (node (lf 15503908999) (lf 90170691190816) (lf 15503908999) (lf 15503908999)) (lf 17114816747) (lf 86871887822876)))) (node (node (node (node (lf 1106053) (lf 139648580960286) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 846754799297871880) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 846764695439769632) (lf 1744981) (lf 1744981)) (lf 141304224653533)) (node (node (lf 1237139) (lf 138553901154406) (lf 1237139) (lf 1237139)) (node (lf 105564995961000) (lf 129749620686856) (lf 105564995961000) (lf 105564995961000)) (node (lf 17114587295) (lf 122060555403356) (lf 17114587295) (lf 17114587295)) (lf 3293453)) (node (node (lf 51131384602653) (lf 9298276011418640646208) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 999876090070286348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906726115) (lf 9445804944504986124382) (lf 15906726115) (lf 15906726115)) (lf 3195229)) (node (node (lf 12953329821) (lf 990890335050367008) (lf 12953329821) (lf 12953329821)) (node (lf 12953575583) (lf 87971265249306) (lf 12953575583) (lf 12953575583)) (lf 1728691) (lf 11275427880))) (node (node (node (lf 4630618117) (lf 102266124582956) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 10737680392) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120885273) (lf 1062937480238268448) (lf 8120885273) (lf 8120885273)) (lf 115457138711704186634616894)) (node (node (lf 954848893111255172) (lf 6862963500321660567580) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12685090997) (lf 693631312992616460) (lf 12685090997) (lf 12685090997)) (node (lf 15772459235) (lf 990888681219326000) (lf 15772459235) (lf 15772459235)) (lf 3277089)) (node (node (lf 12684861581) (lf 98417296834568) (lf 12684861581) (lf 12684861581)) (node (lf 33539064438813) (lf 693632414920163342) (lf 33539064438813) (lf 33539064438813)) (lf 139104127590573) (lf 3457383)) (node (node (lf 88255274414894044026257412) (lf 852019) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 792718201376342042) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16980549813) (lf 1144000076588236828))) (node (node (node (lf 1188963496369373188) (lf 116560312827956) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 105015240155279) (lf 12616957960) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569883) (lf 8117414159328276348964) (lf 14698569883) (lf 14698569883)) (lf 70926889590849)) (node (node (lf 1253401) (lf 7896071247040891846696) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 90169349013516) (lf 1466535) (lf 1466535)) (node (lf 130307497681061) (lf 1071960072789721148) (lf 130307497681061) (lf 130307497681061)) (lf 3522869)) (node (node (lf 105014166282383) (lf 135804584968200) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472891) (lf 738668411193950222) (lf 139101174472891) (lf 139101174472891)) (lf 140203773485231) (lf 3457393)) (node (node (lf 8412526037914533249156) (lf 120958292295748) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595480224) (lf 8191345245313766752282) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1153058410315284664) (lf 92369177608216))) (node (node (node (lf 9887652997285959254020) (lf 117660629778496) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62126769446959) (lf 1071960072789655560) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832803997) (lf 129754184122416) (lf 14832803997) (lf 14832803997)) (lf 3252619)) (node (node (lf 120407194820755) (lf 7896071249239915102252) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120705081) (lf 8117360102938608271372) (lf 8120705081) (lf 8120705081)) (node (lf 57731273498665) (lf 1153043558988234820) (lf 57731273498665) (lf 57731273498665)) (lf 3547567)) (node (node (lf 1318945) (lf 78073312083982) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 8781442890692871716878) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13577380161132323209264) (lf 3391869)) (node (node (lf 26940786647049) (lf 738667307118723080) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 738678306798600224) (lf 876635) (lf 876635)) (lf 16846119099) (lf 105563585773596)))) (node (node (node (node (lf 1138823) (lf 102265856147496) (lf 1138823) (lf 1138823)) (node (lf 59927477755949) (lf 1071934784021839880) (lf 59927477755949) (lf 59927477755949)) (node (lf 6241820741) (lf 990879885126303776) (lf 6241820741) (lf 6241820741)) (lf 139104664527037)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 1153051255569743880) (lf 483379) (lf 483379)) (node (lf 1144036915530088606) (lf 140752253354076) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3244303)) (node (node (lf 103914654638235) (lf 1117018059967430756) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261234) (lf 1062926485121990668) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1126030764565946594) (lf 3342685)) (node (node (lf 6644080675) (lf 98417297096740) (lf 6644080675) (lf 6644080675)) (node (lf 17114325179) (lf 8707583863400931000346) (lf 17114325179) (lf 17114325179)) (lf 8121131109) (lf 12483387450))) (node (node (node (lf 1351813) (lf 125355869110316) (lf 1351813) (lf 1351813)) (node (lf 1062952877965025444) (lf 990879885126008840) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6376104027) (lf 11006410788) (lf 6376104027) (lf 6376104027)) (lf 9445881521099734106302)) (node (node (lf 954862087519273092) (lf 9297969746852769595420) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16443220149) (lf 8707556834106585333772) (lf 16443220149) (lf 16443220149)) (node (lf 1053968771944571042) (lf 1071953475719954480) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3457315)) (node (node (lf 8117414157133615939724) (lf 2023432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221977629) (lf 6493974567954688507918) (lf 35738221977629) (lf 35738221977629)) (lf 1135037413930598572) (lf 3195245)) (node (node (lf 125905692565667) (lf 15972810803) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691323553) (lf 8707655920994969059354) (lf 106115691323553) (lf 106115691323553)) (lf 991351) (lf 954855485616750603))) (node (node (node (lf 1188972293469052932) (lf 136351522422836) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 131404458745999) (lf 851976) (lf 131404458745999) (lf 131404458745999)) (node (lf 51133398294557) (lf 1153011673150816292) (lf 51133398294557) (lf 51133398294557)) (lf 14167680482238152966208)) (node (node (lf 10805780631) (lf 8486529186987256873000) (lf 10805780631) (lf 10805780631)) (node (lf 2023615) (lf 738667311682322444) (lf 2023615) (lf 2023615)) (node (lf 129757741858980) (lf 8781641074365243818044) (lf 129757741858980) (lf 129757741858980)) (lf 3473719)) (node (node (lf 122606218076311) (lf 12013633548) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021021) (lf 9530015758) (lf 139100906021021) (lf 139100906021021)) (lf 139654017663150) (lf 3424627)) (node (node (lf 3154452519) (lf 16576741444) (lf 3154452519) (lf 3154452519)) (node (lf 680003) (lf 9445723842328297963546) (lf 680003) (lf 680003)) (lf 8523849851) (lf 105563317338136))) (node (node (node (lf 94568470126730) (lf 136352327729216) (lf 94568470126730) (lf 94568470126730)) (node (lf 62126769446953) (lf 129749620391944) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825364451359) (lf 120958896275516) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 8043618172539944263818) (lf 7084387492795500675124) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 8117414146134136815628) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642341) (lf 999920070535397468) (lf 66528037642341) (lf 66528037642341)) (lf 3260741)) (node (node (lf 35736342732825) (lf 1153019920428040206) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808193998979228) (lf 8781496933888400261134) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2007267) (lf 3359103)) (node (node (lf 31339370061833) (lf 76970377445384) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925259) (lf 120957017227296) (lf 1925259) (lf 1925259)) (lf 70926889492541) (lf 10469900316))))) (node (node (node (node (node (lf 548869) (lf 94568603549726) (lf 548869) (lf 548869)) (node (lf 101716705222821) (lf 1071933684510195720) (lf 101716705222821) (lf 101716705222821)) (node (lf 5704933395) (lf 140748226822176) (lf 5704933395) (lf 5704933395)) (lf 114852675792889672658419772)) (node (node (lf 9961593105864873598986) (lf 136353669906516) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524526761) (lf 1062970465587003400) (lf 97318524526761) (lf 97318524526761)) (node (lf 12913288357382577569822) (lf 140750105870396) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260681)) (node (node (lf 33537319477275) (lf 9298023803242437673012) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 1071933684510654476) (lf 16711688377) (lf 16711688377)) (node (lf 13282196222757368004648) (lf 1153042459476688988) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244363)) (node (node (lf 1297071879269613592) (lf 10737836064) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 4228341807) (lf 1152999578522910734) (lf 4228341807) (lf 4228341807)) (lf 2023635) (lf 3539327))) (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 84666958954504) (lf 103915728511141) (lf 103915728511141)) (node (lf 134155184283858) (lf 1153009474127560736) (lf 134155184283858) (lf 134155184283858)) (lf 9445872513900345000124)) (node (node (lf 10537345157) (lf 837753101091291160) (lf 10537345157) (lf 10537345157)) (node (lf 1466531) (lf 8190993956846249820172) (lf 1466531) (lf 1466531)) (node (lf 2105565) (lf 15838576744) (lf 2105565) (lf 2105565)) (lf 3195163)) (node (node (lf 103914386186381) (lf 1144050653250650224) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 9445804899425009385484) (lf 35738222026805) (lf 35738222026805)) (lf 13429788193594314408036) (lf 3342687)) (node (node (lf 1351717) (lf 12013928496) (lf 1351717) (lf 1351717)) (node (lf 35738356260897) (lf 10335322138) (lf 35738356260897) (lf 35738356260897)) (lf 7852433461) (lf 16644137080))) (node (node (node (lf 1543626759) (lf 105564793733166) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060967) (lf 11006148616) (lf 61026184060967) (lf 61026184060967)) (node (lf 14967087323) (lf 130852890460196) (lf 14967087323) (lf 14967087323)) (lf 70927023841401)) (node (node (lf 10268893319) (lf 9298023790048298139676) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 6936696424625011425292) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 59930430971941) (lf 999895881279586352) (lf 59930430971941) (lf 59930430971941)) (lf 3211569)) (node (node (lf 52228882915343) (lf 16576446472) (lf 52228882915343) (lf 52228882915343)) (node (lf 33538661785629) (lf 720654012684435470) (lf 33538661785629) (lf 33538661785629)) (lf 69826572574767) (lf 3211631)) (node (node (lf 125905424130181) (lf 135801497747504) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197728433) (lf 8781496940485470027802) (lf 141300197728433) (lf 141300197728433)) (lf 2023655) (lf 136348770959472))) (node (node (node (lf 1155211) (lf 125356808634426) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715618958) (lf 999895880608120840) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12839492372788973043740) (lf 1071946878650482724) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17249050873)) (node (node (lf 85232590831888008332066826) (lf 1116985074618597416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 120955675049996) (lf 1515577) (lf 1515577)) (node (lf 108203214782563847118798886) (lf 120953259130948) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277117)) (node (node (lf 122608365592719) (lf 1153019920293822476) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472877) (lf 130851414065166) (lf 139101174472877) (lf 139101174472877)) (lf 62129856913457) (lf 3424633)) (node (node (lf 11745419427) (lf 1062970470351863900) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 8781713113267584204826) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980599019) (lf 136349643374616)))) (node (node (node (node (lf 155659) (lf 10604118046) (lf 155659) (lf 155659)) (node (lf 101166882300070) (lf 738668406630367240) (lf 101166882300070) (lf 101166882300070)) (node (lf 14430134419) (lf 792721502327144480) (lf 14430134419) (lf 14430134419)) (lf 139105067180221)) (node (node (lf 95668115988618) (lf 15301738596) (lf 95668115988618) (lf 95668115988618)) (node (lf 864788446912544936) (lf 1062971565098647560) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070879) (lf 15838576708) (lf 14967070879) (lf 14967070879)) (lf 3195149)) (node (node (lf 51131384569883) (lf 1026926275673751616) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 8707854071681992327180) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7449960547) (lf 1153043558988316766) (lf 7449960547) (lf 7449960547)) (lf 3211609)) (node (node (lf 10805829785) (lf 98417028661280) (lf 10805829785) (lf 10805829785)) (node (lf 8523341855) (lf 999877189581914126) (lf 8523341855) (lf 8523341855)) (lf 2056371) (lf 10201686040))) (node (node (node (lf 2483101701) (lf 139649252048936) (lf 2483101701) (lf 2483101701)) (node (lf 130304812916909) (lf 1062934181702746120) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108007568553951382) (lf 999887085186564128) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089087)) (node (node (lf 12147990661) (lf 6198817663272125448220) (lf 12147990661) (lf 12147990661)) (node (lf 11363716799950966136882) (lf 84671790792716) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140752388325536) (lf 140753327095916) (lf 140752388325536) (lf 140752388325536)) (lf 3178785)) (node (node (lf 14832378013) (lf 98415820259336) (lf 14832378013) (lf 14832378013)) (node (lf 33539064504365) (lf 693632412504244238) (lf 33539064504365) (lf 33539064504365)) (lf 13429788193594314358828) (lf 3359079)) (node (node (lf 88253503491431971867082756) (lf 2023492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567457) (lf 129752707727386) (lf 70922862567457) (lf 70922862567457)) (lf 16712114357) (lf 963856091493089308))) (node (node (node (lf 1237127) (lf 139649654702126) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122137102) (lf 990882084149297160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14967070931) (lf 8191147092427720228900) (lf 14967070931) (lf 14967070931)) (lf 70927023808577)) (node (node (lf 10671546503) (lf 8412490009113151242280) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 720652913172807692) (lf 1515671) (lf 1515671)) (node (lf 59930162274341) (lf 8781713125362212110384) (lf 59930162274341) (lf 59930162274341)) (lf 3391797)) (node (node (lf 105014166282395) (lf 122052099334152) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899919687724) (lf 90169483231246) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 110621361578709332567638062) (lf 3342703)) (node (node (lf 6641602578041397330052) (lf 103366106054716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7121298999747529801888) (lf 1062934181703090202) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 113643749955258445950943288) (lf 1135043453861691459))) (node (node (node (lf 1206980094170578948) (lf 138550948364346) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695688749) (lf 990895278289027080) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832853149) (lf 120958090969136) (lf 14832853149) (lf 14832853149)) (lf 1157564759124410560)) (node (node (lf 102815008792731) (lf 9297969755648862617644) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 130851279847436) (lf 8120639541) (lf 8120639541)) (node (lf 1108016365720846502) (lf 122052770775108) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408193)) (node (node (lf 8191210140627843104910) (lf 16577052686) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 8191147080333092323342) (lf 139100905971869) (lf 139100905971869)) (lf 70926084186161) (lf 3187075)) (node (node (lf 1384489) (lf 639588113840177160) (lf 1384489) (lf 1384489)) (node (lf 15436791942) (lf 738678304382681120) (lf 15436791942) (lf 15436791942)) (lf 17114816731) (lf 92369446043676)))) (node (node (node (node (lf 1138821) (lf 94569274638376) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 990869989521211400) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241820755) (lf 8117414157129253093408) (lf 6241820755) (lf 6241820755)) (lf 141304224653501)) (node (node (lf 1269907) (lf 16643981424) (lf 1269907) (lf 1269907)) (node (lf 105564995944616) (lf 130849266532360) (lf 105564995944616) (lf 105564995944616)) (node (lf 140202699612375) (lf 14764802140) (lf 140202699612375) (lf 140202699612375)) (lf 3326221)) (node (node (lf 51131384569869) (lf 1117009263874408532) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 8707863078881247084556) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846266603) (lf 1153052355081388136) (lf 16846266603) (lf 16846266603)) (lf 3244381)) (node (node (lf 12953329817) (lf 1153019921635999776) (lf 12953329817) (lf 12953329817)) (node (lf 17114341567) (lf 6936696432321592819738) (lf 17114341567) (lf 17114341567)) (lf 9224480056518695862450) (lf 11543863340))) (node (node (node (lf 4630814725) (lf 105564659515436) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 792721498568917000) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120868889) (lf 1153009474127855648) (lf 8120868889) (lf 8120868889)) (lf 140204578824383)) (node (node (lf 954862087519273106) (lf 7084324429206577840156) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622757) (lf 8117261023746805940236) (lf 12416622757) (lf 12416622757)) (node (lf 15772475619) (lf 999895880608284720) (lf 15772475619) (lf 15772475619)) (lf 3326241)) (node (node (lf 14832345229) (lf 135800692178952) (lf 14832345229) (lf 14832345229)) (node (lf 68723570860077) (lf 9445426598155821203470) (lf 68723570860077) (lf 68723570860077)) (lf 138554371817700) (lf 3211625)) (node (node (lf 88255274414894044227608580) (lf 1466472) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96718788228421268288241696) (lf 8117360110635189665818) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16443547861) (lf 1116979578335592478))) (node (node (node (lf 1188972292462395396) (lf 125356405981236) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131404458762415) (lf 557064) (lf 131404458762415) (lf 131404458762415)) (node (lf 16846119067) (lf 846766896878944292) (lf 16846119067) (lf 16846119067)) (lf 70926889525313)) (node (node (lf 18143619768329) (lf 9150449844055423057960) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466519) (lf 6493992581253686394892) (lf 1466519) (lf 1466519)) (node (lf 134706081079461) (lf 1153024867290349628) (lf 134706081079461) (lf 134706081079461)) (lf 3359031)) (node (node (lf 122606352326799) (lf 16576741384) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399665325) (lf 8707601871202370748430) (lf 103916399665325) (lf 103916399665325)) (lf 140203773452463) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 122057803939908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933327044768) (lf 990876587396923418) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1153058410315284664) (lf 94568200896536))) (node (node (node (lf 774704907278172292) (lf 125357211287616) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 120952453627912) (lf 35737416605737) (lf 35737416605737)) (node (lf 16980353181) (lf 130853695766576) (lf 16980353181) (lf 16980353181)) (lf 3318163)) (node (node (lf 120409073901723) (lf 864785693971841068) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825541145) (lf 8191147079233580695564) (lf 3825541145) (lf 3825541145)) (node (lf 66528037642343) (lf 129749620686916) (lf 66528037642343) (lf 66528037642343)) (lf 3178821)) (node (node (lf 18144022470681) (lf 990890333842407438) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697948) (lf 846754799835119630) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 958563) (lf 3416479)) (node (node (lf 57727649128485) (lf 9395339272) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328519692063621130) (lf 96767761055776) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2072701) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 1152999578522468360) (lf 59926672416781) (lf 59926672416781)) (node (lf 7852499029) (lf 999887084515262496) (lf 7852499029) (lf 7852499029)) (lf 139104664395965)) (node (node (lf 10537345171) (lf 139654620758136) (lf 10537345171) (lf 10537345171)) (node (lf 417827) (lf 1153052355081388040) (lf 417827) (lf 417827)) (node (lf 1827037) (lf 14899019870) (lf 1827037) (lf 1827037)) (lf 3260687)) (node (node (lf 121506840682651) (lf 1135032458745348196) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150620029082) (lf 1071933684510949388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1941613) (lf 3162463)) (node (node (lf 10699552943005363372067) (lf 990890335318802468) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819226783) (lf 90170288537626) (lf 12819226783) (lf 12819226783)) (lf 8121131093) (lf 12886040640))) (node (node (node (lf 1105927) (lf 11543642156) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 999887084514967560) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241869907) (lf 120957285662756) (lf 6241869907) (lf 6241869907)) (lf 9445881521099733975230)) (node (node (lf 2080579607) (lf 7084387479601361141788) (lf 2080579607) (lf 2080579607)) (node (lf 16443154597) (lf 8781343810401557757964) (lf 16443154597) (lf 16443154597)) (node (lf 1876069) (lf 8191345257408394657840) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 1302559) (lf 135801497583624) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 6936696425724523053070) (lf 68723839311925) (lf 68723839311925)) (lf 138554371768492) (lf 3244397)) (node (node (lf 125906229436579) (lf 15973376110) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744817) (lf 8781442897289941483546) (lf 141300197744817) (lf 141300197744817)) (lf 1040503) (lf 105562445316160))) (node (node (node (lf 1138699) (lf 138550545711156) (lf 1138699) (lf 1138699)) (node (lf 855780697969049742) (lf 15838576648) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 68725718605853) (lf 8191345250811324891172) (lf 68725718605853) (lf 68725718605853)) (lf 17249067261)) (node (node (lf 12416458905) (lf 1026913081534218280) (lf 12416458905) (lf 12416458905)) (node (lf 1368215) (lf 8707601870102859120652) (lf 1368215) (lf 1368215)) (node (lf 134155788370084) (lf 999902478349353020) (lf 134155788370084) (lf 134155788370084)) (lf 3522871)) (node (node (lf 105014032031887) (lf 98415686483980) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 120955809267726) (lf 106115557138605) (lf 106115557138605)) (lf 62129856946281) (lf 3473779)) (node (node (lf 6912548903) (lf 129754385449028) (lf 6912548903) (lf 6912548903)) (node (lf 811075) (lf 999883786651680794) (lf 811075) (lf 811075)) (lf 8389615675) (lf 116558433779736))) (node (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (node (lf 11215908654132681343016) (lf 130849266237448) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 69825364418591) (lf 122058407919676) (lf 69825364418591) (lf 69825364418591)) (lf 3383707)) (node (node (lf 8043618171440365453450) (lf 8412553066105004310580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 990868890010025996) (lf 12416622745) (lf 12416622745)) (node (lf 62129454227497) (lf 8707863122861712195676) (lf 62129454227497) (lf 62129454227497)) (lf 3293509)) (node (node (lf 10625612834976808796184) (lf 1153057303823384590) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1564735) (lf 990869989521653774) (lf 1564735) (lf 1564735)) (lf 2007251) (lf 3383707)) (node (node (lf 57727649128457) (lf 990868890009567240) (lf 57727649128457) (lf 57727649128457)) (node (lf 15705260170) (lf 122056528871456) (lf 15705260170) (lf 15705260170)) (lf 70926889361469) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 95668115193886) (lf 155655) (lf 155655)) (node (lf 828759099802173604) (lf 1152998479010824200) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14430150867) (lf 792721499911225376) (lf 14430150867) (lf 14430150867)) (lf 114852675792889672658288700)) (node (node (lf 96217938911367) (lf 138552693194836) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 1071977664975962120) (lf 106114751783085) (lf 106114751783085)) (node (lf 12913288357382309134366) (lf 14764703812) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3293449)) (node (node (lf 51129505521691) (lf 1116991671688364084) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 1152998479011282956) (lf 12416524441) (lf 12416524441)) (node (lf 13282196226605860028456) (lf 8781713149551467921500) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3260747)) (node (node (lf 106113677910173) (lf 12013797408) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341791) (lf 8191345238716696985614) (lf 4228341791) (lf 4228341791)) (lf 2023603) (lf 3211649))) (node (node (node (lf 729663413244969092) (lf 11275206696) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 97318390243469) (lf 990876586591076360) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 990879885931806752) (lf 1761367) (lf 1761367)) (lf 9445872513899808129212)) (node (node (lf 12147990681) (lf 864774698855563288) (lf 12147990681) (lf 12147990681)) (node (lf 1466515) (lf 639588119879991308) (lf 1466515) (lf 1466515)) (node (lf 1810593) (lf 15972810856) (lf 1810593) (lf 1810593)) (lf 3277083)) (node (node (lf 121508719730843) (lf 1144052852273938544) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 6051225688587089690638) (lf 35738222026797) (lf 35738222026797)) (lf 13429734148749317144620) (lf 3514795)) (node (node (lf 55528088969251) (lf 12616958003) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356162593) (lf 120956614574106) (lf 35738356162593) (lf 35738356162593)) (lf 16980582645) (lf 16912572540))) (node (node (node (lf 10134610055) (lf 116559910174766) (lf 10134610055) (lf 10134610055)) (node (lf 61027123601455) (lf 792723697592205320) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832853203) (lf 140748495257636) (lf 14832853203) (lf 14832853203)) (lf 70927023841393)) (node (node (lf 14429659287) (lf 9371810766343270563868) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 720652910756888588) (lf 1515699) (lf 1515699)) (node (lf 57731139018789) (lf 8707863098672456384560) (lf 57731139018789) (lf 57731139018789)) (lf 3244337)) (node (node (lf 86441664369572064459407374) (lf 120952453488648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570810925) (lf 8707583856803861233678) (lf 68723570810925) (lf 68723570810925)) (lf 69826438324327) (lf 3260783)) (node (node (lf 99517413499013) (lf 990888681219186736) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115288670369) (lf 990876586591420442) (lf 106115288670369) (lf 106115288670369)) (lf 2023639) (lf 138547794247792))) (node (node (node (lf 1171595) (lf 126456320278586) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 96764002959368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1567320846287667228) (lf 8781713118765142343716) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 141304224751809)) (node (node (lf 85232590957989897477251082) (lf 1144006672785473576) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 122055186694156) (lf 4362543157) (lf 4362543157)) (node (lf 13208400238713586335782) (lf 1062970465587003460) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3309885)) (node (node (lf 7010483411371519295630) (lf 1112477078420455438) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472861) (lf 140747018862606) (lf 139101174472861) (lf 139101174472861)) (lf 70926084202545) (lf 3449251)) (node (node (lf 15503515811) (lf 122052770775091) (lf 15503515811) (lf 15503515811)) (node (lf 1892567) (lf 9445795899922336022554) (lf 1892567) (lf 1892567)) (lf 16980599003) (lf 138548666662936)))) (node (node (node (node (lf 548883) (lf 136350046027806) (lf 548883) (lf 548883)) (node (lf 101166882300068) (lf 9529573384) (lf 101166882300068) (lf 101166882300068)) (node (lf 14698569875) (lf 8707655924293503942688) (lf 14698569875) (lf 14698569875)) (lf 141304224719085)) (node (node (lf 783713206178758790) (lf 136354743648356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318457409704) (lf 1071978764487606280) (lf 97318457409704) (lf 97318457409704)) (node (lf 17114587351) (lf 15972810820) (lf 17114587351) (lf 17114587351)) (lf 3244301)) (node (node (lf 33537319477261) (lf 1116998268758130752) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 8781641047976964751372) (lf 1531963) (lf 1531963)) (node (lf 8255299691) (lf 8781713150650979549278) (lf 8255299691) (lf 8255299691)) (lf 3277145)) (node (node (lf 12953329823) (lf 135800424005664) (lf 12953329823) (lf 12953329823)) (node (lf 12953575611) (lf 1062927584633618446) (lf 12953575611) (lf 12953575611)) (lf 1859795) (lf 10470121500))) (node (node (node (lf 4630585349) (lf 95669054717996) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 1071941381091704840) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120885333) (lf 8707863089876363362336) (lf 8120885333) (lf 8120885333)) (lf 70927023726687)) (node (node (lf 14295670941) (lf 7084261378811794538524) (lf 14295670941) (lf 14295670941)) (node (lf 11363716797751741530148) (lf 6493947545257412608012) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6913040483) (lf 140753461313646) (lf 6913040483) (lf 6913040483)) (lf 3211553)) (node (node (lf 103914654638221) (lf 84665818103816) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 8117261024846317568014) (lf 33539064504349) (lf 33539064504349)) (lf 139104127639781) (lf 3408231)) (node (node (lf 88255274378863047984037892) (lf 14764703795) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953509409) (lf 130852219371546) (lf 35737953509409) (lf 35737953509409)) (lf 16980549861) (lf 85771236016156))) (node (node (node (lf 1368199) (lf 102266661453876) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 999889283538255880) (lf 97318524477583) (lf 97318524477583)) (node (lf 16846151899) (lf 8707655926492527198244) (lf 16846151899) (lf 16846151899)) (lf 70927023743041)) (node (node (lf 14429708439) (lf 774711502401011752) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 8707583855704349605900) (lf 2023609) (lf 2023609)) (node (lf 107598678076773038304280612) (lf 990895278289092668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565)) (node (node (lf 122606352326811) (lf 122057803939848) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714816837451367415836) (lf 6493992582353198022670) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 110621361578709332299202606) (lf 3375473)) (node (node (lf 8412526040113757855906) (lf 990895278289027123) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595545776) (lf 1071941381092048922) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 141303956283577) (lf 1144050653250650179))) (node (node (node (lf 1206988890263601156) (lf 139650460008506) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622121) (lf 103361072824328) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103053766869) (lf 122057602613296) (lf 139103053766869) (lf 139103053766869)) (lf 3162371)) (node (node (lf 120407194837147) (lf 7084387488397454164012) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543145) (lf 140746884644876) (lf 4362543145) (lf 4362543145)) (node (lf 62129454243941) (lf 1062971565098647620) (lf 62129454243941) (lf 62129454243941)) (lf 3440961)) (node (node (lf 8191210140627843072142) (lf 846775145766289422) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905906333) (lf 792711606722494478) (lf 139100905906333) (lf 139100905906333)) (lf 70926084153393) (lf 3219847)) (node (node (lf 22542605918217) (lf 693631310173929480) (lf 22542605918217) (lf 22542605918217)) (node (lf 745551) (lf 8117306070738196004896) (lf 745551) (lf 745551)) (lf 17114816699) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 95668786282536) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 999877188910170120) (lf 59926672416805) (lf 59926672416805)) (node (lf 5704933445) (lf 846764697855688736) (lf 5704933445) (lf 5704933445)) (lf 141304224522429)) (node (node (lf 1728659) (lf 16912449648) (lf 1728659) (lf 1728659)) (node (lf 1466419) (lf 140746079141896) (lf 1466419) (lf 1466419)) (node (lf 122610245099679) (lf 129757136912476) (lf 122610245099679) (lf 122610245099679)) (lf 3162383)) (node (node (lf 10478164998020239958042) (lf 1035953266137808996) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138001394393243) (lf 8781650055176219508748) (lf 138001394393243) (lf 138001394393243)) (lf 16040943843) (lf 3277149)) (node (node (lf 864779649745649816) (lf 11006271524) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325103) (lf 8117288053041151606810) (lf 12819325103) (lf 12819325103)) (lf 2007157) (lf 11678081070))) (node (node (node (lf 1155205) (lf 116559775957036) (lf 1155205) (lf 1155205)) (node (lf 130304812884109) (lf 846764694902669320) (lf 130304812884109) (lf 130304812884109)) (node (lf 189121772027928) (lf 96768029491236) (lf 189121772027928) (lf 189121772027928)) (lf 140203773386943)) (node (node (lf 954862087250788484) (lf 6862999529118679597084) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 134702591025317) (lf 8191048000041778364428) (lf 134702591025317) (lf 134702591025317)) (node (lf 15504007331) (lf 96764003123248) (lf 15504007331) (lf 15504007331)) (lf 3359011)) (node (node (lf 14832607389) (lf 417800) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860061) (lf 6051252710184853962766) (lf 68723570860061) (lf 68723570860061)) (lf 130307833233580) (lf 3309929)) (node (node (lf 125905424130211) (lf 974952) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691421873) (lf 8191147086930162090010) (lf 106115691421873) (lf 106115691421873)) (lf 16443547829) (lf 1134993976845107230))) (node (node (node (lf 9740061028098481635332) (lf 126455917625396) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221903) (lf 14764703752) (lf 131403519221903) (lf 131403519221903)) (node (lf 9224371956933029675162) (lf 990882084149559332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926621089857)) (node (node (lf 1677910025) (lf 954855487496159272) (lf 1677910025) (lf 1677910025)) (node (lf 1564839) (lf 738667309266403340) (lf 1564839) (lf 1564839)) (node (lf 134156258156770) (lf 990895279094595644) (lf 134156258156770) (lf 134156258156770)) (lf 3408183)) (node (node (lf 122608365609119) (lf 135805658841096) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021045) (lf 96766553096206) (lf 139100906021045) (lf 139100906021045)) (lf 139654017663206) (lf 3359091)) (node (node (lf 8412526040113757855876) (lf 6979878963) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602263833815416992) (lf 8707854079378573721626) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 136905708437688) (lf 98966247473176))) (node (node (node (lf 85771370446980) (lf 126456722931776) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695672361) (lf 122052099473416) (lf 62125695672361) (lf 62125695672361)) (node (lf 1135028616763703452) (lf 140749300564016) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3326211)) (node (node (lf 6862900449933387776138) (lf 9150449846254446313516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 792710507210866700) (lf 8120639529) (lf 8120639529)) (node (lf 62129454243881) (lf 140746079141956) (lf 62129454243881) (lf 62129454243881)) (lf 3195205)) (node (node (lf 35736342749213) (lf 1112511163281424398) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 8117414147233648443406) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 111830139851395718072385586) (lf 3441021)) (node (node (lf 31338833158153) (lf 792710503452475400) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925339) (lf 103364830920736) (lf 1925339) (lf 1925339)) (lf 68727732019293) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 738675003700232200) (lf 33538124849165) (lf 33538124849165)) (node (lf 7852433477) (lf 87967910101024) (lf 7852433477) (lf 7852433477)) (lf 139104127525053)) (node (node (lf 12147957907) (lf 139654889193596) (lf 12147957907) (lf 12147957907)) (node (lf 417811) (lf 5682236762817187397644) (lf 417811) (lf 417811)) (node (lf 17248805085) (lf 129757271130206) (lf 17248805085) (lf 17248805085)) (lf 3293455)) (node (node (lf 10537361549) (lf 1144039658134306916) (lf 10537361549) (lf 10537361549)) (node (lf 1126003273486450842) (lf 1152998479011577868) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 68726792478765) (lf 3211615)) (node (node (lf 11208532131) (lf 90166933217316) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 6493992588950267789338) (lf 17114325167) (lf 17114325167)) (lf 8121131061) (lf 14228217940))) (node (node (node (lf 1006706695) (lf 136350985551916) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877965025420) (lf 87967909806088) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8255152219) (lf 122056797306916) (lf 8255152219) (lf 8255152219)) (lf 9445881518900173848766)) (node (node (lf 5838675991) (lf 9297996768450533867548) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424759972) (lf 9445426597056309575692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 59930162520133) (lf 990888682024828976) (lf 59930162520133) (lf 59930162520133)) (lf 3375401)) (node (node (lf 18144022454287) (lf 103358119960584) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221912093) (lf 720654010268516366) (lf 35738221912093) (lf 35738221912093)) (lf 1957999) (lf 3260781)) (node (node (lf 99517413531813) (lf 16577839214) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557171377) (lf 846761396904886298) (lf 106115557171377) (lf 106115557171377)) (lf 974951) (lf 1116998270033264704))) (node (node (node (lf 106507) (lf 139650057355316) (lf 106507) (lf 106507)) (node (lf 1071961176731410598) (lf 15972810760) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1567320846287716436) (lf 8707854084876131860516) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 141304359002305)) (node (node (lf 101165808427158) (lf 9150611973642008690728) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023591) (lf 96766418878476) (lf 2023591) (lf 2023591)) (node (lf 1099008066820260004) (lf 8707863105269526151228) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359035)) (node (node (lf 122606218076303) (lf 990890333708189708) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 122055320911886) (lf 106115557138589) (lf 106115557138589)) (lf 70926084202605) (lf 3252619)) (node (node (lf 6912598055) (lf 140749501890628) (lf 6912598055) (lf 6912598055)) (node (lf 1459221260487139394) (lf 8707863086577828479002) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 8523833435) (lf 117657945423896))) (node (node (node (lf 9961448981879698046982) (lf 139650862661696) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124826914795126824) (lf 140746078846984) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12913288357382577635406) (lf 12617318460) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3178761)) (node (node (lf 8043618172539877081226) (lf 837768494254080052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 999876089398984716) (lf 16711622837) (lf 16711622837)) (node (lf 66527500738601) (lf 8781650099156684619868) (lf 66527500738601) (lf 66527500738601)) (lf 3342661)) (node (node (lf 1297054836638056472) (lf 10335182874) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 4362592315) (lf 999877188910612494) (lf 4362592315) (lf 4362592315)) (lf 2007219) (lf 3408255)) (node (node (lf 57728185999369) (lf 999876089398525960) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449862223) (lf 10738270240) (lf 7449862223) (lf 7449862223)) (lf 68727329366109) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p24212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4c3be878f0dd636ea3cfc64302ea1b323bfc06900ce36b2071c35101c61e7463b805d07f21dfc5db849b0f5219342e38da90f4a05d43d3477f8f721edc32687b50b8205d46d440e38f3a36a4321805d02e601a403280e30f221f1c3d3849f070204ec1ad86650152029c191879b0f4a1e7c3cc82f30b3a34642d2cd8705590d461a881731b2e01742d2865d09422edc3db45a580ba1e9c63b85c302ea36743d2435182e6365c6d4879c82eb0c2c69740e382e601a403381691b8d017602e85a50f3901761a880e318ee05cc1e9877f07aa0b6c1ca805d02ea1ea43c786451b021e942d585d482eb05d43c6405d87f2038c0b9877f07aa0e5416d8c770bea0174080831308ee108c2ea87a50c8a1ea202ec77f06a2038c0b983d5072a034c1e985a5030a1abc3b7868d0f5e1e8409f805c8f5f04dc3c7405d80ca01a4557805d00da00cc5d947a198ee17d40338b6b0bf22dc43d087b30c8e1eba3d0c3fb06c614e23bfc0e318ee0c141818351176e1e943c686450f52123c331c4330f410d466e58790866f019c1c88d9881c71694071879c862701a40328af3155e04445da40e38cd6198c3218dcb02e601a403287910f521e8c3d28dc5176e16f41c685db0b32127c319877b0efe1df43ba87710dc20d4409d8d890f1e1e6c19b829b01c60c4a1a8c3230c0e1814291879506c60d443c7879b020e0a6c1894dcb8b4a05cc034806702d212446e587a10f3a0e4c33581670f4a030c219878c9b9705cc2d28db90f39370e0348067059a0b240b34db980d2019c6dc45a582e6370c63b86490b4a365c3d445a58b4a1e426e1c6430b4a370c0b9806900ca019c3c88d9702d211e43d485bd0bb6372c1c186330f1a1dec0bd82f10efa1e3c375813b06460eca6e5c7a90bb616f4034817300ce05a423c80650186059c1be83990f36372c319829b06561e3c3bf87750dc20c4c579c103020e2bca6e5c06900ce030c0b3837d02d211e43d48dbb0b7a176c31986eb1b931df43bd45a59b860e8c0b9806900ca04f41c08dc90c8636a43e3813b0646029c05487990f3e0b9c2d282ad1b0e0eca6e1cdc3093e372663b86550f45370e6e18dc78f222ede03480671b8a2edc09f8b6c9b8b01a4033814102862ca26e1c17300d2019c6cb8169093e31dc32487a88ba7170418485d29b83110c0a280e49b7f0b641ea4dbd9b5e01ba6ddc06900ce030c05381670f320e641c9879b1a321e7237bc76f0ded36e61c983d5059a059a6dbcd210d1536d61ec8db1806636c40364db387b201bc6d8c3e11b5f1a5437486fe9b5b0e7412e82dd02cd36ae6cb87909b531e440bc878c8d9f1d9c36746df8efa1b7a3e3c78f0f8e1e42366c79d0f4a19343d446798cf21b341564da782da0ab26d2c5c1061234ba6d1c5c11a5d36861c983d49b3f162c3124d27873e1562369c201058a349c35f467b8cf61b4a156c299055936763ce86570f45366e2e185e30c711f1e0bb879c8f8311d40c9836780d201941b3436d80d201940108015016602dc1b6813a8f7b1f0432986510f791f063e386570f8136661ea82cb04b9365e0348067092605a23b2c7670ec936562d786249b1301a41518d8882db36143b1416982d20b640b64d9382fe36463468d8f8ede1aba6c6c5b30c491bc633d86f09b172f545858103184d36261c783188e671d5439947578b8216b417f85d28cfb19f43ab85769b0f1bb46c2c7750d99360e2f7863c8dab19f436a82c48e5b1df439647538eaa1d4a1b3c36702753606010801506be02da6bfc2a1057d35f661b8c7304422b7a2eec22318d10c462ee826385360c42130c26105ae098a315c44b01f1189e31585790c4d35ee15185e9063d357e2e085a91abd13662d786290b1213626acc2a3063123562d8862891a70b1469386ea91a317046ac44e18b8a079c25b84ec89b72354469842f11a10f5e26d857b09c10f4e1eb82c907a535e618380df05ba082a6bbc2c905ae082a6bac90f124619244924d738b6a135a6b8c307041935be01c8d4a825304a46b6c065006e01da0abc0df02ae0b8a1e4c3030316037a1dec3c9077a0b8a39bcd490986140e37e85030ceb19d439b407980ca08d401c80789ad735246b4c73d0df31d7c37c4d6785ae0f3a6b2c037026a01da386c3050bb11b0637b876f0e19093612682c50d821d9c36c4d638b820c242ec4d61898615a448d47358a0e1cec3b78734844f15e42c58424841f089c03c420984120b2c1074d5f8612175a6aec3f9004d356e18585d89ab30c2c2eb4d5780ce022a6aac1eb096213b26a9c5a90ba112660678499074210b42c5863c9aa300c410a8d4f80de353613f86c58d1a1dbc3624d4b80ca01e26a4c3d9098600bc1f1467380de1a3c33986f907c5351e17c83d09a8b1a446a1c7490e2d35061ec84cd006a0f8a69fc02d03f2015269ec51107f934ee37e86bd8e461af269cc44d0b2934de28885369a6b09240414d3388a20ff2698c6010a5501be02f806e9a5f169c2ea408380c2020a696c03503ea131c0d74d2b86060f52694c5610a4d349e3be86d49a4b1a2c691c76d0d2d34863b686a292431a943b78698814b1d043918692813b02740528026838b17140f182e2836f06dc0e2802691c7348449084fd11c5348627784f311c9347e0f184ec9a3b031c2164d1b809a0fb268cc2e7064a0eca68bc4af09c9) (q (ReplayFast.packedGroup 6 0x1b2713c68b00d9389626383e29c4716c43124e21805e387e37c8e089c3b032406680269c37348c04046118c221a740404e1988260f8226fc58f09bd385e2fc856d0a51385617e8d7e9c2700fc69a4e118c8219b2707c1191b69383620d83e49c1700cc704c41b07c1381e0cf80268f0b110407346e38dc61e12702c3f308c51e2608c87889c0300ec7004df58e96152a6e3cd210882039400786d69b8300fc0294db5812a03e26d8c02b00d936b612b8d569ab700cc1f04d51807e020268cc21d0f95345e06d80dd05c51e2e01f80828f130254059439b8bde0e6c18d4727828a1c9c3bec00701011dd601280b08ee7142c124854c8edf012c044476d807e1a2c69180828ecf1cbc38e8606833b0674381475f805637d2281c3d90a05055e06181568ebb017c6d8475b843637ba3acc05f1b591d561ec8dc68e93017c6da467387b219ca393c0631b81083e032820e8de716fc68b44e78b7e139a272c5bf09c90f861ec83e087cb0f641f243df87b20f7a1f1c3d907c517362dd85cc8c6716f431946318b7a18c2075c06301d503a603180e881cf018c07340e580c60392042c06101090aa614c82a885570a6415542af85320aba03fc06100fd0206030808086ff0dfc68c406d80be01b2038c05f00e101ce02f80728dd30a8c6a846e38de61b8a2bbc7670aed1aee3b386ba80231ba400846a18dd21a8236dc76f0db51aa639386a8833b1d540ce472b8eaa1caa391c7750eb119de3ba86768e3b1dd43b946e18eea1b8235bc77d0d6d1c3e391878a8dcf1c8c37347098e921e22383c7490e1d19c63af86708daf1db436b466f8eda19ba382c76d0e3915de3ad85768e071d742bb43f58e0e0fd2380c70507e91b6e38183f48db31c241fa46d78e020fd2162c6db05891aee36c82c48d731b5c162419d8d76067235bc6b7033919de35c819c802319dc00846718ce20042337c66f002105d62e0817481971034065462b80d218aa24cc5c3093135562e08d5a9aa717046a9470d8b821c3268fc5c51aa903ee03480fa81ef01a407b40fd80d203f207fc06901fd023e033808e8c73170c31c432185460c8218fc2a3063d19062e186408c77170c31d40f980d203e203dc06500f501d603280748baf17042eb45d18b82174231fc5c30c7d34762e28d1e89db171427641a3854a068a044c067011101de03280768f83171c68e442d8b8e10b22c3c5870f811d1e2a684850e431d1c3a487209c07172c2834e0185c6037415a80b09bff1bdc3404dfd8c5e24926e5c4491b9537ee2e588949bf3093c171474b8e461d2a6fbc62f0a9919ce0198221099a19ca1ddc3bb04aa0a4a6fac6a700a60bd43694df39ad2149a344c6e90d11075e3008462839f075c00c81ce8117019c0248259011537c620484569bc705641714dcb888e16526c7c0330ce51b7616286f30db91a963b786a48d67372c3594bc1804a02da1e6c30107991c4e6c78712972b08fc0eb4ac580ce11440af8de295632e545628ab1020e2bea5cacb95020604445e04b95982a042c5ca4def843a2b826f6c1fd00b137ae340868d8ede1a326f4c1c10411379e1d88c849bcb08746404cd5999e17e466a4aaf80d22aba38bc7170e921bea6f1c0f9003a02226f0c5ed0631377e30085288d8b00ac0fe806f0d8a0a0a3dfc02b0f7d37763628280863b0a8c1cc831c9bb71a343b78681172f03640294aab9556043c082811315692aae5cb8115021a2aaa5cbcac902122e5a6ecc2a30639375e697817c9bab0ea414047318ece1cc2365c6e90d9537360098dcc9ba7101c2ca47598eb215da6e8c037023e025405c4dcf803e07426e6c01f0399372e3a486849b8f00cc26186729b8b07f46e1c0d900b136ee0a08db981b205fa341c41308ed016e3af868300b3016c00080589b5b106c6da46c78d061d7c36343c981860f226d4c6911a5e06126cec1e104bd366637b86ae86370a8c18d46a38d461db43564d6580ca359235ac6e90d69365e1fe85178a32145c2ca408d80ce02326c4c3a90301360e0e982b505c5360603483fc9aa317a418d4d4f81b20612372c7490dc91a5637486949a5f1d243594bb78226118a579c069012a18aa557c09508a203e23e5c02b00dd1f06169859109d9140e28183e28f7f01b4345868d0eda1dbc351868101ca001c02a46a780560152308c7490d4d182e30586110b291ef60fa8d508f731ebc03747b7844a0a323dac6010446045429480a500e11c663a087188f670a9c15280268f5f029429447a983e606b23d0c02b03fa353a364c7230d911e7e0a8815305c51d0639187408f1b0c1c06f40cb819610b231ec5c30736360a18cc5c30c790afe1518355057e0c6401d81b9012a009a3bdc7bd0f7e1f2c32a87c48e77014c34bc6970eda19fa385c06900ce0b3416481708d9b00fc2ecc06f0d1a1dbc34080528bab1c2c1fa437d8b8217521a8c75f0d050c4e2e085d881c709740f5855680bb01743d3831301c605cc3348db90f210c4e071805d02e600540108bb706a21e3c18987a7093e11c41e9836101710d46071805d0f821e9a16dc6990ede1cea071c05d0f4e0b6c071806902e6019c0b484911b860d441be8c770cca198e3d286630f190df63218da30d990b6e1a887a901c605cc03480670186059c1cc879b0bc216f402e87a706fa0b6c0b484790f3e31dc319849f0ef6) (ReplayFast.packedGroup 6 0x1b0c13f4f9580723e52118c0390462352a7ccc15d012a36c27cbc3a90226353a7cac23100e919e635c85a30cf13e4e0d180269f23034c0c24f8f84ae3bfa33fc67f00a5373e04a8e0f08a618ac2dc842501650fbe0098dce81cb1c94350808080ff04fc0c086af0d5a1a94691808500fe0fbc00380e49f1b02640a480f89f170ae40e64f8982422b127c3c10b01c93e166a280709f07135426985948e8f02246ab813d04861d1a7c0c1890edd0abe17682ae9eff180428587ae8dbb0a6c1c386dc89cf077425784e69efb050c79e450f8a16143c2674f7b846e01ea7bcc441020e03927bbc1130876075a7bac10f00e5391e01f8e469ee707cc02a4f71843a01ba7b7c3b103091c5e1f0871708bd3db62038f6b819e10b27b4c14b0edd3d9e2318e299c521c6a7b2c10b0eb13d8e0aa876e9ec31be41ef4f5f9b6e01b27aec6150a793d6e1df8f59840a0a52793c1111e4e01c273ec04d1cf93d5e393868a9eab042439346d580861b527a9c025003202da5e0c03b178207527a8c02f1cdd3d3e1c9816b059a0f427a6c1031e153d2e18183d08fef0b6416480de8feb1ff43fa842f0fed176601f802b0bb13d2601d80b71e8f00940e94f45864e21427a1c10101693d0602d868e96ab05146a84b5383da0162475c21f00e522d609b80b4916711c42d88620868b124c1d0863e867f0cfc5a88b5309862d5219fc33f098e13345c7433f970613145c04333867e0d1419988fa916322cc19488b1064a22d2194c8b306520cbc4754f3f84523be279ec03f0cfe015279dcca511f3088c63f48ef885a0fb2459c8b311d20cec47748f18432177463948ed9e7623e4476832511e13cee79d88ef066223aa79dc32b067a23a279cc03300dd1cee01f873b010534ee26684c516011c9e6908d2308021c9a0dacd3b036939ae0198e6a9e6f13a41f64f358192009a56dcadb099a2c6a799c03f00fd3ac61fb85348ee3167c75846df8dbe1dc26d9c0331b653cc62e285c30aad3cbe01f80549e5b04240384f2b807602c2794c093016138be0178e2e9beb00ec05a80b3054237d275cceb90d211df63be80e49c3f387c3474f279a8a1182792c441020e12da791c39d04bd3c86081821d00e13c7e0198e1a9e3b350c2334f1b8c5e121278cc30704151ebe3d780729e2f0f0c1484f158e2e1192789c14b01113c4615980b09e1f1a4c34f806f00020202786c10b1e1700cc0364f098c7e18e4164857906f9179e0f584ec83cb009c3d981e505c517962f285e707f93c1e18580de9e0b004c00f81d49e07096c780c1530119029601884c50149363e1ec8d8e86bf064c1af83d09dff012c6ab4efd983617e46104efb8c920e0c1da431d81da0c7277cc5110a713bde2f183189deb10ec2314445888a0ff2779c22100dd3bc61d086409ddf14242fa8538841f00e41074eed8a2214d2756cead1b693bae1fb85369dd300dc09a80749dcf1144772c11f1b693b8e0158e1b822201b233fce1b0cfd053e08c814f1b69396629e85370bca3962770c6710d1d0fd6715843b07e93b7e2c7851a9dbb0f2c14a4edb8056029629380a500dd3b660bb82808d87348c3614ed79a760f8a76ac45102dd38260178e089da714442ad4eb78b6e3ada6fac09305c51b666fa86d89da3002402a4ecf863617c41fe4ecd9c9e1202765c0351d8d06be69d81ae9d9300bc763c41b1d8b12dc38b83e09d8707b41474ec18d1201520b1cdf902c6022275fc4b10b293af601a84cd07c93aee22084b69d73350c25b4715896e1c4438a8d210df2039400183e09d6f07246bf4e8381b23a0a75ac24901093ace75983e09a6b100c69a4eb38e2e38aa758c2ed0b993abe16e825e8023004437f83e29d5b0e6407e4eab845e352a469c8d307650fd66a183f49d5338ac73d8ea78d421c6a741c03f1d0512de20d846083cf079c25b81a29d4b13346944ea3827a36d2694c50b1a511b061f086c1086d3a862218e9f87fe1b5a6fcc0891bf2355a74ece5d00e53a6e2108e5a9d3310c40bf4e9782c605941714df9873a37e274ac1231d27025407e4db187fa03f42f8831a88531a043468db08823025c21484109d2306f40134e8f859205aa746c14108860392745c04700920b8a6f1c15d1bc53a2672d83fc8d47110409f80e50d4605fa743c03f1bb51846220813f0c220392742c13d01013a0e0a18e7b02fe3a06697869c9cff19fc6918e7a9cfb013c1714e7b8802050c0404e79810234940364e778c32108c23b4e758a2201a46994e7387321ba2738c2fd01bd39be06c8dc09cdb00cc2618e6b9cba01b2734c235007201d2733c21500dd39962008145010916e605885b90165398e17d8d7e9cc300cc10a84c71cbf01bc72ecdaf07c5396e28a8e598a2616526fec5cb1bf9395e05880b30b7235fa72ac5cb0ac6141a729c6750a0d394601080b29b97372c2ca851507f9393e36d871e9c9b163c2164e4b83da015205dce130d2e014205ac0bb002e02d2724c21503e61f2c6f586a69c8f00ac0fc8e251bfe1a9a722c52f07f9390e22985949c8314d430c8dcb07f938fe0a58e0e9c7b00ec0e88025016538ee1cb86e89c73144411485369c6f15943d0472b896213b2267c4cf0e561c0a162c733058938d60448e33808e0b8a718c4070859384e2018e129c5f07f402a8dff07c138b622080e89c5710ec2304e298d2a))) (q (ReplayFast.packedGroup 6 0xa2417d831b109d0d6e129824f01e206cc14b81c50a7a26141ad8295078e05542c183be86b714f414b81c5049e094c374835b040a0a5c1df876f0b061e7a1adc29b0532082c17d830911fe23a448088fd202613ec4e843538b020552144c5790b1213720d8c04b20461dba0aac79f1c6903c677f8155097a06cc14b81c500ce00cc02f824f04a6347c1db80871cd604040d880f1052a0f0c4c241b1806626141e181b1052905560d98297038a14f47c3860d0c2a0d4c148824f04a618ec0aa82050ede021c81085370a2634741f641559b4a0a6c14c89851376082c17d8307109e216442a885b10be0d6c27d815513cd06ce14481b3097a39ac08789a683670a2414b81c5036605cc29e85370a260efc1478291011a08141c9866907a10efe14d824f04a613b4374886910ca219c27789b2838b095c2888fd11b5a156c1478291011a03341d0830103890a26019805f130212f414483b7853e0a741ec8011811200f400842899dfe260425e8297076e019c019824f04a6347c0438e6b020204444cf80f1052a0efc81140f185360a640e18289109e0dec0db860d01e20c824cfc4bd03623e1c29c83f70a26137473b89ae83630a640f6820b03620bec184899f10b2215c27a885a93030f6402f8eeb0a7a187c81289811dc1409629e860d0c2a0a5c1db83530522094c31d824f1f0e021c29b851309da40941029022a04b0a644dd820b05f6216442b854110bd0d4e14d829906a50ede12b85111fa236b41478291011a033418083b70389408e1f690218b8e033c171501786e603b41bd500f8c2a3bda770cee1007a02220d9c9a7021e06cc4cb49819f56260276bc301041527ae0878111139d26060888103130106c614e82991dae06c24f3c9e70c5e27aa6fbc3ff1bed21be434886f0a82219a803c563200b18bc44c434f8d0625a20d9c03300da1a4c373829b0532087c0d9834f097a40062fa853c9f0f0a6c14c829506a70d4c1b0884e835f00d40d74dcf8232373a7bfc2231efd184608386108d47041c3514dc780c6371a7bec10b1f0d0cce2008f7c86530ccc19440a5844202927ffc02f172d1dce2b087728f6b017c3da47a9805a1ea20b6c2ed02d93f563288fd49eeb00ac7ba4f2d84463cb2478c32311e1177610e85dc86bf0be41af4fd184ae1562712c0351c493ef60168e248d6f0a7435b4677853a19da379c4b920011b8e1c986e28c6713bc3794383870618ca279c3891f79139e27984e6855f167c1574df3818e3c1a49bcdf307c524861b08fd08197171c065468380660f64030829f053a401480b803307b21a0c807861f126e00fc7ff8ef913751a0e80b90070066018481184bd1242187c341902092430f64030829f053a24844a35023a00e26bc80b90038c3e14f2341c3f720061a0a696c29d134626cc6968996a043405c80fc61f045a14e280ec2b9039d3ffe7ff89a28d0700cc1ec829f053a19bc77086f502021a0c1f24921807e0042075c92101d5399e0198e66a037227443f8653113d40661e18294869b0eac1a65017934e403c1ec8061126e00fc770810f094e261280ac44b07f9404e10f8996a00b084403790050d1506ce019821f036601ba808c0c302dd403e80389aea01b0ec4140500b8c3e3fea804c5610a95399e733821503671a4c35e81b2a00f382c1ec803300c20a7c14e86f5200b19bc801c03f126d120621d8480a00317c428d4eb99d723c7a7ffc061053e0a747ff46718ce21a6a7ffc6710d3634d27fec03b1ffd383625e8e0c9c5b08647fe4db782163c346db829f053638b2770c29f053a00cc7708f0a9a4f349c2ab4f8b80763e2a7ffc2b91562345c79541b3853a0a6401881b295e7048c57947a9853a0a643d44ffd85360a6408783a906953a9610b8ea49ff7112c09384769ff3046c18a814d01ed0d6e1a9835b032d3fde11b8d4a9feb1bdc3a24ff38802090c3c54ff1883638aa7f7c09f004d3fb623583fc9c4338843474feb882636ca7f4c03f1cf53f9e01e8b969fcb04443ac4fe3843a1d5273fc03f1cfe2e5a760c1fd1d8235227f0c5ab0ba13b0e1218ec29fbf124c18c414f88a2053a0d7c1af07c503960a18401087603927eec09501fd3f6e20080809d833b0437f4e9f88763a7a7ecc50b0aba149a71dc21500e51b8e0c58f4a86b30d6471d42ab8712178413186e30c6105b6155816d0ee1381e04a80f68293046406d81491b9d2ac60278e068b47154c1fe42ad8b460ab2555caab15611bce0ef85430de50fee1fd806701c609823bbc2b903a91b3e30386cf0eed3f5e1cb825c9fab166428085cc9fa7168415642ab8b3e0aaa7e8c2f91f9f16cc6bf4fcd8cce0c146d14fcb8186037a7e4c5a70ba11b3e36782ac9f8f0e7c31f46338c92176c3194fc586ea3f0e1cb83209f830e5c2ad407f820e01fa38ec71d0ec53bce0198ef31b5e3af27dfc39f1ded3e1e2208f871b6e01c27dec5e10c6510a6015803f085201527dcc4bd1cd516b62d68fb89f770e4c1e84fb985fe175a7dbc2ff0b5a35fa7dac073069e1b9637286909f67090c1494fb18c2a14e27d7c61f0a713eb637c87009f5704046da40e581ca1202392c6a10e493ea61b183d29f4f04440384fa584fe0bbc1404fa38062399a7d0c1f3042a0a0a7cfc3ab0d891b5602086d48f7f017c3df4f9d808201427cdc11f1ad92d562008b548d87) (q (ReplayFast.packedGroup 6 0x1496285855f0a4941b61e1821102560ae41b889010bd200ec28e84bd03aa009445980b892db088c5ac8033188e2d8426183e30dfa1d04108803b095614741e1812b057224041b885f50bd20a8c8358b6512da3ccc7ad8291094e080c12a862105c6345c04985b8a0d7142c2ae8524921b15a4296890d0bea194c3248d61123e128c3ab863d06e90e2e01f8dc10d4e034c0f6819707160a3233fc03f0cfd311e2558c46a0d329bc08a8a82988f311c6c78c55899a41a2623c51d07ae08841118c4718aa321426185691119311e83583c30442084428e83d710ea41b414a8d63111e195c623506d8a3a0f5c446506b844241a62618c409da30ae47684019804a006405c506785420a8c1b84fb38f961a347d95065912e17e463d5063812a3802768ced11f1514a62af85289f1b40745ac4df98abe37e20a6c44b1f1a0532830c24b0f950536096803b00d2112c70780950299417e2fd81090f5d3cce1e18f329cbf12f472f4e1f9c3e01ca82ec58309ad4076112901c8497100c01f868b0d1e348c1a880810106092c029505b844a241a82cc67316993dfe3398a449e67089414a475f822a3dfa1c5c13d04863cca125c0bd0716092c3af4fb3807e1a0434c86a70f1607b47d9505782223d027d1c10302822f027a0c5f908c527ae15c89ea96a7048c5a9454983e63d047d1438389ce0e0c2a450018212040c60c4f5f812640020cec29d0339248649080b49a9b040c7af8d4ca0ab0684013500d8ada4032829c44b01fd35360818e8c8a1f35347b8450d8a1a143a828c2f905c5413e10a8c42a09b3bfc0f589c6a097106c78a8e08a0931bd470450478a1641161ff835aa087025c21246d98a161b6238cc7190a59410609e876ea07f022400e80b105f2065a81ec2b5016940ee10d86010a5940e622186db0e8940de300810d08c540d606583eca0670e4412f503187c635a4295502f8a163a7a816c13d15e5101e20387c101613b460128f2a835f00bc6a084cd042e07cc37f81af0d123b42815c10720531104764463f90f222641ca863ea04f3c7437d502587fa408e2f8831ea02713ac1f65001812a05aa7fdc6f71c113f7637f86891b851b0606c86c09fa3382464b4fb59c123362294c50b0a513e6605c802503a93e1e20d8a849d27047c7494f79856a3d22766c50b0ac23b327bbc0031a423de2757c2d91d5d3c8e2c784d69dc313342618bf28d83106c3604ecd806a133410b89369d470a8415281d29d430a9c15080b69d2b000c7bc4e91826601d2733c2d702d5392e21185949c87048407e4e3581860b8a6eac21b1ba938b60a08d2c9c1b378c5794df98a1624da38ac41b0882041c38a4ddf88362fea6dbc41b184d36be1cb825e9b4b00940e64d89857222d2696c1051b11096e12d808c9a3b086c6ef462b8882041c2304099818602643154bc1876206025a9c44b08ed27ae04a81211e55279e21d8ecc86b7018c1ad49d188a23f724e7c4cd042e149a4e3c76f1e463bfa4e0c11f1c0d26ee0898f770e2636224d7c44b1d29269e129808d07260a424d1c1cb1d21267e1028997856a073a4c8c03d1c960fba4c5cbfd18063a845c94985853203f404d8e5a930300cc085892b12ff3514039492b8882042c2314907857204ac480c3c306f523fe1fb85388d0700ec47f81cf1e0a075410182050d060a940aa48ff85420ad447448fd809237e2474c04b0ede05446fc45c58b8a171c437c04b07d91b9e20384248dcb01cc6d783e08d07094c0a9808e8bdf110421d8a28877f08b480143b7822238aa1adc4430dad0d4e15c8bc1039e034c5a941b3840a06ca073c4430282039a1a5c2a105460de214cc2a7054603f214bc0c901863caa078c353094e0044108803300de1a4c35e829701e20844119835a852f0a6414b89848533129c1a9429780220d4c108803300de1a4c14b89a70dce0a6c14c810f06960eb425289c086b709a46964353935e0044108834d883636ca078c98501e2269a14bc22d134507160af808881e300cc0e240118d0625a407884a70dca0a5c25e80f1053e0a7401983d900be052c00842978dca03c40a58eeb1c1d03c607883b7052e12f41a94297852e0edc1a6434f88960d3a14bc3b701e200cc14b85ef077e01b434786f91c1a21bc4c5900106b521be019806d0d261b9c71689a6877f04544f5898a876f03c41db84bd077e268c735886f12fe040c4c2486f897a399c30f82991ff612944cb8fe1136627042b785cb0572241a1dfc3bf076f400c01983b70d1e1be41f0841b135d219e0908ea290af0254090885690bf025442bc03b057202e2374c4551c851b964bf8db7135d17be07889a286a700cc1f186ff0d2a0d4a1dfc4bd006639741dbc9af1e3e26121a9c35300dd0d6e14d82990066086408a8fb4869b14f42fa80f105360a64019861306a601bc34986e71346269c1a689c086a7268c10c89a6869f019c57981231f310a5e01989cf138e26440e2c2191c5a1b94037414d829a070e5588e0081e303c41a741b38562073a078c0f1051e0a441808297011a355c1c980cd009224ac17140f181e206cc14b81c5049e094c1ad8d1f130a070c14a83c706a60edc2e18154876f0a6c43789ba83870a5c0e2835b1a3e094c12780f103850d4e1a9831a83870a6c14c89bb076e070c427885910ae0c6c2a085ef10bd0ede14d82990416) (ReplayFast.packedGroup 6 0x38f204cc25101311a0e0908db4869f172c6b04297878a0a5204cc25505c5010e42f87550132010c1118a528133217c04c875483630a5c06f4099813206c4112803310be130c1f186fb1a861bf433a86f5069e010c341893b1272295c0888937040a080c4b68a5f1b5a269c719496d927224ec1ec805f0a163a7c52c8e970edd24de112851d05de048475d8a208d07089428e8137094a0bbc0f68a610ad2380a18ac3e307c212f4209868281330d3c019885f09860f8c37f86950086026478f8a568133088c0218a53069e084442f81b10086024428e813705de080c1028e6d0206288449d893913d626bc5798099062a055c0b748f988362a0a42fc04314b51a0e01d8225057204dc7cc452d8836295a294c10f022229b21a7c0430d050a36105828e83633dfc021c51d0066010c6a486ff0d2a1a2442f85290a5a3b8c73687550202043c0818211036202346ab8013003e00f4024804713221a9c0f6828d039a0e4c47c85b720b906c6108851d04ae093c0d889bf175e26f464c8c8305de081470641b18422352437e87410986157483585f5069e094c1278257069622347ad8d1f036114b6021885f0a5224dc01980911dfe0e2c29649378122084411189370a5a355c0248047130e26245fb8f5b134e0b8a49bc2230422352437a809100be0f6477f850b0a7e093c4c3898917ee1dbc7ad8de31d2e262a294c04310be130c28e83d70eaa0844446855d0a52355c148828f00923b5a294c2570a51217e6a486ff0d121474736875502020844111885f12da3d4449b8b5892db352437f86890eaa088c42f809116722fdc6a486ff0d1200fc35381ed0eaa084473681010a3a0bba49bc2ef03da370a42fc67301222fac7a890588b57368c1be85ab08ed1b4e01d8ea3003e011c6c143a595e626bc7398b52808724dc369885f074a00cc037868f06a236cc2098d8f097a0d4c3488d2f0ce609a43b7813d008524de42f83a5006603643668b60921b0d447a848f98542414242fc0910a3a00cc1ec8211074a1b4c79d885f11f201b4735875d0d1e12f4209835106a523e6080810302222eac64a89eb15e605643c682ee90bf14743698f3b074a08440488b6111f2217c0f6842891f3040408181110f6e2eac64a820513d63f2c579434f97460d3c63d485f9cd612f4019806d0d1e0d441118f511f191ede019901d05723e2c25e802507c63cac37f80d30d123702369c6731881010e4db89b3008631fa1a9c22506a50e960488bfe85df00ec15c901d1f1600940d08d730171010e08780d91ffe370c0be804100860bbc1d286d28e7b036408186bf82fe1ade6c8806c8d070244519452d84ae300a215c0d90d9905b6322816c82a7034c4f541318236065a048c0911f1e12ac0a98131195d0f2e28d83fc82a700cc0a9838b0122129c28583d914b632548248f630ede052c5d5904519390e2e28584c30aba24da0d9c45707f9054e04881531dfe088c1088091049e094c29489bf137a06cc64142b187960a420d9cf5b02a9054e04881310a16088c11082110066017c1ec8f630ede052c0d984c307c61bd4158815307fe0d6c74f8bb1094a2e9a0a9c5c51ec626c40a98c7c856330fc8228b9c836717141088c7f188226d40a9cf5b11d104c60488f8f012200cc1c581530856329c261856907c61bf43a0852d0bf606cc2fd824f04a626fc4de8c8302aa0f0c11282b10261116e08c90628857054c1c580331bf2130c25e855f0a1602447b1876f029610ac11284a708b61d7c82f8bd488b700cc6fc84c319ba335c1ff845a8857171434141538d7e054a0d9cd57011a01244df89bd190606cc3cf41318bea17e41bd8131193106ce102842a82a7088c108838b01223d8c2e2876f1dfe012c0a98151049e1adc4de8c8311d206cc39583ed019604ac70046b781223bfc121876f02963d8c019805f07b2142c39e84c307c61adc37e85f90e9637dc3d7c4a719251cf664e8bab07fe40e46fb438b87161afe2af8569194d0e2e35f851d07ae00cc39e838b07c61bf437f87410d2a14b403981010bf6329c3218c830786243239ec03318aa37e235fc6bf0abe14a235fc22101223d8c77f8529148a30fc62082430a1637dc7fa8d488a530884622445b8bf200cc02f83d90a16157c29487af0e721cf436b86f908b60f8235bc03307c635a4292442b87861eda1c5c4cd0986319217ac4010dad0806125806c83b339f421583ec8123311c255838b11f21d54654885f12da363c048812d023232544c08baa8123217c01d81a5012200cc25390691c3e2a0a048c4bf04d200cc02f83d9007e1f2c3668db30d161a3c069841306a202cc02a809105ea19bc0ec82010d6e1afa5b3c435113525b62fd85f9094e335a42fc51d0786089409582b912020dc42f4885f0066069413489b71366329c8308a5a91f30e2c255803311f22d8426183e30dfa1d045b385690a5a17ec5ac48f98716311c2558033044a04ac15c89010bea2d8426183e30dfa1d04296856916cd0e2e255851d04460e2c64288f90ad2129c3139064871725b41088c47095614741e1812b057224041b885e920da0e2c42fc291094e095431083210b62217a1c5c4c304220ae409589010bea00cc1f186fd0e8241ac37f86890dea348c1e1838b14bd41b609583c312da084462384ab006641b41f186f50dfe348c344838b14b5)))) (q (q (ReplayFast.packedGroup 6 0x22f27bfc21f18d11dde01d8776818b030c06280889ef7191443e44bb8a2612ea7a0c5f90f713cd60d18f3505c53cee6ab839d0111098e2f082629e3b122c1fe4f1b821601b2308c03f027e1844001867e84e700fc7ed424d904e20741398816817f02fc1264ed785460a9c0a5811901ed3b562bf859305420a9c21280b89c6704ac15182a1078608b41b8412f825e3dea375c2d104b9047608e8e328dab1b543754e7b85460a841168e7a9d77185411c437384660dca751c4150aed3a5e077813a9d2300ec3d94e8d806e3fda71ec2c705aa0a841538e3c9d0b2144430833110f939f615182a720a50d2e09b834a85330b4416a82a3054e03dc76a82989cf718541b94e739c8e00421a5c61f069526a64cc821f1351396e19285a506fd396646283311179395e0938e329c9b0b1c16a80de9c8711cc7194e3d81be02c2719c44b0531387e05982fd017138560818d21208a003c7464e0f812a0c5c7214c6582263192706c55d0f69071602581c49c07088c3dc4e018826215a6fcd04102fd373e2168dc78b163b7a6dbc4b509d936d678e86909b3f010c52a4d8f89c207426c1c095027535860818bc68eeb1dd47c54bc3806e2f0a685c6f307f933861a88ffe99bf0ef414a4cdd806e352a4e8c15f13a1336604a8e42994f11040838f40994b180464245258bf21492115c22b024a01ea632c60108cd264672d899091d700c44754c4789c2068c72683ec9887371c3884c33987608845714c1998f2087c61d4bc384563a425c7c43b1d8d2de62638d0094e312740b549b79626172c58c41b59c4a131c0da49b3822226ca4c5c111175d25b60818bd89243030c72b4131829604c2483c57d1b3d23be2c9858711dd0a5e116829691f3030c0b547b781fe03e408d831a8ebb1244216452d8af6146a232c12b08570ae41b84333936e2d040878b76862b0ae401d831483ab16d4212858f09b900964b68025066636cc0218f8700660754037435386a6042408a8bd686a72f0c0858cd88667010c2538a5d0066010c36680d9180109467108072829b04b40a641b186d202da0a7c20504060b8a012c02512da053c0218a5d006601b43478351008600fc5cb8c00829f08444b6842b004a053c021825103620ccc087811518510cce60c811119b10946520810f14e106c6021802520020404215896d042200cc0d8810f180106c601f8c19178626bc5798399093a337c0b783331cf6030c0f682510d31053e021803307b2053c0d88e6b00da1d7425e868f08260d441a98f8683630ae401d8043006604040d887b70d021bdc18ac3e307c212f42098f98836329040888a84829f0ae40218033026e0c5417786ff03da081434a86891e5e01b45208103145a2bcc0d889ea804b08444b6842b004a010c253814f14ba00cc03681d58d1e1be40218fd0829f010c0a78a85022a29c20a7c03b0086053c0218115192d053e01f803319b23ed408586f50dfe2f0c6918689029e370466f80d308023a146e7402582560f0c48382b906e217a4253803b0a5a00940ea85af08c914b605c85b108cb12ac310442b92da00440218a5d0086391c62141e9888211920a4c1e503d20b8a040c2cb16f1004600880331cbe2d840a48011171e02040198db311f210ac6db4081894600cc1ec805f00de36cc345868f1a461be4296822911f200fc4c58921080214d4040850907ee04f40a286d71c1e10ec5ea49218826128c4c584011f66064c490498b9c1233ea296c03300de1a3c1a8868b1a4636cc69b852d1316100c2008d0a97e7008400a80b91c2a02ca5c7c01116c2129c0198a5b0d9a03645ff4b798592099a490c0330d9a3ecc0698920945708b429e861b1cb126de0888115167926862fe8ef488ef0fdc23b4201871e0a4a0a4c011008600cc5c78a930d9a1f2c34786f901b2382461984a71a0100465158211134200440a4821f006609a45b08b7914b626dc1008e6b194e2e7625e8e3896f3043c08a8bff094e3252515c149043e31024dfc03313633a1c03649a182920c8c79d48ff894e325a0a4c14918fd092e200867e835304047dc41498292084401983d904d226c40088b6111fe1d74735806d082612f434783bf1a6e0d440d4835311f106a652d8033085206a44d0824b18c923fe10880330202040c08888ff00760ae45bc86ff0d121edc51589bf15052de61f18b9d097a0efc5ea48ff8422325430f83bf203e23fc2898e7709b926ce0818bd6829305244d98bf703da00cc5378b79007e015425386811ff6335a4d9c149136605245fb42518dee09424d9c211008600cc1ec805f14de2de467084a3051e129c66e824319ae100421d878b13661a641f186db097a142429b4901884a02d20a4c149020204ac51f8b45085239ac0f684bd035240745f94149936208446238bff07860a4483381e1120200ec15c8907040a0dc4306839704ce0c842888f3102920262480c3c3052207846bb820b060e0acc05a8901094e16c4212858f04ce137469b4c47842240645ff4baf82162e4a5cdcc2902162e6a5cec09507c60f8425e84131dd614f407e8357017126fe4f58af30c3e26f61e49016936b1bfc3448b9693671bd437f8d230d12262a3dbc0330f6e07b479749b1808632924c8c61f0a75262e7978ec30f1525b60218b62926f100c22181451e35217e1ca855a84a30f8c1f084bd0826) (q (ReplayFast.packedGroup 6 0x361c15640af810e35945e180371d56189c3218f9b1af6083c1348065015e076c0bc80bf103622f43b18d85055e06ac26c886482f335ec0ed82f30c4e190c0bc88190a021794314857d0b2e15ec2e687690ea615cc29f851b07fa128422b41db8c4e190c43480bf10b205e62d981678bca18a205fc2f3017d02be04382f31aca2f0c01b8eab0c4e190c7cd8d7b041e09a447d80af10d202fc42c40af841e2f0c47d808705e6359401b8eab0c4e190c7cd8d7b04d202bc27d84d910ca215405fc59f1cb502be1078bc311f6021c6b280371d56189c179864304d2136405785730ea21d942e687710b362152057cd65178600dc755862709423e6c032853f0bca18a42be857b08ae0f2a043cd65178600dc75586270c86352c1078269010e0a1414588fb108a21e4428817910f602bc3b887690ea615cc2a2865d10fd02be27d84d910e9021e6b28bc3006e3aac3138f9b1af6352c10780af010e0b9417b82e91f9e216c3338850815f189c3218269103a209c40d865f050e199c416881710520e242f08545017e13ec26c8822810f35945e180371d56189c3218f9b1af601dc1078269025201940b3887910c20a4c0bc887b0a0202bc3b08dc90cba21e4321887f0712178425080bf0a8221dc0f384f303b621cc23e880902d20e740438f5f004d076e06583eb004d02be28088bd0b9a21442ce80af10e105e6332862682cf35945e180371d5619a431340bf8c6215cc3a98782817b076c44d803700ee352c755820f04d2019444b80bd10560a14145884b10fa0bcc32b80bf09f605e205fc897017e224c0f181670ed21d4c2b9853f0a8a13b46db889f0b120ff46bb848b0c81059e2e687710b3a21740578886817f077c2a1848e817b225c0ed889b006e01dc7cd8d4b1aca2f0c755820f04d204a403281ed05ee14041af889303ba0804436829b02ce0a1c4258543070a123c321864b113e0e541e882cd017e204405e84ac891f15cc3a887310eca13942ba85cc82cf2f0c01b8f9b03da0194094820f1d5601dc0ed889b06be224c44b850110fa0a4c32b848f195212845ff8c9d175631fc0a081671021123e44b889b10fa195c1cf8255113e19b42a08d14840335641cb820086bf079c44b850118820fa41eb8027112202840d5885c83b7083c5e18fb710ba00dc6a58eab04d204a40ed882b050a0a2c44b884b10fa0b9c1af88930a86357c44884ef0c661cbc3968d850e9e0ab42b98571075a3b8460f435f8612078c10541db83b60f5c44884fd112d076e7db885d188206ac0bcc3d7112102f67cd80371786356443680771a96083c0948065112e128405e887d02f232143278657113e226c78e85eb1ac618ec2a98292817b0a1c145835f1e960f44425882b10ba1f9c172830503b602f444d85bb0dba1dac45e864b0866227c247888a82f30c9442e80a71f6e1f9c44d81790cae30120b3cf9b006e0c8c6ac886d00ee083c094816716ce21f20b3c29b1a96083c134832300ca0a1c145884b1056076c1c280bf019a35fc6ab84a102d102fe44b816b02ce01f4250849309223eec371889f11160b943f385bd0a8a02fa5b3c323064a217405780a71f6e221c5b387e69aff0c8c16682d505ba0b8406683d11e6a21f42bd83251afe2172767c2d70592081a11dc23b1a953b060178ec08d47041c351813f000605fc3598e6e82c311447728e9302c23e1c767505f83f210a27fecff91ff91c9e081872691f31fdc47c47278e4e1a2c7a64da78282040c6c98f4c87bb0f740cd866e9a3f3cbc34086f71f79096612c8de291f70bec7e743878aaa347a1a3c2a105f60b8a188c38706210cd61a3833511f5240e2cf8da70ee10c9e19383410672240a82ec2cb05ba037a816d02d20b307cc82bc1fd188140b653781f5149123c6478902c922718b44894f7f842a3dfa80ac06920293d6e1128f5a91d31714474477388061dca25dc4d309753ab604a8eac84c70e241314e7b878a39ea208c44d08213f5617b8fd49fb7033c7ed474787fe1d1a7fec12b1ff936c60348db0a0a717ac1fe4345868a3f1c046405b83fa016a828c13f1eef106c22084b71d8a3ddc388504f9b223c2a824ce871dc540e60458f0302a940b62ee8c809ee700b47b944bb834213a425d5025846a14da80ecd2704b9405e2ab8d271bc13fee7098ffb0d3140061138e228f7b159412487bc9b6b106c0888db51e3d3d06110855f0a163d027fbce130d2e37b275ac4031d69353e1d88d4e9baf375c34e4ff5a05a19fa7edc4911c6132962fc8ca49f730874827479f85420bec3cf4f7b84f62052290c83d1082148441d48eb822a23aa6b9cd730b6a163c2124d75842a087462f49299e76097a493c9271aea249c4944913922635d44938f7a9227192c3278647122524a632a8928924f195c3268653124d2b7616a859308592b6e56d84c3098e2b72361c6c301053386670869a9c171a3c37c8e0a9f6b15440f58db69d530edc0888ea90e3600047d9c6951c35383e22a8e0e824b04945624133826635b268ec50b0ac234727ccc5611ba926d6704802f007e26d270bc6151df10fce10e8fa70d261a443a08d431c2e0fcc82b4f9587a620d218fc31f0be640927c6c02b00e53e1e0928f949c0b01c434986910e82350c702852a917b14043b848b18b2615fc212432991620ca445e88b7064e22e245ec339065a) (ReplayFast.packedGroup 6 0x143a449c3a304f60932380cf610e0110962da84690813102421240c7818e030c24d439387260e44046475d819e1d720dfc36b037d2246745808e9117008400a80b090ef0be41ae83ce90eb155c0f5855a90db00c410f806e884310842118d968403339c1008c5690d71a5c7974869842a2b8a41dcc55107521961248c8e8b3f085c2cf8aea8ae715cc478821b15bd085e2cf821690bb106c38b485b8066382c7b8485580663dc223bc61f08ed1e0e119899088ef3ebc3c1847690a30ae4119837a8017348c28586d7001634d240dcdff1bd9202e16682c902dd03b616482cd031203b40b541b1836202ca400c4531f051ffe2db80b88ffb10ec2fc845e879b3b3c1e647f983e600b43b247ed8066187c7d785350422397a24bc4971ed51ec628882e48e33114407c435f8bf21c641af40a58a16029239cc21d1a521ce43a18d230d2a34d40008f708f5b048c2258af31d5a05ba075c14516aa110c0754059843a016460044f1812e13c23d5c5c512cd13c601d81370572108405c43b9889a0ff202cc4f1043208541088beb17ee1eac5ff8c030aca12f45fc803307c639ac37e86ff020219d43448a3303fa016428380d30b96301415c89eb0c2a0dec1bc8539077217c419047ab89e212f410a8beb17f2262410c8bf7130e08442888faf0a722fec3068f831cd600ec15c80970202042c05c8b9308123602278c21904222fdc69b853d0c2a301451987ab04d22ffc0fe8eff138e0b2c0f581e11b4613c23d5cc030ace09a459c8261049221223c1c3f71cee3a6a3b8cf3b02d51db601f8ec08ed7354c2e588e48ed31804704841b204d1d9601f8f2f0d2e34d23b1c1f91a3d1d86288901e8ea708843e547318b96394c37e40a58aba0292397c03302161b362208ec48b2318047b342f580c20bd2230c7ed0ff609ec3f943e5873a38d2133c29b1b3614e2128c9ab03b72694043895b134a0944012806703b509463a9801300761644128846104ce129c39742678ea6004c2c884610076005416382d50542037c05a85930afe1094209846904cd0a3610884bd07c9099e4d282d305a20b1c1fe85111b66099c108828c88c315fc16882c70b260b54150808908c2037c05a84251c8629c2230c57f0b260a84253818d120109462c887530076004c4d2857f058e164c16a82a108b2109405a80d301be38cc128818d011109464d484a30066118412881150d9a25ba128c03304a111864d4894f1282106c08a84608e5f26944a489751ce626722c8c753007600542c881db934a076c3974591820200cc4d285910b1a15fc16982c70022175c10584dd015e161c2888d3d1a6e14d421c846d045a17d431284a109563d9c39847538afe0b1c2c982d505420a9c3a980b10172037c25384248ea70b1c16a87531d42064406f47538afe164c23984248bab142c20185d488c310ec230871b0d2a01cc01889988ea33494139474f820604fc3f5473192ea264c4a48e8313c51cbe16a804b1b5a23ba38ec5cb01b21f92371c4c711991b7e01587b88dbb1db43e5438b80660e2a361c23d105d199e12484030d85098e131860685db0bb448144f19052209427888228c672174192886c892b12546f0463198d6087457143e5806636f41f2460388a233622fdc645105911de23b8fae8b37166c57e45eb872a0c6210bcd7d042e2b4a2f0c9b3173517366ba8b0d042e2b622ddcc331919167e7dc8d7c8b2f362c2cb8ab902222e622cbc5971b15167616f88fc8b37358460d4597820e042c566457593ee2bdc0fc8ad48ae731a46f78c808ae31ffc40086450ff9154e3fc87fd09fe1fb22a2c545020a04245614545955a043c5c94543944e27f40848a6c809f013c80945198f561ec421787ac83a3067c0e844f9820e2caa27bc71d0c0513ce56d8b0089df004464544e589ca335464044e58bfa17ec67344d98446323225cc19501bd059e0ca8e70815f02bc471891b02ce2462247c049011111f620d8a6a815702ac7f742638dbe098a1f5c5e707d90f2e01590488713158c2e58924870b3ecc38d437f8bf224aa1afc5f91de90bde28c83fc8497050c12542e9805e39743e542e58ba2354c2d38534855f3b8c0888da8855b050c75a41bf837e23ea14dc5eb0c710a2e0338d3c84af095c62590571499095e12b8cbf03e62a0a12bc1f503f2298a100c4cd098a33920efc2271be1021e0948037041e3aac6b28f9b010e080412b828b0bf6180414d81df055a2d7464d813f09420f5c6438169099a202a156c20f1879077e7cd8d65006e083c094806503b6077a14dc201010e0a2c3008d651f362e9a145c0371d5635947cd80770202021c100812904ae2eb464b85fd195a128464f81411eee323212bcc010c022fea100cbc302522fdc5e18f9b174600dc7558bc31902021c03b81011f363594107812900ca31ec2fc8c85094231f40a08f7714d63a0c5ba81df809602240258eff1e76093c0ef41e38b1e162422b41df9ebe068c01341db9dfe093c025876f04ae06ce248848d07da36dc1fe41a38346163c2c484b9036505e62c7857b0849059e27b88de817b050c09f8bdc815f02bc05e88dd09e2238205ec4ff09f2245a057c50109ea13ec46d40879f3600dc6b28bc31d56019405e8d7b010e02bc13486270c86059c2d785a703b621ac44782e702f1076e2d385b310b505e61bf8325017f))) (q (ReplayFast.packedGroup 6 0x1584285824908061ce42878d350ee63ad47d2854b03ba139c022838d05891a8675a85d58d421752466c18f09fd232e7d18d911e990a6e14d86390bda0ff2463c22d06950ba625e82e8918b0c4c5cc48c38432377479c41ab9aa6242447381ab123d1d463a887ca90db21b46a289a091832d54449c725126d21266a98b988f3b13f448542719192232c460424d849a1e7444982708f3b21e41378848888f0fdc22484471f0614d22a1ceb31b0235621cdd023073511de0358542871f395c1c7434b869611da2e3cd530f390afe2e382be8b3b0b4c2ce45738a3a15ca005c061001511de09b8476842f147410b45d580c217522cec2dd0b3905860348160917f17ac2ad48bb9c1631da138c271108905c670e8170916f02846b3489b881e16522adc3910ab518de31b8b7f183a04fc5e4463792922cfc0a08b2c89370e7431b849a8ca7194c45b86550cae226a45bc87b0ca221f2417c44d11991e763ab8d63039d09ae417879d104e09ac4244817912a226432288968f3b09dc1368816802f028400b479b8f3a1e5413c87a28f331e6c3cc83310f4d227643c8d39112d005e00b8da489ff13fc45b86570c9e227245cc435106d22de44a864d1131223e19e8c848ca7225c44a865310f120ce6b380f6865b0cb44194861918e231432288c284b70e7412d439b87363f046ac432b917e22dc45d832b117117ee41585fb1051213e1d0888c8dcb00cc372445b807601a404a8ab108b518ce04a88ec867332fc57b834d196d0cb619c832d1e890ce6427833910c113fe43c887b0c9621fa27ecde709fe140427e888e8ab721d412e855a867b3a14319832b067a213a485ccbf15ee32dc72d8b6e873b0e841ce855a866b321448583351621242e08a810917b52416015808291db1ba407c4335821a2afa193c32711da0cd4482832d12152e66489901a864f0e8c19388ec8d2f106c5cc4083807e1004797869701053af61098c789d6717cc18d460f8c1e1ba2751c39b1f820c6a74ec037023e01d274dc2dd085a013a745c3a11ded37fe7048dff1ee50cbe1978331209520ce4188833064a20d273bc68f06a23cba738ce210f951efe08584410f7d397606c8ac291f700fc47d4d3f807e34fa3b8c77101111df62208ec6876f1a446a18d2f0d161c140888143080239741db41e78d5e1ab43528d230ef9068e0f383ec8047008c0d14e5f9f521fea72ece990901396e5dc8cc502163d5c7864e59892e0fb2729c03b057204ac06d8f289ba7374c500441d883a3a8a4c3c4c7130d232e32688ca9293050c4a44e4b829629c2656c1c71959390e78d8e1b172538d614481e308ae15f426e4dd39ba607d44f94e33812e025422b45e38bc619743124e0b8f261e8c13d879c8da740742ac41a183f2313a055d02d18d1028e0d0803b00ce1b4c82a81d3015602840518d4a9beb00bc7594d83807602dc6c18d4a9bdf208421887d29bcf209c41184fb105137862d885e50c49374e82c85748a87288408585429b7f294c08a8a569b7b042c5104dad843a29426cbca510432294a448c14911210bbe11282ee9b170ae40958f2a9b0f339408a8cd0925324a46ab4d85843231e26bfc219190531ee10c8c7a9afb04047854d7b95e62ab26bac4231d350e3e27888571c1e392a18bc61f026e08cc15c837906f60e3c190411b888240da07dc11b062e03ea6b3c0171e8d105620e84150e4535861168f169abf38740b749a1822a26823b1c02f0ec534ae6958bba9a9740f46fa43df89860f7a272c4e519d51ad635a8f96827304e46b64d47996231dc1d68c689a73192444c4d2b812a1c646634bb78c022eda694c11f1a3f025468acead1b6133565278ee7143d32c61d48de6995b3cc469c83fc89f3044c27c4bdd845a183477c4bc38bca115a5d1c21d17e90f7e20d83de9737131c10f898697333c541ef465f80222fe21cac3950cbe3bda5b3c5f90cb12a4e015802f158d075e08a81d694e304647034a6b86d63f3a4f1c1450802042c73c49b380b23ce215fc5b51ba5033604a80371d2603e4756816f1016030c06685b9057e02c2239c47308e20dea490c80b124205ba4d5d00b07491b3e2d086ce911b3784829831889ff223427f88949353416466281fd03f2313247dc11111f5269675e8d69139d26665498a6f0c022a0a266c4c7099a33224c8c1951a55261e0198e9c8b8717042e1866c930b0b3416e820c92ff16dc26e497595f2180457e41d985aa076225cc22d1f610d0618184b8866b0d0419a49278746249a4b7c03307c5125e205849692cf037481f41b5806a06d2369c0490da5076616681d8924f244c493414d820e414208ec11d0299256e1fb8984929305145c9485f87423f7a1abc5b30bd20d5c311436186c2351a1c8c39110bd136657184d918f118c63188c8c92833f846aa80b690cb2d6c4328c6a9233246465883b1182524661d583ad180d245e1658d6692073064571490192fe118a47ec10b177d23ee0a18e788e7700ac39d42f783fa1d920e3c44f05ed06e60dc81c7004d23be1668dbe917f3964192833d117d2396034844b1a79238e05a904301611dd601d82b9046604ac3ba48e1807e38ba46fc4411ecd236e21d8716919b113c7c148bd96de00445c0489f9ef620f2417c83d102a09c441741b1816e06c47db466789ba08a426b450f8ac2087433382490002) (q (ReplayFast.packedGroup 6 0xac3b2408194c62a144a5894700dd00b6553802d0946020425780830022106c1ec83e1006201842638e4712de1bd437d8d4314b210ec74f8ff10e2e14242fa8539045a36fa041cc8b07c200c429f8c890956295469f81f920be1a0404181150d1a090c3e58d6104223214262c267200d0f8603084c507b200cc20d83e10dea1bec6a18c3f08763a7c7f8845f0a1204542fa8539045a30e2262cc410a7e3164255873118b512be25780251916196c2558c8d0a160884262855d1fb23b6c39f8a7f0e12172c3178b668cb733bc2858221098a157476d8a76895f009461d40818e6a321c0088c870a7e131c723896f0dfa19d43878a81095612bc2b185cb0c5e141c32c865b03da17d41d182931f8e020418989268e6b14fc62e8c410956318c398c5630b9618bc44a8f09113113ce2fc8dd3098a3f2448e44af9a0a391c544441f98be024462b4057912a3f2444b402d954e01840018ad300ae128c255841f087627d40168ae307b2106c70487170dea17d474f850915d22bbc17285350ac6172c0ea8914883f2bfc4ff8b191626382426381f9095d015e0018ad30946015c57584a30a16100c0308b13160213cc20f405787ae1cc458a8a03160610ec01f802d03f2106c7048adb1d8a1bfc080868900ae034c2558b231546158c2e5891a8e63100c030850b1a761cd40fc873115520f6420d870108762b9a554c4ab160d1cd64fd89ff083f0f6420d841e8e6315742e587350a4912be2b18730883f10ec3804417882e107c2574aa788b237542538aa717fe2fac5fc8e6117e92a9e22c8dd50cbe11646ea8a3317d6391c5fc4aa5805619fa551c7571fc202d23b2d0590ec92a7e31787e893af275c0378cf4926f0ea4109827c91833594001430f861e021c5d040bb805a00fc0f980ba88570ea409f81051bae3ad2187c13f0cfd03ae01f8ce080072b946ea8d7b1542000c24e830f01b203ac06c8d5f15ea3fdc589430f940227dc4ff82ad0d3e1c3c69685651e01000e24e8003094a08a41878ae31abe2b9a187c9ff140214fc13385c71bfa281a001c003093a2a94554850b13da05cc29f8aa715460f646a486f5208a342c54f40038006127420181730a7e0c3c06c80eb005e342c772430f82e614fc50189f713fe27ec20584431a1627ba075caf11fee2c02001c49d080605cc29f893701b2342c7728003005e2bfc5598e83118203ac0808105160e0c3c57c8225085524de29f849d02e6280c4ff89fb07b2342c4f789371a5b12945034d0b80d2112c6968d0b135d3c5e0ed895c9e2b07641714ce199c2384a727c1431c9d3c061d885cb0c5e196a6bdcdd51af62a82772c24b0cfe393e09f8ab69af727d406c840315a600b433f813d027e35ea4d2c56113490eae58383ab15e137566ea8e4f17f53b862b18dfa9c9f04a45728dd5894e37521d5c3ab15f137f62b18dfc926f100c49b496792ce2b9a6eacd6515853496108831485df0484177438f80d20e3a4b3c62f15dd24de221893691872c4c1ef8b0890d704dc177484d82023ab455546b78d6e061220ac4150d711e167548ca08017348c00545df9726311c3c245bf84d2416410488268b7b3754536454f8752230a2a6cf4d027e34922a5c0890026259a286c1031441133e317884c84ef09b413b886b0f1512be2a7850d0db615342a585df095e133a2a7c5bd0b7e153a49bc0610a16393c49b4ecf825603741598fdb0169347e22581231a3d3b060848a209d5f00445004c0f98d217740878c0e9d2b3abc3b84bbd8eb2042c5de4e8584a63c0270ec065006e068e025876f0ee2033c0d18e1c9cff07e47ee48a784060742360c02f0d81229608e8a249147228c45383251149399e33f813f174d16ee2dd87ca9ccb0b747334273929209ca72dc39702ad345606c8c0e988f044c0868b929413125c352d04d07d90526757804b0b8a019c12f82cb03d60fb406581488be71a343528e951c3517c64a48a088a8717c42f94157863617c42a140b38166387c82e8156849f012c77f876f049e0564623477788a234520ebc22303ad006600c87769c7707b47684d2988a234a26f3c3c71eb110ae1e2842a8be717cc1fe42db9d4a0b6c75a4d359a6a1a0a3a1c5611a3a09243a186cb1ba9379610c8de4813f027c6b3406f843a01140374d259a4a3ad26eec24915d935a66b4903a8eb71d6c4788aea8b7316e420480b29563013c0658ab09127224c73240458d2601143454dd38b96131448d4da59fd636226c8c24919311b9620d86e49b0300c471d447f886611fa47ec8fd199e04245e348fd822a23f26afc02f1cfd1d7e2ae875e808b1b243a58d2300890e3e04a9055071d34b66968af29a733d543458f2c9413282c0a08a08824f112c0938d3515e50606019814304320ea4087806f0d2234bc0c04d359d5a40444f54d2d889601a401d81231d5a357a65bc56b0505079e2008443020a079c69649a58a1626922eac41b1d51001634c80050db5103601f8dfe88170f642ea82ac81fb102c20680fc88f700ac52a400b88f6002a59fc40111f526ee02589c7209a40d455848fb805623ea23dc77308f63ad248fd0591ba50e1e1c3866c880f032c20380b883af04547c281d69217050c4dd490981b21762476c3fd11cf3ed41f647258876180422f443781b210da1c6c43b1e4d0b16392848083bb04fc6964045843a) (ReplayFast.packedGroup 6 0x99e133802d0106295452284c71cd624ec08788c714a5099e016807d004a32340528c3a81070014041807d0cbe00b2041c02d038600ac035807d095e00ec1348251000a100c29f826704522fe44c4808302020a7c18a834b0dea1bfc5fd8d230d2a390c6a8805310cd020e735842903da020a14fcbf700d604542a28d1f17f5020e25e8d8f0105099e016807d000a080e0128bf883870014519402d810e00b2029c45308aa3e0c775402d80a600b403e81c3000500b6043802c838726d45714083897a1d8c2d681ce80c32adc2508abe80a7021c4fa402d800a2b0a00cc107027e310c315400580fa05cc002801900c201ac0168083038600cc20d8203007e38247fd87490dfe04543448c690d4e014c0f680d30ee9080e00c81c308360184019817300fa01ac01684590076080c13b81011b7a3b54034809512763ff46df4203894629620e1c08302e601f4030806b005a006422c84030a7e219452a802b0f161a64346806d1e36040408a803b1daa03c417b8c8a81e300ec4e28bb318d201a404a8e531ff2070a041c17300fa0184035802d003200142018229010600fc0788e090dea1bfc69186890f163b0c35340f1800a14fc251817300fa0184035802d045212ac13385c7007609a4128801908b203c41e1905b057204ac6b08f3308ca13fc30d88e304060e5c4f08d1681e3001400c817300fa0184035802d010612ac01584a30452171c078853f04ce0a7c03686911a8632444d08c78853f116408a8d871bfa321213bce291c5503c66768ee119e5020e002817300fa0184035802d04520064251853f0956171c13380830066106c078843b0e2e1c0421d803308b236fc76240f195163b84548408394f229fc6fe8a7680c30064002808301e2018403c8adf1ff62b8a078c00500c201e44fa4083800a128c29f8061041e08a425585c704ce2ba45778967071101860b9807d0252020a00cc0050a3a05cc03e8dd500d600b40d2801901e20184253811d04ee31b208ec4a714ad018603e81731baa0064035802d000a128c29f822900c2129c25582670022401c64d406189461eba00cc4a3000a05cc03e8dd500d600b4030829f023a0064659411d8a7e01f40b9806b005a2194158802b062e0bdc4ed84a9023a33dc4498bca862f14fc03e8173005a21944e284a9023a31dc4498bb2856314fc03e817300d600b44328945095229fc44988a4853f08a4253853f095633942628cea80c3128c2538ce2803329d439a8ce48017160418b400582520014005801900c23fec52e4061801631cc0028061053b01f4012406180162baa00cc00b02e601f401681a5000a0f64251840300c237540198019025a0ac401f82771c260a7414f86708563002c52e412d80fa009466089c914d204b4158811d17750ac601f8033028a1d4473c8aa51e7a084408480d303da3b44640401980fa2a344f48277004a331a005c17300fa00b400283d90946100c030850b0032002c20d83e100660ac41fa8e9f022a1a2c37a8f711c120944634893d1b7a105e72980951ff2116a158c03318de3fec15843e1800a0064005850b07b2128c03083e11d3e1bd41ef8e0914010f864ff8ffb15e90ac64a8894d00dd002e00281731baa00cc15883e11ee21a4c345874b00150f862538c6c856305cc6ea80050946100c1588249043a1d541f042b1894e32f200cc07d02e600140488dd508b2142c251840300c21b5c21d8b131186130c37e87410a4a12ac58c40058252323428584a3056200640028a5511ae31aa002c40300c22bfc4fd8af1160210ec709800505ed0066158845902e601f4016841707860894255812b20b60ae423285e90c4216c42d78018882f105c15884a30cb210ec0eb8c788cb3142c6768e0d18f9105e158850b02e601f401684a30806018429f8aff160210ec2ae8417044a12ac58385c70bf218bc2e586590f0e1b6c3e68d9b0f9d105e2ae84a315fe10ec22c850b080601844ba84ab160e189c31785cb0cb21e1c3e486da856305cc6ea82b1094e29d446b8cb28563105c03e81731baa00b447082250562171c2538ce519d615746fd42b1894a0ac476e8a75048607b448248e182e6375428588e1094e29d46728ccf09ca00ac2ae8e0291c3129464344178946322213bc03307b2092420180611c260bdc36e82770d321a7c37b874b07c6105c6ad48dd8a16402246bc02b05ee27644eb489781a638ea005c4030015068e03381a28ff3048469a40cd823e03323dec0311e811d966aa8aa28eb709a43ad459d87ee405a16cc2cb0b39076616c81d88ec712f405740cd80d20332051c58301451c062fa905a8daf106c1ec87010dae130c37a8e091d5d1cfe2ee87ca8e6b00ac17b40fb88aa03ea257c02d154e020c2578bea8e1f1bfc34a89b317e91c26060866e895f1c24257870f183e30347fd8a3e8e1f1ef451a8e47180d1c2632f8bf91c8e28ca32dcc1b1c8e28ea257cc27183639846044083805a2b045668ac70ec627c2016caa7005a1c24257865b01051c263848c6b186e31c47238a508e13000c2ba8af715aa2bc44fb84c71c121bf433a84ab1caa31da32dc65b0ff2398452d465b842a092420187bd0dba29e2257c209000612bc32d87f9083628040fa8565098e235c0ea88dc895f2b5c20d84ae8cb71fe44fd44af95ae310447089f287c31b745454083948a))))) (q (q (q (ReplayFast.packedGroup 6 0x380471741af835e099e57e826714e906be0d782f7843a21543aa868f121a2a0a0d7c9fd005e3d440d7868115b21bdc70c885685b701f4210801905ee0b6c646807d084204dc24e807d02d21d3c215cbdf1abe28b216dcb03093a0b6a17bc07d026e0bdc10e842b08a204fc08187eb093a05a2228c909144910ae10e88550eaa1a3c4868a5a85ef01f424e81691c9e0bdc2158b0085ef01f40b48e4f05ee10ae2b5880c8843395c24e829c88171acc0be41dd8c0236d208dc11b0e260772201c7db10e610c443843f5901a200c13d880886af08fc3ad8834861f0edc7d342ad9a5e3dba133c21d1211085e0818e6c8033099c6b28267093a085c00c82ac85ef28046af8b1285b7280c6af8b14855b2b9c6af89f4853b01a4225812315e626bc756816f20220b8421080b516a612941ab426784ce31b410b8267136a2942133c2170032099c0438ae484cf021c130c9b513e9085e10b8c6a849703643514217810e085a124c56909e5085e00c8ae28387000c57640198032070c65c8217198229a46af849d198d085e00c81c31fca32e20e1c07d004a070c00c8a7b01b200ac125849d19dd070e00c845b14b9053651683cb17ad006600c814d053a294424e8d5f18dd053600c8033029a070c7f28a63007e03647ff86810106176437b81011a4a303a0e1c1c30ce6312a0e1c9b508363bcc523414d853a006600c8ba501d6295207cc3cb145103ae0818083805626c2037cd9300e1006600c806f00fa321c68f849d024d01be1e58a54805b000c647401994aa00fc0158ddb00d616ea005cd451f4d00163a98deb1a7d000e001802d0385000e00c800b000a14fc03e80031d1a03e40758261010631b41248ba7027e201c037816881d7085c20d814d01d603e40168a20829b03e410b800b029a2e8207cc01900060014040c07d00db3a746b28e8d05ee025408f8037019a16e43fb901101f1000e10b800b000a14fc03e806d04920204001854d04c2099c5d3849d02d22ea40a1880684cf01b403e808100060924016800b04ce383c29f826114ae129424e863914c2133c52c42678a7e01f4130824914ae294c091810f0fe10206187802d13e901be03784a11a8d01be422804589420f4a00cc019005a297200cc04500fa006422c806b1181006600c8045042e01b40168561049201bc16d8eb5149a1a7c11886c90b7901be09e813f0286289c7738a808033011410b806d0a1600b400284030836006403789a50e8614fc04082311446058463e4081806e01944998935143e293c66a8a49023e0254707845101660fd41fe4045842e01b42b0850b0492100c03e804508b2000c01988550e720874287854f0f72099c34984c911ba1dcc36484e70bb640343b3406f8876102a022c217005a002c03e8045000600cc0404045842e142c036802d0806106c00c804513de24bc498806e808b00b40368045042e106c005807d04920f6429f80950242383c1568719027a098435087f1108e117425088b310950ab601680450242085c20d89a5001601f400282490a7e0ab43fc826108721fc4205811113fd0ab601689f3055a293a037c03300dd0fd60bc851a861f3f9410b42f79d1a34a2162c0950eed0ab60888143055a3aa4162869d1a5e3a62162c40302860b1415642678e8a1d343a5868d0d963c3c76c8070842f00b452a40458e8627e449f8943043a01147d340eb827e18ac7538eb4817709842cf86c2810701ac03e88c080db002c528802d800a01b4016821680db01b401f8fff0d021bdc346802f0806036433f813f027a357c4da80eb0106002c03e82670176000a133c5d91e1625bc1088101021e12f46349003197a2abc5da40838106099c016c06d000a100c1248ffb005a3752133c0050106085e0058bf4810701b401f8fff0d021bdc346802f0806036433f813f027a357c4da80eb0016001404180bb81762bcc7738cbc817701b4075802f080603641874083805e01f40018f0b0f9604041088c0f1a560c5410b406d800a2fe420180d9010601b4709869d1a5e099c05d8e69046a12a406c86111f2e0fd2133c06d1c261a7c364808301b202ec25782490462099c68f82f7085631e2257c0bb00da384c34e8d2f01063e5c1188c78817701b406c80bb1875020e0418ae289533a3474e8135199e10ac5e343f59d1a3a745df42f7977e3e645e6426799ce3e6466740f9823e025407c8eb31381020e00580050056020c60382f7183d020e005807d080614fc06c88650e7501b60058c6a805b016436e400b87ea01b4133802d0106001403e8a55004a08a424e807d09520d2c093800a8953347c52c84298e4e28821fac06d14ae01b4016808307c33f9452a406d81060364016802b080601b4125867f027e0f8424e8ba887c301b4214802c80db020c06c802d0056100c25483cb1cde092c33f8681192604f434684511f5601b2133c02d0106099c01580d907c2092c1fa849d187d0fd6016826700fa13bc1f084af1c8e0fd2214c08301b200ac2018ff487c300b4133808300fa10a473983e0895f010c0528c8a895300ac1e580d91ccd116e1e58c9688530f2c61e43f587ea26b44638c8c87eb00b40418267183200ac63c8e871ee90f86016808304ce0f2c64342af81b20aba18bc06b0222166a158c71909422f8a14fc6e907f9099e52d802d0106099c52a8fe514ad) (q (ReplayFast.packedGroup 6 0x1f1c187c39107a23d2c17c888a85d31ec4256851107fa3fb422484690b3a3be4751813909d2199c2db80b50fee0c6403a40f980fa00040b484a501f22aac09d87ea857701f400081690032144479882e9095a1d8430f834b026e14d41198289117e1f1c1fe84690b3a13a426e82bb116a0dd43fb832085d301f400081690032144425286151c2e03e429a82331c6a1e441fe42e187f63b4a162c5111e3a32b43758ed285331444246849307fa1dfc769406197b601847f28bd084cf08e477c42658a2234dc1b78534824f000c0938bd884c316bc25884dc849708bc03d41dd97860ff207cc13f0286393c07c8bd282df0a4414a8255029d04e62f582871da5046e1f3840280eb2e64447400180ea000205dc2d505a205bc73e40018002000c05d811b19d22c141e58a7c8237000c06680e5136a3262072cfe5150d03360018b0f136a2812041c003010603346748cf1167e29f2066c003019a26d46af8cfe819b000c54785d5150d02ee24e807d02460a6400c87ad05c20216225806907fa35d44d54083800628145828d5f162d0206288806907fa115473a8095023e3a8c0414001800201d6040801880db12f469b400180da0064288806907fa10e473a80850226000405d8eb908b9000608981431d06000406689fa8003050c75483b700ea386c35680011d320392066c4b700ea1c42042c06d0032144403483fd089610e473a808515022c24671810f137d02160a180750d1602140878e831e1629d2042c9fd1abe2bf203ac4011a461c140428485048618b4769406d803201f40368074810727041ce892080eb01d400c851100d20ff42258e75010631f42568e17042202ec1a6845c817727fc4da8afe810701d400c851100d20ff42258e75010612b470b8211061e0982041c40101063aa447d847c810727e44da8af880eb0064288806907fa112c73a8083150231f45848ce300ea12b2041c0190a2201a41fe844b08a6115473a807d0286020c0908299017612b470b861504663ac421282570412200c40f839d092e40446f740bb8a223cc425c822d1456167477c85af1d7d020e5368d5f199d01d670b861504220ba475840198006006404180bb04ca01d406681391956000c08d8127945e26d45e740cd8006336c5e2824b14e501d609380bb023e0b140938037023e01d400c826707520994041800300fa0d5c066843908522a640ee8d0e8853000c4858bb7151e1ad438d435780062a1c0ee8cfe84cf02ec0418003190509966b28127824e006404180bb1bca000c4848a5e83bb03640a18fe91d02060a05dc133017504e60018c98824f000c0418aec8177020c09380bb0006056c00c813903ba09940758f6514f909960018be5145e0fcc7418be909422f820eec00316422af4502813f1d06099c0ee4139800604e20eecb1709422c920adc15b020e044455e415b92da2c3a09ccb0f150e077448440bb824235b409c89eb0242049c041801904d201f411e859f01761fbc6ee81111b2104e60908e0f012a01a4041801900fa04e4301871902b60f2406f878d0566099401d8d330a361bcc25981d284cb09a411e859f017620d41378814827301f4041801904d21fdc82e82650242049c00190110272215c20983571bba1e146c843578006201c3f8814302ee33fc58b82af151d04e6134823d0b3e04e440241dd9a0e0874587413982863282093c139024d053652f8d5f1941049e041801900fa049c24e8169094a000c05381370fd605341ab874f03ba2fa21abcb2503bb15b4406415397d2344c3938cf8829b2c840818be4824f0064134807d15e612940938da1093a202a093c49d01060064134807d026e112c75684a515e6000c09387ad2022202c2cf823d019e16ac0a9814d11e610cc47b4153914205361d88cae814f04fc0a18be0810700641348083029a011400c808302a6053425081dd1a52127403281c70c4e32c406c8d6d0fb6029c3fb8dd9067a320464282f78ada21e20eec0190106053425081dc82a70534041801904d201140a9814d010600642508cb11aca189c43e899910f215ac2b78a9a82a70534041815300310776658826906ad060609d8aab0fe5054e134875b047e054c2508cb082a712847ca414d8032054c0a68c9f19121db464e4153829a036404180190286357c7f4869b0d3a0d446978183075237b4668414d81060534640801902a62a3453d8f9b0286079c2154153810605346408019151a29ec0c08a02829b020c00c814d1f36288452c8a53027e079a0a6c0830032054c0a682f71f4e0edc63e81dd14ed0bde4ff890b13f1054e13485dd043627e20a6c07d14ae296452a89f512720a7421440838266006404182f708b611440a98459029a03ac2544153822209a40a98631136a2972228c11104d208740a983f3043a3f9422880eb094229fa0a9c09502421c643f7813d047a054c037445b81060bdc088845b095e29ec2ea8a8c895f26d47418cee89533f9453d445b81060bdc0888019043a01c41db845b09522f244da8a28895303ac7b28a7688b70bdc04180190222087403883b702421fec2b5845a88bb0f2c53b445b951626d467642f7810609861308ae285b708f43f74267820e329c3898bc0835f1c54580408380320b6c0d78267150a2c342f0808284cf099c17b8ae4835f06bc6808a85161a339c730803f18be) (ReplayFast.packedGroup 6 0x40404a83c31c1e1d947fc831909fd015e64680010956029c2e585690176001402b85f50bf2139482d841e817729d405d8fe11aa6358c6aa85ad04923d2452540bb94ea17e44a285690b9609a412887c51246189c2f28621010616bc6e98a4a814f0004134825119d627846798a7f087600140eb8c5b0106321202bc4ab00ad020e1e182251ca605ba030cae300ab0154251800080ab0184041802f0002015405384a701761a0482c8f2e81771a3437b87cb1c121732053c0a700da02cc37f8fd081671a546be802f0d2a1a243e58f2f1b82084444b8de4814f00bc000876d043a3dc46d985d9069a1a2c20980d31a4601b467d803b0f122d545ea405580fa0184041802500aa029c6278e471991029e02a807d004a00bc1ec80010ce631342538c4b083638241a6843b0dea1c5c28f82f480ab0004128807d004a01544e48cc7080204b43ac810b022a2eec20b8c8080ab000425380550dfe35247048cbe80ab00bc01f86950d121f2c39f8f0b1b8201541088101112d020e57580610002128c0368ae91a921bec6a1808315ca106c57387fd15dd020e255800080ff15f426f406d894e0002030ca5d13ea018410e875514b50186000809114a101160958f10800300040364011805634640fe8e76800300045fc801100ca0004022851107fa10e403080b300fe28cc5fa840d17d501160088001008a02cc20d8c0114662fd401f8e090df637fc6a18beb04622fdc300872517fa05845c98c4703d101fe28882351cd2409477c8101097a17d434b406180ca14441fe820f045e3aac69b8ef9002609841f685571a4e197424a4045810e00460008bf900c20044000804517f6106c3878d5a80c300045fc804500c2020c008800100fa01fc0538beb0836356c37f86950002391c4758a37045a02ec05ec5f51df1029e32d8bee81070004134825100fa020c05980a70a223cfc1148e391e6217d40638b930882000405e810b019a28e40158f66819b412c05d40c780d2014c72240bb8066106c46d872f017628f205ecac713e2106c54988db0e2e2b2c22080bb9cea2e4a059c01100022fea053cacf004a3082041c07d00022fe428e8025158501fe32f8acc80233594008406d8002000c601401180060004601849d00210186022807d0002080a008c07d00020114030806d147e307c61680111292303402c875080db01f4022800100c205a403f806d094a1ec4041802b014e302c61880a98b9615bc44a40a78802252479e880d0a02203a041c07d02d228f451a8a43129215bc406406d97261d84519806d183a31f4723810917e22e74735406d929209cc34c86f717f21d444b7821100d901fe000807f0106029c60e8c2f0eda302a053c02b080225241398f3d154a1a640fe86f7180e352468a4083947229047f18a3480ff00045c9807d004a28e460e8637184200ac2008d391e7a304c0f681f910d62fb2030c07d0176239414e404580022b0a011c06908960ff428884211a3d00660018a5e8003008c0008019000601f4022812700c23a340438a5f010633a46698cbb0752219403f4083936a000c661813f00062a1c66d80d91ea204141d4840a80c300040118045024e000c0308023008a0004001815b019a26fc0724045893a0112030cb0501d629f2022c0190002008c02280871d1a0184001814c80c3000c0538bcf197633c40f38cd2808b00040118003014e01f40b48083094a01143c8880d00c20a6c40940618c96191c4078fc9102101160a98b248047008c00c84a1093a1444000807d00c20194746808707fa071c78e80451a8e122476988750aae02a429a825d1c461fdc08d40a98f623b4c1218d471b2a3be45cc82351bd231dc0ea84db04ae416403f8a3080c3008c00c84a10a2201f405483f9089e1224245804f0aae13a43d880611a6e14d405e80230942127400080b2817b186c11682c48167388c05940618032008c25085110152122c2ab87b109d21234244844f089a0fe424e84791e62000421283e90166018430d82611d221652030c7b10a2201f477c822d1bd2156c3298c7700c204fc1fa40b382762aac3fa40a98046006424e8511000234f40548d370a6a02f4250849d0a223cc405982271c4608b41b282990f8d02f6132813a8153006469e8023094202f429980a900ba1e8c3ca826d0f360cdc3cb40a9803234f405e85af0a66008c25087b1093a14447988001018e04ec1b38bdd052a03e437380a90cc503e6208836d1c9a3e0c6bc40c7803234f405e85af004612843d88015093a11e42888f31000238f405982270dce0754711849b009e3d6c15c82e311c6031c3d28dab0f1e04fc2cb85cb00c102ce00a8e3d00420db405c80b30fee0d843e340bd8032008c25087b10042000477c80bd053201746f487910f461e943d387931c1604fc28086511f520ac205ecef909420054010849d0a223cc479f822d03aa04ec71e830f01661f1a011c019017a359425680010a2201941fe803700f238d429a865d0c1221d42ab8e3300460fa401340bd857601f40008169003203e43d8813907a6351c404887910f6050c7278637017a31f408784fb1cd504e62568511027214d471c861908ea11c45f98fec82731ec4256807d02d20ba423684751a7a3be479f839b00360a2409c877b190a1e641abc5b71d6e199c166858f085a3cda174c51105d2))) (q (ReplayFast.packedGroup 6 0x25aa18bc001169d0c3e0008a1485eb000450942e980022d42172c00116990b860008a0c858b000450542bd80022d2a15dc00116750ac600089ec853f0004550429d80022dca149c00116c90a460008b48851f00045c5428d80022dd2143c001167909ce0008b4084db00045c2426780022da2132c00116ad09760008b6084ab000459c424980022db2112c0011685088e0008b5e843700045c642038002285a0f4c00116fd079e0008b8683af000450741d5800228620e4c0011721071e0008b80838700045a241bf80022cda0dec00116c5065e0008a1c832b00045be4171800224b20b7c00112ed0586000897c82a700044b8414d800225e20a2c00112f5050e0fa8565050504fe09d8881111210d43ef413b8276221421987dc827710c421787e4827320d4335883e825b3b8c3488d2f1b7102c600e80130161049e29a828d0a71046e16c8f131bc60564256820519bd04260008b5c81f3184c1e940f18b1e15ec269878281d707cc49b40e5889e414a04dcd6b0135034628580d08137130c8354021854e008404d86e91d11038e034829e81b7142c1118d3081a3157c6fb40cd8c7e22641d18d9b1e12194a05dc917206502ce08a8590814f017c1ec8fad1c11027e06c85488107036477186911a5e37e2040cf971b32382203ec067112101d60258f631dfe1dbc0f1849707d501b61d883a90c09015e10d8cb680a72a5c53383f31505013e2b78f9e807f3c7c4d9402d80d6166c18b8bae8037247c2ba4019800634da00ace8d006e3a7411a8080802334dc6ca8ef8800b08a4029400384c23be2000c015005a006c00c802b007e00440028001000638243ac834d0dfe04543448dc11e5e034c0f6804f00ae01b47248c4480db000c002804f18e9015e3ba8d7f18d1013e00c801b005600b470486ff0d123cbc0f686f51a460d341088759022a0004251901918fa3fcc147402d800a000c0368c9880370014000800302522bb2008c01102520002008c01b00da005403e8003000a0094008807d000600140008025005a08747f1834d1a0500b63398251139600b46618c5100d202541a68ffd0bb900660028018805b2ef4661401b800a070a00ac0050059004654c8d07199a00fc7048dff0dfe02cc6334005800204a400880050002144425582e48023000425180050a22000425384ab009e046409581910326006c69b85350422241c80081dd0042005405b8011037e13f470583388023006c00285110002013c29a84ab1a6e064c71c80111dee3b4c14284fd09fe32a2026cb0b098e2b6200dc001009e064c0c481910256046400284ab094e006c02682891b2a099a026c001000a013c08c812b032206240c9801b0956129c26a804d0a6636542f185e50f3613fc63b404d800a0004027811902560e6c26984d5032206240c9801b0956144477c81c903760704026842501760ff2026c30d00763cc403e8ea1016e00840498ab100ae0b8c31a8074803712ac253826904a2013414481d51c6a365469e8ef90042006c00a8357016d01362888f3109aa08a479f85e302de155c1f38093009a0342027c005000212ac2538511009e0e440ca8083013e34dc29a887706ca03aa04fc51107223cc406d828903aa17ac06640838a22020c69b8535050e0e547694083832a12ac25380db01060a242f540998b621022027c0050a2201f4000804f0a6a0264255809f032e0e7474580e31da5027e002851100fa00040278535013212ac253818d013e0824053863d1dee0e7c538824d041201f43ce40a78002001404c809f031a01f40278001000a144429a8d371da60d6453884ab09fe082463b84fd07ea2f8c0a28d0c813f0014000818d0a2201f402785351a6e026425584a7007608cc4838e9b0f821b4c6b883e9014e027c80080b901ca0af42f140e5807602e40dc80f10a31036e01d84d511c60ae40e48ef91b2a089c72885e4809f026425584a70a223cc40278197073a036c14481d510be033643a855709d2033206dc511073a12ac2538f310076135476a88e3039206f477c80c71dee0b840b8404f813212ac2538511031a013c14481d501b618f418c8a711a4e38d42748d3d09ba008400a87fe81b7144476988750aae13a413084dd1df216dc7eb83750471013e0c680990956129c2888f31007612ec26a8ed50c66039431e80db0bc63be46f481c90376101c0278d170c6a015c3bd8c77066a1182072c4a700763b540c684bb0a223cc426a863309563b4c43a855707ce3f5c06d80e51b2a179407882270a3103c627f833481cb3be45cc81c9190a0cd419540db8466119204cc4ab094e144404c819701b634dc29a8e39045a0394075c88b1bc202d2072cd8d14d61c2c2f240db8956020c42f8e8b1e7e0a2204cc26904a2144479880db01ba02642ac8291052613ac1148f18810709a412884ab094e14447988ed310ea155c12a8d1709d2033411385b503aa165479f8083120d03366a5897f016902ee3bd88ba814f01a42f28d8d1d4620ca030c5110aae349c80740579e620ff455886d307d2009c3d9889a800b0004094800480ab106c46d40119aee0eea002c0010946018402a806d1916323402b8a55000200fc008802b000a094465a8cb313c6312421d8bb303ae04640784057800212ac02b8a7919ea33b46728cf7007e00ac21d85f913c6075c7b38bcb19a2) (q (ReplayFast.packedGroup 6 0xf32204c409094e1bfc52b869511d510262558e25094e2a5c4368a5687f329844368a5881ef00540808dbd02963c4c046848f003a36bc07b43cd930e296a1e1c14b011a123c6d78e4a878300d45028401094e295c18ccf6906310cfe14d8898832f065c54b85651539041e1d88a60819b03342518a3314a200d424e8a57067e2804503856f0b960ec408383c10785041e01a829f0946041c51943c3921e3ea4464433f802a033424e8a57094628cc528811114c20ec40cb833e87831c3443c433f9cbe21e20cbc5670ade2a520b4c43b06310336530801514a205a451983b1019a100454a80670ade065a066ca5102d228cc1d880150ace03340338197853621e438683d306ca205a066c2dd019905a600a81d700ce129c14d804b0ede3c4c0c7807507fa271c1658531118902a66d98a54801704440058462802b29440b484a10f6202a400a81698a22294401a816914aa065c19f829f14020ff425584a71e06012c3d88a0713fa2234044856f0b96106c492818f122a02644894319806636f4763419794aa12ac3d880a900ce129c781804b111a1dbc789818f09fe2a247b28a3081530754054819682d328cc0b4833314aa3f9412dc4a514ad05a60b487b10516019c519851114a200d402584ad04b623943b88fed089211b418c8a21130a23bc2308b990206281a0b4ca330a2229440ea83c1095a065c80a856f02d10f0611d84a507c20c3a1dcc06707f90ede465808514410cce01a89f4820f00d40808107158a27ba0abc15702ba0e5c0464035806a021c5284169840605a42f8880c806b0ccc03c803514890cce0948d6502663e6c52b8a5d146609a41998cb107a6189c6528a610ada2442199ca331442128452c81410e2a295201ac035034a059201acd651f36295401a8a5700ca2884086877c83670b640d941d983fa3f7470441b380ce012c0d9876e837f000414f84a3067206fc01fce21007d06fe19c8001053e128c0ed81bf1fca0aea0dfc33900020a7c25181d9037e3ef437f86951dc609520dfcfe5037d076611484590672000414f802b09460edc1f186ff0d2a3b8c20481d9105e39ac72183330d06031c15c89bd13d5076619c803b045207621dbc03b04520ce425e81d98a6e267c4538eeb1b6e000414f845909460edc20481d91e2a1d6406f884d13d6262a1dbc0011fca0a7a1c8c03308f5068682c81a086b30c041a38326812f163c04b8f92862f169c31042dd832e080c3178400858b31dc14e862f04910ac62348fdb11d9016e02d8f0a8533019c4dd405b80b61a3a148cfed088d03fe1fb8f130296007404680ff072e1eda118c2311d7634da147cf032072022c098c4ab078204ac68b82b3026202d405882271aae22cc7e2428985ba011c494423b80020ac20afc485090e10e421388ec824b057c4e881251cb602320b2c133006e021c11d41058c760594082423582022b144c542319d620a2a117c39f11190196032822f0a2a179429a822f00f20a22047cfc306420e64047422f9aca02020f4ce951aad0206746808103d2021c63441e980f214445298c7f0462320a0f3cef10c8204161cf808c81030004032807907fa02042be858f0772114c08284dd0a6a241c2558e1c826b012c3524105825e08dc29c861509590206032800107fa0204082822f1d560b6400985370e5639643b741058002012c504876e810300047c7806507fa3e6c22b801589460a643b74001810200540328511000211140844001810200046b281e6810300040828e8d010e04a463e8249044a080c04081e8820b128c12a807906720054032851107fa10e408281131d960b92082ce8d06ad005618b829280030ce4000801502523594139401580020a3c00a8d65061d00567468291026a08d40b98015020a0b12148cee9021104d67468135046b35941ac4135810e099411a8135021108d67468173002a08d423c8169010e0a44162cd6507f10a461d48173028222bc1e688ad03e60b92147c3171aca0a3a000c31700023a3409483b70522044c1c88400800300040948015058a00bc7468287188e2e3a000c0010722075a000c1731d1a0054000439188763b2218bc087062d0cfe0328067053d0c5e66e8265046a075c12e82318aca16fa107c429041e069419f808704c9083e214841f04620f0c18b820f05d240ac1c8420f862e08c41e18429083e083c133902b07290c5e11883c30852107c18b820f1f0e099c63481130ed10c5e18b82319f36075c11883390852107c000842b20520e72215c4290102107a118c23105c90c5e043831687870f0c10782e0885304a412a44219036352220fcd6502110cfe20f833f05d20b846a481fd1fb90cfe20f851d07ae0cfc13481f50412208a20fc1c71d9a310220bc57d1e45003e09080b4801b003c006902e8823130c6a4856b1ad1103610e826481e308cc078900309e213546e540f98a7a03e447a4001800213e2205c0011179102600087aa86670004199433f80020cfa201c001166910060008a1a87f700045c443f980022cba0a3c001028d0fae0008b8287d300045b843d180022d1a1e5c00116d50f0e0008a10877700044b943b780022dea1cec00116550e6e0008b2c872b0004594439180022c9a1b6c00116650d9e0008b3086c300045b7435980022dda1abc00116b10ce60008b5a866f00044b4432b8002) (ReplayFast.packedGroup 6 0xa4c0188053053e002c01a821d0a16158468c86930d160cdc3a085270d2234bc34783510e961b2401587b90bee17fc33e85770e061c8c39487810e6601841238245033a01f4015805f022201c4362828309a207ec1ec86b901aa0104384817c80e309bc038407d80a6015e02b825480e30ebc35c806f81aa3e72030c5610a160a041c1827e80af128c1114053806a0a4c018829f0a16015c0054035801600c414f8293037a00d4029826504ba0ce41ff843b014e14242b281fd07fe10ec0158e0910ba0d3437e86f50dfe17d410886750e0a1a2429d8ded097a140c283854708fd015e1ff843b014e0ce2029c1bd00a608b4149803507fe10ec0058031053e00ac19c80a71dde2172029c03500620a7c005802b06ae04545c78338806b06f401a822300620a7c00584a3037e070c1b084a1055e0ec40e4403580620a7c0058269081606fc11140318526000410781bc802b07f46f686c700ad002e0eb80f1006200d400a800b00de048411f8143066624ec0068a33022203fc054805300e220dc3488d2f00fa2a34640843b00c20ea454d8185086a04e203ec143066600c4005893b001a28cc08880ff00e21a446a18035002a01bc090823f01a220f42b5810680df002c04a80a900fa387c05c82a100dd01f60a183330062002c49d800d1466044407f8015006a01f2037c00b015224ec037815d02b2050c1998031001a28cc088809501fe019c00a80351bc601246ab81e500fb00ec16d406f812a02240468e070026011c15183971c3e01f2006c3c31dae052c08c854b2071002e49d814300a617bc1998dbd01fe00c400a8a5914a22974510800b001a28cc00a8a5d02860ccc07f84ab14c217e44c08a54801b0fcc0a08f21071a17cc7be806f0d161c7c690800d01ce0aac21884828017005452e8053028617bc19980ff0c0204740058a32823b0ccc0a18dbd002a2974191811d14be00c401a823f1272014c52c80d101fe3c0c81c808b1ab20b340af84ab14c2189c1fc835f06b2291425e899682bf005452e803114a215ac52d411d8666050c07f805f14aa0e4408e80728287295c068ca5501a200c452880a902861294530856d0666129c519805314b203fc4658f3914421a4c80a88570e8214244e78a448287050c2538a32828702a41d2833301fe143451080710d2234bc078805314b238b4529411d87b2014c01886930d161d048178a651a3a31f2083c52900a6005454189991dea2a2a054c333015203fe01880151b5a297207dc39901ea05aa07cc5790a59014e01a89f5006203446d6805281ef04443724053893a12840298a550eaa0342029c0d1094628cc018805281e300c452840a9882602a2068c01514b9033631783ff00ce012c3b78eff027a090c0af872101a102ae2a18320806300d44fa80151b3e297200cc14f0529005601a8015146627d400c8a57022203da00cc0cd006203c452f82290156006425285c7085103de01a89f514aa00cc00c8b8f14b103c652a8015146600d44fa80f114c2006452c80f714ae10ec528806114a604441d880311e3e232c3488a211a5e3e444f540f7803229640788a61002a28cc528803513ea24ec49c83b714a903c612d8015146600d41f089f4819b0f340eb40ab83ae02ac2f680c78a2a0ee2055c01903ce075a030c5fd0432002a00cc03513ea127452a8a57002a3f94519401583ae047400c803513ea128c2f7845914aa005423b80331d8d006600a814b0232055c70340158946005401a801913fe080c527894f12a6019c1198a5501e22a0415c841b0e5e28a40a58f1301f638fc4008f048033129c00c4031802a291200cca55002a0064526843b006a27cc18c82e0803329541198019006214441e68f311a6e08ec0b8830f018e05a2018c4ab0032186c2518d9b006201840eb819714ae012c78980890ba206240c782711b7a0cca030c4ab094629441288f331eb6174c47482dd03aa0e2420040318956298200cc2330a7214540eb804b01fe02240478189031e0dda00ac0150942006200ac031002a29440d2820914be296c0fa8565104d00c600c821f034a075c1e68a5300370b6430a822d09720f1414b89a70a2a082c1848e10803300d44fa81d7003214fc018801b0366294200dc0310946006c00c8a57046a28cc10a80ab1b0100c600d84ad0036295c018804b14aa3c4c6de85ef1d8d006600d821f034a033452880f71466128c52a8019079a295c547843b0781006617a8401045a3be400c806081ef033452880310036087c20482f5061e10041168ef90bea0e140888ef51256080c73a8a20819b00c400d8269042a00542008a57152a0334039868f0df22954263896e819b044407b8a328037129400d40ab8d261b240838142803706ac52881d7079a065c0d28209094e087c01a80cd01f202ac00d8035140e1dac50040ab843e06ac05581a50412294410a88cf03ea25541a540ab834a082401a89f91efe02ac46740f9946600d429e861f13f2365c6a380f88357075c1e6821f094a12741a2841f085629bc6428c7d0c5e158c1c487571ac606aa215c41f03ae127425283cd068a0efc6a9842994b22984317838914b5107e0eb83cd043e255c4638a72843f075c10f8a548287050c52d440994be0f367c78014843f0ccc10f8409079a128c545804b1e263b044c3440988120f36519810f043e)))) (q (q (ReplayFast.packedGroup 6 0xee421c80ef092e03cc12583ed0e56161c27085370a6a00140138211050a17d4332802900e2025c04e80a5021e13f458540a58016314c0598cd6813b0444089885d15f1025e2a980a480e3002c5fd809700e22174609409790ba2b1a026c00100ee171402584a502ae01f40a58159027a00c47c782d907ee36dc1f68add019610b41de8db10152093c0438001001215f428984dd0202012c16c8f8f1b6e0fb4213851503ce002c0528097013a02b405380bd15fa2b240268b0f15f6036445188ab0a8222a205ec0bd182a306c5cd8bee817b002c05e8c530167008c66740a78016029c09680b2817b0cf4298832c81671b0457140a9800201f401882290235029e0058a9317f22e3c5fe40a58016029464a80a9014e106c60f40a988362c02053c12d001502965ff80a516161d2467240a5825a2c046fa8b1280fb1dbc000401b80023e3c00d8e7b052e18541e285c3029d01de000825302ba0232038c11500df00ac4804069840231545bc8c5e80cf00e403b40618fc61f6c13d87d280bb0494000405181b20ab2027c8f10ae62baa020cf89000100d66008ba3158500c60e28000804b012c000400980ce0002003cfed0a69000612e83390012129c0058025001200c400387610a224054000829f04aa008c0288e6b097a38e417240318016001c288901500020a7c01984a50fda00c415d8287057a01640274031800e000414f80d900a2351c35b400980120a4c19c81090062095420d800700020a7c0198511094601a401a85f510b900d600385110002049c14f4031800e000414f841b1ab61bec6a1811101ee119c10880bc804b002414940239cfe3ef2004c0090a7e00c2004c4a70a7e001c020800b094a00242b1856518ed002629f800900460aec02e82c5067d008e0fe825501b21f8c82e8d71104d001e01a806f000e009420540078672009401a806f00c2002c3e5868f06a201c403e802303863ffc003849d0066086c6a6836c80fb129c01a407180de00241498071094e00cc1ec822507a226cc02c83ff0a1615843458db30f720d6c20985f516a62e4a038c00900de002c0b980d90a92086c6208da71a160db2037cd65053d00d603e8108804b01f401a833900de0fec1398129053e0094038406f806a129c12a403582e601f401a833900de0a7c01283cb07d2085c1ca8023081a0e2c14e406f806a01f40438d65079500d6005826900fa3714340868d014a0fac01a829f00de3ce201ac07d006902966e286810dee1a3468c8d49053e35940ca407d8672029412e800b00fa0a7c09482551a921bfc34480871b8a0992052c25d001601f414f8129010e0fa41e881d907d501f619c802500fa10340058e71067101f61f5841b00de36ca034c439087611041fe806906cd01c67f183ca80df10340de40418002010414f4061843a06f202fce151c4d015e5cc877b1119014e4c5875880a3040c087839c8083002c1498009008209a4205805102de03642528ca30b96158c46387e318fa1fdc7a58d55075a243a028c26908160364252873104da05846d38403028a0212020c2250cbe129439882bc806b35941fd400980121274084403182120026020800b00620a7c004805300ae00d402883ba8013014c11184a304aa0a4c0058009008200c414f802b1c361a446a1868f06a2044402f803500a6015c028875f0a3a0ba40a9828d025a0abc6e18b97070207b40ff806f05de0dfc1cd405f801600c414f803500a6015c13380519a92010c37f82490d2a128c77182ba8083014c020821b09420722020c03500620a7c020840d0086071a020c293006a157c2fc850b001600c436f829e80130a4c01a8031053e1ef4018829f006a0a4c0528053006a002c018829f00560a4c0388e1b0d261d040a6800901b613040a680710056386c3488d430d1e0d44088812d1b862e5c15780b318ca0e040f781f7008210fc20a4009801600c414f805300ae01c401a8293055e0a7c2858221005601c470d86930e82014435e800905860b040f78199076616940d64009853e01c40888009070204b2028c5ff099614aa004c02b1c361a44697868f06a21a4c35e811104420184004805103ee0ecc37786ed0d7605fc060805f0bee10fc7b3405f80be386c34583dd0222088403e841d1e4d01f6110805f07e210f4337819b034e1c8c2ff8e0480e3086c25181c28013002403781f705ce06b2037c6d50765018617880d511a5015e14980350a1600c414f800b0056346410e85610f6a1ee4349868f0bf21d0436486bd06a2149c05480571d4a1ea47d081f304fe091c1dd8061035a002402880d91a321a4c36485611f4207cc347835100560144178821d04fe091c28586bd0f5202a43dc85f90f6a0ed437780d70d75018601582e700c201bc33c406185ce02fc1da4057806a0a4c2b08031053e0874285800b1a321a4c3a085270656015c25f833880af00c4029829f00160184157805680c300c414f80350016346434582930a16029c21e8053043a15843da86931a420cdc36480a90d1e0d4401587b900fa04441d383af00c209bc038867700de1aec35580d1000e039c370831101d2051a073c1110259034621e83db0056017c33784051e4d018610e85611a321a4c364850b0e82149c3a5802b0f7217fc71b80610e52134420c874880c31cb46e48060815309140f8827e814f) (q (ReplayFast.packedGroup 6 0x4260028c10820f001412f40ff800a2e7a07dc00507a503de00283d481e300141e740e9800a32fa06ec005047d036e002823881af001463540d5800a31c2068c005041903360028206818f001410440c1800a313a05fc005189902f60028c4a815b001462840278012009a046c08d0001022604480008153355c00040a782960002052c1510001026e0028ade812f001457b4091800a2fd2043c00507a632c40c04063800200140314083842a2052034c00520b20684664406383a20fbc494405f800200141444053800201240f08d568097001416582d707a901160048001109e08bc04640438002001411840199a6e14441b28534800f08f4002c00500023e3c0d94005800e000416c80191f1e001403b4007808609a4128800100120b6400c8005094e12ac04d8f8f009623a47c08eff0ede01d416683c7000e06341fe83ed0a261454718842d0afa13742e88ecf016a18947318057015e32a2021c00104d2094416c80191f1e001411480771bce23a2014c0dd008900660218019000209a412882d90136027406e81548033010c25380010086026c029826904a223a40148019012201ac61985c505b2001409888fd04823e043f74053808612ac02f82b500a5017e000826904a223a2029c03b078e08141868d530eca22dc4a04043803200a40218053094a321c5fc8001000a006402984a5005a020c00540538002001400c80530052017c016876f027a2fe400c800b0056018a02fc0430031014e01480190086000400480050016014c5e88b9301b212745e48f8f0ede2f3c14d88f9153d014e00090410052014c24e8019001600ac035873d0149014e029800b003200ac39e805e80c7036435f405f80023e3c61140538886142c02980691849014e00580190056017a014cc8d0002021c002805317ae12945f3826903b600a40548be513060b64005804b11d23bfc3b7806302c62e4c7e383e50c5e03643f44087800200a4029826903b6012c2e288e902c6025c2528c29010e33f204bc063000200a413481db11d23004043c019010e002a031c001005209a40ed88e91dfe02a40258f3b05b21dbc81083ed0bce15ec2eb85c507ca058c0058c2f1a221c7468440298002014c00c80050016018c04b8c290bc2036401440978002018c002849d00de1dba043c0d91b4d018e47f8053800a006402980630002128c22c826903b6002c00c802b000a260c5ef809b171e0b641a9813111d1018e7b2801880bf040c02f40198152021c0318aeb000206cc00082d9000a006425380778002012c3b78eff0ee2001c0678d1a8033000416c800504d2012c2e2876f1dfe3cec0038f1707da033c71890210eba1dc41e3857d09563e042e880770452006203bc001000a033c3b8818d0956163c2be82d904d23c5c79d9021078e137476780b5120e1e7c02b8096800f00243958db7000e01ca031c063013601da051ceff0001026e742800080ef018c253851d00ee0b3400080a9094600140258d5700ea01cc05383b880ef000428e8063015209a412884a305b200140aa85810b06161422b8076812f02bc58f40638002018c04380050ede04f405980a3010e018c05480ad0016025c04d8ae5010e17e45774097815202b4051808700c62c1c04b8afc8147128405140b3959a2ae40d78b0a815b018c043800500162af45688b0f0882056c7648b0480c7018c24e808715cd028e0438ae700c70004004808705b2001423c804b1f1e1dbc3b8806f019e346c271872b1b6e13b42bd85d7014612941fe843900c62c74582834f1649018e0008eff048600141ff80cd163e2afc583855d00c60f6436c40a38002001423c876f00961dc40678f8f1a3601cc77f40978bf2021c005809b15c501de28d83b880e700042f384b503c60ee2038c1f9104501be1668e8e80d30004285804b0c5e157c3a34029a082413c0bf400f8566003a002c001006202a4025800515ba161c1f64005800200140238031012e02a477f876f0b8a012c7b484a500ee0b641de82e3015a0fb42f38fb50af616240f3802906120d1c142866d077201c43144029800201a4025876f1dfe00140238031012e02a405683ed1f6a3da409e82d90b8a0ef403b82e30e56179c2c484a502f20a541dc80f309c2357401480ef0422079c2bd800b00e617d43328629045601bc6438bf902222b8a037c06f0aa62c02039c66d05fe0c2c05a4069810e0004025876f1dfe00140238031012e02a405683ed1f6a3da416c85c5077a01dc171872b0bce129414a83b901e613846ae802901f603bc21c82110146090415983750bea21740348c97008640c42858b0e80df01cc3488d2f00de30740968ce280df01bc6dc8c1a80df10ec03740ad8002011c2e28005006210b41f3857d0b1e029c07140a5814a30ba04bc09701533e3c00040a78002012c6e783ec814b2b2c0218c1c808f00040238159011102762e28000812f00043b78001012e052c0ac8031000a0b642569015135e2d4c00d85e91dbe10b204bc00102b20b640188e310002006c0bc84ed10dd006e00090151b6e21ba002c00100ee0b647c7803100fa05640a5804d000a006c2569015077e402c72b85131b6e0afc437407181de03ec1b8404d800211540634005800201f40a58031000a347c25640058002002403e814b027a00c47c782d9094a012c2e28eff009a) (ReplayFast.packedGroup 6 0x1a643480d680ab37b4001404d80461cda023c46f0131008e0fe8002803700941f64019860203da007c03b071d000e001800f01f201f2007c01b004600640018047004a0564051807d009a033c0b580cf085a01fc2c7858b0afa3db4213813d018e179c02a80af0b5a37cc2eb83051ba2003c05a81610c520c7406d832680ab035c1ec812d023204940748c550a16106c1ff87c313cd013600181348037008c00c8003004a0564051807d093a12940af804d07da07ac7da85e7003605c42bd81b30ba2065402b404d819e125c2168dc7021d008e00c8003004a0564051807d008601dc01184a50392112c076900b026a074c0658db08087028c03e80250922239c0f240238032011c06b804300aa013405f8023023901560218019008e035c05e80230221013600c800300fa04f406b841b1c121bd437d87050e0e04d42138481086e0ffc0844043803201f409e80d7005e049c09280e9171e039c0898065012d00660018047004a0564051807d01ae00bc251816f094e00642558073018e01d407680c9021e17d429780af024a01540744019804a05bc2518003008e035c1ec80190232078409681250086045200cc04701ae01a4026801880d3129c012816f0946000c02380d707b201a40fc81ad02c60f7c05680ff0087411c37a4019808e035c1eb80c7094e01f4052802502de128c00180a3005e0f8c37e86750032172428284e307da10b42be84ab0ba1006603980ae8007011c012800300fa0fb424b816901aa078c067842d00fe031c057802500060fb40f1807d019e10b4023849702d2006403f80c700e200940f1807d00060fb4067842d0afa174425288d10b5a3db402380d7005e02fc05e8f43171d006602680d68007011c06381e3014601f404e825109d2154400180c1000e036c0458eed0282010c00c836b0f6212b40db818d0619022e00180470182001c04580250126036c051855509d201f426e8533084a16dc2d480ef07920d8c05a40ef8cda2e640af40c98956063c0a140c18146154408784e9008e078c06484dd084a16dc0608dd11c690306023802509d213742d48003018214cc11b80a30aa2078c0ac807d094e4054252815f1e9e015a064c0c101461544274809d04a23bb40a085f50236028c2a8810f0872035c017885c8183011c0b2400381461544023800302ca0302001c0030a6d030602380d707ae05fc41d80d707ae031c09680c100d21b8a026cc5503560302023c047004a0564051807d01e603bc24e84a70392032403b804d2016074c18d813501fa1d7203bc07d1cca01da064c04701de129c28888e5019103be023807d004a056404e80ef01ea022c0b481e3095a05bc0a5818d03be352a07ac07d01ea03e6248813481df128407a80470956027412884bb02d21444064860f01dd03d601d81b881df011c04e8251097603ba079c047004a0564051807d013a094407684a1095619947af803b02aa0524077c1690a223bb406484d50dd103b618987b101c70b2c0a9404781f2022c0128159014601f412881e3008e0fdc2a883ed2042033c0658e31085a105c01d82b51c3e02dc0c480ed0f1a23e47498cd903a1011e07c807d014602740128251021e125c1f68555008e12ac253814b031e057c0ea87650c4e2e62023c0f90146009403e810f092e0fb42aa8f3703c6027412880c90896011c0ae80e301ea114c07980ef095a173c15b806703ba0d0479541dd84a219b4305816101ba0ca2064c10f03c600940ac807d00de0324252817102be03dc0ee40c98872032406b802f03cd032603e80250366032447c803b0b71079e06b81011d8e046a0f1c1e303cb01f4246810e83c7028c03e80250aa212441f641d3894a11d40af80fb00ad050e02b815e81f302840a9819f00fa04d424b802502b2028c0cc810f01f2078c01d806303a60ae406e40a182a60b2c03e8135092e00940ac80a30332017c04e80670072043c0a180f90142359c0f1c4b309ad03960728104829f122c249814f0119051e317814683c3035c6208d41025907761898056815704f403e409382d2075a027c0ab06e900d600e809303650016002804e801b001401a400180020014006400980120a420edc00503d2000209ac005026a00020ecc0090a8502ae00480aa82af055c0004105820a00020ebc005125200020eac28f000107460028b94811f023c00041c980120ac2072c00901c901d603a80008177001405d41c780120c7a0e2c00903b9070e0048444837f00141d541a3834600020a4c005029200020dec009053506e60008005053106de81c800083671dc400041af800a351a0d6c005135106ae00284cc834f001431841a1800a26420cec0051231066e00481b8833300146ce4197800a245a0cac00511dd06160048e4482ff00142cf417d800a21da0bcc393000105c60048fec82df3c4c0004169851600020b1c00504ad05860028c6882bf001463b415d84b20002062c0c50001056e76b800082b33cec0004155801241520a9c005138e00020a8c0091345053e00485a2829b00147d4414b9f0200020a3c7470001051600485e4828700240f2414180123902045c08b000104e65628000826300240db404980920002096c0051991049e0028c0c824b0014662411d800a302a08dc00518d904660028cca822b00145dc4111800a3022087c00907f9))) (q (q (ReplayFast.packedGroup 6 0x1ec0458e5d0006129405b81a503e6031c04140b7811602143f780a11062116419182eb05521b44354811701c202dc1bd861d01860df441f84731171030e253849d00de01f205bc4a700ea0c1441f8433086a20e441b849d1eda01f2050c0d90015022e3ea80858012000202cc0591585015e12180a280131294004808b0646019457780a1010a002c253808b064601940048ac301b2190c24e80571ac6000c030805f1e0d02860428643094e0c1403a4085894e022c19180650012002c56180d90c86187c04281950182190c24e80450fd21f9432287e6810b190c045861f173212740de80578c86022c30f87b100ad0026042800b016e190c006808b0c3e127402280a10a2205a477c8eed0f623cc400480d520b217ea050c08500be127432184a70116187c05040b781ae021432184a70116187c3f6849d0a22017c050c0cf00960322042c4a7016e02142528c90810b1294005808517623d343488d2f020636ec05040859386003404240a1893a328a045c49d01a6030c25281af02e603ec045851d08b20c4c02b8045001e21ec43c887f10fa20742cc80a11fa9034e0618173059a0b2c067c0250366112c04940c38116030c06784a7093a129402280fb1092328a067c08b1dda129c68f849d004a076a061c0c3094e129407d84790116032202bc05717320e841cf808c819301140128b9901521ec405f83128187129c05bc4a51809022e24e846b021e0614298808a815b012478283ef05f60342045c4a71a6e14dc30c84750116017c01281b303ae0b7c4ad40a18bb613da01bcf9b006e068a04dc073009a016404d408181863c1a03ac17901ed00660bc801880e7129c033c00b010212ac0b980030252019c02680231cc201d420d8759015a0404085803d0eca05bc03985cb176101d603a807f804a05ba03ac0030046128c2558045001a01d42e5856f00e617043d88fe10626358c6a982cb059201fc630900518b901d62558c9a80e712ac2518829004a031c029800f060e024c039807511120284212813a810300140408c970016106c0b98001013502862888d371dda08cc48381c48103020404fc00300150206040841b02e60274005804d043a026a04ec51d0009026e6d9804c810314740b9800b0102001402640818016000c68c868f0df2352464a407f9a2e3de2039c49700f9019e02680030066019c2558045004a01f40b78073094e340c68287b1119901ce3ac810b1755019e03384ab0ace32a2033c4ab008a32748028ca8809b00cc0018ac3094e12ac012816f02b2028c03e804d0a7e0f6403980750036043c7b680bf0332142418980671c12106c37a8ae900461eec46c8e9f136d019e5848b0b156a2c442b28443028d013602684a715c90136576802502de056403e809d08b200bc02684ab0a2205a43d88439031e217476385f50a6a3be402b8e3504660cd2026c459005e00345738b8f009a2aec08681d519010136006851d08b22ba403f81d515c100ce2518033158500e671089b28067128c00180591b6612746ef400d8016003425384a505a2127416382d501ee15fc1be82a10066265402b847508e200e2019c00d094e129416882c705aa037c07b825101b2003c030400d801601340198101116216342bf82c700ce0034040809b094612ac0c88add06fa04fa04dc2c705aa037c3ee80d9131a1d244ac400d8546218c1508853064a0cc44388887032619a40064067800a0134019810100ce258c3a489dc80cf0944458804d110615b400580330202019c017874912be25945c784a112c1019e12888b1009a220c2b6800b006604044ae89d313be00ac13b84a113a9013600582a5054e013401d8025004d013645882c705aa0a84153804d01be02dc0098037011204f4033841b12ba039c4c6406784a2257c4ce809f1325013616382d3019a00cc12884a3025204ac56e804d12be26740f9854908622082026c4a3083625744ea899b139a21b425589de806722c42c682d3058e164c150804d094604a40ad8ed5016a115c009803b0016034c0498089019a062c0198067083627944af86731339019e12888830192207a026c8b1058e0b54150803981be02d2019c25112ba15244cd400f80a60342006c2c705a203da002cd6502ca04a405081e31ade019c01c8025011202a408f80350366009c0cd80cf0186006c7a98551044e37c40874001842233740268001001608740014001809a069c0028c97001638247f286ff001a1a5478689b900022eb2002c00b009a000c00284a700b1001602689b9034e00cc002817f042204dc18a86ff0d2a1a247a68fff175a00f4007404d95d6026c0d3800502fe03a4572804d001503a624e8137057200ec203800b005e006c2718ae90ad6130c0118502809b00140bf81a7005e084407483150df6350c15c803b083603b42038ae70876117c291801b09c6013457440ed834e00142518041001a3c9455640e9834e0014080813702422b943be8aac81cb076404740d58382031a065c05303ad032613d887081830c0c06f40bf85960b2408340638332018a05ec0250261021e0b9808680af190c02b4015802a000a041c0830005016e02d8002815f16fc00140ad9c5e000a052c7a1000502562108002806b025401a409981ca06f204bc0231b85022e0ab81c680ff104400140779b0a035a038cebd01ad) (ReplayFast.packedGroup 6 0x15c052401180220064004800d00ce324200cc4ab00230064191801d00222b0a00ecbf90016027c004803917f500660058bf717f20064004801d17f5006600c84a117f9007621d802f1d920d0c42e4019801200340178c2b095a00cc02e841b188e1b345c94017808e02e200ac2d705920342009c00917f500460328004801b002c321800d000200441088ef9002600540018019000600340088013002a084400b8cdd003e0ec40498878803305e40258019020e09aa00bc0090c86003400984ad002b00240338001002a04bc0388c3a802700440068211002614f40004013801a0844008864300023be426a8051003a005c00981cb015202240eb80bf0042012c0cb818702de013a010c64306fa13fa00ec64300a200442e9800f06022e6200bc011001a08440008ef900be190c00b81d7003a37343ab802102f20be40b380f11b1601d2010c64300a213fa00bc009001a0844000864309a6135402482df0596067c054802706fa0734010802d00ce190c006800100a200441088ef91ade0ae400b8055017601dc0df8860805b135432182cb06fa0144008804b173100a669b80ad03ad007e02c80908023010c03d8009001a019c0948011002b01a461d401180fe0024321800d0252004425182110002183400a8089011e062400f818508ae063c207815106e1007e00682110002005405481591a6e00ec03140158c86003409480110422007c009801d1f1600a400740118012019c1088627120605146c68d950022073c78280ca801b00b4006864302f205f400a81790326063c0d080b1011100b601680150946190c0228b99001200542518643008a00b403380d71ac6010444e882b04f621f2020c6430946011444e86550c8e21fa018c00501b900b63218fc9002a190c251808309fd0056004800d0c86016c016806b00f6005401881450c4a169c27f403180f6190c00a800b00062e6444e8d63012609ec32a882a805b002402d8643005a12b4018800b0012190c0018181010e00cc0ce402d80b6003403d8041001602140468099005a000c1d88878805b00240198ac315262e4c60d8efd005a237a04cc0030ada024c1d880331841024e321887d0c8e005443f408d801a016c042807b0c8600545cc831304660b2c1858fe1011a02242468092811b007400981b0810b0024321836f06d602140ba8da3016a02c41658227008e024c18b40858c8601ec00a84fe81073efc745808c80b7016c03dc0090c8612b2035c2370009016e0048643001a053400c80fb06ca01d4182805b0ae204e4099800b0bf6008c2cb405b80ea0c0c0bc817d029a016c00480b1016a02a40448227093204142aa801a80b700242564055801223f457e8ab3021a2be2006c055001a210a02ac64300a3011400ac14f0131003641e86470c96193c420883f1f9a20d2004c07b013e12942538009010a06bc07d80511aca003458d82f7163d003603d800b094a021406c8015035e00340808da91e15014603d800b002a0034080805101b2016a028c07b0016027c2528015001a040400480d900aa359404a868500a22c8a00ac00d026e01ec00580d900d6035c0048c8d1aca2be41d48015160101ae03d800b001a0404004806b0106021426c8f8d0d1e0d4404b8cf4810b04dc0064083801a04dc006812301ae002c68c86911a5e1a3c1a8807b0202353c04b8cf719a22f2c716849f19d901ee2538bf9094e002460084a7001201ec0028ac280f7002c0018fe3094e2ffa027c0e506f10036006807b094e031406f83070182002c00180090002227c41a400d80f6129c06280df05fa0b2416780c11aca0024041800709e200ec042800d093a00d405c400d801a108c28b810f202a11bc0274085894e031407180de8107359400480dc80f7020c00580d900f6129c0048d65000e0374042853f13d60ae4058849d03b502160048d6500f6037400384a7158608446d280091aca01ec06e8007001a129c611898f057236242788f2b0846145c0e18034810701ec0048083028a02143eb836b0b66129431140858fa2129c042832306761f6c25280fa810b020c042807b0136129c7e487e501420d943ed80b7186a195c3f140b78016008c3e980c703821f8427d87e2814332142e58c168137129c00580090c2e32046098095182d020e3e8807b0fce127404d87d706921294253800b008a1fa405087db010603ea050c5db08b20b9c32486ce813712743f380850fa201ec2538459094a026c191834301f61f6a04dc0450eae1fa43f286450bb61664642860706ba1de43ed86f105e63bea042c07b0016000c2538459094a026c191849d008a1fa404187db076202843f385db010a0d543ab87d90fca16641314085894a127402287e9010a0286253807b094a026c1b58471016902163f385db0016000c253807b0136020c3ed83af07620c8c22c86cf0fad020e1918003003201d4182835d06ca1f4c3f287d70fce008c0f9816c80f7002c00184a7001201ec04180850faa13646f2804d094a026e07d81af0fb50216041800b094e000c03d80091cba379404288310fde028425280fb106a0cec6408c130eaa305a042c4a50016129c001807b001239746f280a101f612743ab8835008a20fc421864d184a10d404d4083810a020c15980b7102a014c15c80cc816f0ae4005808ba0b2000a041c00b094e)) (q (ReplayFast.packedGroup 5 0x34000851d001e002400980d9003d003e0018001003200ca006c09d000300040078011001a005c03c806500063e5c3588351012e370c0f98c40802f003400880d915c6382437d86ff1a5e1a240038fff027a00f4044400d802200340268ac309560052006c01700f2003425584a1006d0036094800c802f01cc03c806500062fac00b807d03e6084c70484a1027a2ffc37a8bfd036a348421d832f1f36177a006c00d1849001e0038182803b003467b401b801a30d200bc00d180900560068b068013002458540138012013457e401180ae0024008807317f6004c00480030046416403c8b0a8027001c0018dc30d0e1b2413e821119ba00245724011801a002406b8afd19d6019403c84ab0146022c62b8c1b0486370c36380ea801f0024000800f190e0044039801280230024015800300220054340809719290056004868d0dee3ce41f1821118f612f47ae4011801a002464d400f8006003c01f8007001e0abc5fc400f80120034255806700fa04f40538cf717a2008c3df40018002003c6468db30836002464b400f800a00240038b0d1606013406c8e0900fa1bec09e8d2f0305001e0058007005a004400183a90036005c004805302e6031c00780151ade0b3c17d83071b0600742508029006a02f200ec009044e320400088d51ae6148200bc01102e600b400380030752005a00dc01102e600b40038003075200e40178017801200c403284a101b600d4012803b033602240dc802702d214440dd8e97002e14d2003c01b0016031c001801102e60e8c01c802f000e01040104007801a006c00580c70746000c12680af20b20c8c0168007003a0bb427a84fd104a09841c340078016006c06380030266001c0058003003641640638011075e0c8c016851d0c2a20ac33085a11fa620b433d85db0ef201b2020c2b306d211840bb817b07ea3f2c03040218042000a01cc00304ea09e4413402f913e000a003c001000e227a010c81904f6216200ec003105209ec44a401b801200440b98133003a002c72e802d004a022409e801b13d602cc01187d3001e1284037401b804a02240548011057200ec0168173074603140408fcb017e12840d9812110ae101c00d85510aaa043c023866c803b002c1d1802d004204cc017803900390086012802080730044771868f06a200ac073813d1fce0222017c0111fca004401780011e721a3c1a88dc30012008c64a403380123252010c2b90c2a21440908020805f00b430a83a3046621440d48f5c805b003400881af02662bbc004800d193600347f28c90804303941b9401f80122bf404a8b0c803b00240018afd19ca339c00cc21d0ad6) (ReplayFast.packedGroup 2 0x16000c000851d000a0034003800f00120004561885b183d003e00384ab001d0036003800f0002006400684ab1585003e000851d001e0064002804d0029003e00d80730039001e00080070d5e1a3468c86b106a21bdc28e80050012382404b8b00800f036405580068013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24212 : (runProg 6 (evenMask 217) (s24212,get4 s24212 0) p24212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h74 h85 h99 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u98 := (R u104 (R u100 (R u99 Z1845 99) 100) 104)
  have u116 := (R u104 (R u100 (R u99 Z1850 99) 100) 104)
  have u68 := (R u104 (R u100 (R u99 Z1851 99) 100) 104)
  have good : Claims4 f s24212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4767 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1011,(R (R Z6727 u68 68) u116 116),Z1011,Z1011⟩,⟨(R u37 Z1973 37),(R (R Z7420 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3178⟩,⟨⟨(R Z322 u8 8),(R (R Z4868 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1225 u8 8),(R Z6869 u68 68),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2404 u48 48),(R (R Z7585 u21 21) u85 85),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3352⟩,⟨⟨Z671,Z5595,Z671,Z671⟩,⟨(R u91 Z1425 91),(R (R Z6997 u98 98) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2665,(R Z7837 u116 116),Z2665,Z2665⟩,Z3661⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z6269,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u27 Z1559 27),(R (R Z7133 u98 98) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2935 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4791 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R (R Z6766 u21 21) u68 68) u85 85),Z1114,Z1114⟩,⟨(R u74 Z2150 74),(R Z7450 u98 98),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3205⟩,⟨⟨(R u74 Z491 74),Z4955,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6888 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u112 (R u104 Z2469 104) 112),(R (R Z7625 u21 21) u85 85),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,Z3390⟩,⟨⟨(R u74 Z703 74),(R Z5863 u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1499 u85 85),Z7034,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2764,Z3754⟩,⟨⟨(R u65 Z866 65),(R Z6387 u116 116),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),(R (R Z7320 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2953 57),(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4811 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1146 u85 85),(R Z6790 u68 68),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z2285 37),(R (R (R Z7497 u21 21) u85 85) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3263⟩,⟨⟨(R u27 Z524 27),(R Z5144 u120 120),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1364 27),Z6932,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2548,Z7675,Z2548,Z2548⟩,Z3539⟩,⟨⟨Z728,(R Z5986 u68 68),Z728,Z728⟩,⟨Z1515,Z7076,Z1515,Z1515⟩,Z2811,Z3816⟩,⟨⟨Z922,(R (R Z6445 u21 21) u85 85),Z922,Z922⟩,⟨Z1644,Z7347,Z1644,Z1644⟩,(R u121 (R u91 Z3029 91) 121),Z4546⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4838 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1197 u85 85),(R (R (R Z6817 u21 21) u68 68) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2351 u38 38) u48 48),Z7555,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,(R u112 Z3296 112)⟩,⟨⟨Z618,(R Z5408 u120 120),Z618,Z618⟩,⟨(R u91 Z1392 91),(R (R Z6960 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7727 u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3591⟩,⟨⟨Z766,Z6082,Z766,Z766⟩,⟨Z1539,(R (R (R Z7103 u21 21) u85 85) u116 116),Z1539,Z1539⟩,Z2863,Z3858⟩,⟨⟨(R u91 Z967 91),(R Z6568 u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7390,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u57 Z3118 57),(R (R Z4745 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4773 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1038 u68 68) u116 116),(R Z6732 u68 68),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u121 Z2096 121),Z7428,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3186⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4880 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1232,(R Z6873 u68 68),Z1232,Z1232⟩,⟨(R u112 Z2409 112),(R (R (R Z7592 u21 21) u85 85) u98 98),(R u112 Z2409 112),(R u112 Z2409 112)⟩,Z3359⟩,⟨⟨Z679,(R Z5649 u120 120),Z679,Z679⟩,⟨(R u91 Z1429 91),Z7022,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2700,(R Z7843 u116 116),Z2700,Z2700⟩,Z3668⟩,⟨⟨(R u112 Z807 112),(R (R Z6300 u21 21) u85 85),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R u27 Z1566 27),Z7160,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2939 121),Z3890⟩⟩,⟨⟨⟨Z35,(R (R Z4796 u8 8) u72 72),Z35,Z35⟩,⟨Z1134,(R Z6774 u68 68),Z1134,Z1134⟩,⟨(R u99 Z2207 99),Z7476,(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3209⟩,⟨⟨(R u74 Z498 74),Z5042,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1328 u10 10),Z6898,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2477 112),(R (R (R Z7629 u21 21) u85 85) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3456⟩,⟨⟨(R u74 Z708 74),Z5872,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1503,Z7056,Z1503,Z1503⟩,(R Z2777 u38 38),Z3775⟩,⟨⟨Z896,(R (R Z6406 u21 21) u85 85),Z896,Z896⟩,⟨Z1620,(R (R Z7327 u21 21) u85 85),Z1620,Z1620⟩,(R u121 Z2974 121),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,(R Z6795 u68 68),Z1158,Z1158⟩,⟨(R u101 Z2310 101),(R Z7502 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3268⟩,⟨⟨(R u91 Z550 91),(R Z5187 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z6940,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2558,(R Z7682 u116 116),Z2558,Z2558⟩,Z3550⟩,⟨⟨Z751,(R Z6006 u68 68),Z751,Z751⟩,⟨Z1519,Z7080,Z1519,Z1519⟩,Z2828,Z3823⟩,⟨⟨Z927,Z6484,Z927,Z927⟩,⟨Z1650,(R Z7357 u98 98),Z1650,Z1650⟩,Z3052,(R Z4715 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1201,(R Z6826 u68 68),Z1201,Z1201⟩,⟨(R u112 Z2356 112),(R (R Z7567 u21 21) u85 85),(R u112 Z2356 112),(R u112 Z2356 112)⟩,(R u112 Z3306 112)⟩,⟨⟨Z643,Z5431,Z643,Z643⟩,⟨(R u27 Z1396 27),(R (R (R Z6967 u21 21) u85 85) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u99 Z2632 99),(R Z7757 u98 98),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3613⟩,⟨⟨Z772,(R (R Z6117 u21 21) u85 85),Z772,Z772⟩,⟨Z1543,(R Z7108 u98 98),Z1543,Z1543⟩,Z2870,Z3862⟩,⟨⟨(R u91 Z979 91),Z6677,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u100 (R u99 Z1801 99) 100),Z7397,(R u100 (R u99 Z1801 99) 100),(R u100 (R u99 Z1801 99) 100)⟩,(R u121 Z3138 121),(R (R Z4750 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4782 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z6736 u68 68),Z1095,Z1095⟩,⟨(R Z2112 u97 97),Z7432,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3197⟩,⟨⟨Z406,(R (R Z4892 u8 8) u72 72),Z406,Z406⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6877 u68 68),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u112 Z2415 112),(R (R (R Z7596 u21 21) u85 85) u98 98),(R u112 Z2415 112),(R u112 Z2415 112)⟩,Z3376⟩,⟨⟨Z686,(R Z5748 u120 120),Z686,Z686⟩,⟨(R Z1469 u21 21),Z7026,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2729 101),Z7847,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3742⟩,⟨⟨(R u112 Z816 112),Z6325,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u91 Z1584 91),(R Z7169 u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2943 121),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4800 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,(R Z6778 u68 68),Z1138,Z1138⟩,⟨(R u44 Z2227 44),Z7482,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3233⟩,⟨⟨(R u74 Z506 74),Z5089,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1344,Z6921,Z1344,Z1344⟩,⟨(R u121 Z2516 121),(R Z7633 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3471⟩,⟨⟨Z713,(R Z5967 u68 68),Z713,Z713⟩,⟨Z1507,Z7063,Z1507,Z1507⟩,Z2788,Z3787⟩,⟨⟨Z907,(R (R Z6430 u21 21) u85 85),Z907,Z907⟩,⟨Z1626,(R (R Z7331 u21 21) u85 85),Z1626,Z1626⟩,(R u121 Z2978 121),Z4178⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4827 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1181,(R (R (R Z6806 u21 21) u68 68) u85 85),Z1181,Z1181⟩,⟨(R u101 Z2317 101),Z7510,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3275⟩,⟨⟨Z560,Z5364,Z560,Z560⟩,⟨(R u91 Z1383 91),Z6944,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2565,(R (R Z7693 u98 98) u116 116),Z2565,Z2565⟩,Z3569⟩,⟨⟨Z755,(R Z6011 u68 68),Z755,Z755⟩,⟨Z1528,(R Z7085 u98 98),Z1528,Z1528⟩,Z2845,Z3828⟩,⟨⟨Z932,(R Z6517 u116 116),Z932,Z932⟩,⟨Z1655,(R Z7361 u98 98),Z1655,Z1655⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4850 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1208,(R Z6836 u68 68),Z1208,Z1208⟩,⟨(R u112 Z2367 112),(R (R (R Z7574 u21 21) u85 85) u116 116),(R u112 Z2367 112),(R u112 Z2367 112)⟩,Z3321⟩,⟨⟨Z656,Z5452,Z656,Z656⟩,⟨(R u27 Z1400 27),(R Z6972 u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2649,(R Z7761 u98 98),Z2649,Z2649⟩,Z3619⟩,⟨⟨Z776,(R Z6129 u98 98),Z776,Z776⟩,⟨Z1547,Z7115,Z1547,Z1547⟩,(R Z2882 u40 40),Z3873⟩,⟨⟨Z995,(R Z6716 u68 68),Z995,Z995⟩,⟨(R u37 Z1882 37),Z7406,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z3149 121),(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4786 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,(R (R Z6744 u68 68) u116 116),Z1109,Z1109⟩,⟨Z2122,Z7441,Z2122,Z2122⟩,Z3201⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6881 u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2427,(R (R Z7621 u21 21) u85 85),Z2427,Z2427⟩,Z3384⟩,⟨⟨(R u74 Z698 74),Z5854,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1494 u85 85),Z7030,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u101 Z2740 101),Z3747⟩,⟨⟨(R u1 Z833 1),(R (R Z6350 u21 21) u85 85),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1591 91),(R Z7303 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2947 57),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4805 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u85 85),(R (R Z6783 u68 68) u98 98),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2276,(R (R Z7490 u21 21) u85 85),Z2276,Z2276⟩,Z3258⟩,⟨⟨(R u74 Z510 74),Z5116,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u74 Z1350 74),(R Z6928 u116 116),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u121 Z2532 121),(R Z7649 u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3479⟩,⟨⟨Z717,(R (R (R Z5978 u21 21) u68 68) u85 85),Z717,Z717⟩,⟨Z1511,(R (R Z7069 u21 21) u85 85),Z1511,Z1511⟩,(R (R Z2803 u102 102) u120 120),Z3810⟩,⟨⟨Z914,(R (R Z6440 u21 21) u85 85),Z914,Z914⟩,⟨Z1636,(R Z7339 u116 116),Z1636,Z1636⟩,(R u121 Z2982 121),Z4250⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z4834 u8 8) u72 72) u120 120),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1193,(R (R (R Z6813 u21 21) u68 68) u85 85),Z1193,Z1193⟩,⟨Z2329,(R Z7526 u98 98),Z2329,Z2329⟩,(R Z3285 u48 48)⟩,⟨⟨(R u44 Z583 44),Z5387,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),Z6953,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2589 u116 116),Z7720,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3575⟩,⟨⟨Z761,Z6042,Z761,Z761⟩,⟨Z1535,(R (R Z7096 u21 21) u85 85),Z1535,Z1535⟩,(R (R Z2855 u103 103) u120 120),Z3835⟩,⟨⟨(R u27 Z938 27),(R (R Z6555 u98 98) u116 116),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7386,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z4855 u8 8) u72 72) u120 120),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1216,(R (R (R Z6844 u68 68) u98 98) u116 116),Z1216,Z1216⟩,⟨Z2382,(R (R (R Z7578 u21 21) u85 85) u98 98),Z2382,Z2382⟩,Z3331⟩,⟨⟨Z666,Z5462,Z666,Z666⟩,⟨(R u91 Z1421 91),(R Z6982 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2656,(R Z7768 u98 98),Z2656,Z2656⟩,Z3635⟩,⟨⟨Z783,(R Z6153 u116 116),Z783,Z783⟩,⟨Z1551,(R Z7124 u116 116),Z1551,Z1551⟩,(R u121 Z2931 121),Z3879⟩,⟨⟨Z1005,(R Z6720 u68 68),Z1005,Z1005⟩,⟨(R u101 Z1902 101),(R (R (R Z7413 u21 21) u85 85) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3172,(R (R Z4762 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4768 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,(R Z6728 u68 68),Z1016,Z1016⟩,⟨(R u37 Z1974 37),(R (R Z7421 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3179⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4872 u8 8) u72 72) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1227 u8 8),(R (R Z6870 u68 68) u116 116),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2405 u48 48),(R (R Z7586 u21 21) u85 85),(R Z2405 u48 48),(R Z2405 u48 48)⟩,Z3353⟩,⟨⟨Z673,Z5596,Z673,Z673⟩,⟨(R u91 Z1426 91),(R Z6998 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2670 u36 36),(R Z7838 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3663⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z6284,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u27 Z1560 27),(R Z7134 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2936 121),Z3884⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4793 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R Z6768 u68 68),Z1115,Z1115⟩,⟨(R u74 Z2162 74),(R Z7451 u98 98),(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3206⟩,⟨⟨(R u74 Z495 74),(R Z4987 u120 120),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6891 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 (R u104 Z2470 104) 112),(R (R Z7626 u21 21) u85 85),(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,Z3441⟩,⟨⟨(R u74 Z704 74),(R Z5869 u120 120),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1500,Z7035,Z1500,Z1500⟩,Z2768,Z3756⟩,⟨⟨(R Z878 u85 85),(R (R Z6401 u21 21) u85 85),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,(R (R Z7321 u21 21) u85 85),Z1606,Z1606⟩,(R u57 Z2955 57),(R (R (R Z4034 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4812 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R Z6792 u68 68),Z1148,Z1148⟩,⟨(R u37 Z2291 37),(R (R Z7498 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3264⟩,⟨⟨(R u91 Z544 91),Z5145,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1371 27),(R (R Z6933 u21 21) u85 85),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2553,Z7676,Z2553,Z2553⟩,Z3545⟩,⟨⟨Z733,(R Z5987 u68 68),Z733,Z733⟩,⟨Z1516,Z7077,Z1516,Z1516⟩,Z2813,Z3817⟩,⟨⟨Z924,(R (R Z6448 u21 21) u85 85),Z924,Z924⟩,⟨Z1646,Z7350,Z1646,Z1646⟩,(R u121 (R u91 Z3038 91) 121),Z4597⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4840 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1198 u85 85),(R Z6823 u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2353 u38 38) u48 48),Z7556,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,(R u112 Z3300 112)⟩,⟨⟨Z621,Z5409,Z621,Z621⟩,⟨(R u91 Z1393 91),(R (R (R Z6961 u21 21) u85 85) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2594,(R Z7754 u98 98),Z2594,Z2594⟩,Z3596⟩,⟨⟨Z768,Z6090,Z768,Z768⟩,⟨Z1540,(R (R Z7104 u21 21) u85 85),Z1540,Z1540⟩,Z2864,Z3859⟩,⟨⟨(R u91 Z971 91),Z6654,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7394 u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z3132 121),(R (R (R Z4747 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4778 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1039 u68 68) u116 116),(R Z6733 u68 68),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u121 Z2102 121),Z7429,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3188⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4881 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1238,(R (R Z6874 u68 68) u116 116),Z1238,Z1238⟩,⟨(R u112 Z2411 112),(R (R (R (R Z7593 u21 21) u85 85) u98 98) u116 116),(R u112 Z2411 112),(R u112 Z2411 112)⟩,Z3372⟩,⟨⟨Z680,Z5661,Z680,Z680⟩,⟨(R u91 Z1430 91),(R Z7023 u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2703 37),(R Z7844 u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3670⟩,⟨⟨Z809,Z6305,Z809,Z809⟩,⟨(R u27 Z1570 27),Z7161,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2940 121),Z3891⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4797 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,(R (R Z6775 u68 68) u116 116),Z1135,Z1135⟩,⟨(R u99 Z2214 99),Z7478,(R u99 Z2214 99),(R u99 Z2214 99)⟩,Z3210⟩,⟨⟨(R u74 Z499 74),Z5046,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1329,Z6917,Z1329,Z1329⟩,⟨(R u112 (R u104 Z2481 104) 112),(R (R Z7630 u21 21) u85 85),(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,Z3463⟩,⟨⟨(R u74 Z709 74),(R (R Z5902 u21 21) u85 85),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1504,Z7057,Z1504,Z1504⟩,(R Z2778 u38 38),Z3780⟩,⟨⟨Z898,(R (R (R Z6410 u21 21) u85 85) u98 98),Z898,Z898⟩,⟨Z1621,(R (R (R Z7328 u21 21) u85 85) u116 116),Z1621,Z1621⟩,(R u121 Z2975 121),Z4154⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4824 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1167,(R (R Z6796 u68 68) u98 98),Z1167,Z1167⟩,⟨(R u101 Z2311 101),Z7506,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3269⟩,⟨⟨(R u91 Z554 91),(R Z5189 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z6941,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2559,(R Z7683 u116 116),Z2559,Z2559⟩,Z3551⟩,⟨⟨Z752,(R Z6007 u68 68),Z752,Z752⟩,⟨Z1521,Z7081,Z1521,Z1521⟩,Z2829,Z3824⟩,⟨⟨Z929,Z6488,Z929,Z929⟩,⟨Z1652,(R (R Z7358 u98 98) u116 116),Z1652,Z1652⟩,(R u44 Z3069 44),Z4722⟩⟩,⟨⟨⟨Z247,(R (R Z4846 u8 8) u72 72),Z247,Z247⟩,⟨Z1202,(R (R Z6829 u68 68) u98 98),Z1202,Z1202⟩,⟨(R u112 Z2358 112),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u112 Z2358 112),(R u112 Z2358 112)⟩,(R u112 Z3309 112)⟩,⟨⟨Z644,Z5432,Z644,Z644⟩,⟨(R u27 Z1397 27),(R (R Z6968 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u99 Z2639 99),(R Z7758 u98 98),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3614⟩,⟨⟨Z773,(R (R Z6119 u21 21) u85 85),Z773,Z773⟩,⟨Z1544,Z7112,Z1544,Z1544⟩,Z2872,Z3864⟩,⟨⟨(R u91 Z980 91),(R Z6697 u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u99 Z1811 99),(R (R Z7398 u21 21) u85 85),(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R u121 Z3142 121),(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4783 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1106,(R Z6737 u68 68),Z1106,Z1106⟩,⟨Z2117,(R Z7434 u98 98),Z2117,Z2117⟩,Z3198⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4896 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6878 u68 68) u116 116),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u112 Z2418 112),(R (R Z7618 u21 21) u85 85),(R u112 Z2418 112),(R u112 Z2418 112)⟩,Z3378⟩,⟨⟨Z687,Z5750,Z687,Z687⟩,⟨Z1470,(R Z7027 u116 116),Z1470,Z1470⟩,⟨(R u101 Z2732 101),Z7848,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3743⟩,⟨⟨(R u112 Z819 112),Z6326,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u91 Z1585 91),(R (R Z7294 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2944 121),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4801 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,(R (R (R Z6780 u21 21) u68 68) u85 85),Z1139,Z1139⟩,⟨(R u44 Z2233 44),(R Z7483 u116 116),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3234⟩,⟨⟨(R u74 Z507 74),Z5090,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u74 Z1345 74),(R Z6922 u98 98),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u121 Z2519 121),(R Z7646 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3472⟩,⟨⟨(R u74 Z714 74),(R Z5974 u68 68),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1508,(R Z7064 u116 116),Z1508,Z1508⟩,Z2797,Z3789⟩,⟨⟨Z908,(R (R (R Z6433 u21 21) u85 85) u116 116),Z908,Z908⟩,⟨Z1628,(R Z7333 u98 98),Z1628,Z1628⟩,(R u121 Z2979 121),Z4186⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4829 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1182,(R (R (R Z6807 u21 21) u68 68) u85 85),Z1182,Z1182⟩,⟨(R u101 Z2320 101),Z7516,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3277⟩,⟨⟨Z565,Z5365,Z565,Z565⟩,⟨(R u91 Z1384 91),(R (R Z6946 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2574,(R Z7695 u98 98),Z2574,Z2574⟩,Z3570⟩,⟨⟨Z758,(R Z6012 u68 68),Z758,Z758⟩,⟨Z1530,(R Z7091 u116 116),Z1530,Z1530⟩,Z2847,Z3829⟩,⟨⟨Z933,(R Z6546 u98 98),Z933,Z933⟩,⟨Z1656,Z7383,Z1656,Z1656⟩,(R Z3100 u116 116),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4851 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1210,(R Z6837 u68 68),Z1210,Z1210⟩,⟨(R u112 Z2368 112),(R (R Z7575 u21 21) u85 85),(R u112 Z2368 112),(R u112 Z2368 112)⟩,Z3322⟩,⟨⟨Z657,Z5456,Z657,Z657⟩,⟨(R u27 Z1401 27),Z6976,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2651,(R Z7762 u98 98),Z2651,Z2651⟩,Z3620⟩,⟨⟨Z777,(R Z6131 u98 98),Z777,Z777⟩,⟨Z1548,Z7116,Z1548,Z1548⟩,(R Z2884 u40 40),Z3874⟩,⟨⟨Z1001,(R Z6717 u68 68),Z1001,Z1001⟩,⟨(R u37 Z1885 37),(R Z7407 u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z3150 121),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4787 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1110,(R Z6746 u68 68),Z1110,Z1110⟩,⟨(R u44 Z2128 44),(R Z7447 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3202⟩,⟨⟨(R u65 Z450 65),(R (R Z4901 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6882 u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2434 u103 103),(R (R Z7622 u21 21) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3385⟩,⟨⟨Z700,(R Z5857 u120 120),Z700,Z700⟩,⟨(R Z1495 u85 85),(R Z7031 u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2748 u85 85),Z3749⟩,⟨⟨(R u1 Z840 1),(R Z6362 u98 98),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1592 91),Z7304,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2948 57),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4807 u8 8) u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1143 u85 85),(R Z6787 u68 68),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z2278 37),(R (R (R Z7491 u21 21) u85 85) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3259⟩,⟨⟨(R u74 Z511 74),Z5125,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1352 74),Z6929,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2537 u97 97),(R Z7650 u98 98),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3483⟩,⟨⟨Z721,(R (R (R Z5980 u21 21) u68 68) u85 85),Z721,Z721⟩,⟨Z1512,Z7070,Z1512,Z1512⟩,(R Z2804 u102 102),Z3811⟩,⟨⟨Z916,(R (R Z6441 u21 21) u85 85),Z916,Z916⟩,⟨Z1640,Z7340,Z1640,Z1640⟩,(R u57 (R u27 Z3003 27) 57),Z4277⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4835 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1194,(R (R (R (R Z6814 u21 21) u68 68) u85 85) u116 116),Z1194,Z1194⟩,⟨Z2336,(R Z7530 u98 98),Z2336,Z2336⟩,(R Z3289 u48 48)⟩,⟨⟨(R u74 Z592 74),Z5403,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1389 91),(R Z6955 u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2590 u98 98) u116 116),Z7721,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3577⟩,⟨⟨Z763,(R (R Z6050 u21 21) u85 85),Z763,Z763⟩,⟨Z1536,(R (R (R Z7097 u21 21) u85 85) u98 98),Z1536,Z1536⟩,(R (R Z2856 u103 103) u120 120),Z3837⟩,⟨⟨(R u27 Z941 27),(R (R Z6556 u98 98) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7387,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 Z3106 57),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4856 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1219,(R (R Z6845 u68 68) u98 98),Z1219,Z1219⟩,⟨Z2398,(R (R Z7582 u21 21) u85 85),Z2398,Z2398⟩,Z3339⟩,⟨⟨Z668,Z5587,Z668,Z668⟩,⟨(R u91 Z1422 91),Z6986,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2658,(R Z7833 u116 116),Z2658,Z2658⟩,Z3637⟩,⟨⟨Z789,Z6166,Z789,Z789⟩,⟨Z1552,Z7126,Z1552,Z1552⟩,(R u121 Z2932 121),Z3880⟩,⟨⟨Z1006,(R (R Z6721 u68 68) u98 98),Z1006,Z1006⟩,⟨(R u101 Z1903 101),(R (R Z7417 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3173,(R (R (R Z4764 u8 8) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4769 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1026,(R Z6729 u68 68),Z1026,Z1026⟩,⟨(R u57 Z2074 57),(R (R Z7422 u21 21) u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3180⟩,⟨⟨(R Z324 u8 8),(R (R Z4873 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1228,(R Z6871 u68 68),Z1228,Z1228⟩,⟨(R Z2406 u48 48),(R (R Z7587 u21 21) u85 85),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3355⟩,⟨⟨Z674,Z5606,Z674,Z674⟩,⟨(R u91 Z1427 91),(R Z6999 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2671 u36 36),(R Z7839 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3665⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R Z6297 u21 21) u85 85),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u27 Z1564 27),(R Z7136 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2937 121),Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4794 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,(R (R Z6769 u68 68) u98 98),Z1132,Z1132⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7452 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3207⟩,⟨⟨(R u74 Z496 74),(R Z4998 u120 120),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6896,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R (R (R Z7627 u21 21) u85 85) u116 116),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,Z3443⟩,⟨⟨Z705,(R Z5870 u120 120),Z705,Z705⟩,⟨Z1501,Z7036,Z1501,Z1501⟩,(R Z2774 u38 38),Z3757⟩,⟨⟨Z883,(R (R Z6402 u21 21) u85 85),Z883,Z883⟩,⟨Z1609,(R (R (R Z7322 u21 21) u85 85) u98 98),Z1609,Z1609⟩,(R u57 Z2956 57),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4815 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1155,(R (R (R Z6793 u21 21) u68 68) u85 85),Z1155,Z1155⟩,⟨(R u101 Z2304 101),(R (R Z7499 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3265⟩,⟨⟨(R u91 Z546 91),Z5146,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z6935,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2554,(R Z7678 u116 116),Z2554,Z2554⟩,Z3546⟩,⟨⟨Z739,(R (R Z5992 u68 68) u98 98),Z739,Z739⟩,⟨Z1517,(R Z7078 u116 116),Z1517,Z1517⟩,Z2815,Z3820⟩,⟨⟨Z925,(R Z6456 u98 98),Z925,Z925⟩,⟨Z1647,Z7351,Z1647,Z1647⟩,(R u121 (R u91 Z3040 91) 121),(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4843 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1199,(R Z6824 u68 68),Z1199,Z1199⟩,⟨(R Z2354 u38 38),(R Z7562 u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u112 Z3302 112)⟩,⟨⟨Z640,(R Z5412 u120 120),Z640,Z640⟩,⟨Z1394,(R (R Z6965 u21 21) u85 85),Z1394,Z1394⟩,⟨Z2616,(R (R Z7755 u98 98) u116 116),Z2616,Z2616⟩,Z3602⟩,⟨⟨Z770,Z6098,Z770,Z770⟩,⟨Z1541,(R (R Z7105 u21 21) u85 85),Z1541,Z1541⟩,Z2866,Z3860⟩,⟨⟨(R u91 Z973 91),Z6662,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z7395,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z3136 121),(R (R Z4748 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1040 u68 68) u116 116),(R Z6734 u68 68),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u121 Z2106 121),(R Z7430 u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3193⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4890 u8 8) u72 72) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1248 u72 72),(R Z6875 u68 68),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u112 Z2412 112),(R (R (R Z7594 u21 21) u85 85) u98 98),(R u112 Z2412 112),(R u112 Z2412 112)⟩,Z3373⟩,⟨⟨Z681,(R Z5739 u120 120),Z681,Z681⟩,⟨Z1446,Z7024,Z1446,Z1446⟩,⟨(R u37 Z2712 37),(R Z7845 u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3726⟩,⟨⟨(R u112 Z810 112),(R Z6310 u98 98),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u27 Z1572 27),(R Z7163 u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2941 121),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4798 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1136,(R Z6776 u68 68),Z1136,Z1136⟩,⟨(R Z2219 u108 108),(R Z7479 u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3211⟩,⟨⟨(R u74 Z502 74),Z5057,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1330 u10 10),(R (R Z6919 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 (R Z2484 u108 108) 112),(R (R Z7631 u21 21) u85 85),(R u112 (R Z2484 u108 108) 112),(R u112 (R Z2484 u108 108) 112)⟩,Z3469⟩,⟨⟨(R u74 Z710 74),(R Z5958 u68 68),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1505,(R Z7058 u98 98),Z1505,Z1505⟩,(R Z2779 u38 38),Z3784⟩,⟨⟨Z904,(R (R (R Z6412 u21 21) u85 85) u98 98),Z904,Z904⟩,⟨Z1622,(R (R Z7329 u21 21) u85 85),Z1622,Z1622⟩,(R u121 Z2976 121),Z4158⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4825 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1173,(R Z6800 u68 68),Z1173,Z1173⟩,⟨(R u101 Z2313 101),Z7507,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3271⟩,⟨⟨(R u91 Z555 91),Z5321,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R Z6942 u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2560,Z7685,Z2560,Z2560⟩,Z3564⟩,⟨⟨Z753,(R Z6009 u68 68),Z753,Z753⟩,⟨Z1522,(R (R Z7082 u21 21) u85 85),Z1522,Z1522⟩,Z2830,Z3825⟩,⟨⟨Z930,(R Z6494 u98 98),Z930,Z930⟩,⟨Z1653,(R Z7359 u98 98),Z1653,Z1653⟩,Z3074,Z4723⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4847 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1205,(R Z6833 u68 68),Z1205,Z1205⟩,⟨(R u112 Z2359 112),(R (R Z7572 u21 21) u85 85),(R u112 Z2359 112),(R u112 Z2359 112)⟩,(R Z3312 u120 120)⟩,⟨⟨Z647,Z5441,Z647,Z647⟩,⟨(R u27 Z1398 27),(R (R Z6969 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2642 u116 116),(R (R Z7759 u98 98) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3615⟩,⟨⟨Z774,(R (R Z6120 u21 21) u85 85),Z774,Z774⟩,⟨Z1545,Z7113,Z1545,Z1545⟩,Z2874,Z3866⟩,⟨⟨Z989,(R Z6713 u68 68),Z989,Z989⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z7401 u98 98),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,(R u121 Z3143 121),(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4784 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R Z6742 u68 68),Z1107,Z1107⟩,⟨(R u44 Z2118 44),Z7438,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3199⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6879 u68 68) u116 116),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2420,(R (R (R Z7619 u21 21) u85 85) u116 116),Z2420,Z2420⟩,Z3380⟩,⟨⟨Z691,(R Z5811 u120 120),Z691,Z691⟩,⟨Z1476,Z7028,Z1476,Z1476⟩,⟨(R u101 Z2734 101),(R Z7851 u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3745⟩,⟨⟨(R u112 Z822 112),Z6346,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u91 Z1586 91),Z7296,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2945 121),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4802 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R Z6781 u68 68),Z1140,Z1140⟩,⟨(R u44 Z2239 44),(R Z7485 u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3252⟩,⟨⟨(R u74 Z508 74),Z5091,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1347 74),Z6926,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u121 Z2525 121),(R Z7647 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3475⟩,⟨⟨(R u74 Z715 74),(R Z5976 u68 68),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1509,Z7067,Z1509,Z1509⟩,(R (R Z2800 u102 102) u120 120),Z3794⟩,⟨⟨Z909,(R (R (R Z6434 u21 21) u85 85) u116 116),Z909,Z909⟩,⟨Z1629,Z7337,Z1629,Z1629⟩,(R u121 Z2980 121),Z4242⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4832 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1183,(R (R (R (R Z6808 u21 21) u68 68) u85 85) u98 98),Z1183,Z1183⟩,⟨(R u101 Z2322 101),(R Z7518 u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3279⟩,⟨⟨Z570,Z5370,Z570,Z570⟩,⟨(R u91 Z1385 91),Z6947,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2585,(R Z7696 u98 98),Z2585,Z2585⟩,Z3572⟩,⟨⟨Z759,(R (R Z6016 u68 68) u116 116),Z759,Z759⟩,⟨Z1531,Z7092,Z1531,Z1531⟩,Z2850,Z3830⟩,⟨⟨Z934,(R Z6550 u98 98),Z934,Z934⟩,⟨Z1657,(R Z7384 u116 116),Z1657,Z1657⟩,(R Z3101 u108 108),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4853 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1212,(R (R Z6842 u68 68) u98 98),Z1212,Z1212⟩,⟨(R u112 Z2371 112),(R (R Z7576 u21 21) u85 85),(R u112 Z2371 112),(R u112 Z2371 112)⟩,Z3326⟩,⟨⟨Z660,(R Z5460 u120 120),Z660,Z660⟩,⟨(R u27 Z1402 27),Z6977,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2652,(R (R Z7763 u98 98) u116 116),Z2652,Z2652⟩,Z3632⟩,⟨⟨Z778,Z6146,Z778,Z778⟩,⟨Z1549,(R Z7118 u98 98),Z1549,Z1549⟩,(R u57 Z2916 57),Z3875⟩,⟨⟨Z1002,(R (R (R Z6718 u21 21) u68 68) u85 85),Z1002,Z1002⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7411 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3158,(R (R Z4759 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4788 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,(R Z6747 u68 68),Z1111,Z1111⟩,⟨(R u44 Z2129 44),(R Z7448 u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3203⟩,⟨⟨(R u74 Z486 74),(R (R Z4902 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6883 u68 68),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u112 (R u104 Z2463 104) 112),(R (R (R Z7623 u21 21) u85 85) u116 116),(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,Z3386⟩,⟨⟨Z701,(R Z5858 u120 120),Z701,Z701⟩,⟨Z1496,(R Z7032 u116 116),Z1496,Z1496⟩,Z2753,Z3750⟩,⟨⟨(R Z852 u21 21),Z6378,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1596 91),(R (R Z7307 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2949 57),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4809 u8 8) u72 72) u120 120),Z88,Z88⟩,⟨(R Z1144 u85 85),(R Z6788 u68 68),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z2281 37),(R (R Z7495 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3260⟩,⟨⟨(R u27 Z518 27),Z5127,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u74 Z1353 74),Z6930,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2541,Z7673,Z2541,Z2541⟩,Z3495⟩,⟨⟨Z724,(R Z5984 u68 68),Z724,Z724⟩,⟨Z1513,Z7071,Z1513,Z1513⟩,(R (R Z2805 u102 102) u120 120),Z3813⟩,⟨⟨Z918,(R (R Z6442 u21 21) u85 85),Z918,Z918⟩,⟨Z1641,Z7341,Z1641,Z1641⟩,(R u57 (R u27 Z3012 27) 57),(R Z4538 u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z4836 u8 8) u72 72),Z194,Z194⟩,⟨(R Z1195 u85 85),(R (R (R Z6815 u21 21) u68 68) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2339,Z7552,Z2339,Z2339⟩,(R u112 Z3293 112)⟩,⟨⟨(R u74 Z603 74),(R Z5404 u120 120),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1390 91),Z6956,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z7723 u116 116),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3579⟩,⟨⟨Z764,(R Z6062 u98 98),Z764,Z764⟩,⟨Z1537,(R (R Z7101 u21 21) u85 85),Z1537,Z1537⟩,Z2860,Z3839⟩,⟨⟨(R u27 Z945 27),(R Z6558 u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7388 u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z3112 57),(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R (R Z4857 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1222 u8 8),(R (R Z6846 u68 68) u98 98),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2401,(R (R Z7583 u21 21) u85 85),Z2401,Z2401⟩,Z3341⟩,⟨⟨Z669,Z5592,Z669,Z669⟩,⟨(R u91 Z1423 91),(R Z6995 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2660,Z7834,Z2660,Z2660⟩,Z3639⟩,⟨⟨(R Z798 u8 8),Z6168,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1553,(R Z7131 u98 98),Z1553,Z1553⟩,(R u121 Z2933 121),Z3881⟩,⟨⟨Z1008,(R Z6725 u68 68),Z1008,Z1008⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R Z7418 u21 21) u85 85),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,Z3174,(R (R Z4765 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4770 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1036 u68 68),(R Z6730 u68 68),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u121 Z2093 121),(R Z7424 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3181⟩,⟨⟨Z343,(R (R Z4874 u8 8) u72 72),Z343,Z343⟩,⟨Z1229,(R Z6872 u68 68),Z1229,Z1229⟩,⟨(R Z2407 u48 48),(R (R (R Z7591 u21 21) u85 85) u98 98),(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3357⟩,⟨⟨Z675,(R Z5647 u120 120),Z675,Z675⟩,⟨(R u91 Z1428 91),(R Z7000 u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2673 u36 36),Z7840,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3666⟩,⟨⟨Z806,(R (R Z6298 u21 21) u85 85),Z806,Z806⟩,⟨(R u27 Z1565 27),Z7158,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2938 121),Z3888⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R (R Z4795 u8 8) u72 72) u120 120),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1133,(R Z6773 u68 68),Z1133,Z1133⟩,⟨Z2170,(R Z7475 u116 116),Z2170,Z2170⟩,Z3208⟩,⟨⟨(R u74 Z497 74),(R Z5008 u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6897 u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 (R u104 Z2476 104) 112),(R (R (R Z7628 u21 21) u85 85) u116 116),(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,Z3446⟩,⟨⟨Z707,(R Z5871 u120 120),Z707,Z707⟩,⟨Z1502,Z7054,Z1502,Z1502⟩,(R Z2776 u38 38),Z3763⟩,⟨⟨Z887,(R (R Z6405 u21 21) u85 85),Z887,Z887⟩,⟨Z1614,(R (R Z7326 u21 21) u85 85),Z1614,Z1614⟩,(R u121 Z2973 121),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4817 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1157,(R Z6794 u68 68),Z1157,Z1157⟩,⟨(R u101 Z2307 101),(R (R Z7500 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3266⟩,⟨⟨(R u91 Z548 91),Z5147,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R Z6936 u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2557,Z7679,Z2557,Z2557⟩,Z3547⟩,⟨⟨Z750,(R Z6005 u68 68),Z750,Z750⟩,⟨Z1518,Z7079,Z1518,Z1518⟩,Z2817,Z3822⟩,⟨⟨Z926,Z6469,Z926,Z926⟩,⟨Z1649,(R Z7356 u98 98),Z1649,Z1649⟩,(R u121 (R u91 Z3041 91) 121),(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4844 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1200 u85 85),(R (R Z6825 u68 68) u116 116),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2355 u38 38) u48 48),Z7564,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3303⟩,⟨⟨Z642,(R Z5414 u120 120),Z642,Z642⟩,⟨(R u27 Z1395 27),(R (R Z6966 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2618 u35 35),(R Z7756 u98 98),(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3603⟩,⟨⟨Z771,Z6112,Z771,Z771⟩,⟨Z1542,(R (R Z7106 u21 21) u85 85),Z1542,Z1542⟩,Z2868,Z3861⟩,⟨⟨(R u91 Z977 91),(R Z6673 u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u100 (R u99 Z1799 99) 100),Z7396,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,(R u121 Z3137 121),(R (R Z4749 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4781 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1041 u68 68) u116 116),(R (R (R Z6735 u21 21) u68 68) u85 85),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u121 Z2109 121),Z7431,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3195⟩,⟨⟨(R Z352 u103 103),(R (R Z4891 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6876 u68 68),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u112 Z2414 112),(R (R (R Z7595 u21 21) u85 85) u98 98),(R u112 Z2414 112),(R u112 Z2414 112)⟩,Z3375⟩,⟨⟨Z685,(R Z5747 u120 120),Z685,Z685⟩,⟨Z1447,Z7025,Z1447,Z1447⟩,⟨(R u37 Z2714 37),Z7846,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3729⟩,⟨⟨(R u112 Z813 112),(R Z6312 u98 98),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u91 Z1580 91),(R Z7167 u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2942 121),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4799 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1137,(R Z6777 u68 68),Z1137,Z1137⟩,⟨(R u44 Z2226 44),Z7480,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3219⟩,⟨⟨(R u74 Z504 74),Z5062,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1331 u10 10),Z6920,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u57 Z2490 57),(R (R Z7632 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3470⟩,⟨⟨Z711,(R Z5965 u68 68),Z711,Z711⟩,⟨Z1506,Z7062,Z1506,Z1506⟩,Z2784,Z3786⟩,⟨⟨Z906,(R (R Z6425 u21 21) u85 85),Z906,Z906⟩,⟨Z1623,(R (R Z7330 u21 21) u85 85),Z1623,Z1623⟩,(R u121 Z2977 121),(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4826 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1180,(R Z6801 u68 68),Z1180,Z1180⟩,⟨(R u101 Z2316 101),Z7509,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3273⟩,⟨⟨(R u91 Z557 91),(R Z5323 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),Z6943,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2563,(R Z7691 u98 98),Z2563,Z2563⟩,Z3566⟩,⟨⟨Z754,(R Z6010 u68 68),Z754,Z754⟩,⟨Z1525,Z7083,Z1525,Z1525⟩,Z2831,Z3826⟩,⟨⟨Z931,Z6509,Z931,Z931⟩,⟨Z1654,(R Z7360 u98 98),Z1654,Z1654⟩,Z3091,Z4727⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4848 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1206,(R (R Z6835 u68 68) u116 116),Z1206,Z1206⟩,⟨Z2361,(R (R Z7573 u21 21) u85 85),Z2361,Z2361⟩,Z3317⟩,⟨⟨Z648,Z5443,Z648,Z648⟩,⟨(R u27 Z1399 27),(R (R Z6970 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2648,(R Z7760 u98 98),Z2648,Z2648⟩,Z3616⟩,⟨⟨Z775,Z6126,Z775,Z775⟩,⟨Z1546,(R Z7114 u116 116),Z1546,Z1546⟩,Z2877,Z3868⟩,⟨⟨Z992,(R Z6715 u68 68),Z992,Z992⟩,⟨(R u37 Z1879 37),Z7405,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z3144 121),(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4785 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R Z6743 u68 68),Z1108,Z1108⟩,⟨(R u44 Z2119 44),(R Z7440 u116 116),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3200⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1254,(R (R Z6880 u68 68) u116 116),Z1254,Z1254⟩,⟨Z2421,(R (R Z7620 u21 21) u85 85),Z2421,Z2421⟩,Z3382⟩,⟨⟨(R Z694 u10 10),(R Z5853 u120 120),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1483,Z7029,Z1483,Z1483⟩,(R u101 Z2738 101),Z3746⟩,⟨⟨(R Z824 u72 72),(R (R Z6349 u21 21) u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1590 91),Z7301,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2946,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4804 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1141,(R Z6782 u68 68),Z1141,Z1141⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z7489 u21 21) u85 85),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,Z3257⟩,⟨⟨(R u74 Z509 74),Z5115,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1348,Z6927,Z1348,Z1348⟩,⟨(R u121 Z2529 121),(R (R Z7648 u98 98) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3477⟩,⟨⟨(R u74 Z716 74),(R (R (R Z5977 u21 21) u68 68) u85 85),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1510,Z7068,Z1510,Z1510⟩,(R (R Z2802 u102 102) u120 120),Z3799⟩,⟨⟨Z913,(R (R (R Z6435 u21 21) u85 85) u116 116),Z913,Z913⟩,⟨Z1634,Z7338,Z1634,Z1634⟩,(R u121 Z2981 121),Z4246⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4833 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1184,(R (R (R Z6812 u21 21) u68 68) u85 85),Z1184,Z1184⟩,⟨Z2325,(R Z7525 u98 98),Z2325,Z2325⟩,Z3282⟩,⟨⟨(R u44 Z574 44),(R Z5386 u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1387 91),(R Z6949 u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z7719 u116 116),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3574⟩,⟨⟨Z760,(R Z6024 u68 68),Z760,Z760⟩,⟨Z1533,(R (R Z7095 u21 21) u85 85),Z1533,Z1533⟩,(R (R Z2853 u103 103) u120 120),Z3833⟩,⟨⟨Z935,(R (R Z6553 u98 98) u116 116),Z935,Z935⟩,⟨Z1658,Z7385,Z1658,Z1658⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4854 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1214,(R (R Z6843 u68 68) u98 98),Z1214,Z1214⟩,⟨(R Z2380 u102 102),(R (R Z7577 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3327⟩,⟨⟨Z665,Z5461,Z665,Z665⟩,⟨(R u27 Z1403 27),(R Z6978 u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2654,(R (R Z7765 u98 98) u116 116),Z2654,Z2654⟩,Z3633⟩,⟨⟨Z780,Z6152,Z780,Z780⟩,⟨Z1550,Z7122,Z1550,Z1550⟩,(R u57 Z2929 57),Z3876⟩,⟨⟨Z1003,(R Z6719 u68 68),Z1003,Z1003⟩,⟨(R u101 Z1901 101),(R (R Z7412 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3166,(R (R Z4760 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4790 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,(R Z6765 u68 68),Z1112,Z1112⟩,⟨(R u44 Z2131 44),(R (R Z7449 u98 98) u116 116),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3204⟩,⟨⟨(R u74 Z488 74),(R (R Z4903 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6885,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u112 Z2464 112),(R (R Z7624 u21 21) u85 85),(R u112 Z2464 112),(R u112 Z2464 112)⟩,Z3388⟩,⟨⟨(R u74 Z702 74),(R Z5859 u120 120),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1498 u85 85),(R Z7033 u116 116),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2762,Z3752⟩,⟨⟨(R u65 Z859 65),(R Z6385 u116 116),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z7308,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2950 57),(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4810 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u85 85),(R (R Z6789 u68 68) u116 116),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z2284 37),(R (R Z7496 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3262⟩,⟨⟨(R u27 Z522 27),Z5136,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1355,Z6931,Z1355,Z1355⟩,⟨Z2547,(R Z7674 u116 116),Z2547,Z2547⟩,Z3508⟩,⟨⟨Z726,(R Z5985 u68 68),Z726,Z726⟩,⟨Z1514,(R Z7072 u98 98),Z1514,Z1514⟩,Z2806,Z3814⟩,⟨⟨Z920,(R (R Z6444 u21 21) u85 85),Z920,Z920⟩,⟨Z1643,(R Z7343 u98 98),Z1643,Z1643⟩,(R u57 (R u27 Z3014 27) 57),Z4542⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4837 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1196 u85 85),(R (R (R Z6816 u21 21) u68 68) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2350 u38 38) u48 48),Z7554,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3294⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z5405,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1391 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2592 u98 98),Z7724,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3589⟩,⟨⟨Z765,Z6078,Z765,Z765⟩,⟨Z1538,(R (R Z7102 u21 21) u85 85),Z1538,Z1538⟩,Z2861,Z3854⟩,⟨⟨(R u27 Z954 27),(R Z6566 u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7389,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u57 Z3117 57),(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4858 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z6847 u68 68) u98 98),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2403 u48 48),(R (R (R Z7584 u21 21) u85 85) u116 116),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3351⟩,⟨⟨Z670,(R Z5594 u120 120),Z670,Z670⟩,⟨(R u91 Z1424 91),(R Z6996 u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2662,Z7835,Z2662,Z2662⟩,Z3641⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R Z6241 u21 21) u85 85),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u27 Z1554 27),(R Z7132 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2934 121),Z3882⟩,⟨⟨Z1009,(R Z6726 u68 68),Z1009,Z1009⟩,⟨(R u37 Z1972 37),(R (R (R Z7419 u21 21) u85 85) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3175,(R (R Z4766 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24212 ok24212)
