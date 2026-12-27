import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084324429206577840156) (lf 57349) (lf 57349)) (node (lf 33538393350181) (lf 135800021450778) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916693) (lf 8117450176030667472910) (lf 14295916693) (lf 14295916693)) (lf 13872528070710259515448)) (node (node (lf 1171471) (lf 8264916051025648255006) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1062971569863491678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826911) (lf 8707709964190497603610) (lf 1826911) (lf 1826911)) (lf 70926889590849)) (node (node (lf 85232590831888008332066826) (lf 7084387492795500675124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977629) (lf 999902477677985800) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407143297191) (lf 129754989428796) (lf 131407143297191) (lf 131407143297191)) (lf 3309861)) (node (node (lf 4362330137) (lf 98417296834568) (lf 4362330137) (lf 4362330137)) (node (lf 811075) (lf 122055186694156) (lf 811075) (lf 811075)) (node (lf 7584211025) (lf 1062958370958999622) (lf 7584211025) (lf 7584211025)) (lf 3162479))) (node (node (node (lf 1335443) (lf 8855247889082935050268) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 11811577904) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134471) (lf 8707601874500905631764) (lf 14430134471) (lf 14430134471)) (lf 70926889361469)) (node (node (lf 10134659219) (lf 1008916278968844328) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123072213014) (lf 1152998479010824200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139653010940062) (lf 8781641055673546145818) (lf 139653010940062) (lf 139653010940062)) (lf 141304224686273)) (node (node (lf 33537051025421) (lf 9371954901322555981888) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472885) (lf 999920069864292360) (lf 139101174472885) (lf 139101174472885)) (node (lf 1621361844068073572) (lf 15838576720) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3522875)) (node (node (lf 29140078370853) (lf 135805658841096) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520135) (lf 8781496932788888633356) (lf 127007083520135) (lf 127007083520135)) (node (lf 140753663541484) (lf 1153052355081388112) (lf 140753663541484) (lf 140753663541484)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1035937875927810076) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664227982) (lf 15972810803) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711852233) (lf 8781532965983954173972) (lf 16711852233) (lf 16711852233)) (lf 139104127525053)) (node (node (lf 99516071190661) (lf 8855473075661373751336) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543145) (lf 10334978056) (lf 4362543145) (lf 4362543145)) (node (lf 17248821471) (lf 8117414159328276348964) (lf 17248821471) (lf 17248821471)) (lf 3211529)) (node (node (lf 121506572230797) (lf 1080990367828803686) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 6493920523659648335884) (lf 12953575583) (lf 12953575583)) (node (lf 13429788193594314408036) (lf 7305793462074738245692) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342663)) (node (node (lf 8412490009117514285188) (lf 990868891822161932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1810573) (lf 1071933684510752780) (lf 1810573) (lf 1810573)) (lf 1859795) (lf 6641611576436974796824))) (node (node (node (lf 1188963496369373188) (lf 8855464061865049227292) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 132504104607913) (lf 990900781685899334) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255168603) (lf 9445795896623801139220) (lf 8255168603) (lf 8255168603)) (lf 9445881521099734106334)) (node (node (lf 10671546515) (lf 8265105209906579554348) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393243) (lf 12616957960) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497681061) (lf 8707854084876131860516) (lf 130307497681061) (lf 130307497681061)) (lf 3227925)) (node (node (lf 86441664369572064459407374) (lf 9298240000213807661152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691421873) (lf 8191048000041778364428) (lf 106115691421873) (lf 106115691421873)) (node (lf 110621361578709332567834702) (lf 999906875724660804) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3473751)) (node (node (lf 2751782921) (lf 882803943187972116) (lf 2751782921) (lf 2751782921)) (node (lf 184725470322766) (lf 7231862345302922264590) (lf 184725470322766) (lf 184725470322766)) (lf 16980549861) (lf 9150296715071022415900)))) (node (node (node (node (lf 90119) (lf 8412490002516081475612) (lf 90119) (lf 90119)) (node (lf 59927477755949) (lf 11006271524) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832803989) (lf 8117459183229922230286) (lf 14832803989) (lf 14832803989)) (lf 1153058410315284664)) (node (node (lf 10671480967) (lf 9150620975343705309214) (lf 10671480967) (lf 10671480967)) (node (lf 101716973625493) (lf 693631310173929480) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701855) (lf 8191237158922709663770) (lf 69825498701855) (lf 69825498701855)) (lf 70926621089889)) (node (node (lf 102815008792731) (lf 8855274923874838855732) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570745373) (lf 107757508788232) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108016365720617126) (lf 120959433146436) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457327)) (node (node (lf 6509797401) (lf 103366105989128) (lf 6509797401) (lf 6509797401)) (node (lf 1459221259480481796) (lf 7231916387398939181068) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8657969261) (lf 8707854103567829532742) (lf 8657969261) (lf 8657969261)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 900822190524940316) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 13153894451) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 120956211920916) (lf 122609976631495) (lf 122609976631495)) (lf 141304224768237)) (node (node (lf 14161207443) (lf 1117002670025932840) (lf 14161207443) (lf 14161207443)) (node (lf 1515671) (lf 78070694395912) (lf 1515671) (lf 1515671)) (node (lf 53332690051153) (lf 103365099356196) (lf 53332690051153) (lf 53332690051153)) (lf 141303419248833)) (node (node (lf 4093878293) (lf 9372026958916594040896) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808194401697964) (lf 1062971565098647560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8255283307) (lf 129757136912476) (lf 8255283307) (lf 8255283307)) (lf 3375425)) (node (node (lf 88255274378863047984037892) (lf 12013633548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200121478) (lf 8191237151226128269324) (lf 126458200121478) (lf 126458200121478)) (node (lf 111830139851395718072385586) (lf 8781713149551467921500) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1080956277062172683))) (node (node (node (lf 1006706695) (lf 8412670146501176623132) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161333678120) (lf 1112497972765573188) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15101141145) (lf 8707754996888236507156) (lf 15101141145) (lf 15101141145)) (lf 9335178535360133824700)) (node (node (lf 7822122132367603810436) (lf 7084360466799689891884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 990876586591076360) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 8707745998485074772004) (lf 15504023779) (lf 15504023779)) (lf 3178765)) (node (node (lf 846763051944411276) (lf 8412724220483030745172) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325179) (lf 666609716033650700) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091621) (lf 8781532987974186729532) (lf 139104396091621) (lf 139104396091621)) (lf 3342667)) (node (node (lf 3154452519) (lf 1062926485121556492) (lf 3154452519) (lf 3154452519)) (node (lf 6376005711) (lf 8781641047976964751372) (lf 6376005711) (lf 6376005711)) (lf 2007157) (lf 1080973871933161496))) (node (node (node (lf 106507) (lf 9150620974244193681436) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 135804450734160) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 8117306067439661121562) (lf 68725987057749) (lf 68725987057749)) (lf 9408965512754617893054)) (node (node (lf 14429642887) (lf 9298167914032467279916) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 14764703752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008066820260036) (lf 9445795905419894161444) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162395)) (node (node (lf 122606218076303) (lf 9372081019704308629600) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197728441) (lf 90169349013516) (lf 141300197728441) (lf 141300197728441)) (node (lf 140203907735783) (lf 8191345268403510935620) (lf 140203907735783) (lf 140203907735783)) (lf 3277149)) (node (node (lf 3288670217) (lf 990873288056397844) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 103363622961166) (lf 5839167571) (lf 5839167571)) (lf 16443547829) (lf 7084306414808068325404)))) (node (node (node (node (lf 286739) (lf 6641611578635998052380) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 90165322604580) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 8781641049076476379150) (lf 134704470204565) (lf 134704470204565)) (lf 17114833147)) (node (node (lf 1163404) (lf 8855211866882985787432) (lf 1163404) (lf 1163404)) (node (lf 134702322458773) (lf 846753699786227720) (lf 134702322458773) (lf 134702322458773)) (node (lf 105784551419033653416149022) (lf 891797393983979546) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 116061638510497148659695712)) (node (node (lf 102265185861787) (lf 9150449850652492824628) (lf 102265185861787) (lf 102265185861787)) (node (lf 95509714830349899516968988) (lf 1071964470836232200) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913040425) (lf 140750642741316) (lf 6913040425) (lf 6913040425)) (lf 3375413)) (node (node (lf 1297089473536049180) (lf 108863664209928) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 13490495621) (lf 8191147079233580695564) (lf 13490495621) (lf 13490495621)) (node (lf 70926084186161) (lf 1062970465587003472) (lf 70926084186161) (lf 70926084186161)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 900825489059872796) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 655411) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101255881) (lf 7305757411287486660628) (lf 15101255881) (lf 15101255881)) (lf 141304224719085)) (node (node (lf 83417800140907063963435012) (lf 8855401018067335692328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564839) (lf 846758097832804360) (lf 1564839) (lf 1564839)) (node (lf 6510338129) (lf 120957285662756) (lf 6510338129) (lf 6510338129)) (lf 9482770504547611443392)) (node (node (lf 6241624093) (lf 1008922878186094676) (lf 6241624093) (lf 6241624093)) (node (lf 4362592315) (lf 1153051255569743880) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930667) (lf 130856782774366) (lf 68727060930667) (lf 68727060930667)) (lf 3195205)) (node (node (lf 125905424130211) (lf 882782500765073420) (lf 125905424130211) (lf 125905424130211)) (node (lf 876623) (lf 891789697402585100) (lf 876623) (lf 876623)) (lf 2007219) (lf 6198808653873847435288))) (node (node (node (lf 1543626759) (lf 8412679153700431380508) (lf 1543626759) (lf 1543626759)) (node (lf 11879702697) (lf 999906877402497092) (lf 11879702697) (lf 11879702697)) (node (lf 1008923978503880856) (lf 1071938082557263892) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023726655)) (node (node (lf 7822230220957885309060) (lf 900825490133614636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 792723697592205320) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 8117459195324550135844) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 8117414155484147122316) (lf 9298276022413756923988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9371810785588751483038) (lf 8781316788803793485836) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16980484325) (lf 8191345264005464424508) (lf 16980484325) (lf 16980484325)) (lf 3260753)) (node (node (lf 15503532199) (lf 1153019920293822476) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 9445732841830971326476) (lf 7449731143) (lf 7449731143)) (lf 8121131061) (lf 8855464059666025971736))) (node (node (node (lf 1206980094170578948) (lf 9372026939125384740892) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 417811) (lf 999920075568562268) (lf 417811) (lf 417811)) (node (lf 12839492374438441861204) (lf 107762474844186) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841345)) (node (node (lf 1677893641) (lf 9298276000423524368428) (lf 1677893641) (lf 1677893641)) (node (lf 35738222026781) (lf 17180917768) (lf 35738222026781) (lf 35738222026781)) (node (lf 9003074083391570215076) (lf 120958090969136) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440927)) (node (node (lf 855771350710796430) (lf 9150666050922397696102) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9445602264933595545776) (lf 8707601870102859120652) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139654084812974) (lf 8707863109667572662340) (lf 139654084812974) (lf 139654084812974)) (lf 3211615)) (node (node (lf 101716705222821) (lf 1112518860265586708) (lf 101716705222821) (lf 101716705222821)) (node (lf 46734814781461) (lf 129751902421006) (lf 46734814781461) (lf 46734814781461)) (lf 1040503) (lf 8264898035527627112476)))) (node (node (node (node (lf 1204357) (lf 6862999529118679597084) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 1112510065246175268) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104419007622332438) (lf 8117261028144852451348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072701)) (node (node (lf 1204243) (lf 6862999535715749363752) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 990868890009567240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862815) (lf 1071941381092147226) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002305)) (node (node (lf 1946378261) (lf 1080973874617516096) (lf 1946378261) (lf 1946378261)) (node (lf 103916399599773) (lf 1062958370958917640) (lf 103916399599773) (lf 103916399599773)) (node (lf 8121098341) (lf 129755660517446) (lf 8121098341) (lf 8121098341)) (lf 3473719)) (node (node (lf 15235063971) (lf 135804450734088) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511682) (lf 7231970430594467725324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 141303419363565) (lf 1071978764487606352) (lf 141303419363565) (lf 141303419363565)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 9298023790048298139676) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221903) (lf 14764703795) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430052505) (lf 882786896194338836) (lf 14430052505) (lf 14430052505)) (lf 141304224522429)) (node (node (lf 99516339626131) (lf 9371954888128416448552) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361316282518) (lf 990873288056143880) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838173) (lf 7231916400593078714404) (lf 8657838173) (lf 8657838173)) (lf 3252619)) (node (node (lf 86322065875085) (lf 1135030264822464608) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228243487) (lf 8707502790911056789516) (lf 4228243487) (lf 4228243487)) (node (lf 68726792478765) (lf 8117450194722365145136) (lf 68726792478765) (lf 68726792478765)) (lf 3342661)) (node (node (lf 125905424130181) (lf 98415686582284) (lf 125905424130181) (lf 125905424130181)) (node (lf 1810629) (lf 9445624755439914237964) (lf 1810629) (lf 1810629)) (lf 2023603) (lf 8855193843688383250456))) (node (node (node (lf 11208351879) (lf 8855446047466539712540) (lf 11208351879) (lf 11208351879)) (node (lf 11879686313) (lf 1153057307447263300) (lf 11879686313) (lf 11879686313)) (node (lf 6376104027) (lf 8781641052375011262484) (lf 6376104027) (lf 6376104027)) (lf 141304358887615)) (node (node (lf 10268893331) (lf 1026930677746794540) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 1062939679260966920) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 1062939679261327396) (lf 7852564549) (lf 7852564549)) (lf 3244303)) (node (node (lf 6375596059) (lf 8855473106447699329120) (lf 6375596059) (lf 6375596059)) (node (lf 4362575921) (lf 7231817308207136849932) (lf 4362575921) (lf 4362575921)) (node (lf 69826572574827) (lf 8707755023276515573828) (lf 69826572574827) (lf 69826572574827)) (lf 3391829)) (node (node (lf 15503581351) (lf 12013649934) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 7231790287708884205582) (lf 7449731087) (lf 7449731087)) (lf 16980582645) (lf 6198817663272125448220))) (node (node (node (lf 11610988677) (lf 8855193846986918133790) (lf 11610988677) (lf 11610988677)) (node (lf 1466515) (lf 1112518865097424988) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441811996) (lf 129752707727386) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023743073)) (node (node (lf 12416393365) (lf 7084360467899201519662) (lf 12416393365) (lf 12416393365)) (node (lf 33539064438813) (lf 1062946276330831880) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927751) (lf 107764756545596) (lf 7449927751) (lf 7449927751)) (lf 3277089)) (node (node (lf 999903581552427150) (lf 9372081032898448162936) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1153027620096901296) (lf 107761535320076) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7584211053) (lf 9445795923012080205892) (lf 7584211053) (lf 7584211053)) (lf 3309929)) (node (node (lf 101166412513444) (lf 846761396367941658) (lf 101166412513444) (lf 101166412513444)) (node (lf 12544308438262509879316) (lf 8707655914397899292686) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2089207) (lf 9150341751067296202780))))) (node (node (node (node (node (lf 90117) (lf 900814493943431196) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 990876586591281178) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 8707745986390446866446) (lf 117112149942421) (lf 117112149942421)) (lf 17249018101)) (node (node (lf 9961448981879698046982) (lf 9371720695450234617886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568007182266614972436) (lf 1071978769118249054) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332690034775) (lf 7305793443383040573466) (lf 53332690034775) (lf 53332690034775)) (lf 70926889525345)) (node (node (lf 85232590957989897477251082) (lf 7896044232040197341236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738221912093) (lf 1062952873400696840) (lf 35738221912093) (lf 35738221912093)) (node (lf 1108016365720846534) (lf 140750105870396) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457321)) (node (node (lf 6509813785) (lf 417800) (lf 6509813785) (lf 6509813785)) (node (lf 1613893) (lf 129751768203276) (lf 1613893) (lf 1613893)) (node (lf 70926084202577) (lf 1071965570347958342) (lf 70926084202577) (lf 70926084202577)) (lf 3285391))) (node (node (node (lf 89070240841860) (lf 9150395794262824747036) (lf 89070240841860) (lf 89070240841860)) (node (lf 130304812884133) (lf 12013928496) (lf 130304812884133) (lf 130304812884133)) (node (lf 14967038151) (lf 107762072190996) (lf 14967038151) (lf 14967038151)) (lf 68726792364093)) (node (node (lf 10403094675) (lf 1026930677478359080) (lf 10403094675) (lf 10403094675)) (node (lf 1515699) (lf 738668406630367240) (lf 1515699) (lf 1515699)) (node (lf 1144037465621446814) (lf 9445723842328297963546) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141303956250849)) (node (node (lf 51129237069837) (lf 8855464081656258527296) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472861) (lf 1062970465587003400) (lf 139101174472861) (lf 139101174472861)) (node (lf 1621357445350457384) (lf 15972810832) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3195197)) (node (node (lf 55528357437477) (lf 140746078707720) (lf 55528357437477) (lf 55528357437477)) (node (lf 126458200129735) (lf 7305793435686459179020) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507124990128) (lf 8707863122861712195676) (lf 132507124990128) (lf 132507124990128)) (lf 3539327))) (node (node (node (lf 13221798021) (lf 1080973872201596956) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 882808893070671932) (lf 1450033) (lf 1450033)) (node (lf 14295834777) (lf 9445615752638705991700) (lf 14295834777) (lf 14295834777)) (lf 9445872513900345131196)) (node (node (lf 117110136316053) (lf 9150620980841263448104) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 846761396367736840) (lf 3825541145) (lf 3825541145)) (node (lf 17248821469) (lf 882795692287361060) (lf 17248821469) (lf 17248821469)) (lf 3227913)) (node (node (lf 121508719730843) (lf 1117019164847833190) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 6936642381429482881036) (lf 17114341567) (lf 17114341567)) (node (lf 13429734148749317144620) (lf 8117450201319434911804) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162443)) (node (node (lf 8412526037914533249156) (lf 1112510063635562508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1941645) (lf 1152998479011381260) (lf 1941645) (lf 1941645)) (lf 1859763) (lf 6862999526919656341528))) (node (node (node (lf 1188972292462395396) (lf 9150611967044938924060) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16174686377) (lf 1112510067527876678) (lf 16174686377) (lf 16174686377)) (node (lf 6376087579) (lf 90170288537626) (lf 6376087579) (lf 6376087579)) (lf 9445881521099734106302)) (node (node (lf 14429642899) (lf 8412679162496524402732) (lf 14429642899) (lf 14429642899)) (node (lf 855787295844221082) (lf 13153894408) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 125909316706469) (lf 8781641061171104284708) (lf 125909316706469) (lf 125909316706469)) (lf 3277077)) (node (node (lf 87421577519247) (lf 9372026976508780085344) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744829) (lf 8707556834106585333772) (lf 141300197744829) (lf 141300197744829)) (node (lf 110620845065368920025317422) (lf 1062957271447371844) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3490135)) (node (node (lf 26940786647049) (lf 891811142442729492) (lf 26940786647049) (lf 26940786647049)) (node (lf 1513271053890756686) (lf 8117306060842591354894) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549845) (lf 9371657643955939688476)))) (node (node (node (node (lf 155655) (lf 8855211860285916020764) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 12013830180) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443416773) (lf 1062927584633421838) (lf 16443416773) (lf 16443416773)) (lf 2056315)) (node (node (lf 11745353871) (lf 9150666011339979096094) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025301) (lf 738667307118723080) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825364451359) (lf 8707745992987516633114) (lf 69825364451359) (lf 69825364451359)) (lf 70926621089857)) (node (node (lf 102815008776339) (lf 9150422829054728552500) (lf 102815008776339) (lf 102815008776339)) (node (lf 95507501207548606221221916) (lf 990899676335603720) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870067985174806694) (lf 122058944790596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211569)) (node (node (lf 6510092313) (lf 107756703342600) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565910645915652) (lf 7305703363693911605260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584194641) (lf 9445723866517553774662) (lf 7584194641) (lf 7584194641)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 8264979100320919928860) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 13154803780) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798001593970114710) (lf 122055723565076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224768221)) (node (node (lf 14161240211) (lf 8265096200508301541416) (lf 14161240211) (lf 14161240211)) (node (lf 1564851) (lf 1062927584632881160) (lf 1564851) (lf 1564851)) (node (lf 70925010329693) (lf 107763145932836) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506747171700960)) (node (node (lf 6241361941) (lf 9298276011418640646208) (lf 6241361941) (lf 6241361941)) (node (lf 9298023808194401632412) (lf 1071978764487606280) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449960547) (lf 130856648556636) (lf 7449960547) (lf 7449960547)) (lf 3522881)) (node (node (lf 88255274414891845003001860) (lf 16577036300) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 8707745985290935238668) (lf 13490512069) (lf 13490512069)) (node (lf 2056437) (lf 9445795936206219739228) (lf 2056437) (lf 2056437)) (lf 1080956277062393896))) (node (node (node (lf 1543577607) (lf 8855392004271011168284) (lf 1543577607) (lf 1543577607)) (node (lf 11216124835161333661736) (lf 990899682174271556) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16711950489) (lf 990873288056635412) (lf 16711950489) (lf 16711950489)) (lf 9445872510601273245884)) (node (node (lf 7822230220957885309074) (lf 8412526040109193527340) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 1062934181702746120) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 8781532974780047196196) (lf 15369789603) (lf 15369789603)) (lf 3195149)) (node (node (lf 990878240020267148) (lf 8855446078252865290324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819226783) (lf 8117234002149041668108) (lf 12819226783) (lf 12819226783)) (node (lf 16175177957) (lf 8117459208518689669180) (lf 16175177957) (lf 16175177957)) (lf 3178833)) (node (node (lf 11342766243) (lf 1062947927746248716) (lf 11342766243) (lf 11342766243)) (node (lf 7449747535) (lf 9445723834631716569100) (lf 7449747535) (lf 7449747535)) (lf 8389599349) (lf 8412724187497681911832))) (node (node (node (lf 122891) (lf 9298194926834138529820) (lf 122891) (lf 122891)) (node (lf 434227) (lf 129750358917200) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 8707601877799440515098) (lf 53332555767837) (lf 53332555767837)) (lf 2105473)) (node (node (lf 7895918115861830975622) (lf 9371954890327439704108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 14898937864) (lf 1548349) (lf 1548349)) (node (lf 1099008066820260004) (lf 103365904662576) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195163)) (node (node (lf 122608365592731) (lf 8855473108646722584676) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197728433) (lf 7231862344203410636812) (lf 141300197728433) (lf 141300197728433)) (node (lf 140203773452463) (lf 8707854102468317904964) (lf 140203773452463) (lf 140203773452463)) (lf 3293533)) (node (node (lf 3825541129) (lf 990890334245060628) (lf 3825541129) (lf 3825541129)) (node (lf 14430134419) (lf 107761669537806) (lf 14430134419) (lf 14430134419)) (lf 16443416757) (lf 900812294920142876)))) (node (node (node (node (lf 548883) (lf 8264925057125391384604) (lf 548883) (lf 548883)) (node (lf 59927477723149) (lf 90167940087844) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002017000365523092) (lf 9445723835731228196878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980598971)) (node (node (lf 11812323468) (lf 9150359772062875484200) (lf 11812323468) (lf 11812323468)) (node (lf 6936804533563976614036) (lf 882782497342062600) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 105785658228184424664186910) (lf 8117459189826991996954) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 116061638510497148122693696)) (node (node (lf 102265051635858) (lf 8486511182484352008250) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115557187765) (lf 1153029265336860680) (lf 106115557187765) (lf 106115557187765)) (node (lf 8121098343) (lf 13288210502) (lf 8121098343) (lf 8121098343)) (lf 3391797)) (node (node (lf 1297089473536049176) (lf 5369126920) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 15369674949) (lf 8707655913298387664908) (lf 15369674949) (lf 15369674949)) (node (lf 62129722499121) (lf 1071977664975962192) (lf 62129722499121) (lf 62129722499121)) (lf 3408249))) (node (node (node (lf 2483200005) (lf 8265006121918684200988) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 1466448) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711950551) (lf 8117414150532183326740) (lf 16711950551) (lf 16711950551)) (lf 141304224719069)) (node (node (lf 83418980732527781374738436) (lf 8855446054063609479208) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564823) (lf 882786895388639240) (lf 1564823) (lf 1564823)) (node (lf 8657838175) (lf 122056797306916) (lf 8657838175) (lf 8657838175)) (lf 9482761497348356702400)) (node (node (lf 33537050976269) (lf 1135023667752697940) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592303) (lf 78074720927756) (lf 4362592303) (lf 4362592303)) (node (lf 62129722712109) (lf 130857722298476) (lf 62129722712109) (lf 62129722712109)) (lf 3227973)) (node (node (lf 125906229436579) (lf 891789696731340812) (lf 125906229436579) (lf 125906229436579)) (node (lf 647179) (lf 8117459182130410602508) (lf 647179) (lf 647179)) (lf 2056439) (lf 8855148807692109463576))) (node (node (node (lf 4764852231) (lf 9150548916650155622428) (lf 4764852231) (lf 4764852231)) (node (lf 12953460911) (lf 1062957276212330564) (lf 12953460911) (lf 12953460911)) (node (lf 1117015867253227672) (lf 1153002877057892372) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 115457138711704186634747966)) (node (node (lf 2080579607) (lf 9150449846254446313516) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 882795691481792520) (lf 12416524441) (lf 12416524441)) (node (lf 6778806341) (lf 8707755005684329529380) (lf 6778806341) (lf 6778806341)) (lf 3326221)) (node (node (lf 990895282651824268) (lf 8855446079352376918102) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581121) (lf 9445399575458545303564) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 8707854098070271393852) (lf 15906676909) (lf 15906676909)) (lf 3293521)) (node (node (lf 11745419427) (lf 1153057303689166860) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 8781713105571002810380) (lf 5302181903) (lf 5302181903)) (lf 8389566565) (lf 8855473066865280729112))) (node (node (node (lf 1206988890263601156) (lf 9298275991627431346204) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1482931) (lf 999920071542030428) (lf 1482931) (lf 1482931)) (node (lf 12839366271999406669852) (lf 108861986488346) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023808625)) (node (node (lf 3825410057) (lf 9372062976718496792620) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311931) (lf 882802288551657480) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008066820014244) (lf 122057602613296) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178785)) (node (node (lf 999886538786652302) (lf 9298276037806919712880) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 8781388846397831544844) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1144046262788341934) (lf 8781650085962545086532) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3277151)) (node (node (lf 828759099802173604) (lf 738675004706947098) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 64327672045637) (lf 130851414065166) (lf 64327672045637) (lf 64327672045637)) (lf 974951) (lf 8412471988117571960860)))) (node (node (node (node (lf 1335429) (lf 7084360458003596869660) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 999897534573559844) (lf 103915728511117) (lf 103915728511117)) (node (lf 12618104422856248573974) (lf 8707556838504631844884) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68727732019293)) (node (node (lf 1812111379) (lf 7084360464600666636328) (lf 1812111379) (lf 1812111379)) (node (lf 516147) (lf 999876089398525960) (lf 516147) (lf 516147)) (node (lf 140202699579551) (lf 1153006175592775706) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969537)) (node (node (lf 1946378253) (lf 8855446067257749012544) (lf 1946378253) (lf 1946378253)) (node (lf 139100906021021) (lf 1071965570347876360) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584129065) (lf 130855172161606) (lf 7584129065) (lf 7584129065)) (lf 3506487)) (node (node (lf 15235080355) (lf 122052099334152) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 7305757406889440149516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507192107185) (lf 1153043558988234832) (lf 132507192107185) (lf 132507192107185)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 954873082634993692) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 14765416540) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868569) (lf 8117450179329202356244) (lf 16711868569) (lf 16711868569)) (lf 139104664527069)) (node (node (lf 117110136283283) (lf 8486529186987256873000) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 999880487445102600) (lf 1515577) (lf 1515577)) (node (lf 8657838161) (lf 792723699739787300) (lf 8657838161) (lf 8657838161)) (lf 3318163)) (node (node (lf 103914386186389) (lf 1035953272043389028) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 8781289767206029213708) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930661) (lf 8707746005082144538672) (lf 68727060930661) (lf 68727060930661)) (lf 3162439)) (node (node (lf 125906229436549) (lf 135799081926668) (lf 125906229436549) (lf 125906229436549)) (node (lf 1941701) (lf 990868890010124300) (lf 1941701) (lf 1941701)) (lf 2056419) (lf 9150341748868272947224))) (node (node (node (lf 13355835527) (lf 9150593952646429409308) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 108857020432435) (lf 12953460909) (lf 12953460909)) (node (lf 6241869907) (lf 9445723839029763080212) (lf 6241869907) (lf 6241869907)) (lf 140204578824415)) (node (node (lf 10671562903) (lf 8265096202707324796972) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751533025091634) (lf 1071946878649925640) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6778560549) (lf 1071946878650286116) (lf 6778560549) (lf 6778560549)) (lf 3260687)) (node (node (lf 2080563215) (lf 9150621011627589025888) (lf 2080563215) (lf 2080563215)) (node (lf 8657575997) (lf 7305604284502109274124) (lf 8657575997) (lf 8657575997)) (node (lf 69826572574799) (lf 8781541999571487998020) (lf 69826572574799) (lf 69826572574799)) (lf 3490133)) (node (node (lf 15503515783) (lf 882783596854009870) (lf 15503515783) (lf 15503515783)) (node (lf 62128917192783) (lf 8707529813608332689422) (lf 62128917192783) (lf 62128917192783)) (lf 16712114405) (lf 7895918118056491204636))) (node (node (node (lf 11611119757) (lf 9150341752166807830558) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 1071977669606621276) (lf 1482805) (lf 1482805)) (node (lf 16980386013) (lf 130852219371546) (lf 16980386013) (lf 16980386013)) (lf 70927023743041)) (node (node (lf 101165338640532) (lf 1035937877135769646) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723570860077) (lf 882808885621522440) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 12617121852) (lf 6912794663) (lf 6912794663)) (lf 3326241)) (node (node (lf 2080612377) (lf 98415686025224) (lf 2080612377) (lf 2080612377)) (node (lf 565315) (lf 108861046964236) (lf 565315) (lf 565315)) (node (lf 70926084202605) (lf 9445804930211334963268) (lf 70926084202605) (lf 70926084202605)) (lf 3195245)) (node (node (lf 101166882300070) (lf 882803943590625306) (lf 101166882300070) (lf 101166882300070)) (node (lf 12544308434414017740820) (lf 7231970431693979353102) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023655) (lf 9297915703657241051164))))) (node (node (node (node (node (lf 155653) (lf 7822194192156302082076) (lf 155653) (lf 155653)) (node (lf 59926672416805) (lf 990890334647713818) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832804037) (lf 8781532962685419290638) (lf 14832804037) (lf 14832804037)) (lf 16712114361)) (node (node (lf 9961593097067773902854) (lf 1080973872335814686) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103916265447589) (lf 639588113840177160) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 882790194729222170) (lf 69825498701911) (lf 69825498701911)) (lf 70926889525313)) (node (node (lf 85232590957988797898440714) (lf 8264979113515059462196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33538661785629) (lf 1071960072789655560) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365720846502) (lf 108864805060676) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359023)) (node (node (lf 6510092319) (lf 1466376) (lf 6510092319) (lf 6510092319)) (node (lf 1459221260487139394) (lf 130851279847436) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 70926084202545) (lf 1153030364848586822) (lf 70926084202545) (lf 70926084202545)) (lf 3309935))) (node (node (node (lf 872488965) (lf 9297969746852769595420) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 12616958003) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038103) (lf 108861583835156) (lf 14967038103) (lf 14967038103)) (lf 114852675792889672658419772)) (node (node (lf 14161191059) (lf 1035937876733116456) (lf 14161191059) (lf 14161191059)) (node (lf 1564857) (lf 9529573384) (lf 1564857) (lf 1564857)) (node (lf 139652943757470) (lf 8781650062872800903194) (lf 139652943757470) (lf 139652943757470)) (lf 141303956250817)) (node (node (lf 51131384569883) (lf 9150666030031676768320) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971869) (lf 1071977664975962120) (lf 139100905971869) (lf 139100905971869)) (node (lf 1621361843396968488) (lf 17180917840) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3309885)) (node (node (lf 55528894308389) (lf 806225706555179020) (lf 55528894308389) (lf 55528894308389)) (node (lf 117661167575174) (lf 882782498147827724) (lf 117661167575174) (lf 117661167575174)) (node (lf 140753663525040) (lf 8781650099156684619868) (lf 140753663525040) (lf 140753663525040)) (lf 3309953))) (node (node (node (lf 882795696851353733) (lf 1117002669220626460) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941189365801) (lf 990895278289027123) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711852185) (lf 891794095449096212) (lf 16711852185) (lf 16711852185)) (lf 9445872513900345000124)) (node (node (lf 117110136348821) (lf 9150666016837537234984) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 891797393312530440) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668572) (lf 8117450188125295378468) (lf 140752589668572) (lf 140752589668572)) (lf 3260681)) (node (node (lf 103914386137229) (lf 1117024662405972080) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 7231790286609372577804) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314407980) (lf 8191237177614407335996) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195211)) (node (node (lf 8412526040113556504708) (lf 999876089398845452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129757137633420) (lf 8191345237617185357836) (lf 129757137633420) (lf 129757137633420)) (lf 1728691) (lf 8855274908481676066840))) (node (node (node (lf 1188972293469052934) (lf 9298185919634883772444) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16174817457) (lf 999907980940656710) (lf 16174817457) (lf 16174817457)) (node (lf 1810525) (lf 7231862351899992031258) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 10671546503) (lf 9371909854331165917228) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065261234) (lf 13288128520) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 134706081079461) (lf 9445723847825856102436) (lf 134706081079461) (lf 134706081079461)) (lf 3326229)) (node (node (lf 122606218076311) (lf 9298276029010826690656) (lf 122606218076311) (lf 122606218076311)) (node (lf 141300197744817) (lf 8781343810401557757964) (lf 141300197744817) (lf 141300197744817)) (node (lf 110621361578709332567638062) (lf 1071964470836330564) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3178845)) (node (node (lf 3288670245) (lf 81369229582356) (lf 3288670245) (lf 3288670245)) (node (lf 1513271053890756686) (lf 8191093037137563779086) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549813) (lf 6346436651858344083484)))) (node (node (node (node (lf 286727) (lf 9150359765465805717532) (lf 286727) (lf 286727)) (node (lf 33538124849165) (lf 882803944261713956) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295802005) (lf 8191345238716696985614) (lf 14295802005) (lf 14295802005)) (lf 8389615675)) (node (node (lf 95668115988614) (lf 7084324435803647606824) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915996881045) (lf 9395339272) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418591) (lf 8781532969282489057306) (lf 69825364418591) (lf 69825364418591)) (lf 70926620958785)) (node (node (lf 837756402579759250) (lf 9297996781644673400884) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 95509714830349899919622172) (lf 999906875724562440) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7584145509) (lf 129755526299716) (lf 7584145509) (lf 7584145509)) (lf 3244337)) (node (node (lf 1297071879068287000) (lf 107764152565768) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 14295834821) (lf 792710505600253964) (lf 14295834821) (lf 14295834821)) (node (lf 7584194609) (lf 8707863110767084290118) (lf 7584194609) (lf 7584194609)) (lf 3539315))) (node (node (node (lf 1409392645) (lf 9150422815860589019164) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567662002214) (lf 13154312260) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430150857) (lf 129752305074196) (lf 14430150857) (lf 14430150857)) (lf 139105067180221)) (node (node (lf 7748434236364146507923) (lf 8855392010868080934952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466535) (lf 1071934784021839880) (lf 1466535) (lf 1466535)) (node (lf 6510338141) (lf 108862657576996) (lf 6510338141) (lf 6510338141)) (lf 9482770506747171700928)) (node (node (lf 4093878285) (lf 9372062987713613070400) (lf 4093878285) (lf 4093878285)) (node (lf 9298010295745849426076) (lf 1153043558988234760) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255299691) (lf 140752253354076) (lf 8255299691) (lf 8255299691)) (lf 3547567)) (node (node (lf 88255274414894044026257412) (lf 882782497342382092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490503876) (lf 8781532961585907662860) (lf 13490503876) (lf 13490503876)) (node (lf 2007267) (lf 8781713150650979549278) (lf 2007267) (lf 2007267)) (lf 131954818023435))) (node (node (node (lf 2617319431) (lf 9150539909450900865052) (lf 2617319431) (lf 2617319431)) (node (lf 11879702701) (lf 999906875724562483) (lf 11879702701) (lf 11879702701)) (node (lf 16711753881) (lf 999880487445594132) (lf 16711753881) (lf 16711753881)) (lf 2089087)) (node (node (lf 7822230218758660702340) (lf 7084387488397454164012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 1071941381091704840) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 9445615761434799013924) (lf 15504007331) (lf 15504007331)) (lf 3244301)) (node (node (lf 990895282651873428) (lf 9150593983432754987092) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325167) (lf 8191020978444014092300) (lf 17114325167) (lf 17114325167)) (node (lf 16980517101) (lf 8707755018878469062716) (lf 16980517101) (lf 16980517101)) (lf 3211601)) (node (node (lf 11745435815) (lf 1062926485860220940) (lf 11745435815) (lf 11745435815)) (node (lf 5436465167) (lf 8707863078881247084556) (lf 5436465167) (lf 5436465167)) (lf 8121131109) (lf 8855446045267516456984))) (node (node (node (lf 221195) (lf 9150666010240467468316) (lf 221195) (lf 221195)) (node (lf 483379) (lf 135805524607056) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 9445471640749164757018) (lf 68725987057693) (lf 68725987057693)) (lf 70927023841401)) (node (node (lf 1253401) (lf 9150611975841031946284) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 15838576648) (lf 35738222026805) (lf 35738222026805)) (node (lf 1062975421309026468) (lf 107763951239216) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277083)) (node (node (lf 122606218043535) (lf 9150621013826612281444) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197695665) (lf 738667310071709708) (lf 141300197695665) (lf 141300197695665)) (node (lf 139654084813030) (lf 8781641078763290329156) (lf 139654084813030) (lf 139654084813030)) (lf 3342685)) (node (node (lf 89462576903014139050622984) (lf 999897533499818004) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 117661972979858) (lf 9530114062) (lf 117661972979858) (lf 117661972979858)) (lf 9298276040562678857908) (lf 7822176177757792567324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412499009715336232988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 135800692539428) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761367) (lf 84672327663636) (lf 1761367) (lf 1761367)) (lf 17114816699)) (node (node (lf 1441934) (lf 6862972514117985091624) (lf 1441934) (lf 1441934)) (node (lf 9002857885867424759972) (lf 891789696731021320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424664121374) (lf 990876586591518746) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002361)) (node (node (lf 102265185853586) (lf 8855446063959214129210) (lf 102265185853586) (lf 102265185853586)) (node (lf 106115557187741) (lf 990900775847247880) (lf 106115557187741) (lf 106115557187741)) (node (lf 7584145449) (lf 120959567364166) (lf 7584145449) (lf 7584145449)) (lf 3359031)) (node (node (lf 1297089473536032792) (lf 120952453488648) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1026937276696404100) (lf 8781442889593360089100) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8657969233) (lf 1153042459476590672) (lf 8657969233) (lf 8657969233)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 8412580074508629049372) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155279) (lf 974928) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101255833) (lf 8707709960891962720276) (lf 15101255833) (lf 15101255833)) (lf 141304224653533)) (node (node (lf 86321931657363) (lf 9150593959243499175976) (lf 86321931657363) (lf 86321931657363)) (node (lf 1368215) (lf 891794094777597960) (lf 1368215) (lf 1368215)) (node (lf 70925010313297) (lf 129753378816036) (lf 70925010313297) (lf 70925010313297)) (lf 3162371)) (node (node (lf 51129237020685) (lf 1080987069293920352) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592287) (lf 7231763265011608305676) (lf 4362592287) (lf 4362592287)) (node (lf 68726792478821) (lf 140753327095916) (lf 68726792478821) (lf 68726792478821)) (lf 3260741)) (node (node (lf 99517145063557) (lf 891811141905858572) (lf 99517145063557) (lf 99517145063557)) (node (lf 876635) (lf 8191246158425383026700) (lf 876635) (lf 876635)) (lf 2023651) (lf 6346436649659320827928))) (node (node (node (lf 4764917767) (lf 9371909845535072895004) (lf 4764917767) (lf 4764917767)) (node (lf 132504104607919) (lf 1071964475467087940) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867253129368) (lf 8191345242015231868948) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304358985967)) (node (node (lf 5838675991) (lf 9298023798844391161900) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 90165322481672) (lf 16711622825) (lf 16711622825)) (node (lf 7315693637) (lf 990882084149657636) (lf 7315693637) (lf 7315693637)) (lf 3162383)) (node (node (lf 1302559) (lf 9298185957018279116896) (lf 1302559) (lf 1302559)) (node (lf 4362592317) (lf 84671790792716) (lf 4362592317) (lf 4362592317)) (node (lf 1135039063399366828) (lf 8781641074365243818044) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342673)) (node (node (lf 15503515811) (lf 806229005224329230) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 9445795892225754628108) (lf 7449862223) (lf 7449862223)) (lf 8389566549) (lf 9150620972045170425880))) (node (node (node (lf 1206988891270258698) (lf 9372062967922403770396) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1532083) (lf 1112511168515915868) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861148) (lf 10335420442) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023808609)) (node (node (lf 10330428896601853558792) (lf 9372080991117006307372) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064504365) (lf 96762392346632) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 129754184122416) (lf 1892455) (lf 1892455)) (lf 3211553)) (node (node (lf 999903581552459926) (lf 9372063014101892137072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 96766418878476) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139654017630382) (lf 9445732872617296904260) (lf 139654017630382) (lf 139654017630382)) (lf 3318163)) (node (node (lf 828759099802173604) (lf 10335182874) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 51132995510293) (lf 140747018862606) (lf 51132995510293) (lf 51132995510293)) (lf 974935) (lf 8486258964412544385052)))) (node (node (node (node (lf 1204359) (lf 8264952078723155656732) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 999889285216452644) (lf 130304812916909) (lf 130304812916909)) (node (lf 103367511432038389123694614) (lf 90169885884436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 70926889492573)) (node (node (lf 1812127763) (lf 7084387486198430908456) (lf 1812127763) (lf 1812127763)) (node (lf 417831) (lf 1062926485121237000) (lf 417831) (lf 417831)) (node (lf 139653010940118) (lf 8191345245313766752282) (lf 139653010940118) (lf 139653010940118)) (lf 141304358904001)) (node (node (lf 4093878299) (lf 9150593972437638709312) (lf 4093878299) (lf 4093878299)) (node (lf 106115557138605) (lf 129749620490248) (lf 106115557138605) (lf 106115557138605)) (node (lf 8120999977) (lf 14764703824) (lf 8120999977) (lf 8120999977)) (lf 3522871)) (node (node (lf 1017911383462019235) (lf 122057803939848) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027736546106338197510) (lf 8117414146134136815628) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141303419363505) (lf 1071986461069115472) (lf 141303419363505) (lf 141303419363505)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 1008916278163537948) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 14898937907) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101239497) (lf 8191237155624174780436) (lf 15101239497) (lf 15101239497)) (lf 139104664527037)) (node (node (lf 86321931657349) (lf 8855464068462118993960) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825639449) (lf 1062930883167813640) (lf 3825639449) (lf 3825639449)) (node (lf 15101321437) (lf 8117360116132747804708) (lf 15101321437) (lf 15101321437)) (lf 3383707)) (node (node (lf 121506572230805) (lf 1080989268317175908) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575611) (lf 5682263784414951669772) (lf 12953575611) (lf 12953575611)) (node (lf 62129722662957) (lf 1062946276331094064) (lf 62129722662957) (lf 62129722662957)) (lf 3211591)) (node (node (lf 6641602578041397330052) (lf 990868890009886732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613965) (lf 999876089399083020) (lf 1613965) (lf 1613965)) (lf 2056403) (lf 900814493674995736))) (node (node (node (lf 13355901063) (lf 9298167905236374257692) (lf 13355901063) (lf 13355901063)) (node (lf 16174686381) (lf 108863664291910) (lf 16174686381) (lf 16174686381)) (node (lf 8255152219) (lf 8781650059574266019860) (lf 8255152219) (lf 8255152219)) (lf 140204578824383)) (node (node (lf 10268893319) (lf 8412670155297269645356) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 1153011673150554120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 64328745918501) (lf 1153011673150914596) (lf 64328745918501) (lf 64328745918501)) (lf 3326223)) (node (node (lf 4228112399) (lf 9298194964217533874272) (lf 4228112399) (lf 4228112399)) (node (lf 8657575985) (lf 693631313797922828) (lf 8657575985) (lf 8657575985)) (node (lf 69826572574767) (lf 9445624786226239815748) (lf 69826572574767) (lf 69826572574767)) (lf 3408215)) (node (node (lf 8486285992611741450374) (lf 882783600276701198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756686) (lf 7231817309306648477710) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16712114389) (lf 8264852999531353325596))) (node (node (node (lf 1417357) (lf 900814494077648926) (lf 1417357) (lf 1417357)) (node (lf 33538661720085) (lf 1153042459476590643) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353181) (lf 7231970438291049119770) (lf 16980353181) (lf 16980353181)) (lf 70926889590897)) (node (node (lf 1269787) (lf 1080973873409556526) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 891816085010481160) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407143526599) (lf 120958896275516) (lf 131407143526599) (lf 131407143526599)) (lf 3195173)) (node (node (lf 4362330141) (lf 98416222961672) (lf 4362330141) (lf 4362330141)) (node (lf 581699) (lf 9395896332) (lf 581699) (lf 581699)) (node (lf 62129856946257) (lf 990900775847329862) (lf 62129856946257) (lf 62129856946257)) (lf 3244397)) (node (node (lf 101166882300068) (lf 891797393312735258) (lf 101166882300068) (lf 101166882300068)) (node (lf 14832804051) (lf 8707709957593427836942) (lf 14832804051) (lf 14832804051)) (lf 2023639) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 548869) (lf 8264916049926136627228) (lf 548869) (lf 548869)) (node (lf 33538393350157) (lf 1062947928685772826) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443482325) (lf 9445615749340171108366) (lf 16443482325) (lf 16443482325)) (lf 17249018041)) (node (node (lf 9961593105863866925062) (lf 8855446048566051340318) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103916265447573) (lf 666609712007053320) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690001951) (lf 8117450182627737239578) (lf 53332690001951) (lf 53332690001951)) (lf 70926889394241)) (node (node (lf 87421711769747) (lf 8412553066105004310580) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570810925) (lf 891820483057057800) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108012517094375590) (lf 13153992772) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440943)) (node (node (lf 4362313753) (lf 2023432) (lf 4362313753) (lf 4362313753)) (node (lf 1459212463387459588) (lf 140746884644876) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 62129856716849) (lf 8191345269503022563398) (lf 62129856716849) (lf 62129856716849)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 7084387479601361141788) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884109) (lf 12617932860) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430036119) (lf 9932767252) (lf 14430036119) (lf 14430036119)) (lf 114852675792889672658288700)) (node (node (lf 10403111059) (lf 1080973873006903336) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 792711602964119560) (lf 1515687) (lf 1515687)) (node (lf 1843297) (lf 8781713113267584204826) (lf 1843297) (lf 1843297)) (lf 141303956119745)) (node (node (lf 1946329101) (lf 9298239982621621616704) (lf 1946329101) (lf 1946329101)) (node (lf 7084401006900703232156) (lf 1153042459476590600) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7449976939) (lf 122060555403356) (lf 7449976939) (lf 7449976939)) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 806234502648332300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126457260597382) (lf 8117450174931155845132) (lf 126457260597382) (lf 126457260597382)) (node (lf 679987) (lf 9445732885811436437596) (lf 679987) (lf 679987)) (lf 1008892084880957468))) (node (node (node (lf 1105927) (lf 1135017067730141212) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678124) (lf 891820490371940420) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16711950537) (lf 8117459186528457113620) (lf 16711950537) (lf 16711950537)) (lf 9445872513899808129212)) (node (node (lf 6641530511650192507012) (lf 6862999537914772619308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 84667764260872) (lf 12416622761) (lf 12416622761)) (node (lf 6913040483) (lf 8191237164420267802660) (lf 6913040483) (lf 6913040483)) (lf 3326217)) (node (node (lf 121508719730837) (lf 1144046260170244208) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325087) (lf 7305577262904345001996) (lf 12819325087) (lf 12819325087)) (node (lf 13429788191944845590572) (lf 8707746011679214305340) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260747)) (node (node (lf 8412526040113757855876) (lf 999897532962947084) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465223) (lf 8707854071681992327180) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 8855301930079440338968))) (node (node (node (lf 1188972293469052932) (lf 8855473069064303984668) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8855301943827497320616) (lf 1062958375723958342) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725718605909) (lf 738675006653104154) (lf 68725718605909) (lf 68725718605909)) (lf 9445881518900173848766)) (node (node (lf 14429708439) (lf 8412724198492798189612) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 655368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705543946405) (lf 9445732855025110859812) (lf 134705543946405) (lf 134705543946405)) (lf 3408153)) (node (node (lf 105014032031887) (lf 9372063005305799114848) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557171377) (lf 9445426597056309575692) (lf 106115557171377) (lf 106115557171377)) (node (lf 110621361578709332299202606) (lf 1153029265336959044) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3195229)) (node (node (lf 2751766537) (lf 81371847065620) (lf 2751766537) (lf 2751766537)) (node (lf 184725470445649) (lf 8707601871202370748430) (lf 184725470445649) (lf 184725470445649)) (lf 16443547861) (lf 6641584557038233780252)))) (node (node (node (node (lf 548871) (lf 9297933718055750565916) (lf 548871) (lf 548871)) (node (lf 59927477723173) (lf 891811143516471332) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416725) (lf 8707854072781503954958) (lf 16443416725) (lf 16443416725)) (lf 8523833403)) (node (node (lf 11879440525) (lf 8412490009113151242280) (lf 11879440525) (lf 11879440525)) (node (lf 134702859460757) (lf 792710503452475400) (lf 134702859460757) (lf 134702859460757)) (node (lf 105785658228184424664186958) (lf 9445615755937240875034) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926084087873)) (node (node (lf 86871888846994) (lf 8412580087702768582708) (lf 86871888846994) (lf 86871888846994)) (node (lf 95509714816837451367415836) (lf 1062957271447273480) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121016421) (lf 130855037943876) (lf 8121016421) (lf 8121016421)) (lf 3309873)) (node (node (lf 1297089471254331416) (lf 107760126033928) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 15369576645) (lf 8117360102938608271372) (lf 15369576645) (lf 15369576645)) (node (lf 70926084186193) (lf 999920069864292432) (lf 70926084186193) (lf 70926084186193)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 9297996768450533867548) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122137102) (lf 13289021510) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150809) (lf 130851816718356) (lf 14430150809) (lf 14430150809)) (lf 139105067049149)) (node (node (lf 1220629) (lf 9298113868637915480104) (lf 1220629) (lf 1220629)) (node (lf 1466519) (lf 9932275720) (lf 1466519) (lf 1466519)) (node (lf 70925010329681) (lf 11006509092) (lf 70925010329681) (lf 70925010329681)) (lf 9482770506746634698944)) (node (node (lf 6241361933) (lf 9372081002112122585152) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808193998979228) (lf 1071986461069115400) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1941613) (lf 129757271130206) (lf 1941613) (lf 1941613)) (lf 3178821)) (node (node (lf 99517145063587) (lf 882803942651101196) (lf 99517145063587) (lf 99517145063587)) (node (lf 745551) (lf 9445615748240659480588) (lf 745551) (lf 745551)) (lf 2007251) (lf 131954818023491))) (node (node (node (lf 4764803079) (lf 8265105201110486532124) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783081) (lf 999906881429028932) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253227720) (lf 1062930883168305172) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023726687)) (node (node (lf 7822230220957683957892) (lf 8412553061706957799468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 11006148616) (lf 12953526425) (lf 12953526425)) (node (lf 126459139874978) (lf 891802891542118436) (lf 126459139874978) (lf 126459139874978)) (lf 3260685)) (node (node (lf 990895282651873420) (lf 9298185950421209350228) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325151) (lf 8707529812508821061644) (lf 17114325151) (lf 17114325151)) (node (lf 16175177901) (lf 1062952873400860732) (lf 16175177901) (lf 16175177901)) (lf 3244369)) (node (node (lf 11342766215) (lf 1071955127001006092) (lf 11342766215) (lf 11342766215)) (node (lf 6375989319) (lf 8781650055176219508748) (lf 6375989319) (lf 6375989319)) (lf 8121131093) (lf 9150593950447406153752))) (node (node (node (lf 1155085) (lf 9298239962830412316700) (lf 1155085) (lf 1155085)) (node (lf 417827) (lf 135805658841168) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 103364428267546) (lf 68725718556701) (lf 68725718556701)) (lf 70927023841393)) (node (node (lf 1677910025) (lf 9298185928430976794668) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026797) (lf 15972810760) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099004218327990436) (lf 11811815472) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3326235)) (node (node (lf 122608365592719) (lf 9150666049822886068324) (lf 122608365592719) (lf 122608365592719)) (node (lf 869299194305118384) (lf 8117306059743079727116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131957436235950) (lf 9445723865418042146884) (lf 131957436235950) (lf 131957436235950)) (lf 3162463)) (node (node (lf 97318121824421) (lf 1062947928283119636) (lf 97318121824421) (lf 97318121824421)) (node (lf 1744981) (lf 120955809267726) (lf 1744981) (lf 1744981)) (lf 991351) (lf 7895963154052764991516)))) (node (node (node (node (lf 1106053) (lf 9297942725255005323292) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 990882084149420068) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 7231817312605183361044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139654890217658)) (node (node (lf 1441932) (lf 9150368779262130241576) (lf 1441932) (lf 1441932)) (node (lf 9002857885867424759956) (lf 76971182751752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105785658228184424395685918) (lf 999883785980477466) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304359002337)) (node (node (lf 1286173) (lf 1035937878343729216) (lf 1286173) (lf 1286173)) (node (lf 139100906021045) (lf 999907975236206600) (lf 139100906021045) (lf 139100906021045)) (node (lf 8121016361) (lf 122059079008326) (lf 8121016361) (lf 8121016361)) (lf 3424567)) (node (node (lf 11208532131) (lf 120958292295688) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 9445525676248111906828) (lf 1630279) (lf 1630279)) (node (lf 7583965233) (lf 1062971565098647632) (lf 7583965233) (lf 7583965233)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 9150449837458353291292) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 2023504) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711868617) (lf 7305793440084505690132) (lf 16711868617) (lf 16711868617)) (lf 141304224653501)) (node (node (lf 99516071190675) (lf 9298167911833444024360) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023591) (lf 81369229328392) (lf 2023591) (lf 2023591)) (node (lf 6510321745) (lf 130852890460196) (lf 6510321745) (lf 6510321745)) (lf 3227907)) (node (node (lf 51131384569869) (lf 1117015866312949856) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341883) (lf 7305550241306580729868) (lf 8523341883) (lf 8523341883)) (node (lf 59930565189677) (lf 882802289357127728) (lf 59930565189677) (lf 59930565189677)) (lf 3293509)) (node (node (lf 125906229469349) (lf 891789700019830796) (lf 125906229469349) (lf 125906229469349)) (node (lf 12175328519692063621130) (lf 8707754992490189996044) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2023635) (lf 8486258962213521129496))) (node (node (node (lf 10134610055) (lf 8412724189696705167388) (lf 10134610055) (lf 10134610055)) (node (lf 16174686383) (lf 1153029268759904324) (lf 16174686383) (lf 16174686383)) (node (lf 1117015867118911640) (lf 8707854076080038838292) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304358887647)) (node (node (lf 5838725143) (lf 9371810775139363586092) (lf 5838725143) (lf 5838725143)) (node (lf 9150449853405299277976) (lf 990882084149297160) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7315693605) (lf 999889283538616356) (lf 7315693605) (lf 7315693605)) (lf 3211535)) (node (node (lf 2080595983) (lf 9371972933313251541088) (lf 2080595983) (lf 2080595983)) (node (lf 8657575999) (lf 6936669403027247153164) (lf 8657575999) (lf 8657575999)) (node (lf 1957999) (lf 8117459212916736180292) (lf 1957999) (lf 1957999)) (lf 3375445)) (node (node (lf 11745419399) (lf 9529876494) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 81373390077966) (lf 6375989263) (lf 6375989263)) (lf 7852564565) (lf 9150666008041444212760))) (node (node (node (lf 9887652997285959254020) (lf 9372080982320913285148) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466531) (lf 1062970470351863900) (lf 1466531) (lf 1466531)) (node (lf 12839492372788973043740) (lf 120956614574106) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808577)) (node (node (lf 10268893333) (lf 6862999539014284247086) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 990888681219162120) (lf 33539064504349) (lf 33539064504349)) (node (lf 6913024071) (lf 140749300564016) (lf 6913024071) (lf 6913024071)) (lf 3244321)) (node (node (lf 999903581552459918) (lf 9372081028500401651824) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231119024) (lf 103363488743436) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1974385) (lf 8781713136357328388164) (lf 1974385) (lf 1974385)) (lf 3514795)) (node (node (lf 96768366002340) (lf 12013748250) (lf 96768366002340) (lf 96768366002340)) (node (lf 64327672045589) (lf 7231916388498450808846) (lf 64327672045589) (lf 64327672045589)) (lf 2040055) (lf 8855193845887406506012)))) (node (node (node (node (lf 1335431) (lf 8412526031313100505116) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 1062947929356861476) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967038163) (lf 7231862348601457147924) (lf 14967038163) (lf 14967038163)) (lf 70926889492541)) (node (node (lf 5570256915) (lf 8855301938875533361192) (lf 5570256915) (lf 5570256915)) (node (lf 417815) (lf 1071933684510195720) (lf 417815) (lf 417815)) (node (lf 123160269340830) (lf 8707854079378573721626) (lf 123160269340830) (lf 123160269340830)) (lf 141304224751809)) (node (node (lf 6241361947) (lf 9298167925027583557696) (lf 6241361947) (lf 6241361947)) (node (lf 106115557138589) (lf 130849266335752) (lf 106115557138589) (lf 106115557138589)) (node (lf 8121098281) (lf 14898937936) (lf 8121098281) (lf 8121098281)) (lf 3440955)) (node (node (lf 1351717) (lf 129754385448968) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 8707709956493916209164) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419347121) (lf 1153051255569743952) (lf 141303419347121) (lf 141303419347121)) (lf 3539325))) (node (node (node (lf 11074183301) (lf 1026930676673052700) (lf 11074183301) (lf 11074183301)) (node (lf 855780697969049742) (lf 15839158380) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15101239449) (lf 8707745989688981749780) (lf 15101239449) (lf 15101239449)) (lf 139104664395965)) (node (node (lf 99516339658901) (lf 9150611973642008690728) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639541) (lf 1071938082556772360) (lf 8120639541) (lf 8120639541)) (node (lf 141302345490653) (lf 8707655926492527198244) (lf 141302345490653) (lf 141302345490653)) (lf 3178761)) (node (node (lf 103914386186381) (lf 1117018065336205412) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 81373255860236) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930605) (lf 1071953475720052784) (lf 68727060930605) (lf 68727060930605)) (lf 3227975)) (node (node (lf 8412526040113757855906) (lf 990890333708189708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1941725) (lf 1062926485121794060) (lf 1941725) (lf 1941725)) (lf 2056371) (lf 8264916047727113371672))) (node (node (node (lf 13356032135) (lf 9371954881531346681884) (lf 13356032135) (lf 13356032135)) (node (lf 12953460905) (lf 135802974240838) (lf 12953460905) (lf 12953460905)) (node (lf 6241869851) (lf 8781713109969049321492) (lf 6241869851) (lf 6241869851)) (lf 140203773386943)) (node (node (lf 14429659287) (lf 9298113870836938735660) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 11811553288) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930162274341) (lf 8191345250811324891172) (lf 59930162274341) (lf 59930162274341)) (lf 3195157)) (node (node (lf 6375596047) (lf 9150666047623862812768) (lf 6375596047) (lf 6375596047)) (node (lf 96718788228421268288241712) (lf 8117261023746805940236) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69826438291503) (lf 990899676335702084) (lf 69826438291503) (lf 69826438291503)) (lf 3424599)) (node (node (lf 1384489) (lf 806229005626982420) (lf 1384489) (lf 1384489)) (node (lf 184724396580942) (lf 90169483231246) (lf 184724396580942) (lf 184724396580942)) (lf 16712114357) (lf 8412426952121298173980))) (node (node (node (lf 95118293049477) (lf 7895981169550786134046) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 1153042462899437660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135030266232471708) (lf 8117414153830718210074) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889590881)) (node (node (lf 85231410240267290920763402) (lf 8855446057362144362542) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738221977645) (lf 990895278289027080) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407143526567) (lf 122058407919676) (lf 131407143526567) (lf 131407143526567)) (lf 3227941)) (node (node (lf 6509813789) (lf 98416625664008) (lf 6509813789) (lf 6509813789)) (node (lf 680003) (lf 120955675049996) (lf 680003) (lf 680003)) (node (lf 8657969263) (lf 999907975236288582) (lf 8657969263) (lf 8657969263)) (lf 3309933)) (node (node (lf 1417261) (lf 84667764465690) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 882783597659455502) (lf 14295916741) (lf 14295916741)) (lf 2039929) (lf 6862963500321660567580))))))
set_option maxRecDepth 524288 in
private def p24018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82c68047698ed21e0c39a41259d0a2f140928b609d0b048409b8c9c94b3009452c4e838cb208f42b842e784ea0d1c1734e81825a04740988b5e9cff16ec28385749cfb12e423a4e73802e39ca73dc039027239e605180ce9cef04740988c949ceb007c0e04e73803e06f2738c11d16b91b163c186c49cdf00c426a86b88dbf395c3a640678f321b7a032c06700020192736c6cf1cb206523cac6af0d560b441b746e18f1e1b823afc7950ebd0b9613a82e48dd31ba43cb86f29ca3195c7284e6b8eaa1bee39386fa9cd30d640c84e678386399614482b89cc703c4013809b0161398607680c88c9316b42dd86489cbf195c2b84e5d8c260b92391c7990e45396e25584749c3b0a2406643b387660ebc70e46d38e4e1b4a72cc7830df1395e3cc87669cab07a40314e539ba211d2728c4c10941393e25d83e69c9b07a41254e4b8486025a724c0a3021d391e01280729c8717f42fc849c9abb0ab42e18504982700ac26d81e70ef31de41c44a5980e21b2436587970f321ba436081010016018a0f0c3cd03c2357425b8a590772390c25d8c131c8b016c71f4e4394b20ee425b81e1079235ee25d8da694b312ec52c4c07880e18142294a59896e35740f083c907960f341d983af094e35bc6038a5714b235ec6ba83c100b62ebc211849f093a0ea40aa816d02de05a432d84fd0a022c4c15c8c8f004a046c3c8807118861b2420480f90f2e114c37486050202171c04c83ec9c7f0eac6f04d5d896e07841e38e3f0976357270cc02500c507860f08e19096e38fe1dc83c71a291e4608d87909c3307841e38d048f2338ec04d8e188ddb1e0c37641e18f2207823d0c59d0ae107860f083cb094e1e841dc83c1175a303632b8a75884612723d0c1e1084607841e583cd094e127432b87a1077a2cec539c3ab11fb016c1d247a1879638fa3c8c1e107960f341d983af094e12dc211849f093a055432b879100b605a46f083a907562c442768c8d004a046c03886c90d961e5c3cc86e90d82040404c800b0136008c0318c41007e079c6654791980a0ee460841e183c23902382c40d0191180e3118213026e15146db80748b9309e413b8022881736dc2a243db83d2229a0f0c3c707920f6c1e583cd096e0ee41de84a71b4a361c60683ab00b60e941d38421084e13f42808e4303c2167404b41e1877229c453a8da514e60ef4335857111fa195432c85c705721724301840b0576251422b8601059e0b4c3c880971642246445387a104860ccc0f08705045d390e11c80969c830f24685470f8eea1c3a71fc4b71ad938f63aa876d07be0ebc2394e158062385271dc069005a049c0384e39896e0f9a71bc02d00ee36dc2a1477f8eea1dfa71ac043072937b62fc83491bd919962fc86649c67028c0114e3184e602fc16482968dab1b543cb86be8e931d241db4e2f8e621d32716c0311c5701cc714c3df1c4f1b4c39387549c4b018c361c78f0d851dee3cc877a9c470d0c34e8376886b10d425242dd84da0b72710c2a9054a05c270fc2b306ed387604d81009c371b5c398c7990e6138660808e179b721b2270ac071070e384e36987270e711e7e3b787970e951cae395872d0f3d384616381fa9c1f07442834e0b867e382a60bc2b301f52d165a2811b182d383606b83e90831382e0e6824f047d37ae2fb8dea83eb07d415883769c13108c24f4e0785a603ea702c3fd0b8d380e2de86449c0317dc16a8dea9bff0d342b74dfd85620a940fd46098bee0b5430447178bee1822378c2a10e2e1bc2140c26b05011e6e2fc86110cc11d663cd87589bdf09cc19082c50bca0a5a3c3c5fb1bdd1c0e3c387029bf72dfc08f8b5482ef09cc162829682e705cc15981769bf3063c6fbc6cb1beb1e6437a4df3899213a26f8c5f70bb637bc15386088f1317dc2ef82cb0c111af635e87890b511b9e38986e69bdf132428347138f361c4a6f6c6150cc91c5635e8715054137ae2ec86088b7f16fc15c4de984ea17e430a85c6852b09cc14a429984e60a6244ec21319d50b6e13682da8f97184433147bf8f7e1f3429e87ca8fd3065c0ee46e38f061b8a325c27505ca16cc15c429384e60a4a323c64b0b56191a279c7e911360bdc44e42e384ea0b8a276c5fb03aa1334282437989da16b4279437586f20a941ba4975924a25cc33889749bcf179c2744de585a607ea6f1c36d06ca0ae26f0c4230749377e6eb84d50ef31cdc29186bb8d761de23bec77d0e671e3c399441b8bea106a6eec22f05421c1c38bc7950e2d1c263c387089bb709e4070897083fb074428441f783ee0a9c0fe4dd983b213242824dd786f6135401583888d7301cc36686b90e660e226eac2c506e5374e3678dd18f061da26e7c37b09be00dc1c44dcd89ae079c0d44dcb8052079c0314dc9806e0dec1c481ad1b8f1cdc380c7750e01371611580868dff00bc37f807380d201ca6e1c1e31b83013c031408780d6021a3c5c4170e7716a43ae879b0f151c463cb873a84ff09fc15087110f421c526dfc0f1031d36f60298086817b0d3c30880bc9b771e5c36a4db98f2e1ba26dbc77f0eea1b4237fc1a90d9a1e3c37f469787d2105a05ec5f909321a5c33240b5816a02f401149718bf6074415c48c5836206e401148c3918a25c428d88c2918b143428888c49b6b14344a24db383a214126d8c42b01be115a6d7c07b02a5) (q (ReplayFast.packedGroup 6 0x1b0c22d40d5809e116406a4f2b9e5639227c1c04f1da200ac1bd86c10e7a1d34030839b07be03bc258818900e21e3c36684170e66175c1c444bf897e3aca208c0271c25100e20884029f0304e47244f7f9efa389c7b24f7d804a3dee09780709ef33d841ef4f779d621afa7bac0150d993dce3a683de9ee33ac43a54f6f896e055c7b6c3cd1ed20f7a7b5c6dd0ea93da63a58dbb1c293d9e0ab80849ecb12dc1ef4f638b1600a4777876f1ec31b1c3aa4f4f9e9e0e727aec3c71eba1dd27adc04f1da300947684f598e4e0452770c3c7004a3d647708f5a8e7f1cfc3a74f5f9c4e01c27adc04f0d821cf47ad4f5d809e01c436486cd0e221b0c7adc39d0a2a071a6dbc5431b6e01ca7acc0250ede3d5e71380729eab117c38d4f53804e013c3b7874f0d86384a7a8c02d00e53d3e2888dc09b8f371c1c44f4d8e620e1a7a5c02b07a6385470dce1b07113d260b48e489e8f028415c4f4587121cdc39c87010d8e3d0e0d48f41801a018a79fc0ed01993cf66e381a89e771b1c0314f3980a60f4c042478b8dae131e3988dd688bb109c1d2445b80560e1c3c5806081ab117422d802b0736018406a84c68f170fbc73044c7870e0e241cd839d07e6131c3c54ef182263bc40874f37870e1da47624f35884614141d44f338e861d92798c7350e721b8c3638f2f8166002c030409b81363c0a1a4c6150692198a796c049006a384c74d86b09e570d1c08946b1806a1ac2378c6c5031d058637881609e53013c0138e131e4f1afc3888e5c9e4b055c70a4f2383aa13340ce4f2182aa392278fc6cb1c753a9e22f8f03095a36e47534f1d87aa1c6278dc2c9052d3c660b6816f05713b162568ec49e2f04f478ac0a302253c4e3608f118d9638da787c219012d3c360d980229e1703c471b86cd1e131b0c783c1e700c93c1607c82b89e07056423181009da3049c7688e129c3b03e470e4e7180ae016415c475d82ce39c220bc3e9082e0fe43acc7590eb93c066d884a48dd3117c0ab81010dd2063a77fc45f02ae3abc0804efd81f203dc15c4efb8e1208b26ecc13d1bb13be602f82b89def0f5c0af80849deb0d1c1724ef3883e0fb2778c3470e4d3bbe0f38dc09ddb01240304eeb80621354771cee300e1384e07880608717384c1c54ee9840601ca773c0a3018e06bc0114ee587a213e41cc4ee39c260e22770c6cb00e53b7e1ce822909ea15ba75cc3d11d713b763c3856e9db7077c031470580821c1276cc0a507d93b5e01081c081a33a5414b40cb81a200640654ed5804a079c75d8e9b1c313b4e1a287269d9b3b340384ed19d0e01c2767c13507ea1e3a766c6cd0d860182358c3f5070d19a635986b10c2219a2765c3490c2a19a2764c4c90a0939761e88e5c9b8b0f646e24ec788be0412762c45908e53b0e36980709d831b240384eb989b63ae275fc7110e5d3af621380ea9d77136c1c44eb9871213e4397871107393ade2f186449d6b00e40674eb38cae1272072c0e101ca008a758cdbb01093abe37686db01093ab62f384128a47135c2914eab8452021a754ce9b07113a9e3b284729b8b01246e24ea58a36018a751c4590e913a8602d822901193a7e0cb80228f47117c08144038806171a390c7210f453a762a28e93876a11d2273c4e309ce171a1c5c3f5071539fe26484ea9cdf3a7415c4e5d89f20e7271bc02500e1385602480849c1f01240434e0d80b602326ecc0a3019136d62508db18c2a0d2417247a5801602123ccc021018d1e5e02486c91b76021a3bcc37b0ef11e462d98e7e8f1f01a470a478d80da1e423c0c0691c6d1dde2fe8db08eeb0f1c749476f878e0f8235cc37b1cdd1a5e1bd86b88ca717d4706438786f60e1a1c5c37b07150e161bd838487130dec1c4441d8bea107220bc5f5082d18062fa86968bdf17bc30044198bea10622f8c5f10ca503fe03680fe820b01b4082410380da040a1ccc37d07310e761be839c8e5b143c6da410180da0402141c26b0505020e0358082810b01ac042439b86fa0e6a038c06900e101d6034807480ef01a403b472784ea3972390c72d0e411bbe39386ee8dcb1c9c37246dd8e4e1b7238dc7990e351bf63cc86fc8ec71ddc3b1475b8eee1d6a3a3c7750f491c963ba8724802b1e3c00a473f8f1e1cfa38cc7970e311ad63cb86b48e8b1e5c3c047438f2e1dba2d4c78d0b510ede3a383b68e371d141db47198e860eda150c71b05411ade38c82a0802b1adc00a46b58d6a00526dec3d300d636f26d9c5fb1c1d1f2e2fc87ca9abb17ec6ec41fd8bf607f2330c5f90cc10ba613a82e88cd317e433446638bf2198a333c5f90ccd02b613c80ac852f09cc14b45078bf6141a285c5fb0a15140e2fd85028f0717ec6d945058bf61412284c5fb0a11067613b819c885717f421545b98b7235723b9c7830ee5077628081dc9d3b0a240634e9b8e621b0274cc2310fd11e163ba87848acb193c2b24e97847215ba74ac03f03811ae6018821109be1ae2749c0691d251df63be85429d2300c47484e93804a3a42363c7270d8d3a461f0874d0d9601c2654c21119513a3e1d78e8d8c4611d20e3c04f1c3106fe0e3801b037d39c60b182b89beb301c2e3471d825a39c237cc2a10e5a1c72375c7990dd51b1636286f88ecf37d43b34b579d162d5c08f8b9c9d17046c0978c7e9d1307a40324e878d821b2e3cc86ca9d0b) (ReplayFast.packedGroup 6 0x21e0298dbb0e223b7c0434c3586b2092a60bc45f023e0402605c131095a11647464bfd825a01da58ec02b070d248e018838692231c446dd80531f66021420a8fc4921f012476a48cd809e0e72464c20b00e5226e097878d88ea3b0c3b646f7838207140e88e108d8b385c038463b80b637822f7c6370aa9178e1e58c2e857f0afc2f7405d80ba3be22ecc1a10782025a23ec2b503f511ee0b481148343068423d8fd70c76178c319863f0bb21bdc3c68c35077211f21f2c4bb07c911f601380af1a8e11f45d5808f202a300c07884bb06b601240ca86c51c2511f66a38027026601c4365874d113635647c783c9079635c46bb8423093a197c229900d09760d6c23e883291371b3436186c90e220f1c027839b00c2105407684528f1b0ee458746f7834211ec7eb863b0bc618fc2ec86f7163a2c0c44d83af07920f341e583c716522aac5978b19011e08e402d8a9d011a05540b4878d1595226e01a8f73119a2a740478aab09760d6c09483df0e961d5438886fb032a0644076815f08a62ca420a84231f662c6241bc4bb20151bde6a78bfd034211ec7eb863b06b604a407886f7032a06342598155106e2324027889a91933b4460583d31137365c80c849e906f17642f1863b08f606845fe8d4f025203c47eb835b0dee065405785e50bc218cc31f901b08a6305c41b46f7806a1bd437b86cb0d8623342088049181520de229812906b602bc259889b0d12244441b827d1b2e336446481bf00f60524048889f82d2127a44dc89b08a6249449180af1b2e232428e889e91930b4c07d80db093d226e12e8263037e336413e890f1192068c44d501b81e204a41ad80352036302c4668ed10d9e013c72c819509664062605cbbf011e302a80dc415006a012470986bf1b761c4477b839b203336042118d969a9f2ff40d08fd706b604a407884bb032a39643a8900a97fb06847eb863b0c7e353c01a80f10976400c5fe808f203a406c8055011897612cc6cb500380920f347bccf7900c130d61dc8d628eef1ddc2274715809a1c520d0c47d03412e7e26d8ee29063008400d80cc87f30fa41fc481d868240320d0c63f0c6617842f1863b0bca3f5c23d83b9186a20c46a38d6320220d6c25d881d10660dd4801825f037e201c3f881a1199120c631f86330bc2178c31d85e51fae11ec2ec9021186a0f0407685ab173e406441886f50dee1b2c3618283153a2efc25d885720460192418c35b01da06540c684b3097605546cb849f1c92128421c883106864032811c51d10b54066048835b023a04b45df8b63097639247a48155179a064c1e48e591cf31d441ef4b9f812233ec5cf9019023639e464080191c92044c0b382e4a03312ec141885b0d9e1b2c72c874d20320652418c35b106204740968b62a043032c61a5017868205d41548372986b30d41ad83c1189e025c5a784bb025a2074419900304be201c0df90170fe1407e7148070a03b049c0948b9ea0371d343aa86cb0df601c45cf8a9d06b603c40ca50198d160f9a80bc1a118411b5602483cd1c2a1b547fa50159a8e04a461f501384ca3f3a808c12d023a2eac73d8c8aa01f046c14144179ec2019206bc0d7082d40361678372a01716541f34e79824e046c61a8e791901402628d83e0a00f0f2c2c383e0982f0b3c60b8372a00b0554046500384b60dd277ac1131dea043a800c0371d753ffe01f80cd1ffb00840e14ffb87a63eca7fcc3cd07bd3f5e31d86331a69233609980709003083403b47fd828e032a181c34f0ccd0c06181830505f2240217bc30105e21ff4176880085e30c0417882f71191231e1098ff891533f5c454851311491ffe0248f7700c50c063ff88c7060223327fcc20d19693fde0158ea91fe9037606e80d900453fd601580609fe700c40394ff1879a021a75ac27304f23ad27f7c02b005228327f6c63908fd3fae0f288bc9fd3045c23f4fe78d961d341f04fe589aa0e22771c0311dc53f8e07180229fc313f41d44c1386f6304a7efc5fb0bf215d2041c0490105228e26b88a29fbb0f341f04fdb9c5e0f827ecc1e903ca2b62433c51710cd3f5e28f851512853f562fd85f90ad93f4e02480629fa300fc0634f47807e032c06482731e8d3f3e7e78fd1127a14744a24fd18a36147c49f4fcf914e22a428c88a29f9b165c3b74fcb88560e7c22b4fc98a4e0f2c38c4fc78b260f8a758c0491d621b223d0c6570f41125e0aa8415092d3f160aa849e9f871e940804fc18246117c0804fbf826a3eac6e984729f7b3d943a687310d613eee22c83c90e353ee636686cb0e661d341c383df07de129c23f4fb780a60e72729c0311ef50ede72983b69f6b193c24a440b881601da7d9c05307351da63b484769f630e1c3b484729f5f389c1f14fad850e031a7d5c02d026a01c27d4c04f07353e9e71783868dcf048c141c03100e103d614186e701e93e960ec850483a7008c2e481d305713e8e00b801f038936de01784d71b6d3e8618f83729f3f0c9471842e782120b9a288c5111152229428788a28a23144428e8517127514464a18511127d3e762c9876e9f370f341f08f6b010d3e6630886649cb7116472d4f97805e08440394f959cba00040384f938b3615ba7c8c3cb0b020f827c7c59507c13e3632b85729f17013c7c4ce5d0b023e1e39f876e9f0b04bc7af8f649ee71b2c25d8f7288b7))) (q (ReplayFast.packedGroup 6 0x5a414c826706d609b61df826c853327fc11780890fce00c452081ad04d61554268907b02d2077c12f8783053a0a6409d832b1d960a7c1d483a7077e09b421886ae853f00c484689931e4e296a136c031133601c4365874d132a28c2135ca41006219044cd89f2845f27fc1bd8069045e09ac046801d008e3dd408b811b025a043c4fc426b845e27fc2b88f9304da09ac1c18089069e0a7c13382d3099213bc2d585db0bd20b9448589090a3e2262169c26d04d615541739045120e242428d8898853f097c0e881f9058e0b4c05e8555031713441df8a451dc502f61a7826d04d61c9c05e89010f86062c482422f93fe0dec03483bf045e023402388211ee908be1df89ff0ae23f547c9834f045e099c1b3836b01fe0a6c33285550b5616ec31240ff82aa09a40b4816d205603fa117c9ff0ae20d3c7c9825f03a207e415482c7045e05d414d829d86520424197429b8c6e3e62117c24320e6155c14d829d13fe3e4c0e887c1045e1c1c3af81f9058e05541df85710b4e0a7c136826b090205a424d882301fe240c1cb841c8f8307e416982c704be09b413588f911ee1f044118187021220424ffc0310472022c0d68a41210627f601885550c8220844f9c0710d961d3483e49e98116099c1629038930728c44c18a40835b289409681ad1411260e1e589831efe28e24d1c3cb07bd266e0978a3881ff09c41368031212a01c436486cb1b721d3407f8a0313fe419c4fe4821904242524cac3cb132a0f7c7bf84bb14f926564d1899b132a160c7c14821822e04bc0938e4913d1207e26d90748fcf09c41368031023601c43648db9200a03fa173c26b0aaa0efc3099045011a2914173881f1042146c3f3482383be07e416382d5104613444f9482384d615541df831b212a207c849851910452916096812f148927ce6e389f302363b8a6e3c0311b8d4256097811b1405371e137826b1b8d424e18d83171041371e6e381aa8acb0f542b25091806241e43b7508f871238bc82b508389a2420a846c03120e90c3e83989d6835b00c403886d10e4a09b4135820d035a0c3c268908b8c321552844c28d037d421e7c889fe9e3b389c8134eff806e3c7207ac2bd01e93b9e08f8efe8dd300fc77345d3823e1ba2180c79b0ba50bc618082f0a0cf0f1c7b24f5d804a3d726dbc2111b6d3ae601b8eb89d4f047c753460380d2180a7dbc02720cd2ff60128bfc9953084c6544fa1858a3e827c9c2391f253b3e1bd8ece87a70f4c7db477d8efa0e22842c16f069a0232822c32120893e7e2f28f9ea107290483a8a30a103134483a4ee989b600c4774507fa0f20f82185ca2500620c2a068c0d1037d0c2e10380730da21c941855073877e41ca83ecf91146141ee83a89fea0f338bc1c441ad806208340d68072a0ef036c0bc5073a0e628e2774cee9040606b63688701035941d61c48e2f1f213ed622c84908f3f1e7c24a44ab89563ed27d6c0f91f590c2e103830aa0e728c470bc12f05061b2c83946e782461b9c70b8ec6a0e71d343904ec784e209b47634f7584e209bc0188f75050537fe6ff856ca0e3028c81280228f0713243c15019807e40621c5c03107163eaa837c58b1a8d41b625a83e2a0d70f3482e41ad84de09ac01781aca0d30dec3c7506784e209ac832c0f10161418e09e8e48861709b4135812d06b20c2a7fac04f1fe941861e388cc87bb0f2c2c08ebb1c5e0f72817d0271c4e40ba82fc1271dd50ece08c83b2a0bb162c1f042db85b6125282dc0b70045416675283e0a0af0f2425483de9e370f2478d4e659d02399282ac0491ded414e22c8474a0a307a43078dd6a09f0124208409b8232026a372c4b700560fd4078812b1c7a1b1c3728f2ea09b04e47a4504b879615f41f04e7988e60f246e88e78a09303c43d84f6983ce00a48114f3d879a3da47b24f3b8e721b1c7444f1d9e7a0e2278dc4b107bd3a7e08881150146054a390c3cd1ec9183e79d87388be3116478e43378b161dba16dc3370c1e0b6c39085f0821b028c0864e8180be3a7a312c4ef077613aa1c9c39309d20efc20945d38cce37b41a1832a8a77174c306853b0c492d5e7408b568bd717ac0618f1aa08f1cac3125045858a179414a504381b605c2820c211195d0afe2e882bea07f0d343334345868a15c2758c3cd1d6238da78fcf1f0e993c4e01280491e26018a14cc2c70bd206dc14c503d89a23b8a81dc51b1dc540e61a08372a06f165c1f0503585960a5a819c2cb0bbe0a52043c3d3010d40c62ed8608a05f04bc03a502d805e3ba231fc63f0b8d1c560258714a057140415c5029840230d2813c4b707c540860958dbe8e07013c810876e85270b24149456780b61d4c2b38785076a15820f6c6df08e9056e35b870303d90146028815b01093dde7bb80609ceb005c73a5025803e13b41d34eef80523bba281c4c90a05408e1e6804907c240867b08062a03b1dbc7b081c69bbb0ccc6ee4f27809e3c9c6e0501b826239a280cc28d0379405609d8f489fb7374c03a4fd789ca13842e34fb39f5e3eaa2b3c7530e961e143a18495091e055420a808d075208a427a85669f1f19342b34f8389523dce1e483e29e9f0f840f083e69df30f1c7c14edf80b613f41d34ec380561d343a5874f0e621c443618f4f0711384e1e5857d07c538462cb83e692230f4c4884d4f87960f826a3cfdb1fc9) (q (ReplayFast.packedGroup 6 0x1d5437d874f0d861d4c38781e900c6011c6808359049234a44088229208924663a68731163a00ac1c484d107de3dcc61644479dd21d343988b1d00560e241f7874f0d861d4c38786eb1a9a19ac1ae84bb200a0dd4323866b03d2169403280630492246c48c892701da011c1148447011a264c492866d1251401626882211ee6280c62b81e900c609240058229011a05540b48c171835353677490050eaa1bec3a786c30ea61c3c01581e91216018c0238d351a9a0d641248d29045212dc822c08d02aa406a6a6c4c1181a3532802c74d0e622c74015838909a20fbc7b98c610982242c6068c489dd31d3c3618e8f81e23a22123c22903fe091a07ac98701e908ee036908281eb03d411d877d159d08ee11d8f1b16522b6401b85971fb241cc26d8779163213d4391c05b0a8b108c1d4423ba08a2b62082c731200103d65768593020a03d48038e3907822c9207ac0f507962bba07ac3c10e9a03d400180350e4608ec2c9877b1d1e0dec38d8ae91f76117c2a282091602413456145458a8a188c5704e8f95622afc55c82090c46149c2a247238e9a0f04557823b028a0dec84c8ae881eb067c3a683c10eaa1bec3988723070e0e242eb8e8f15d212dc7de8ae104120d6407a4e8f871213441c383ef1ee62abc3588ae88477149c577410595da164c0828e3907822ba2082caed0e9a395c375873104760ebc1e48aeb07822ba425b86b1155e3f94002810515c204c47474105828a3d24560811f020a3ba423a423b8e9a1dec72b859320de000c0028035155e0f0457484b704762b84782c2090c463a760988e9c847712dc4c286eb00760dec0a2828d2132426c1f780cb019e401406c823d04763c1284dc3b50e62395c1c2853508e1401614686e7019e2b0400e9005182d426638d8fbb08be42565758f49158103d6311901b0262065418880d301e93dce01d8221028a0a3478ac0cf172f00840e24b9182723c525c5cf73151e00ac5c18b8b212a2e525c5cf73151e2e0c84c8b8b212e162c20e83e71722129c25d8c0d172d426601583c720dd3dce7b98b83151a00ac5c29095879641ba849c04f21253dce2ab8b830b262a3484a9097083a0f9c25384bb1702108c7b95097898e1d3284ac02b20de0f1c5bd50939d861dba79fc18f01323cfa846c64d0ae9421e2048dd8a107117c7e4507d84e609dc0e1507b806a41ba839c5970ede41167179000a05704ec08946ad8c9a1ab27d7c0db0571042e070810a9eeb05647344f73970e2e047598b848efb13542c98037040a41bc1d8877c9d4305547504f57804206f23fec28d0ff939a608e8e6882df05bc78fc23d1c19399609e90630146033c0b181671cc93c3622c84ad08e13a2e22f8e8a9dd3186416c8edb84420a340a2832c9daf0a341944ddb8272028c01d828d018e03e47c080891bb53a2e08f84729bb7028c01d80231f02065c3ae4dc7847a05bc0464d7b86ba12cc0c84d518286130c7f64c9780da117c8138fc90e9530661109018965b029c08a4a7d814604e40644a5b814604ec7e8490380da240a522c14308fd0d1e0aa8e0c82170d1c0858174948304e40864767826212b460587671cd128f625c8a3986b60642518c127023604bc60c4a2583763c32510c0191dad285e1398277038928260f88289037d280e0238edb1ce927fe1068cae93fb054c135814e93f3117c091847493eb023400e811493e717ec2fe805b075127a608b812d024e3a2c6a88f491865275e25484b51659266e01889959eae0f824c9c4990936114a07bc05702da109405080f701d518ee590863b1629260e0978ec492170f1c484c04f1d85241e2cf82391cbd241683c8f1a9207118c38c490184c606fa47cc0f10822002c05848f7809e3972134c1f104d1226622f8459192d208e23181590205208623a83af07bd204625b84b11a4d1f9e13982750659169e13c82750225115e07080db1fa10c3e2588d7a802b0054187430b895e0f7a00ac3bf08ae0c2c00a84570446169c00a82230fce3ba450847e78b2e0a7a2d3cee9142d115e2d38a21002a07fc018807314720dec034826f04e21b2435a80470d961d343e1845714611f0e0b4824d01191f060978ee28dcf028c09d86e68e0f028c373c03f051a033a2d3c9f50dce28e222bd057147910762588f72802b0054173c06f012d0b4e71783e6853f394c365829b8e9a38e214cc74d1f050056839801513ad09b67d78070817b01cc1e58fe6802b02f42cf859b04ae0052134c285037d0056520801504d109ae0518114802b09c4137803106f601a400e8047011200547ba874f022e046c087908684d31f9c52089f5011a05a4136422f897606b678f83e6831717a414a40bd817a0efc4c140ff8bfa039c15c40bd86f601a411c80bd011a011c7ba83bf104102f611c8571035a03fc05e8267031615540df869913d102f611c8571069e02247c9826903e2097c4b88ddb01b623142aa80bd035e06d401140ff847215c41a78fd51f2606b41df822f04ce0d9c1b580ff0cca131414d85bd0b5616ec2aa871709a209ac0b190951dc509ae13483830572065c2809019075a0e4c07d8456845f0efc11c8571069e02247ea8f93035a07c46ed80ff053623142aa41ad93fe08bc0d68a4104d627f42688e0d211a0a7c4c981e7142109ae1178a41035a27fc01880890fce09ac2aa84d120f6) (ReplayFast.packedGroup 6 0x42b62048e4c862b0c5408a49ff93fe33ea855c3c707bd42a60e981d70571090615382a50481275e4eb8b21095e2c9a853c4bb1a0542963108e5aa147059415c50a1843a17ba84fc2330add42563108478a117046c64f507d82ae305a169c2d3071141ae2bb905fa1162082822c17f03123dda195c47505b218641954cb589ea32d280dc3430ae13a660968cfa846708cc74c4b8b84f22e2a775c13b1c913a6611b82b89cf7389c7294e679c762aba698c389070e13441f78cb3807e085414681471e2931ee096812f15fd280601f907d003e015c73346b984e6280234bc69715ce375c39c86c70da61a5c29783831dd61ae408b81ff042633ec71d811b2082309c5f481df00ca03b452d8c74985739ec03246978d2e00c426a8fe50e721ccc369874f20d6241471d8eeb022e046c5529095155d1a5e34b86b897eb3c645ebc05b03de140474c479789823aca34bc52f00620e0c0ff82130d2e1e5c80d8bd711f213542c58dd71dd6241439c8733022e046c363874f07ce06247fb8065008e077c0468bf5182a05a46154bf597d233fc7a48c6e97d300fc1469045203200840cc8de7019d23e6018812701e238ec77186cd09a21b0c37080651cf623e23cbc2290f2e2f5c11c8cb3006213547759075120a045c08d8d311e9231ea5ebc03117d213542c58dd720de3bac39b87330762045c093877f0e9e2f5c2a08e4f051a18645fa836b065d32ce01884d51dd641d40938c2e8d2f32cc34b905f183932ce84f8697006213547758905022e046c6598f4918c5427e34b80311fda2f7a84ec7110d91426e6fb8070a133085480c50938146376a841c36b04cd05ee1e6874d0e961d3c3658dbb0d8638dc70a817b1dd9393e2c78e4e9c37036c07d479780620f3470d879700e509a610a8268a0e7084465b5053842a099a826c5270af215027bbc0491eed15ce2fc857288e31164238401b8042006c0674b0188b22c02822c2152111406e0188fed879a41ba7d3c5270afa150a7b9cfa707c13d360aa8e089c37012401883cd1f36383c29e8e1a9c0b0fbc7a64407880e381279fc11b02b235ea73ec61d1cf92c7658e81591e7d296e1468a5a9c5f27cc53149a39c5e268a786ce271c6d02f62be80bc9dff12b48294edb8c722912753c13d08fd3a3e0a3847e9d1304f47a44e7b83be09ec0df4e4d828e3fb2223c0a1088d3876204847e9bb700fc70e4dc98eba3832362c11b0d8a2c7264dc19900452e2e13980cc88c314b42308718965714744304b1d82363c0a16bc28505ad158e1e5856281eb0b9c07a4a01858a0ae248cc4390751240e018906e8ed71054227476787aa240a2b1c5270ac516361f78b1c8a8b10540aa8fb488ef00ac2a243698512032a188c3cb1655040e3a687311b9e2b3a07ac0f502062e2a104c02b01e209f40948e4d1b91040e6778ae71a4211dc57381031a4224641b48cfb06b2082401583c11a3e163468e8c0b0262188c79b876b07de1c94188827b1cf631d22c6ccfb02b21d9c68e4369807200ac1e08f730b1a1cd439c80470016013c6e886c70b9240141f78d1f1d1e0da46ed89f314bd0da680283ef028a00e42e48221051a0f045008c951e1a186430e8edb065e326c19e83691d1203b47e88f410142042c15c81cd01193a3e7538d1c92332b9c48c8d20898f131c3604e4d802202c22c6c02b1ee63a6c031806103be03b47a04103820616348268c748b1b2b9c69083c11bae1ce4363858d1e62309a2c6ce8f1895040e5738d21020611de77f8cae82072b9c69089192036047c6eb87370e5e1cd439c870f1b723744363810319f608241ac858d1c99040e22f80fd04420514146900507de11cc23b84a70c323b6c19782d9067a040c17481550c2a128280dc3c11a393d060a2828d183200847e849199232309a77fc02b1b9e137c10281e30e723bfc3638f409e6300ac07886b107ea04ac7985005851a051401d80cb019e03b4010806503be30627b9c389070e13441f78f729fff0d0c3334f9d80c2018c07681df1ffd091e20082468ffb10243fe4f75807e39925c5cb7d01eb03d45c54f3b81e23c1a6a6c4c70537162c14d4cb5845215ca07acd4d196a03d41e084c70e9a162c71c8cf09dd31d342c583e69cc300ac8374ddf8b1638e26a6c0f515bd32d607a8cf48efb14041d44545879241ba223c0a302e9091e0528ef281eb03d412383c1088e164c3be8cb500b6425c78d8e390a8a337a65ac0f5048e0f04223877d0b2632d47ce8e3919a132d607a82470782425c223ccb51e3635342238da29a9b32d46a6805b1bbe108c1d484f50b2e304a6efc44719c135362cb8e390ede362265ac74d0e6230d68008cb48a8b07a46ef84f50a8924660788f3b1bad041608286c090233d040d347798b26082461a46f7879641ea123c24701ea0f042c9802b212e0f9c71c88110dee108c02d84d503d20ea427a87788def3454124c3c72125091e07a82490782091c8038da9088f165c71c42478b2e3ba437b874d0e622c741f787550df600ec1238c2d1a020d6469788111a523dd40988d4d18f1091e37b874d0eaa1bec3a9870f007634cc01587310712134468083591a523e2c25b901b1a32055402d8e0d048e111a37bcee91231111e21183a909da1bda124c0f50782165c1248e391a5109262238ee9123209226a6c139014639840ca42498056)))) (q (q (ReplayFast.packedGroup 6 0x64a1e8c0070475064e0c980b3067601541e8448b800e01c21e8c57d07560f4455d84b1083a0ff422c83b915710f461d583d1153612c41dc8a9908b2384c1fec05b074e13d447e84150afa0f2c3a9874b0f0a1d0c2b18ea109210f461d5857d079638ec7d986cb0e9a10741dc863a8327016c19d8e3f03250e0612b8e0c8327064c059833b00b615f41e583ab11fa0e9c20a84f507022d34258841d0ea61d2c3c287430ac608a470681551f6a0ee45a5438187720e04709874d0d963df46144381896e12c462a419380b60cec71f833b0166140c078805b04860eac1d384f507720e0470983d10ea61d2c3a7875502561e1436186fb178a27044de841100ca002400781eb03263f221e8c57d1c261d4c3aa86fb0f0a063c7508562870312dc2588bc486ff0f2c29040b3867601540598c451692016c71f806913ca279c55b83830a4e31341ea83b9189642d47be84590d921b3c38c8dd107020dfc4c18eff0baa186c0c2c6bd0eae0fea059cae700aa344c078833b00b615ec0598e3f177604ac19d8bbd1372016c4f98557075623f41d3842709ea0ff45e1818502aa056470690e716ba08c412b8d5d07a2181c7e7418591fa105425683d5091502ce2bd805b067638fc093805b13e603c42938557075623f41d39025084e10842dc85790c7e02cc70690e704ae094c1268d5d1f9e10ec21981850f7d02ce71d86cf1cb21b343708127004e03c40aa818f0bfe010c0118099015a02cc058816707de09ec60b8e35037a13440ff87808bff33542568cd68af70ee419d448b831e3ed43a186f287fb11641ea85270af6193c73e85610e8a1d920c2c7c7030a1eca19dc3fd0676122c5498ab30a0738ec365874d2095122e37b8697150d0cee2818c230a060ff402a833b21b22e8a19dc50307fa15f41e582430a42149c1e58f910eaa1bec3a9878500b615f419d8423075213d42b1856104521934706849d02aa129c25e9021174d0cee29383cb1f221d343a786c30822003c004871b01e201940f587550df61d4c3c289ad13622ea4258819309ea145c1d383a9086e10e421887ce832712c4078857d0796149c2b185610676122c3278715031e064c394812906bd14867f38e3a8a070ff427cc3cb1cc10ff65be86971a0d0f7621083fc87a31d7415c823501190bb60aa82ed0319056e3618798817b009405e4055811e015475c8503151a0ee47c8874d0e961b2c388815a83fb42e4038415b95d204bc7ca405580aa3ae461c8503151a056c5858f91025e1d343a586cb0e223e520adc06907a239ec34b80311646207c2c08f9115ae3a443a68219022e43a463d40559d7230e4281805515c60e5c1d6815b0d2e0efc2c08ad909b642420adca8b200200dc27c858109b60f7439b872f094e1aec38885211dca10242ff876a80ab30e401f819f072e0eb42818eb90aae090c54690d503fe07f4581898f131613e42c0876f12821d2c131826504ae1c44452891711f639740e482c1066601540ad4b03987207fc75c8697077e00c403483d10b020f84748874d022e2c0c874c7311e29140e75c8ae683fb07f428184ed03813ae60478eb8a13b028c0a74eb99f163ae2794c11b190d3afe1dd8d069d732df475c83b9213a347275cceb91a0d1e66012828d007e013c0e3806103be03b43cc90189d73023c7c58f29070630e475f90ed1d7242748744eb987061a5c1df8eb89d7f013c10a8ebf16f93ca67c58f289d733ae466c4f2999f62df40968f28a1df130c72650ed9d722db275fcebf051a00ac1c483871e2a13441f781171f3a3a1c14150e99d723352794d0e90505399e3a98f908d670db43594c39811e399c61c8a971e522d221fec0ab07f930e67338c3915cd42ce0b4808c9873399c0278c390d2e42cc47b873d0d960efc85a82829873399c8768f29077230e2876ce671e52312c84ec8f7213a3df2733ce671f162a324d1c4b713461ac2875c0ab1de5399e7c58e669f6712dc7d950e98d921c4447b50e784a20232733c3d10b020f843a686cb1ccd439625d858307cd438e5d7864f17513ae68718eb915cd42ce8598bbea1c73c9c58450e182d209aa86fc0a32055437622f811f1cf93c9e01481e71e4d0c3630f830c9d7f3afc47b4eb9809e3ae286dc0730d9a1b0c77746e38c4611e2104cdcf0e6a1b8c26f820f041120060178800a1b338ec86bce271f2143562c083cb132a00043b7873f1cb9434e65589f184222de231fc4d70c7d00ce019812904fa02c24f7ccf9041a32aa233c467070926ae4f889ef057126a64d589a90571434601b881ea19f12dc5d950cd87960f245e7508b825e422a865c11b1941380e2d78e02a193046c0938c1aa18f046c0978c76a18b049c097812d1865430e08d812f192939ee73d9066a1831d0c7da49e9825e27a285fc7530f0a158231fc2110a4e15e43c0462f8c5e18fa85ecd19042232b2187c4b7061d42ee25c8d8ea16b049c0978c4a8b7f16cc2df4ca9995242d278ac28d1e2942e60978ae8928b04bc08d8ac8915322a44a289410a2e229a82cc6d70db236ec39886c30e9641641c44f15807e3c52640c11b025a320285bc8430a361faa186c35b061942d64638d0087fb0ff41f650b39da2313a858c06f012142be2ca8b30982f07c40f782b88f4b055c3d28c169aa704b40978d52960704b45814f1587120e1c26883ef1e29) (q (ReplayFast.packedGroup 6 0x26bc4f087291c76049c078802d0d9e0f2c72c8a55031e08e41a3456980b60abc15180fb0b8616c41df8a3f01661a5c4bd89a5139e03c421184bd09d212741d4858b09aa15a43e846f7933a293c4f689c70dee23e410c8a808c771bc40a08a230c7628aa394c5c3055a129c25d8a5708463acc79a470788ca1a5c1df8a67133e281c08d8f111df118ee31d86af0d2e0efc51f46af855a0aac15182af135118ee2e182ad04ee09e4357863b137e271c4bd89af13961c1c02d842300463cd41d4803f120e13d44d389d10e2b1654609470792f626d4290873f20cd18ee357863b131a293c5298a4b096e3df4365874d0d7a42ac52346bd80b6170c1568f35120e38e42ca8a568c771abc13b82790c76265c73d8e5313221b3402d8733004600fc80089808c770dec31d84b7025e39ec7298f7f0f1e1b3436783af07960fbc3998e591ba211d4517861904ee09cc13c805b004600fc35e82391c1a05540c7819101da0d4c06587072002286a383c27504e643840a78329043a400450f46bd8b860ab479a8a828c77170c156827514e229dc8708a05023638dc365874d0e0e18ec35e4707920e20dc53f46af81661abc5258697137d1abe13a84b70e0e263452789af14aa3df4870812f0d9e27ec6e8845f13f239f430c862314ae290c2ce836b0cae13043574707855a0aac15182af0d2e26a237bc697138d1bc60478a228c77016c79a414194460504047863a8d7b29ec02a8a608c7727dc4c282ad05560a8c15789a903fb046c0fe8e3682832614511814114760f2415682ab05460abc7bf808f135114864da89cb00aa41844e784f51f250f4671d8f7d12f9050613a82791e2e169c08a81170282055425883c907a200b44bd80f1031e39641fec7511e3500b6016901e87a325f44d28e291c6d07f67138f1a820305042d340bd804e03c480140b380aa02cc08081fd07fa2dec2be83cb0a4e148405e83b9162a04bc301902715fa1d343a590150d962b141e88070817b14842be83cb09220ee41f080bd0e9a084c3658d4b1c6e40542f8c11b192514862f8857d0796124434b8d571d12148464143fd83fa040402a83fd16f5122e20686e687fb15f4293806907fa2c5c20e874d0d9618ec1dc8b15025e122c7dd463b87fa17c634b8b0687fb15f41e5849107fa0ee468a43fd8d2e34120fec1fd00b6040471f852f07fa0f12290c3e102363c321fec05b0afa149c1e58423097a0ea424e83e109ea193485f41fd820202cc2ab81fd0a4227cc2be852707fa2a4c4bd8a9b06f6135420e874d0e961cc43b38dcf1fca0e145448a8b00060fbc7ba8fbb15310ff61e5852720961d2c35e863b07fa13e45d38b59023e17c21fec4b10e9e1b0c3a68e570e960f2c7308ba708b2302c1fe80091732372c5b586e70886296a31dc3cb0d7a12c4825874b0e861d343bd8527081218ec27c8b5902b2118c2f88495023a438c8778b988c7727cc1e58f1704ea3dd43788e610c751bc67d384d709aa2daa35ece61175107f62ab852103f918fe5808afe8c37046c2f841fd80d2155c31f904b0e9a1d2c3658f970d7a07f402d803f0b9227cc29784091cca186c0a38cb3042a1ff45f4878312320e9a35ec69715a518fe2be83cb09221a5c68484090d2e15f4293863f0d7a384c371c74d0d9638dc08d8c708d7b129c25d84b11aea39346a28213017918fe34b89f3027a169c7ba863f083a1d343658f97195518fe6db8cc68c7727c45b540098012003c7e4461b8c3604b408d8ac283fb07f400380311f922c3422c8b0a8c370a0c03a821315f5040602a8d130166016c0808a970c36155c31d85218082016c290463b8d2e2c2230dc6971c7e2c222ffc6f100c915e602d89f303de07c42bc45f19b721d9c0098f0285c3028c170902a820304045be457b82621b8a2bccf1921cd150e1268e0c82c305541c04101804a016c05985270aae058471f842307521a5c2bc8db709ea13b4661803f004602640518c85023601c436886c90f0a36e40808d5f0c063f0467d8155042a0a3487381bc8203108c25e849f093a05543268101075e15820b0c05b0166155c0b080410a4310341d58395074e40947648d5d00460ac42238e0c86770eac02d8193808241c20b0c02500d202cc29381610a42430c03886c90676064a290c1610a423df468e45218af2058429386cd0d9e1ccc6e881931bae36dc6af8cc30c06260c67d850387de1b9a1bfc2151dad0cee6dc833b06fe17c464a437f9b720cec3b34161804a149c2bc8161022e04b408d8cfb06fe1a5c642437f88121c1c82080730da21dfc2a184d51b6e330a0b0c579004a149c03886c90d9a36e4399816103260cec3b38dd71909058620489f30a4e14bc2ab813d1e2e058413a8ecb09863dd40c985a106f221c4430864f09aa359a19dc37b00263c0c64241938d2e35820b0c9f3027a3c5c23f82750c323dd4820840a81670154059819302c22ad42818a9482c3064c059833b00aa1484240837f168e15f41e583b91766433c09590270e9a395c0b08b5b0296325c22f87a71cfa13045dc4161825603c42be83cb204e1d5437d818f032a0cd43a786c3136626dc04080fd08220194026804b03d60582290c19300aa0cec059837f168e2ed42be841d0e9a1d3c361852707722ecc2088009001e3eea248cf1d1ef90dfe2be837f1849064e19d805b1c7e) (ReplayFast.packedGroup 6 0x188c40744898426188c29042e391960cf472482e2890b1214244884f091a217a244c489090e2152242c7dd0fb612143f148cb85920cf414b88058b560b92325c807101e11a4402410b867a192c0bc810b00b2008c01f80fa8c97065c325476d944a062a0e7c0c120b5072e0e781ca82f700940bd45c98b921db2460c61d1cb522fe0b48e0c8ecf1d9c20e48bb8c6a340a452c3ef124522366dd8fc501091b7636e90548e57014c72e85810e5522167be812f1cd9072e0e5802291070fd47df481187961604813470d8b163402385c0290e161c3437e86c3102122064408cbd03d22b5a440c1e503ce2bda17bce570ef60bda43fc515117d21c6438887f117a143c460487f8a3a145c4b548718a3e144c28c88ba905f01240159050904b0f342d88720903309ac7758db488b71cc422d4767800241ba395c73f1fb900b609a802c8a770f240164309809e1d9a183c23d011904160828fd2860b1a14179835f0e5614ea17cc67b12d10bd617c82f5060e0c1441742f985f22064184890c85f30bec17c8824904f209c4708881091a23aa413c82710fe12144414827890e122447246af8de225d43578928903f3c6c7b58ef6883b3bdc7b5841c903700a46e147fd825e049c61946f18c9a1bc233ac6770ce91e9627087a485e30b4417847d181463caa3e7c59f21411f260368a588acf0f542b347c7804e3cba3dfce7b1df11ed66fb82828f6705a472847b1814604e40aa810e8e330f5c0358dbb0e32003c77b45638afa158a2d8c74d0b621d2a3d3c51520c11e960cc84fd099d1e3e25b812f20d638e23c0c08f01e91dfe1f08f611dd91dae1e68e608ecf0f1c7bc475786ba340a233c4d50a4e0dec3bd87310e36119c8264745879a41bc0008f9a8c27184c1744729869a198a383c20304163382381c6af12ea1bde35786f68de31c0c4ba86af0de11c0e339867b0cde24aa37bc68512f11abe34586770d5d1bc6339866d124d1abe34089768ceb19b433a891e8c77135426d8b708b931b4c7bd45c3824e37e471d45b18dd636ec3d244a182d212822c6c4b70b26409c3a68e570ef63c122b4c1d5099a141a2a3c1571e71148603a86d10d9e1dfc6e882f79d26151a178c6a50e2d0bbe17b82f10a422064177881a8a430bfc17a882689e700fc14681c4887f1f2421f893488f7013c1e38ec3206d0f4649a88850912251a1d8c3c71efd0abe1f580e301590ab67c390608557162c01782111b6e0ec44ca42a380b60e9a13bc3cd1c1d089e20480ca80f3401c7b58dc4807b00f403c8e4a828339ac0c84101896e00d47de83f5075e3ec203dc3c71f7901e61e883bd007a090c04a827700f2263403d80f480f300f41e8827700f201ee113814080f300f41de83d10486025413b807b00f2282c0f18fef04e609e407a8a530202164c75a80c70e0610bc523844311f909de01e8243012a0f0c13b4101855e0a8c07d82ad048607cc506898d13c2078c15580f114961ec4080811913f509de15182ad007a090c1e881f3077a09dc157827901ea294c506898d0b2608140f180290e06291c02d8023007203ec4f080f10f690f461de803d04860ab4151827704e600ec04a83d10486089407a8a2a87a307ec0de4347827e169a155c12b209109d6013859703d21c0a0a0c24305560a8c1b782ad1416289c100835903e6079413a8273111a01ec279403d828215a401e419f8e9a0cda01ec03d13b101fe012858b132900f685885b11b76163429083cd007a265c1a38e14807b1484048858d0b8616c41e6827704f20f4409c813f08f6011c024897d133e2624011803d007601fc4c6819f130111ee6dd827504f211ec04243d18a420f4404845c38b4e28141e8c97f077a27ec37283d08b63163404885210d7e1d2c2d885a70e4228122d8c721140a265c09c8049082227aa2c6c0910a4204044fb4531879a055c70a8dbb0e961b5c72b804900d612dc08f845f1dce409c23a80130a621c6a290c6af0a4226122b4c3c302820242290cf6f078228ea1a3c155068d11ee0aa811487a312dc01589d513be1c8480180390e9a03b4398858d17150d1e13a8279022a28120cfc52f0b8616c4139819f04fa083c26f84f11195050651181410de20d1c1e8805b08f638fc4ce447b87a2016c71f827704f20f4402d8023008601044f689c71436049c78543d1930a0f4415582a3055e01042e4804708f60ab44d4447b808209cc13c8025081a033406780ed022e3b321e8c27704f20f4423d89b513c638ec0788ed10d9a011c361802300ca010c0f38a0e88f70f4402a804f08f6271c4d289cf082208e435f86c30e221d3c29090610ede163c27a85771f1a274223dc3c71eb63dfc1dc89ea87a325ec4be8991024e0f1c01684b70772265a1a3c6f10282288c31d834707a211ec2b4898488f709d413c89b513c629947678a6108f61c1a2b4c04f0ad2269420886bf0d861c443a783370a4115a615682ab05460abc34b8f5b1cf626ac1df89ea87a326344d789e11eb6291a1a3c34704ee09e402d8023008a1bdc1e88569137e25ec37289a48ad30f4413b827900b6008c0228697147e08642b4897d13d612dc0978e531efe3b8c36783af0bc613446e8859b0d7b155430c84748ad323e4767899687a326bc4f08a4b07a212dc36581ad0e9a1af42c58a52868f09dc13c805b0046011437b8569131a))) (q (ReplayFast.packedGroup 6 0xade80982e68527035c17381a386d61e22057c44d01ae02bc16480fb06c2097c132829303461ae20f9c1f300522ba2149c5fb0e4d07ce1088b7f15d234b40478d1d17de163c34f41a385c61c9a057c449090a035c18e831f06420b2407d828d015e173414982b703e6175c0d18097077a02543c08caa856f10e42c88096815f035c16480fb051e0a340578417087211240fa8485063a0c4c19082eb09460ac41bb82b70d3a16442f583f903ee22044488519112516461de82e3012a016440242b7856e02dc139809500b221fc0cd81ce89470c74190835304f621c4306834106c6128c2f583bd012a1e0468444a38946209c6d18da71642337c2c881e30b9d1836438835304f61ae41bb899914f22864355820503c615dc2e7c70b04950fe647788dd119e23b447388e30c1a173c1fc867f0c4e1d6c3ce44178d42035c190844903ea121418e831f05921c1c20b80fb016e33c42e682930346175c0e5c1cb03e5105e22480ed197a32fc65d8ad10b9a0a4c29e84168e0f035c164828d01f51a8616480c101f5105e2e68293012e02543c083bd19723d3c0d184168d3f0f343bf464b81ea34ea324ccb1042234a2149c87b0525173632586490b9a23a2324c46f08da236a2ebc6490bae11b423487ec8c9322bc45b846b0ff517ae3838bc7040a2dba2ebc83b0fe1173623588de89c3434c68641f581ae172c24282c904e603ec224828d0896130c0fa84e101ae172c164844901f6112c139828d098607d41b085cd05c614422e6c6b90bf614420fac1f506c209844b8872c8b97035c18f8321059211fc06180fa89c316947e7448581ae0c8418e855504ca0dba21ac43509890dbe1e1809685f72f1408d8c9c85272194424846910ad035e164829301ae0ac41b740d781ae0a4c04b418b905a21cc17d880c81af0f0406b414d8fe61fe428c87f6821b21b428d886281af035c7cf83c30c8e1a8434f8649052622ac40e880710e222243fa40d78526035c1ba410b90561df442e40d7909e17ac0858829029a20741a0880710e20a4c6f280d7089a112c21d84a3090a0bf469340d7815e17ac0c584d10fb6112421c810d090a138442687e110e6214c2eb80d689c3173428e87ed0fb21fec06b87ee831702bc1de818b05220f0c27085cb1be61f6a2e5c841108913862f583bd089210e4355848509c237cc2ba85a289c3218c3ef884910ca043442885cb01af11a406b418b8bd60b240c5884910ca1fcc3ed888108921f8a0a6c0bf0299042e270810a916b12b42588d1c8fb71f6c41f48ab859207ea3f1c469021b216c42b851d0fe1042e085882906820b2408680fa8e5b1cb43f1481d822e20a41a0810b109e043440e888b911604740968b5491172ddc08d8c6e87430e84680487b90f611ac236894e90f72524237895490f302541e180f490d303d404a481d8782213c085811705260f0c05b881d012a03d4433ccf902623422427c2c901f520ee455846f116d04960928cfe90530b24149836e900f0a4c164833f06dd20161d483ac8fd30d040ba41d7867e075c35c4295859202dc14a477d85f6201a352c05f0ef9148633f886e86cb19f41b244e18592213a1e8c19703810e86640880486cb21cc344885c85fb20ec423846910790a4e14982c90742177c14b85f704e61e246f183650216113421d844b1c621a9434f869b0bd611fc05b82e304a6096c60b87e900b2230c08984a301220f0c1e882fd108e20a417d880285fb39dc29084e105f90f466808cff19f6162c1e845219cee138449a851511411386098811d096232721d0c2c901f61384132825304b6097c149810b016e02fc43d888b07421fd440e8521075920761de811316ad1486060887b04be099405f829304b6094c270829111160e843fa80b70e4e13a432485b5036610e4224810b04e63a04290881d10e2378c1a08a41094621e443485130a2e219a434c86905fa0c3c73b48699a0233fc67d8d030966162c4ac43a1852203041d08df30382065c43484ec874302dc06083ab0ad207041d0802291173f3c45484c905c621c4444c5710a0921ee1498291016e0304270826504be09cc1e0888910f63f3c1dc8df290f709cc14980c1016e0f0443d488984ca22a443dc3b9103921e643c88890a2a21ec0bf88b49113222c0bf895e90f322240bf895a90cf22cc0bf887889c3096c13282c909c20a5c6f785e90aa91386132825f052609cc06080b710ce3f3c454829309c2030405b826504a6232c17187869197232c740850491971404434c8710ae1219e1e183bb10391fd643488670fea144c3fb48678a3e219a434c7f910da145443448c38682215240ec253075a024474089f31c1a378c40e42fd92ba0bf448948418fd6145c420487f87da185c2e348718bf20d0c35c4855822605c21d0c4c905c60e84283484f817e03ea396c72d128614644a04805823a2d8a3eec6971a011f6e3f5851d10890a5614b85af01590a4e16482950b5a0a4c819818b0fba097c3ed47e3927e24ec289893c8fb71f6c28382651f9e0e8479181ce8fbb0b2414980b7018240cc0c581cb05c61f6e132872685c70754171410b85920cf4085880505291c9e43888c312de21fc4b64521859209cc02e81ce85c7076c0e7410b867a0b24806836f0a420b8c3938db105ca16fc085826509821aac21d849c8a432014718448d8426) (q (ReplayFast.packedGroup 6 0x3c3a39fc3c721561cfc1ce469b86860b4434d8372839b07342b746f79c1615c223ec71111990d7e154847c86630cc4179835e8cf719ec37b429580620e2206cc0d905291fbe25e8e088fdb00e453e40d5875e03523f5c11b16391fa62be8c968fcb020485847e380b2280237bc5770ded040609581008fc3009c832446187aa11822f3c13114790e4e2f3839286430c846ea47db867e406a3ecc139027604f41b99039067a27f23d3c5db06c51e762c485951ac509861a787ca84ab098416682550ae91dfe25c84bb1abd1df62c389948db3035c5fe445b8dae116c36c45b1896e16c22f0c5e109d104160f381048edf0aa470f47638266200225ac4b521291d6e13c8ef48e9304c4852472789760b4a385c02b211d197632e857084f309e40558fd686170f24185469d82a611ac094c69d025a04c40948b4a8e0f1a7c3c3856c880f101c779470389721e3234ac6951bd60a943e542ad8b160ab2284c5090d73197c2b84261859a0984711469d8ffa1a745ce46aba0621552354c40508fd106e7f38074854317d4150876308351a9e738808c8d432d14093811916b107662fd81d905711a7e2b681d90ae11a760958131168517ae2b480228b630f342d883e28bcb17ac2f2467780622322324c28d0036173a313c4d10f9d17f64af89610d02246a1d1c5fd0bf60e8a306c203132917de4b389690d0224822f8c2a9054a05e22f5c5eb11aa19b446945eb8cee19c447845e591ea235c34088f28bbf16542ebc02b20fd173e11184f28b9b00ac7a242978bca0a5a2e5c3cd010a3dac39045918056018e02787a700c5148607880270d3d13c625484591cf113be05181390072116a26fc02b1d523f4a1d3c05f0a020e9a265c58b1ed1128e01790da893b12d4805446f8a2a1dba236c6230f190d962cc8e5e86c70b4438b40e98bbe40d206ec0e91fc502be06e80ae863f0f2c2c1906c863b0f341e58b3a85fb18643c642e78a4e0f643a442c9898229d215bc6c309a20fbc7ce42938de21c0c49741f387560a8a06bce87038d030e01e8a32818308a47f840b780923fda057c2c901ae02bc07d828d016e0d8c04b40b7816e035c1b5846d1a5a035c05b80c106d60d4c07680c3096e3492061c88515e102de060826501ae11b414980b7063e0c8417390c7082d030613280d706d60b2407d828d018611b414980b7015e17a418f832105fa16d42fc80c11386274c25c82b703e50bf606b82c901f60a34057836305f90ade25182b708de253217ec0d706c20c8418f831d015e17a405b8293059203ec061828d093a137c173826503e6173435c846d05fa024402c83bb039e132c27742e7859203ec06b831321bd07ce17381f306ca216a26fc36b06c62e1a24ec0d708da0b2407d828d093a02ba251c4a312d219cc4b044a38cda19f44b1449d86c62dfa242c11b194511b614985ca88d721143f5851f108511a661f81271755112e08d8c76882f0b9c42d836510b10b9e17388730d0621b2173c6890a410a4e0578293036e0b9a1a0c12f024e30a2180c11b024e305217ec417025e37ea149c0af0bd2035c14984c9109e0a34312429388920a4c05780d7109e0a341b18265012d0a4e05b88a884ab0cfc12a837683eb202c28f87e4816f112c05b41a396fe33c41018cb081830f0c1de84f0816f035c190831f109e030c22681f5034609cc06b8321015e17a42fb884f018602dc21d831f08fe113418982c901820d0446186b911fa01640e7819b21be1fa412385c7093a0a4c32d808f05e201548658bc885e317c45d941d79e522e9a060c0d701820f0c0eb40c181ae0c7c18e80af109e0a3419080c308fe10ec060849f1a4e17a41788e7f0ade0bf420b88270d360c0217ec0af01ae213c14682fc882f19245bf41d386861992060c5f7109e02dc06082c903a50d8e1e182fd877a0de20ebc09105fa025a0e9c33f03ae074a17ec5f706c2094c35c80590119068e06b8321063e113442780c303ea035c18f884f063a02bc19080c308fe11342f482fd06c634a40d1836e86c7211c29f880285fb0bc4421429386861a6c1bb41f390962164234886e839728c42368b5f02322d2a057c0af0186213a057c0d7015e072c1b5825f04ca1e247e741cb81ae0c7c0e580af064207cc0fac46b05f907ce06b884f015e0a340fa8485059207cc20b83770d4e07dc7e741f386820d0c1b184348397035c427828d052607d4242831301da072c0f98ce1178e00dc3c08c0f21be36442c88c9e83e7072c25180d7109e0a3414981f5090a0c740f9878105ce2dbc54c803709be2e3c2f581e3111d137e1b58bcb177612ec2c782d283e7128c06b884f051a02bc0fa831d01da02541b58cb103e623620e5c4a3015e213c060839501ae0a3405b829303ea121418e82c9174e35ac6628d5f1616072c1b5808f1ade30042c78f6883972c2c6628d39040a078c0e5888e894702bc42780c1072a035c146829303ea121418984a321be137c171c2e31ad5137e076878109be33846c88c9f181e00dc2c8c15716460f347bb44df81da137c66a8c6917c60f340ab8ad700563dda251cbc7174e137c5b7446d8256047c59e446b88da11bc235893888db24cc2368930882f1aa42d242e389ae331215bc96508d62542149c0af05260b8c70382b687f3049c62b42e381ae0a3417182e784be07da171c0af0526) (ReplayFast.packedGroup 6 0x121a2f7c4151cae014459f887b16aa2e0c86e8b86830b047c745845f1d8e06122a0c3c720ce1d2c38888cd09ea0144287cf93012d0836111820c890f16545ea4471895211c213ac275167d118e0288f891f16014c542422d80323ff2100c4b10e86118c0ac884c82fb187434886930a1e05f44228540810f0804043805116d1080602880870402121c1168eef0d7e1b0c3a783c707be129c4888b80890f080477786bf045a0f1c361874f090e0f7a116c2011dde1b0439890010d861d3c7b1808700a208b45d583b920ce2f1a116c405045a080477783c70d7e1c4446684f5010e01447c98b32880b014404b422d80a2080479380871ec62f4c11683bf179108b61008eef0d861d3c8334201810e069e0288a8c834701445c2415d8402069a043c22d076205741dd815d045a3d7408b8ee1010e068c2c5859519c233a426186391951068e0ae822d1eba00940278087078e0f843a786c300c2068c30080ed080a046c60e80411bb2318a0d1cf5b0459057611683b1045a3b840ff8087034617bc30685950c821a8c1df8cc519ca083426882950e5e057439c46a3810e17bc1168f5d025a0efc6604641877e338a306c5ef045a021c12483bf198917be1168f5d010e17bc2c5859519c233a42618f5b025a30848568d008bdf08b4770805104921382116c087159d08362cc85ee810f021c1dd81a3045a021c32082ab078e1834770820d1eba045c77786c30e9e079c80e85770b2a1cfc1ef84a70d7e1c4446684f51a021a8c69490571d2e34bc5f8880d1a691a8e31c8d348c830aac1e38ee1041a3d7408b8eef0d861d3c0f3901d07be129c6998641076234aa320c6a90c821a8a39fc3bb19e9021e1e3822d1dde1afc38881e7203a233427a8577009e3b5430682ab034633b46878d0d1f26021c5f5422d878e00bc1168f8515d1183601785970c191a8e2ca88ba845b0aac1df8aec83471cac7c5822d0346015455141a3845a3e240008581078e26547c581a30e7e0eec56c41a39f221d343658f8900023dec2c083c7132a01440d1822d1f1200042c083c7132a3e2c395873f0d462b4a116cf910e9a1b2c3a786c31f161cac86882ab205a1d8402a822c8ec32bcc1dd8af88d470efc351473f84162b42243cdbb0e22121c79c47098c9a15c2351c0f517cd0a667dd829887cb1b2c7bd41e58b1e0f9203dc20b105901461e0807b0d4601441de83c318ae2c8c0f28d6a8d470ef403d864b0786224203dc3bd078e162c3518e6100f51a8e028885c83db116425481ed1f05192e1e18d0c8b4b023c552459181ea33b22a3c055185d144626d890489f7192c5fc430983d21de2013c027096e0c22156c51507c107960f2824880f7014403d41e5809e104407886bf1fee1c44401415d8e221b1c2c840518782057402884fb077a0792116cbdf1dde2a920f2c08f17d505761de80511a1201440ae83bd19da0f0c7e6874f0d861d3472b83c7096e0254431858d19f22b8c0f4900500ca0fbc0768e8b14b631c20aec05107860ef40ae822d197105761cb83ad03ee0de42cb84b702ba332456981e9055a229c45084f50b4a1a8c288415d872e079440d815c89f713ec384858b0a8d1c2627d83c31a5118066948cb11ec62ba227dc051077a014c2e58155104a3e04638422d95e63d8c69d415d875a2c3c1bc88a2816f166c0434051878e014405b8e6115d102de02883c3078e2c8c12489091f16165478d8da91b56368c32b80b70f02303a05bc3c7121242ac12485770056013c05b88050d7e3a92028c87904860f0c1e384b71eca1d343a589090e621c44448858b09aa41bc1c280011f121cfc1cd84fb00a21e0455240519eca1d2c6dd85cb1f36207c028815d0c0208b4384876091230f1c7b2890915d9223e07a8aa486d30da47a34889954e03d4579488197ba296c5fd487f8b3a3e3243dd01521c205a4780487384464222436c34f0ae109ae1358eeb1b61151e1e383e10e9636ec2a38f390f6231da431c0f51a1921765718f531845215e7c08c4090a71f4415c484f805624120c2c3e908ea17540c2407b95d201ec557484da11a1252425c3bf153921265a08f53151d211e02a80f486b30d6467b835b19d521161da8e7c904704ac59f42f7841e188c09882f685b7188c25b90270e9a395c3bd8e9c84770df41e384b71f8e1d3422c87550df61d2c3a186eb0b1a047c11d8159104635ec16d45f382aa17ca3abc243012917d660f8f8118c917ce6108f8118d515ce11c8572873317cc2fa839883070fbc74540b79e96060c05b435986b21d5a184c0f10611206e8338f611035210e098811f158521060aa81571f023282036c06d1ea920ee10a9082833f1b2c0cf482d8b262652414c315021d209e0548fd68e7b1cf439882948ed31da41c2481d87ea11ca3d1ceaf0f4517ee27a8e968ae717ec2b9480d8cae2012243c4871f51202e01481048c7318e435440638e961d3c38886c300c5201e34c8f98805b12a40164805809e36ec3888ff1196a4182401c50d20c1190e78c86a68343068432148019ec2415a35ac1371d19173e2c08f688ad7173c3fe901884e3028c020802284df09bc13886b4869b0d342b587ca8ffb07443c3419d9fc206723a8c7511bbd1fee7af90e483b707540ed80228ff322a46ae8fce88df11bc1e94443819e110c06347f5825a084c03a47f1844a))))) (q (q (q (ReplayFast.packedGroup 6 0x32ba11dc02701860e5c1d68bed007e08642cd82391f263f542b88569047607142aa81c1052218443228e8304de015c60b41cf804e073c67740d5855a14bc0ad81cf066e0adc2cd80271a0e0ce40188015043a009c5098ad5025e394c77186c90d9a134438886c30e661f3c2aa80d519ba186438142b7843a009c1cb828d06fa3e4c5ff82b715510df62b4856a866f009c69b833719760ce626d87c0866f009c1468af5056f013c018812f1ca641a477182b70d990ab6297815b004e309c0138ecf1eb62c2213ac0271a3909be741856f1cbe023422385ea839f14bc0ad806f1c9502ee0cc803f0fc6326c0e181cf017202ec1b4424980563cda122c03f019a42741b4423b807e15a43fe878704ce06f40ed869b017211aa0adc15b0786009c5be4185848e3f5a0adc0271a41021e015860f0711018615887871bfd009e03083b9004d018e1098cfc804f009c0c28ee10476018c0ad8185004e084c67e8f5d0b16045c043423b84ea061401383411eb9018e1e38185004e018c1378e37004a0912031c0610772056c1248c0f04760ab40138185004a3d740318f1b1aa6422c80a8da2847709241568027030a1dd408b808704750ab60ad8027030a01841dd8f5b0772315a0adc02707620612043c027030a009404383c707c226543a781ff02b506261dd8aec830b09d415683370e9a0ab40c286cb004e1fd4570418595d21d3436580271f560f1c3a5871107320ab40c480610706021c1be84b71f0a0004557898707360e740be84f7030a2b02105cf1b165105f605180c300860854146817d1936138c7d1418983121b2c3a68337041509d61dc806084170624365874d04923f3457c418980c2009c1e382ad0416062413a889d00e9082e15680270672082c7a88aaf00c2009c043811b09162b02105c02704162b7a19cc2ad004e0f1c13a8ade8587118c56f42ad95da09261dd8060833f0ee45744189877231ea030c061033e0922030c02708fa09240c48069078e0df472380610d821afc36187110e9e3ea41f0904b07be10542c785330e36120c6888d0f0f2e342a030c087004e11f40c482491c6e391c027802500c203b410981ff022e101408d83d3007e1e648438c7c84df009c02783c705590916122904507bd09160138e47004a013c03483c706fa1d2c3a78dbb0e2209bc3618dbd1e720e6470c8061048a0724069833905861adc7c58efa855b1b2436686cb0e221b0c3a688cd055a3862124c46f1a1a062601383c71206009c3f2847d0836009c0c4846f04750626013847d08f609240c4847d004e00940438405077e42c469888471eb6317a124c7310f7d062601390b108fa106c1248577078e142c8558e9709ea23343a086c70311142e485847c88f710141df847d08f613ea23ecae3004e1f9401383c708de11f401384df8d2e2bb223ec0310a1e142a237c3bf0809118e1038ae0880b101423185291a12009c1e38249121211bc0e384df0d7e143423e446f804e11bc28d873c8a53009c1d8846395d2118c5714405880a342401383b115c610162028027010e14a420d8541022e1a5c0188d53034e1efc10a90e88a831014294846317de009c20d8117010e3d6c3df873112460a541f784d1121642ac78d84bb13d219243e78c5a831306247fa452988c62ba2287c07b1111142e07a8aaa890f42a435344639cf6009a20dcf5d004d100e10a8be88037379c00d43f983b6142a1e9c127184509d62c9820b083509ae0978c28847704b468041a7825e0fe2029c21500a5068e13c8a2082fb0b8420186e6816f04bc0968d5480a303d45f84027816e1cac028802702fa118c59d417d80a2009c2028055170902de0d18027804e02040288090804f01440138b3280a740640a3828d0035009e01380b70772014c02883c702fa0cdc546890916f105f602883c717562f3454e89091e3502de01383b900a20f1c05b8b791cc22a3205bc4050472014c01380511756212c12487a1090d014e1df8027804e069c02980511f122e12013c05116fe069c0298051103e0f1c4128f650b961d2c0aa87111ff6105411d81a700a6014440f8b8104d6069c1e38f650e961c441e984f51ff610546dd8dbd0452014c2e58155016e21fc252864d00a2069c02985cb078e3d943a5871107a6121c3a987470e9a1dec72b84b702fa01445a78027153909ae02880b704d62e4c2c5884884d7069c1e38f650e961c447fd841507a61d4c3a3874d0ef6395c02985cb096e014405b881f0b2e2e040aa84a50c9a195c5c1817d82fa2e1a05bc05116fe069c0298051078e20947b285cb103e1d2c0aa87111ff6105405b823b97022d5413584a4816f014405b823b04e902de1e38f650e9602dc0d34275968204041dd8b888477014413a8a8c834f01440d38b32830b1bac72b806d0a5206120d3c1a700a22dfa100c65b0f21069e0d380511f162e140d383c720ce1d2c38888cd09ea1d3472b8909004e021c02885410a1e2cfc11d823916f22e045c1840d181608045bb86e716a908ee02881a7078e419c3a58711119a143c11d858b0b2e2e4a11dc05116ea069c2a08051010e12dc1e3906712121d2c38888cd0a1e009c3a68b3f16f210343bd8e5717063c142f78b5504762e022f7c6e716ed143e27a850e8a830f1c833874b0e22233427a8fa90e9a009c2a08405047221fc2f744878b16) (q (ReplayFast.packedGroup 6 0x17446240a78b363f5410c80190042029c05581bd038a3f5c0f88c17046619720facef10aa906ae2cd8237035505060fa83c902820f7a0fac1910dea1bec3988e3d070a35a2085c10b012106ae2b8834304cd06162cd8fd502fe08dc436417f81fe01741d2410b818208642cd805b047238342b8834f1b62042c5ab814f01ca05b40ba817f055203840d581f506ca33fa0b6c0c10b3608e42b88db11c1a0d3c5eb8219018615e432d890702da1264133900d0d3621c44c98eb7068a0614681417f8216030410c814f01ca2d5c2cd82390ae236c4706834f00b605d415480e102fe06ac0fac2ef0316405a0d5ca25052e15520c5c2ef04be1a6434d818585ea07d40c5417f99fe05fc5ce81fd18fd039611c8e0d0b3615c41a780c117ae08647ea80c301ca196c32181851411039601f834f043205d40728457036606bc2aa880704cd042e060859b047215c46d88e0d069e2f5c10c8fd501860eec0b4875d02c607c4133836d201a1a6c43884c51f3206fc2688339021600fc05180c7048a0e6c08b83ef13ae2bac1e481ab15323b8c58541ab88b206ac7998472821704a40a9830f02150e6e0608bd70b363f5406182391c1a1d7410c81f104ce0db42b8834f201a058c438816906a6055401f80a3018e091408b83ef073613c41e480c117ae166c7ea80c3047238343ae81f1043215c40b1826710e206fc1b683bb078e41a468443c789a22e9c2ef8bca8737349c25b8e3d0df6064219cc2391c1a166c2b8834f02d23e645eb8fd519fe340c853834506720d960bf8afe86730f241ef8e2706710d160948153082d0ce601f80a3018e091408b83ef09e238dc5ce43378efe359a182c42d07510bfe3a786c31e750b560af8f3c858f03c462a42bf8092207a15ecdb1068a0b92140c05b05010a2e2cc8e830f290a061518431075103061e180c083af0d3c7cc40c183ae0304657426f808e0ea20ebc0c11d7e0efc06081d716f9096e14586050bd9075e060838320021ce43698336824700ac82c40c1877e03040918ace82ff1164254817e824703040918cb0839f1d34365900e824703040918b6882ff166c11c8e0d0ae2055432681d68247048c06080751959048e04b8123018202442cd82391c1a15c40aa864d02fe12a422c81d682ff3df4365874d093a05fc48383bb199905fe1dd8cc68247025c060817f024606a61e48f7e82ff030401280910b363f5401e89071f2608e470685010ae205a478c84991ef604bc15d86cf0d9637443a6849d18da12dc0e789f88247048c70b8be4824728742cd8243002a00942ab8081047238342b88155096e3dec0978f85053e1b3436786cb1dc60ebc2ca903b0d8639646e8874d09a21e3467380651d4a06441e987cf01de03cc026825919fe36c46ee82f3112903060d48ae90182048c0bf81a9077634220ebc3c90f3e0f7a0bfc02f0a21048e060802f02460f3402481e71b963c4c3ff86c30e9e05fc7fc4123818206a4091809704b609bc0eb83bb1801075e11c89071c1a05a41dd8d6f03ae3c3441b426f877635a212dd00109b61ccc771874f106e349c5f78239120e38340b484848353024406081230352025c22c84a9079200bc0d583e50ee1073e1f382431dc60f4c10e825b1b62053c409883310560ccc18241a9818206a404b81cf005e241c1dd8f7b0d9a1b2c399874d2002127458941cf805e3dec36687331d760eec58641a9896e03040918097077608e47068f930a0227cc0aa82390b36079c0178557067206a448381691ef61b2436686cb1b721b0c3a68e19093a002c7e08c8e8353055412181e7010200bc01e8a51149a3dec09786d10d9a1b3c36585ff0e021b0c72c874d01de03cc70c8191093a38e4006804d06a635d46ee81a9075e3dfa0d4c15503ce00bc3c687c90c3232243ae8607039e099c44b81ff0a3206a20e7c259058e155414e84d113de1bfa060c0c116fd06ae2cd8239039e3832082c415091d03060608123151a025c0f3802913e600f42cd82391f2609bc706857109ea14040aa83bb020a400426d87150e6e1cd439c85cd010e1c0435d8e590d8e00340d585251e0e0af42e882bf0f261c4c25b86e5050204c417f8190820b2ea424c86571e3205a425b8baf16b2165424e845f023e22cc3a6825f05aa395c48d895f0d0211d2060ca8d0776030401481051665030659a8463175201247b48dcb0b2a1afc5d78dbb01820d92091c12300ea3452091c39b078e025c2358447047201d41dd8d051daa048c02390b31a2d11ae137844780ea2b92137c45909520f2411c859b088e011c82b808d04de1d2a1e3c075078e11ac03a8339162a243c604446b80ea0eec68244638092111a1e3cb3717662a5402483cd1b963da422386bf078e2ed46dd8eab06c9111e4008dca833b1a940ce441b8dea1bcc3758dbb1f85101621783a487a7134482f43c78b2a2ee2185c4db20f20c2a1d8c6a50571048e26d8ee31a2a048c639439b80ea2dea1ccc56f0ae215a432c80e512e10e5e7ac8554866f0cdc6618e5319a90cde0178f7b1a390ade2cd823902d215c4156cdb11d3d09d62598a3880eb0efc03a426f8e86073a11dc35d097206420e7c15501161c2424a407584ea01d40adc3c301ab0204048407587760ab4297815b004e035467d8137039e08ec4ff80751986128c584407580ea1b3439980272002) (ReplayFast.packedGroup 6 0x94404940e381c61552085c10b0283166c04a410b8182042c1e183450125042e11280e38432024a070cb9b1a9635047678c30819f36bc094810c80c303043f8836f018203842cc8fd50aaa0174071865500c20f0c1df80cf02160d141b6809104723e4c353878701120ad40ba875b04f2054c01f85ea8217017408540cf8b320f0c2aa80c100ba0dac067810b8ffa3e4c04840e58f120732071c54b0e0d03861e1809701820eec02e83ad0432166c2aa83bf078602447c984c5017e1ff46f888a1126a147c49b40dd8ede37f4166897104a901761df805c817f039425d84b3217502ae0b488288153257c1b48960814f042c32f84a480bb0f0c02e8096814b1a0c15b405d8182029406183c301ba166c7ea80bf04461e94053855504d218f431685c708521a940c2805d05720ce405483ec814f030405283c30b363f5405f855101c206142cd8fd50186030411180cf015606dc0ee832f014e052a06ec0c1017e0294061859b1faa088c3d280dd0aaa09a431e862d0b8e10a4352849f1e32024206ec0c1017e02942cd8fd501ba03861b380c304a602445fa8e0c81bb030406181850b363f5406780ab037206c460b80e101ba127a01ac02b006a00c454340af874e0e8c07540ab8b363f5406180c1030a02ac06740a5817e029431b854d078602bc7cc8297030a024a057c0af06dd03163c48609037d02be052854d0ae20f0c0c540a5814a166c1b740a5814a030405f82230f4a3f542aa84e5018a09cc14281b30376050418987db015e0174011817f01c605cc1bb40e39faa0dac1b184c503a616f41c9845301c63f2c84f417f9faa1a7c30b8827057105061e18141012d05ce32a86591fae017401180a907d60ec20a0c0c1017e088c2aa80c5036e0f0c06740c58786031404b40e792c62584338891a818b030405f82230aaa3f5405283c3018603140f881850156305c02e80a7015203840a58fd721ce0cb419786150ded031606080bf0446155405283bb0786031475685bd019e0dac0e982530ae1031606080bf044600640d5855509ca134405283bb07860504067836706d60d8c26280e702e6043c0e584170189039e7ea80c301ce1a947d7845281cf3f54073839f213d05ce18a814a82830e9c06080bf044606ac0618fd5078603ac1b380ce81d7017422e82b8814b0f0c05280df8b36025a052c0bf018200fc11187a51faa029431e862d0aa213cc50b80210b8e108420083ec814b0f0c04b83bb01be030405f82230aaa13447ea80a5022e0a3401f83c3030a030c0ee8e8101563bf480c80cf1062007c1a9836706d60fbc21682b901d605540a0830f046e0cda0a0c141049103961878d2481bf02fc06082230786155404b83a701823f541e18223030a030c0ee80ab2032007c1d280cf06ce05fc15c80df1d79033e0c59052814b030405f8293051a088c072832d065e0cf4052859b0a9621cc27982e906be0b340cb85be814b030405f8223051a03941968293007e1e942aa80cf09ca1a7c74080a51bd1039605f80c1051a088c2a88232819f3f5405f80c1051a088c3f3832f01ca03fc06740e5817e0304111828d065e0cb419e87e703ba0d9c072817306c90a4e146803f14b6028c09d8eeb0dce1f4422185a7085e0e8c0bf88fd0be102fe1e180be837b0bbc67d40cf803200fc06784431fa20e9c6f281bd003e1012062c2930189006600c8f5681ff37f416680fe86d319b44b1434b9faa042c15c817f08721a920bfc3a702fd0c1e018878c860b03a408642f587de114a15bc6890d1e24aa14bc10b1e3d0a462fe829112ca1a2c48f42918d0a1a0c33e891c848b19bc3418920847f103c06541fb82ce0c1a0e6c5f70cea2594338891c82ef016c18282a282db1a7c11f857081ff0d7c07f81fa82170d3c1a5857081ff25c40e640bf817e025a062cbc31b2a314c1c58d66817f166c7ea80c3018208643d2818502da053c0a980a3007e3a0408580c5017e0a44144805d0eda15541cb82f501fe3b642e386290f121314229410b82da054c0a781770216045c04880c10186166c7ea803f0432028c0c280ab09a23a041dd8239056e3834133875d059e09141f78249846e2e945848d5f1ac23df46e98ec4846f3b8c5dd8bbd04922a5a0bbc0c102da053c0a9803f01463a040c2859b1faa030c10c8a09072e1d74048416d830a05dc0b641858b3608dc048886d1c1905de0c280c10432166c14b855509ca06dc0bb8344852f0a5c6f781f1068b099c0c5c239012105b60c28129021633ec06180c10432166c048823902da38342b88db105de0d140c58372868b0aa40ba80a7022506162cd8fd50186061415882a5046e0244706875d01c90616060859b1faa030c10c81dd030a0d14144805d14490d16060803f0432030c2cd8fd503ba031c22181af874e3bf20c2c0c10432030c2cd8fd503ba00fc0858cfb03ea282438e80e500ba0e6c740802302e2036c0c2836908ae11040d7810c829b216c339885e821b0534086851f165508ce01f8b970689077601f801d0042028460b81bd05120ae411981dc873700fc7408365857201742138efd01d50d1601f8fd11f46033c217844307490d0e21184a4867310f46f042f58146086450490a3072d0a4e1498ee31aea35bc621802d879200b2149cbd1175e2f2c3858aa0838b1bc414986af0cf619f449640ab83e2))) (q (ReplayFast.packedGroup 6 0x3eec29b8535049607b40c38064847b07dc1bc81bd15a508ee77e8a5a846f06c468380f517da20bc5734233804e3462112c1f71fb222ca111c4a91a51000e0018007053108360138b7a83bb135c7a141d391fa151470641cd9c6a1ebc3d6893d07de0a6429a8470826f04dc7ed86b4837b135c7f541bb864e06f20dcc025113506de6798d2f012e06c404a8d1f0b2603d458681e9036e06e41e08d68837307a42c98ddf096e1d343a78e570ef61b0c782806519fe03b40788c3d200a296c1f78e8b191106de1bc81f7117a135c26a8cc6836b130c85641b1877a025a0d5c66b036103fe07f82f9123d05fe1dd80a98786025c1df80a8829b0f64792412580621fea069d0d7050502a61e181ab1a3e02a433584c5017e06ac02e81b50796160c0928cff06b605fc0a68bc5138a04c4310885912c2054c701858302622164328835b123619ac01390e50e9a1d5412f82531cae1bec45988ff0fb212d42f381950abe072415482bb05a20b3c1f780d312b23f2c1508952829b04b413680311a1504960d58b81035619ac05f84c5015201740da83cb0b06049401887fb025e349a092cba91ad23ecc0978c3d02762162054c66b098a02fc0d5805d015233fc092814f06b621644198fff029a217c1688373067e204c2ae81b51b3102a602e81ab0cd6131405f821d036e35846cc8d8f177a0dec44c812f006206e42bf866b00ba3ffc10e8859064615543d380a8837301746cc821d037615fc0dc41bb80d204bc0dd891b0ce21e320ddc66f0ab2156c1db41b7836a160c1e581b703762f145b0811f08be2a6c01583df20fe1d342688e570d7906ee01887fb025e0bea0dbcba91ad204bc3fd8025161906d66b98bcf1b4a00c47bd86cb0e9a12720d5c3bf0355030620480c083570f0c0da81ab036e33ec1ad866b098a12cc02e81bb0c9e15fc0bf41bb896601746c98bc108b204c43108306836f06ac33584c5036e01740dd81cd0c9e12cc0e9817f06ba33ba0e9c1cd0b0a33ba0e6c4b300ba364c69f845907862f0409788831ca631443678e591e7e08ec64c81551dd506ee259866b1a6e35942c2835d0c9e05fa0dbc66b098a12cc0d5805d043a06dc0dc864f1b2635940dd83c3178106ee22c864f096600c40978859163e3df4441878d0d9e31443388e59027606440ac8c98837319ac0bf896306a61e6c81f82910d56099a0dbc3c3036a06ac2bf805d0966364c5e08459006204bc58f8f7d11061e343678c510d0a39640c8815502b23bac64c41b59a0e06ae1e18e4b077e06aa0d9c73b083106ae0d584af0cd601742628595036606e40db81bb05d60734327896302fe199c7658fff0cc21e6c0da41cd87862e520ddc37506b2246a0dbc4af0cd606ec04783c9095e2f2454f802b109e06dc37283e309a208745a8874d061615543988b730c323c5408b81ec837306e41e18b88837312bc33581b90377193c4b1817f0cce3b2c7ff86610f360d6c0dac357069e24543058291036a221a0dcc08f175906ce257866b037206ca0dac15903020b7401387cd0e3e10ec222875f12a6194c4a541b3895e06d40d941b98c9e06c20dbc4af07920f7c3a68e57011e2f243a48ba0836b0f241ef874b1b7641541e18b3a83670f0c54f410580b6193c1e484af020906ae1df81aa820b1d2c08285670e8608a427a8e0d092e0ea20d5c4af0cd6017426281ab0c9e160c0d8c9631ffe1e6c0b6829083570f24257805d0b2a06ac01883c9095e09b40978d2a835735b40978b11004a09b2082c05b0b0612bc1ea864f0ea61d2c2b387850e8613d42b283a9076a04120c5c02715c906160138d0482ff258c7ff891a81bf188406f414d829a1a2433c887482e7043c0888317003105b63338661054a16ac38b4151847a1ae20a5c9f31b9105061e5877c81c31714070410b8b161d1207fc6850489038e2048e8e81c316dc20340dd87961fa2060c9f31ee9024e03582e680eb04dc246405d8786017404b4061a16e20fa02ec3c30182086403a805d0126018406e86310c6e1664070869906da038c2b685710ad2093c06840e381ba038403a805d0126018434c85990e0d03860608219077601d402e809300c2037431486370c6a166415e8fd501223a0c11c8f93068a07440f886a707321d740da803f02a20bbc07040df826e1e3206ec3c3018201d402e809300c2037404b859b04321f6c190825f0aa206fa06ec3c3012e03742cd8fd50182086403a805d0126024411c8f93068a074428481f10c8503761e183bb077e025c02e80df01820eb406e859b043201d404980611c021cb46d985c10b5a16ec322837d082613143bb40df86de03042cd821907860d1206ec07500ba024c2a88060812700f452e406180ba0304030809301ba166432b87db0e0e083406f816d09820a2a06fc59b0432155206ec09300ba030406f80e30b36037206fc0df0126018406080ff0b36152c2a781bf1cea0b146e3837681ff037c02e83bb075a030404980610fb603fc2aa821904460dc41688fce81ff1f6c7ea805d07760eb41e180c109ca1c1c1b1865b1fae091c20f809704723e4c3c382b5054e03ec353849908a9038e07f8219049e07bc76e855481bf0f0c04840938786037c060809307863c3c2aa40938a96024c1e18553012e01747c987fd0689024e0a080c101260f0c0714093821601743fe856f0786) (q (ReplayFast.packedGroup 6 0x5a470684a504523e3a030d0e50b060412001c061000633b2030c1b100070184001818a805b01041ca4005804e2c6a001c0bd029a023c05e8061031205347228003029a08e454681a900b602340aa805d16522b2c1548f7b000a3f0437683fc8007053402d8239011a01740b48003033a00b40d4c24f15d500b6594802d1579067625b8a9b03260f2415d8f828007016c11c808d02d2055402e89f304e20674001817d0351000e2328003076a18fc22c8b290b16180a001c4b715da04dc386800319fd067613884b700ba2a6c54e819307920f8c3a6874b1cae1d0c605828b152210540be819c839b02cc54e4189817a01840c4814c83533c8c0f9418995de02cc0c441938b162a720bacab11576302c55e412b848242a2079c5b11581018605e814d011e02f4079814d035201840ba80b304e60bac1dd89cd139204ac5a74175881a0eac151855700820e5447e84271c8a064c0ba81cc83270eac1dd88fd082a39141e585570676064c012829283272f345b1811f02b2074a030c0b300c105d60c9817505623b220c9c3ab00b6155c0c941cd89ea383411485630f0a399a030c55708ca0eac72288fd082a0734094806102aa0eec0e9cf910e9a1d2c36587431c6e0a2c5e6406187560a8c02d83811c1a439c118815302523b2403041cd875623f421382a31c8a155c020840d072a13240e6833b02ea0ac428241cd87560a8c2ab8041081a0e542648fa51c1904ae078827f025506a60d483bd041906a60d4857d079612420d4c2730776009c1de8bb681e702f412a829b049603cc0d484b70756391415b82a3011e433427a858b1bbe1d343a9874b1cae1aec3a1822503a62dcc12b8d5d039906a612880f381e606a215bce45011e2f3a0d4c08f07762f4a079ce45035203ca125c24b053702f412a829b056e094415e808f1c8a2e0215ec3c9096e08e41d581d30ee61d4215bc255056e023c10642b7817a0954128829b80ba0a6c04782b7057e08e415e42bf9c8a2f3215ec4b707923c6c15dc74b0e860eac0e942b7853601747be82a91c8a34ba154c6cb0e9a415a14dc02700ba3462145c3c909523ed212ac14d0179092e0138d1a826f084c09b422583ce148a0a6c3bd012103ce1dd8dac817b2b8c112808f044a02f412a824b08ca219c14d84b707962fac0248c71029a117c0ab85b11dce1b5c20d81910f46063c2c180131cae03cc0368e8b08ea0cc429685d505e6411a125c255053612dc1e5821b04960f0c0a28c03191601240a6845f02ae047c36b841b03221e8c72b83530655092e12a824b0b9e0a2a13fc27f1f21092e14d84b70796092c1e181451806322c664804908be055c08f8ee7051a106c0c7809901da3f42125c3cb055201241258f6718e10aa617589dd13b604ac5ec429781e2308a145cbd905fe3e4213fcf090e9d0956325808f0afa0f2c12a827f0b9e2fec10782da84ff09545f5857d0092009c2978cab1a0a3e4420e874f1a161b0c07c904f184509561458255027e0bac5148a2d02563cf47908c2284ab04fc5f0803b096e276c4ee8be105d615f429780fd02562f644408403051a1b9c05180ed04c6110c21f412b8256095205ec0bd15c509e622c8718817b343c14b8225011e02f42658bea817b089404780bd04f20f0c6bb427980ba300c13c8f6f191509e602e8c0304f23cf43a781550d863e048278c3e817b030c112808f004e0aa413f829b1a0a2fac07e852f017a09e479e874f02aa1b0c82785f4817b2fac05e852f01f2308c2c5852081f3085c01d80a3027239245c887d11d02059417285ab0b7616fc2748a08817b2fac09f84b70a5e03e405e8c2281f3392452d840302ca03e4131834a85372fac2988c7084ff0a6c602827f0e9e3cf43618155209e215a154c08f1a160afc5f5429b980a14c4646429780ba3432149c4b7025e1604136428b8b9e2faa128c2511ef908965bc822515c509fe3908c04844b3df4365874d102208947be86cb0e9a377c68642799bbe1c84601427387963dfa12ac0f1096e3e443a6874f0eaa019c36186fb0f8e10440329021032a0fdc005804d009607ac19a827f0fc10946365829a84973dac7c8422580ba343a103c2251dd504ce1038e84816309f409980b081b30364116423f89aa0b4a0dbc28f047d061e1258187036e025c1de8af91a7a12c412884fa8497025c1de8187012e095412583c11a71092e0db818719de03d41254255830e16440db818719de092c5fb82d515e5092e1e4824b1cc22a9a128c15f1ed9093e2c58003825e12c41e4902f04da07b429c800284970f242c58766830f025c1e0818684931f4411d424593e6292211ec02b204508de83d8b50844b1f4483b8a5a830f06c40db818710d235ac6b180271ab208dc601805b161e12a41e4859703d238443a6874f0eaa3dfc72b86c30df62eac03280ed01e230fc112823d191605647348e8b1a020fbc802423d94b604e468086e902621fda112cb0f03d238443a786c300ca03c461f80ed0ea61c3c2cb81f7199208944539029087a34043f681451916047c3fb42379ac60afc5874187836221a46848869046e06c404b81b7030e0f242c98f830e9a16343a786c31cae12a467c8ae303d2019407680f11846401452d83ef1d1631c20c3c1b7046e21a40d885931f061d3c36187530e1e1d340fb8379047a07a43d487ab117a) (ReplayFast.packedGroup 6 0x38e013800301c63464091c0270d2e2dea071c03b0082000c06189f300b6048c0a3819f01c605ec69940e38aae12f40f987ef036a0984071419f8076030c00180410246051c02d89f30d2e02cc5c2817b8472371c39185010c860a1c77e82268247016c4f9817b1a022e0c0cf81231a65067e46390d71fe505ee02d89f30d2e02cc5c281238472371c39184fd0a0202de32181f30846196c0c440858cb60624321404180760f04048403b810a023c01d8123008201745f84041816e0102091c041007601740428003024605ec0808c2c82f701740e541238ed6000a020c03b010a000c5f7805d00560f34024804102460f34013805d00561dac6c48c5701e2400c7bb84a71e99048e837819e808301241e6805d00821dac64f81231e4901061e6802b1f02055436a8e1501da1b5c70287ec80770214001803b17e60f0c27c8bf0807705ec0428003007601040248101104a1c8440f8ca50e9a1d3c2778c5c8083000c1e1804100920f3409182228077000c042817b0ed600ec1e18101104a3cf462f87b1194d00ee001808502f61dac0158027034e00ec10b81cd02021c843a6874f0e621b0c1c48fd309a2077c50183d1038206a461241cd8786072e4128f3d02aa3e0463c41a7800602140bd876b079a00ac40585811ee60fd41e188250be63cf2020c3cd008105ee5f7817b0092207c693419f903e368a0bdc003010a05ec0cf8d29034e2fba0d6c1ef07a1069e0138d15009200ac0d381231c2a05544208c591c1203c42539002834f069c10f85810076175c11e84d103be07041e88e750353066479a41a7901632c20cfce6102f70f341e58c10820b00ac2c5823e810b000c1c1808500ba0f1205bcd4d0005021604880850006030c082817b033e09cc0158f7b0d9a1b3c36587331ba21d341c484d1016e08743c740b780563dec366873307121344365874d0d9e374405b84b7053e20842bb86190aaa08648008cb6833f34cc139817b9a5234ac013802b02f63e44868874d19a21b2c3988219050638ec08b812d188e3c546a5417b8056067c0bd8219034e3e44268874d0d961cc41418e3b022e06a40d68f150f9e31540308c5a835b04b408b89e9218a01840518d030b3e07d20d4c11716ae3c5451841a7805641d20cfc72309da069c0bd82190af206fc51081c1007e067c0e580d2833f05a41c0810f0aaa0c940cf41a7805642020bdd0d11961041604880850006030c5bf8b83170a009c5bd83cb005605ec10c81a7096e0f7c3a68731071216042688b81020a2e1c2cf87cf0aaa2ddc30c813103d9069e0bd82190e4615e4276802b20ea04042688e95167d067e02d81690f863a7c7068ed30aa9061626882fd0aa905ee8688b68810b000c34b84f91a9a2f22020c02b0afa351a001c003008233b2001c3b9000633c4020c041010a2b8a0a6c027162903362c590ae810b0104001819e80ff2a140e68a9e80c70ef40c240418082000c1de83c11a11010604281a9004e0104061800302f63414012805d034e018c6b58d71079207f42588f1b191638ac3a686cb1c6e11a406084e080c7069c031807f035a08e4706815500ba053427080c1052e033203fc07f035b12c4685407f9c8201fa031c2391c1a009c1228d6903fa12c415583c9190e05341068cc502ce018c5eb823a834f08e4706805b004e091402e842302de05a43528fe11e32069c6b581f3097e196c6bc81890f3a12ec0d68c3e834f108c7f086a51a1207cc32d81890d42079471b4189897a091c77e8df4829b391c3658ee8819b170c611407f8dc60f7a020c08502f606a4013805d0006030c020807f0772362203fc0c3000602140d4817b00820ee40138e2f019a05346c383c90962162c155807f035a33441098c4702fa352a0a6c0cd004e08e40b487b3011a362c00e810f022e38dc365874d1c9d0336013823905e2324c71b81fd0d96361c3a68e4f0449010611c805d00b627cc1d58e451dbe0e9c0c481fb0296010406683b9029a368c62b81a70a7503361dc805d13e60eac76f83a700b607ec11c814b008238340aa8e45041a0f240f080cc841b41743a686cb068238da066c2c70b863152020c041081a3bf405181d3072a03342f484ea8313391402e81890772327c0fe8da283130ee40c481e58d961d342c58f4e8313112c71b417b835202140f2818500ba08346018049031205ec40f85951ff235c46bc84a7181908361068bea83cb06a4042800307720792111d0551a5d0796013805d044630246c48a6303ca38dc3fa8f971c760bc46a58cd102fa311a0f2c3cd004e01746c486c90d9636ec3a6827720aa07941148d87044b1e846c5422397de0174024820d031205ec40f8ff90b2a368c2538c0d1b5508362c581888353000c0d48b7883a7103484941a987722dfa042c003035202145bc8d09030a343c1df8581041a088c0598d71096201840d681d2844716041e58025016635c468084b1025a09b2106c58107961c8c0f983e109ea19343a987850ac2149c68640858352000c5bc8beb010a16040c44085804e35b46028d5b079a012410680851d621b5c096812702361b2c6a48c41191a391c20483bf0dce41cc6bb420d82aa057c3f78d7283e712f453a41d3987e06d46bc41a98122000c1dc81a8836302cc5c241a9833a0eec694419d816634aa0c4c17b1fb905361118da2817b)))) (q (q (ReplayFast.packedGroup 6 0x425c803405184860142029c053151a02441e5803100f601140298aec8123009c029803515c9014e1e58045007601e480382430b0e1d3407a86cb0e62014c7308b3880a7090c07a802b133638dc029807b205a07fc08b8e3b17ce3c545ed407f8456042a030c04515d9014e099899a808b009c029804515c9014e1e1805d008a2bbc1df8053008a2a32029c03100a600d42c383cb008a401c0a0907f1ee61d3410184d107de1b2c141811715d22b3c7678649155d014e01a8045151a090c01882c3028101161e18e4b007500d6020803b0006000454683bf09bd000601d8a8d000600ec0208005000200d409080030002010401d811d1ca500d654680910062017406c8b21164a01845908b270c4e2412000c0410076000c061804508461fbc0aa83bf00fe1e5c01a90b100a62a745428aa100020f347b88e4e806b108c35281f30cb61e5c3f7834f0bf2016c78c8fe1031200d405b8a9d03262a8426a8726816f1a5c55e8b31019a08ba03fc3bf03e6193425e8423016e42c454e8a9f00fe0c74293857d1f221d4c3a58785111a02e42b040b78846020444f807f0d2e2cbc5658581039e353a022c005008200ec022800280bf378402f8017003a0e8c86f813b05be3eb40754045870601141e24085879601ac39084670e9901160228ae900ba038c80a8a8d00ba04bc042404580ba011454c8ac9164a046c069404580ba02dc02280e3806a038c76785e31f0902de56080b7128a0212022c05d0846016c1d484ed00ba011454f8a89096e047c0824045843a01744a282831dc61b2c268874d0f9e13cc26d804482432a6434b8b2281c7040454340d3824a3b8c3138b2680a742c45428fed1539001600283c1004e010401d800301a6017407c80d300ba014c020803b0006038c54690b100b608e48598a8d00ba04b4141811d8d961d3434b820a81a700ec570800300762a34577812d01a5014e00283c100760484020803b0006047402940f9952a1a5c58c40e38fba2a42029c005008200ec0298b0501660efc6804053800a010401d800301020efc03f805305061b2c3a686971f222cba002c03b000a2ba205cc4f504dd001600280b9008200ec0018123011e038c07c805d154a12dc0808ff90dbe05d207ccae100ba2a941e68131028e057c57540e3800600ec02080b9000a048c04780e315c2028c09c8ef100ba009c1c1813102de188c03e880f041e2b9407c8ace82df04c47c0815500ba2aac1e68146824700ec5778123000600ec02080b9000a023c0b789a3155d05be5708f8102aa0f2c0988147896e3d943a687551cae1cc437d818f01da1fb41f7857b070e2aac00085ca82470f0c00240e382022aba002c03b0006001454c803118f60a0c366873301c601747f28b2281c72a645928c7b01a5001605c80410076000c00280e3024342c454640e3804e08e40718a9115fa394c02d82a9216633fa071ca8d026208e402e80e3004e05a47068ae4800b00ec001800502422a4463d8084824300ec5468131007602140014005817200ec0018005151a00ec00180d99ca61b2c3a680d8800b009c0b48e9f1b6212940028423152900160b484a50242108c00241218062048205cc03b15d200ec560803b008202e40478825154902e6001803b008202e408ec05d09be2a3205cc0b9023a2ba2090c3cb1f09047625b8aef020b0f2c1ef874d0d960a0c54640e38d2e0a0c59182a91651036625b905706220f7a05cc84315fe04745644045808a2b6a05bc825150902160698b251c2e2ab2029c1211581011656e831f15ad010656f803b8076000c43483c3012e00ee020808f00760efc001802b008a009c02980851b1a2edc1e48f1b09621d3471686cb0e6207fc1418e3b022e04b46248d011e2a42f2042c0270d2e11dc5da40538186000c01d8041008a014c5c18d2f03fa213c78d84d10e9a1b2c1418e3b025a34040428c1b09b6308413480b718be08e45eb814a816f3c6c3a68d0100561cc41c383ef00c23544630408580561cc46988c3480a711dc34b8b80808b000c02281230465011602280410076000c06189f3016e014c07181a5097a07cc21187ef069e227c0aa90c920d23b8c14183ef09a21b2436686cb1b721b0c3a6808504722f5c32b865b0c8609a40a481a108fd021662f8ca701e20ecc804806480a702dc02080c3008a15e44f9803b0006038c029872303e6108c3f7834f1a6608e45eb84fd0109014e744803f00b600ac2ab83cb081207cc3f7872309da014c01183a11dc60a0c26881c301b202e44c986951f71038e5c180b7808200ec001802b0d2e02cc05b80e3047238340aa816903e6195c8378dd7020a1cbc25d8db916ce0ecc5a940e396a208dc6eb81050e5e129c6dc84230fde227c0aa83b316c902de02080b300061a5c061804513e600ec3918b8504722f5c0b784fd016d0116013800301c601140918c49176e334c7688e3b01e2049c00586cd1dc61b0c3708146808b000c1c180e3008a010401d805b02f6067c0d287231e46008c69982391c1a05a486482af050612fc365874d034e20dc67441a7a1922e7a0d2c4bd0846227c86480d2828f051c3f0419f80562dc45a780f10c760e2474d8f0682f7000c01d804101c6016c1c1804500561a5c0598b8504723834391863b02d23c8c1c480230e660abc3a784bf1c9e2e1a0a3c1a500c9) (q (ReplayFast.packedGroup 6 0x34712406b81b20334251803a800300041de80d4807b01ac1eb86dd041500063f28000804f04b4186400780ba062a000c0bd00ba21a4103800501b2062c1e0802701a600040de80f302ae001c2ce8dd70e6a39642f380b6800f06f407981571bae1cbc39a8dbb1cb2020c2f382291cbe02da000c2050782009c069848100fa00e40408145043601240ab845f023e033421186a50f2e00041bc84d510121f7c4288e2103f21fcc003825704ca205441a81c905820ccc0f381a7007a0a8425c80ef013a174a003c423014e21840b890430a7e028406483ef0ed1000610d8145051a001c12f826300020cbc05386128093012426a880b010e0874075407d89aa3d2c0ab80f2804f081401c80c30272028c7c0815502d6059401381cd043e202c0c9819908461a9477e8e6e804f08147c0816502d60554051813900720f04061821f019a108c35287970396009c0de86470262188c03e880f041e088412b82651fbe20e477e82b906b6031c144803c84433f544378efd057214f4063886505120de2013c0a300be3eb422182b9051a202c01341cb83963bf415c880b018e0a2401a421f8092116c79c420780ba036405c8207031508760ef8006842f1cc4106cdd70351082e1bd8ea2840b017405e818b0282081406c42078f164152102c4c7209d080e34b818283ff18bc52241fd8c3e188c0ba41f78c46084c0f4840b0d9e0ed46e886b483eb135c6e582f70d8107ce176811483df078472341ed823e04bc0d2406d80da1b5c7b3417f8276081a070c48102fd02ee2de80e0816316d405d402f805e02c20f4c21300ed06ee1a48e9e800300040dd41e580023a620f0c001208107760008a6a839f00046ce41cd800229b20e5c00114d106f60008cfa836b00045e041a980022efa0d3c001142106960008b5c834300045e1419f800229ba0ccc00119b1064e0008d808317000469041898002365a0c3c0011b3d060e0008c4e82f700045dd4177800236420bac0011b2905be0008d8e82bf00045de414d8002366a0a3c0011ac505060008c2682670004626412580023142091c001189504860008b48823b0004629410b80023662082c0011b25040e0008da08203000451b40f980023212079c00118e903b60008c9881d7000463340e38002325206ec001158d036e0008c9081b3000457340d380023472066c0011a2502f60008d068173000468f40b78002349204ac00117d902460008d22810b000451a407f8002360a03dc0011afd01e60008c4480c70004667406180022ec2029c0011af901460008a5e808b00046c240418002335a01ec00119b900ee0008cae806b000466a403180022db2014c00119b5009e0008a14803700045c64009800226ea002c00116f9000e279878320310006020800115c600c400080630002000c121809507820ef40028001000600d400d87530e1e0c2467c400580120ef4000800303d200143a786c3052e0192002c005077a000400180351bbe384401e8837094e108c7598d6e80130ef4004814500720ef4000800303d2001401a85930a5e08841468f4f0e9e1b0c032900501da05dc06384fd0042379c27940098002000c01a801b001232aa00dc001006a377c68440098e9e1b0c3a686fd03d2081401481dc800f088460c8145051a066400d81be800b001401a852f0002000c12185a3004e164c1de83ad1ab607a47c880090e9a1d4c3a5874f0e1e1b0c18480651a8203b407883c1186e355c52d8007190500161e0803b006a14bc00080030486168c1de8005008a014480387530e9e07a438786c300ca1de407680f11a8630ec11090051e8205dc3c184ed09e501461e58001006a14bc00182430b263e443a687530e961d3c3c286c3000e061c211872309ea02f46384045800235b4000800303d200d42c984b71bbe1d343a78e570ef61b0c78280651a9203b40788c4114b60112002c0350a5e00040018243077a016c2d180270b2607dc0f483790f561ea445e82e3096e22cc14084f500a6149c1e580dd1f220a643a980510f0a108c6f080bd000a137463240538a5e0de40de8cca8013090c0fb83da800f0f2c01a85270002000c22f806d0012001c72a40518002342a022cc8d0306401201ac03500830ef4018403d9ad212c4708403b80021d5c00140358002192c018c0011c96000a002c001087a112421888ad0f7222c407780f107d210643ac83fa8003001401d818b00020f0401a400180762ba40008005808a014a000c005006201e41e6803b000201ec1ef874d0e621ac402884d50b160e140798503155d0006013803b15ca01440208005007a00c40008079079a00ec21186a50b1641ec4c38aaf01e605141244051806201e401d81030e4101060028001008200f4018807900760144022838313421c8441281010e9a2b3455f8731027e028c6e78adb0806296c3e8810f01b6305a018c03b00c100060188079004e00ec0008a951c2e0532018c0310b2601e41e6803b07c21d343658677151900c603c83cd0076011454e8b2300623e1203cc04500f2090c01d888e80f300ec02085a5004e00ec0208035008a03e201dc0450076014e121886880a3014c0288243008a03d405b405380a201fc03c405180a60f040288ae900f2021404880b780a22a92048c053011e010203dc4b1096e2c8203cc06100a300ec022807900a2) (ReplayFast.packedGroup 6 0x3426180fd01b2018403c80f1005603647fa82170d8101e603c8e1d024100ae1df800d800200ac2cf859d001a029c05e808300ff1a5c0c5405f973e0662020c0010b3e16740b4805f0702021a015c001001a036402080bd005605a426087b31c12014c7988819002500ae0538005001a02f4015807381b2034c7be86cd0e66400401d402b8002003405e80330082029c061802b02ee017410c807300a500ae00080d9001a02f401580410316017410c807f00fa036c22c812f030a3b8a03fc001014e0034020818b0432030c01980bd00e701cc706816302ce305c133908306da378c0de8197025a01fc2d5903d01a101fe17281a31d02044c01f815280e7000410c80c300ba08d411880730a0a35742dd87cf05ca01ec60b8a2101160e5a03dc00102c62cb2039c001046208d402d82810752109c0a2405f800214bc3d9805f0179010600680a70081017e34b8082808302f434b8004801b0004053805f00fe1ecc064807b001a000403d80a70192010402f807f0f6608e401980c314e60e9c7068415084e052c6f181550c0e001406980b903c2036401280730d9e3744364874308b204bc2568eff09261864356407b8002010402f807f047200cc05380c300f6016c53983a703f6109c0a58de3182e181c0e990530d3901ee053800500be01fc064804101a600043d980d9025e01ec71a80e909c612b406e8e971eb6141c2b4813300b209c203dcf7d0d9e37441f7840d130601ec7ad813281d3000411c8e3509a2122474b81bd0ffa20ea064c00700fd02c681081828083000402f807f0f66017405380d9075602c4006819903ce033a006c04103c20032020c0d900c200c402781e70191003600080d9001a391c364871103ce010403180d7809e0f3c2fd839c801b03640f08e470d9a1b0c0e3806309ae0032067c1a902ee064c06b8f7c8193001470c8e8703dd02c6000805f00fe032411c8033018602c406780e906da07c413340e980021d7435340cf80860e3c0d640b18002017c03f80330186010c0648239014e085412c80b1054e01640cb86a7004638cc0838129071e0c140e140b18002017c03f8259042a010c1d580c9014e3a5c00087870ad2141c0e180b101d2033a064ce83000101fe000815d00be029c01983bb00fe016c1d58a73204a109c1388001014e04e40418e3b0d9e39640c580010546016c06180d9001e056c256902102aa3834873823503b2181c3fc407f8002020c06c802500fa014c0438f7b08b212b409780b308da1b3403f81bd0d863d6c6e0812502fa032206ac0d50121014e000810500aa014a0aec001014e130472283bb000203640b4815c80bf000405380d90b3a167c02f8169098239140aec083010e02cc03f8f5b1032049202fc59f0b3a029c02f80010166024202fc1a900be05da0adc19d0001017e00081cf03120f5406c808700be3df453983810d9210540aa90c08067000401980550ae6067a0abc03300aa067a043c0870001051615c8de30c0e19a2098c131004a084c0fb86d90a36122209fc13f0fae1ee428b87d2827f04fc3db85130f7504fe28a851f0fa903ae31083d501d6396a09ec87d11a206043de41398002060c059812480a3009402841358c363b02006c211004a3e5c37f800d0d9904ae22c80de823f045400e9084823305a415684a08217000406680f98786012407c80968093119408b81ed1e92012207cc3c3000a391405e8b9f0076036472280bd1dc61344798805b08460ea427685b9043215e40e0803f028103be01081971bb60ae2076c0f111090376256807a81b712b403e40d580aa0332053c08f0001019e30386b280a317244c1403781a6260c05c403393e60142017c12d026205ea00dc0f10412006c3b18ed10d9a002c370802e803703c413e803700c206a47fa805d0d8206d403386fd00aa00cc00d801103c6057204ac0b30315024e02e80f50306023c34b812081030b640f94079824204f40d2406d826a09aa02fc4ad031101261a08822807b0c040d28119024100060008094807303b402a80da8027060c03c805d0a8d003e059810a8003035400083c101a5000606a800102820ef406c8f2d0179000604083c3000206f40a283bd001e01247c087d1007a05e401c83bd028a01247c0803d0186017c0498013048e1124147806c812700e40a283bd036e1fb4200843d00db390c17080a30b8e03bc0ed819b06f2133a01ec165014e062c06c80b9017a149c01e4049814e024c0ab400f800206f41e1806d03160ef4053800f01f2029c00780dd077a0122036c001037a00e40a2828d010205fc009c0a30886017a000c131014e01b400780f3002601b406c80390146029c293811f0c4602e417580c3014e0f640008081021e05540b5816510aa3bc470a82e51b621b6c2d985bb10ee396409585e7102e157c05b886b05920fe2049c00f01e501b61e1818a802704e407983c3014e062c007c06d001e0f64009806d88be149c1ec806d0126002c377907c823f302c13c87648027004c773405f81aa04fc1a3811f028200e41de8f810146017c05e8155019a087c06c411f81aa03641de811e82af056c0c5411f9e6202f2077c0a302763eb442940eb9e66116425540c983ce00a2063c3ff21d5029e0008090814306f40c582130009021e0e780550325020e0d881a880fb042c02a807a801b))) (q (q (ReplayFast.packedGroup 6 0xc400c8001006200740b4815501b200940538017037a0efc007812d213609d2018c031003a00be00b81bd014e00bc0aa8091008a03ac0694045800205a405c4031801a02da00ec00d016e0004831800d002e029c00e80d9004a06f4013887b082a108c0298f7d01be1b241d787111f520332013c001002e06f4053802f0012003406c80271c1a0e042a1903f01520282013c001001a005c053801d01b200940de8053025601f2004c3b90776002200ec001094e02fc2508169037500260008017014e003400484a7023202fa004c001014e005c0de800d01b2062c059800902ea040c0d08137026208e422c8045117e0532004c00101b2003400b81bd014e062c0fe864701860d6c013800902f6020c2c4823900b613140b48e45018e42cc00e804700b2043c10081f502a600c420684e710f610c471a405b923e09944b04027802e06f406c80a706b600bc012821303d21b4436787251cb2009c0c882d902aa3a7a00bc001011e005c00240518002150c1c08e0d001a1c8c0308d5d0aa900ae0a080d91eb6033200bc02b01b2005c0668f5b0281005e000801701123baa00bc00105c2405401580170472017400681fb0cca015c13885690ae900ae00080170472017400680d900b6383485981550056014405f8025022e04ec03886cf1cb2374403380b102ed019e05f8dbf023a04cc460812280a3005c02e80570002014400b823900b642cc006802b017e13141d5834110790146000801700b607ec4f9805d0186028c02b83ab035e1c12015c001002e08e402d90b31c1a017400680c300563c5c06083b91bda0de42ba800105c210241ee89f309fa140431785c704b61d72015c001002e08e4706815501b2014425383b9017a024c09380f100550146000801707ba08e400680c3077202f40498e3b0d9a1ccc45280010286016c85989f303fe11fc27e80a50ae9005e00b80510772015e03f80bc80a30efc00b4019877e013200bc001018601b4028816900f200640f890e7003a005c02b811505be121a00cc00102d208540068067069201ec08a801d003242cc8428285046216fc3944067800201cc03c8169001a030c2508343094a01dc21a80670866021c05582d7038a095c3534087800208540b48077015e007400c90b30626021a057c00102d200340888115003a00648598fa1010f095c0e24073800201e40b48215001a030c03984a5084a01dc60b817306360c9400c811480ef000411a836105be0d42039c00102d20d2408f87ca80c300043918343069a3832028c06d042a01bc00684c5017e01cc028861900c205d4082816f00ca193c070863d0a9203144ab826312ce147445c406180de03640dc8f7d025e1164367800f1ba211e41f786e7077604cc1fa80bc80a301dc039800d00de02fc262806d042a0364012805102de05340078f7d00c20eec3668133017a1ccc09d8f1480a3000403b8073001a01bc05f84c500da0854028817500ca03841c0826501ca0a72028c07700e6003403780bf098a01b406c805107de1b9c0a083f500c202f41dd804c80c3000406c8f7d0d9e3964076902106a605541c0806080ef000400680bf00da036403e806700a611640288f7d025e06e41f786cf0c3a1b9c6e8808700262074064407380020034262806d01b23ffc0b68ded207e0c0c333879b0cc2383415982a506fe16f403e805301f610ac17a805080db034c000806f00e6405405780d100da036401280770d9a1b8406d80d70941036e0008235202a05a400680d90692198c3e581150b5616ec12b824d04a6026431283290aaa09ec3f0813881af00040688231046a05a403c800d0186129421a842508620ae41b3824d027903460008169001a38348598067003a045408780ab06920c6c18c85e5094210cc25240af8002078404880550216062a039c06f001a036426280bf00e61684026800f015e06ac22c864f039e18740dc407380e603261dd80bc815f16242bf81ce814306f43238025014201dc3678dd1015e07f447a8091016e193c05c40af830e05dc852818880cf0004006806702050136000800d009a040a052cded03ae27d400040818522029404086870cfe2492040c0a5124e1a344b9407982ae0002033c055008901960ad817680c303fc073404d8166061a015c7b5031d003e000800f03110036053800d005601061dc80bc8057000400680410c6618ac01580c301b2013400480830f6616740af820d0e5e1c44032806107ba171c27e8e9680cb000406b80d8809b00ac03f404b8d2e021a020c0010056003426180d901a20ee405e80670b3a0104041813901e2049c71d86cf1cb21a5c025808702c20632025c12701b238ec36686e11f6e1b0c36480f100d20dec015800d09861a5c0ee81cf03123b8c768906900ca118426c84d3009a012c1f783f103d616a476d86f906aa06f2033c001001a0ee405e84c301a200ac06180fd01b2019c064805b0102020c03c820d047207ec07887391c1a052c05786c71c361404352843700ca077c09f4081800200ac00683b9017a130c064806701a2036434b818301e2049c71d8ee31da241a45cf86cd0d9e134400583ef03321b0c3708e590fc23b6c23f806504f606f40ef903b037e08b42a180810212386c3e240c9801a0ee405e800d0986034401580d90192080c7ad8697032503462048ea68193) (ReplayFast.packedGroup 5 0x2410c857900261344771803d0006222a009c001043215540e081bf007e37bc133808b1c121304030400f8002001c06a400b800a02f403f80bd001600360078005173e0032007c001000a01bc004804902360062006c001000e003407c83bf0069002e0008005017a003c14a8013001601bc004821909a22404146803d04f6001c06c80170d9a1b841df8e63024a048c02a810a801700040038009001603e400cc3bf01c5003e003800f0e5d005e80780048027001403780091116001c06c802500e21b24007c71101b2024447b810b077e034a003c05d0316001c00286970081001e0808001000a001c34b80bd1c8a005c0008005000e1a5c05e8e45001e1674061805d0026103400e801901a5007600080f704c60854146801d1ce6371c077401d84c6426200cc00500de00240de814f0c8e097403a401380560012007c00104720174002806f1d2e003c009801d003213443c384c91c1a39142f08499017a379c1e28fe91dc5007600082390066030c0a880130c86003c32d8e971cbe0174002806f0042007c2668569011a38fc2118499017a0f1434b80bb030e171c3028c070bb20b3c0404019800208e401980c302a2004c321805d003207c400e8043017a062c011c69700090076002806f001207040e1821505960a2444581490219006600480f30002001402e811b0032391405e869700bd006602e800500de036400b81930332013c76a81e7028e0ee40674017800a078403540138002003c32d8e970472397c0a880330186017406c8005004a002415a82a700b214040ea84ff0d4e055424c849b0026171c00b87891bd6176c2ee8019075a0e4422683b90046026405680cb022e01c43648db900363f04069401b801203ca00cc00500de114470d80b508fe00b41e24017800200cc0618e9709fe003c32d82391cbe0a9c28081510d4e004c2e3849b0932005c2278455081e386a00bc0010066030c74b800f0472397c153850102a21a9c009849b093207440ea8059056a00140378009075a0e441c7838d0772008c22980ad016a0434024844a8027126c24c85af048e1c5c70d899308aa0ffc1d6400f800208e42b840058002023c002400d800200a402a80628017000401c8009814e0014005805d0012015a005c001001e03640128009014e005c0de80bd03ca00340258697002601c47718f5b003603c476886cd09a2018c00586c30dc2086461587e0801b002405e8017001e079406c8025014e06f4006804d027203c41ad8f3100e21a5c03286cf1cb206340ca81550fde4042006c009017a003c00680d9077e00640ba8f31023900661df802f077e0144013400f814e)) (q (ReplayFast.packedGroup 3 0x1c36280110da21c0410880d9000a00946e64007800e02e2004c003000e02e406c80050236009403886c91b72026c0a080d9000a009401180bd081a046c03886cf1ba200240de8c0b0772034a004c0430d9e39643648db9051a0ee445a87ea8007024400183bb00020014037809480070004002806f0166062c0618003017a002400580b880130014004900f01e5002e00480f300021b3c6e88005017a01a41bd86c908c21d0c1ea80150186000c02a80d9004a056400586c50a56027404f8085077e00dc06983f3095a06cc7da400b823604d2001c001000a002c05e800f0e461a5c0c5800d0002001c276800500de) (ReplayFast.packedGroup 1 0x141e183bd017a000400180f4800b025c001c01b000a017400140058316000c004803b000a046c06c802500e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24018 : (runProg 6 (evenMask 217) (s24018,get4 s24018 0) p24018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h68 h72 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5091,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1106,(R Z6264 u104 104),Z1106,Z1106⟩,⟨(R u108 Z2147 108),Z7131,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z300,Z5215,Z300,Z300⟩,⟨Z1330,Z6678,Z1330,Z1330⟩,⟨Z2382,Z7350,Z2382,Z2382⟩,Z3277⟩,⟨⟨Z640,Z5587,Z640,Z640⟩,⟨Z1512,(R Z6834 u68 68),Z1512,Z1512⟩,⟨Z2639,(R (R Z7585 u21 21) u85 85),Z2639,Z2639⟩,Z3495⟩,⟨⟨(R u16 Z783 16),(R Z5974 u68 68),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6966 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2865 52),(R Z7773 u104 104),(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5123,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,(R (R Z6401 u21 21) u85 85),Z1138,Z1138⟩,⟨(R u108 Z2198 108),Z7212,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3174⟩,⟨⟨(R u65 Z434 65),(R Z5375 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1377 27),(R Z6730 u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7386,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3305⟩,⟨⟨Z679,Z5737,Z679,Z679⟩,⟨Z1539,(R Z6869 u68 68),Z1539,Z1539⟩,⟨(R u52 (R Z2668 u36 36) 52),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3596⟩,⟨⟨Z894,(R Z6024 u68 68),Z894,Z894⟩,⟨Z1801,Z6990,Z1801,Z1801⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7817 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5152 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1200 u85 85),(R (R Z6441 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2263 108),Z7255,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3204⟩,⟨⟨Z499,Z5408,Z499,Z499⟩,⟨(R u27 Z1399 27),(R (R (R Z6766 u21 21) u68 68) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2467 108),Z7516,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3352⟩,⟨⟨Z706,(R Z5779 u36 36),Z706,Z706⟩,⟨(R u91 Z1585 91),Z6905,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2774 u38 38),Z7688,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3651⟩,⟨⟨Z932,Z6079,Z932,Z932⟩,⟨(R u102 (R u101 Z1940 101) 102),(R Z7014 u104 104),(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,(R u121 Z2942 121),Z4966⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5179,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1245,Z6578,Z1245,Z1245⟩,⟨(R u37 Z2290 37),Z7291,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3258⟩,⟨⟨(R u91 Z550 91),Z5481,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1483,(R (R (R Z6807 u21 21) u68 68) u85 85),Z1483,Z1483⟩,⟨Z2574,Z7554,Z2574,Z2574⟩,Z3415⟩,⟨⟨Z750,Z5848,Z750,Z750⟩,⟨Z1634,Z6927,Z1634,Z1634⟩,⟨Z2827,(R Z7743 u104 104),Z2827,Z2827⟩,Z3721⟩,⟨⟨(R u52 Z999 52),Z6194,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7085,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2977 121),Z5070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5096,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1110,(R (R Z6349 u21 21) u85 85),Z1110,Z1110⟩,⟨(R u108 Z2156 108),Z7139,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u72 Z331 72),Z5304,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1347,(R Z6715 u68 68),Z1347,Z1347⟩,⟨Z2392,Z7357,Z2392,Z2392⟩,Z3281⟩,⟨⟨Z647,Z5594,Z647,Z647⟩,⟨Z1520,(R (R Z6840 u68 68) u104 104),Z1520,Z1520⟩,⟨(R Z2645 u116 116),(R (R Z7591 u21 21) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3540⟩,⟨⟨(R u16 Z790 16),(R Z5986 u68 68),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6972,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u52 Z2870 52),Z7784,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5128 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R (R Z6409 u21 21) u85 85),Z1148,Z1148⟩,⟨Z2207,(R (R Z7221 u21 21) u85 85),Z2207,Z2207⟩,Z3186⟩,⟨⟨(R u65 Z447 65),(R Z5379 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1381 91),(R (R Z6740 u68 68) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2437,(R (R Z7490 u21 21) u85 85),Z2437,Z2437⟩,Z3310⟩,⟨⟨(R u16 Z683 16),Z5749,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1548,(R Z6875 u68 68),Z1548,Z1548⟩,⟨(R u37 Z2708 37),(R (R Z7620 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3614⟩,⟨⟨Z906,(R (R Z6050 u21 21) u85 85),Z906,Z906⟩,⟨(R (R Z1817 u97 97) u103 103),Z6996,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 Z2929 57),Z7840,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4297⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5159,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1226 u8 8),Z6536,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2267 108),Z7262,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3209⟩,⟨⟨Z507,Z5432,Z507,Z507⟩,⟨(R u91 Z1423 91),(R Z6773 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),Z7528,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3372⟩,⟨⟨(R Z718 u80 80),Z5796,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1592 91),(R Z6909 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2790,Z7695,Z2790,Z2790⟩,Z3670⟩,⟨⟨(R u27 Z941 27),Z6089,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1960 37),Z7025,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2946,(R Z5017 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5184,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1254,(R Z6608 u104 104),Z1254,Z1254⟩,⟨Z2341,Z7314,Z2341,Z2341⟩,Z3263⟩,⟨⟨(R u91 Z558 91),Z5492,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),(R (R (R Z6812 u21 21) u68 68) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2588 u116 116),Z7565,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3441⟩,⟨⟨Z765,Z5852,Z765,Z765⟩,⟨Z1645,(R (R Z6946 u21 21) u85 85),Z1645,Z1645⟩,⟨Z2837,Z7754,Z2837,Z2837⟩,Z3746⟩,⟨⟨(R u52 Z1008 52),Z6209,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u57 Z2067 57),(R (R Z7096 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2981 121),Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5102,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R Z6369 u104 104),Z1114,Z1114⟩,⟨Z2163,Z7161,Z2163,Z2163⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z5323,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨Z1353,(R Z6720 u68 68),Z1353,Z1353⟩,⟨Z2404,(R Z7362 u104 104),Z2404,Z2404⟩,Z3285⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5605,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1526,(R Z6846 u68 68),Z1526,Z1526⟩,⟨(R u52 Z2651 52),(R (R Z7596 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3563⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5994 u68 68),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u102 Z1751 102),Z6977,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2874,(R Z7805 u104 104),Z2874,Z2874⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5138 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1180,Z1180⟩,⟨(R u108 Z2254 108),Z7239,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3195⟩,⟨⟨Z480,Z5393,Z480,Z480⟩,⟨(R u91 Z1387 91),(R Z6753 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u16 Z2444 16),(R (R Z7495 u21 21) u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3315⟩,⟨⟨(R u16 Z687 16),(R Z5754 u36 36),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1554 27),(R Z6882 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2755,(R (R Z7625 u21 21) u85 85),Z2755,Z2755⟩,Z3633⟩,⟨⟨Z913,Z6063,Z913,Z913⟩,⟨(R u37 Z1880 37),(R Z7001 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2934 121),Z4905⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5166,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u72 Z1233 72),Z6551,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2271 108),(R Z7270 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3220⟩,⟨⟨Z511,(R Z5454 u36 36),Z511,Z511⟩,⟨(R u91 Z1427 91),(R Z6794 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,Z7533,Z2541,Z2541⟩,Z3378⟩,⟨⟨Z722,Z5814,Z722,Z722⟩,⟨Z1603,Z6915,Z1603,Z1603⟩,⟨(R u102 Z2796 102),Z7718,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3692⟩,⟨⟨(R u91 Z971 91),Z6098,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),Z7030,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2950 57),Z5043⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5189,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6654,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2350 u38 38),(R (R Z7322 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3268⟩,⟨⟨(R u16 Z576 16),Z5506,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1503,(R (R (R Z6817 u21 21) u68 68) u85 85),Z1503,Z1503⟩,⟨Z2592,(R (R Z7572 u21 21) u85 85),Z2592,Z2592⟩,Z3463⟩,⟨⟨(R Z771 u80 80),Z5863,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1654,Z6956,Z1654,Z1654⟩,⟨(R (R Z2856 u103 103) u117 117),Z7760,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3752⟩,⟨⟨Z1026,Z6224,Z1026,Z1026⟩,⟨Z2126,(R (R Z7104 u21 21) u85 85),Z2126,Z2126⟩,(R u57 (R u27 Z3012 27) 57),Z5081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5115,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,Z6380,Z1134,Z1134⟩,⟨(R Z2194 u44 44),Z7182,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3158⟩,⟨⟨Z406,Z5340,Z406,Z406⟩,⟨Z1357,(R Z6725 u68 68),Z1357,Z1357⟩,⟨Z2418,(R Z7375 u104 104),Z2418,Z2418⟩,Z3294⟩,⟨⟨(R u16 Z672 16),(R Z5713 u36 36),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1534,(R Z6853 u68 68),Z1534,Z1534⟩,⟨(R u52 Z2658 52),(R (R Z7602 u21 21) u85 85),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3577⟩,⟨⟨(R u65 Z866 65),(R Z6008 u68 68),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1786 u36 36),Z6982,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2887,(R Z7810 u104 104),Z2887,Z2887⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,(R (R Z6425 u21 21) u85 85),Z1184,Z1184⟩,⟨(R u108 Z2258 108),(R Z7249 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3200⟩,⟨⟨Z491,Z5402,Z491,Z491⟩,⟨(R u91 Z1393 91),(R Z6758 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u16 Z2451 16),Z7502,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3322⟩,⟨⟨Z702,(R Z5772 u36 36),Z702,Z702⟩,⟨(R u27 Z1570 27),Z6898,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2762,Z7646,Z2762,Z2762⟩,Z3641⟩,⟨⟨Z925,(R Z6070 u104 104),Z925,Z925⟩,⟨(R u102 (R u101 Z1936 101) 102),Z7008,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,(R u121 Z2938 121),Z4948⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5174,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1239 72),Z6568,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z2278 37),Z7281,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3246⟩,⟨⟨(R u91 Z541 91),(R Z5467 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1447,(R Z6803 u68 68),Z1447,Z1447⟩,⟨(R u52 Z2555 52),(R Z7543 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3385⟩,⟨⟨(R u16 Z728 16),Z5843,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1620 16),Z6922,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2808,Z7738,Z2808,Z2808⟩,Z3708⟩,⟨⟨(R u91 Z980 91),(R (R Z6118 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),Z7043,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2973 121),Z5057⟩⟩,⟨⟨⟨(R u72 Z285 72),Z5204,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6664,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2355 u38 38),(R (R Z7329 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3272⟩,⟨⟨(R u108 Z607 108),Z5510,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1508,(R Z6826 u68 68),Z1508,Z1508⟩,⟨(R u52 Z2600 52),(R (R Z7578 u21 21) u85 85),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3472⟩,⟨⟨(R Z775 u80 80),Z5872,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1658 u80 80),(R (R Z6961 u21 21) u85 85),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2860 52),Z7767,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3799⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z6249,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R Z2140 u44 44),Z7115,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 (R u91 Z3038 91) 121),Z5085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5092 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,Z6269,Z1107,Z1107⟩,⟨Z2152,Z7134,Z2152,Z2152⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z321 u8 8),Z5221,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1331,Z6682,Z1331,Z1331⟩,⟨Z2383,Z7353,Z2383,Z2383⟩,Z3278⟩,⟨⟨Z642,Z5590,Z642,Z642⟩,⟨Z1514,(R Z6836 u68 68),Z1514,Z1514⟩,⟨(R Z2641 u116 116),(R (R Z7587 u21 21) u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3512⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5977 u21 21) u68 68) u85 85),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1712,(R (R Z6968 u21 21) u85 85),Z1712,Z1712⟩,⟨Z2867,(R Z7774 u104 104),Z2867,Z2867⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5124,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1139,(R (R Z6402 u21 21) u85 85),Z1139,Z1139⟩,⟨(R u108 Z2201 108),(R (R Z7217 u21 21) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3178⟩,⟨⟨(R u65 Z437 65),(R Z5376 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1378 91),(R Z6734 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2433 u103 103),Z7387,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3307⟩,⟨⟨Z680,Z5739,Z680,Z680⟩,⟨Z1542,(R Z6871 u68 68),Z1542,Z1542⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3599⟩,⟨⟨Z896,(R Z6025 u68 68),Z896,Z896⟩,⟨(R (R Z1812 u97 97) u103 103),Z6992,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7834,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5153 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,Z6494,Z1201,Z1201⟩,⟨(R u108 Z2264 108),Z7256,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3206⟩,⟨⟨Z501,Z5409,Z501,Z501⟩,⟨(R u27 Z1402 27),(R Z6768 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2473 108),(R Z7523 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3353⟩,⟨⟨Z707,(R Z5780 u36 36),Z707,Z707⟩,⟨(R u91 Z1586 91),Z6906,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2776 u38 38),Z7691,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3661⟩,⟨⟨Z933,Z6080,Z933,Z933⟩,⟨(R u102 (R u101 Z1941 101) 102),(R Z7015 u104 104),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,(R u121 Z2943 121),Z4979⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5180,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u72 Z1246 72),Z6580,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u37 Z2291 37),(R (R Z7307 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3259⟩,⟨⟨(R u91 Z554 91),Z5482,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1494 u85 85),(R (R (R Z6808 u21 21) u68 68) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2577,Z7555,Z2577,Z2577⟩,Z3417⟩,⟨⟨Z761,Z5849,Z761,Z761⟩,⟨Z1636,Z6929,Z1636,Z1636⟩,⟨Z2829,(R Z7745 u104 104),Z2829,Z2829⟩,Z3722⟩,⟨⟨Z1001,Z6198,Z1001,Z1001⟩,⟨(R (R Z2035 u8 8) u38 38),Z7089,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2978 121),Z5072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5098,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,(R (R Z6350 u21 21) u85 85),Z1111,Z1111⟩,⟨(R u108 Z2157 108),(R Z7149 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3105⟩,⟨⟨(R u72 Z334 72),Z5307,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1349,(R Z6717 u68 68),Z1349,Z1349⟩,⟨Z2398,Z7359,Z2398,Z2398⟩,Z3282⟩,⟨⟨Z656,Z5595,Z656,Z656⟩,⟨Z1521,(R Z6842 u68 68),Z1521,Z1521⟩,⟨Z2646,(R (R Z7592 u21 21) u85 85),Z2646,Z2646⟩,Z3546⟩,⟨⟨(R u16 Z796 16),(R Z5989 u68 68),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1737 u38 38),Z6973,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2871 52),Z7786,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5131,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R (R Z6410 u21 21) u85 85),Z1158,Z1158⟩,⟨Z2222,(R (R Z7222 u21 21) u85 85),Z2222,Z2222⟩,Z3187⟩,⟨⟨(R u65 Z450 65),Z5383,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),(R Z6745 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2438,(R (R Z7491 u21 21) u85 85),Z2438,Z2438⟩,Z3311⟩,⟨⟨(R u16 Z684 16),Z5750,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1550,(R Z6876 u68 68),Z1550,Z1550⟩,⟨(R u37 Z2712 37),(R (R Z7621 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3619⟩,⟨⟨Z907,(R (R Z6052 u21 21) u85 85),Z907,Z907⟩,⟨(R u108 Z1846 108),Z6998,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2931 121),Z7841,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4299⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5161,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1227 u8 8),Z6546,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2268 108),(R Z7266 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3210⟩,⟨⟨Z508,Z5437,Z508,Z508⟩,⟨(R u91 Z1424 91),(R Z6776 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2523 121),Z7529,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3373⟩,⟨⟨(R Z719 u80 80),Z5798,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1596 91),Z6911,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u102 Z2791 102),Z7699,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3689⟩,⟨⟨(R u91 Z964 91),Z6090,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1961 37),Z7026,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2947 57),Z5036⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5185,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6619 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,Z7317,Z2342,Z2342⟩,Z3264⟩,⟨⟨Z560,Z5493,Z560,Z560⟩,⟨Z1500,(R (R (R Z6813 u21 21) u68 68) u85 85),Z1500,Z1500⟩,⟨(R Z2589 u116 116),(R (R Z7567 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3443⟩,⟨⟨Z766,Z5853,Z766,Z766⟩,⟨Z1647,Z6949,Z1647,Z1647⟩,⟨Z2850,Z7756,Z2850,Z2850⟩,Z3747⟩,⟨⟨(R u52 Z1009 52),Z6210,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u121 Z2106 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2982 121),(R Z5078 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5108,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R Z6371 u104 104),Z1115,Z1115⟩,⟨Z2168,Z7162,Z2168,Z2168⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z5324,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨Z1354,(R Z6721 u68 68),Z1354,Z1354⟩,⟨Z2405,Z7364,Z2405,Z2405⟩,Z3288⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5688,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1527,(R Z6847 u68 68),Z1527,Z1527⟩,⟨(R u52 Z2652 52),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3564⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z5997 u68 68) u104 104),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u102 Z1755 102),Z6979,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2875,(R Z7806 u104 104),Z2875,Z2875⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5141,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1181,Z1181⟩,⟨(R u108 Z2255 108),Z7242,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3196⟩,⟨⟨Z481,Z5399,Z481,Z481⟩,⟨(R u91 Z1388 91),(R Z6754 u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u16 Z2445 16),(R (R Z7496 u21 21) u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3316⟩,⟨⟨Z688,(R Z5759 u36 36),Z688,Z688⟩,⟨(R u27 Z1558 27),(R (R Z6888 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2757,(R (R Z7630 u21 21) u85 85),Z2757,Z2757⟩,Z3635⟩,⟨⟨Z918,Z6065,Z918,Z918⟩,⟨(R u37 Z1881 37),Z7003,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2935 121),Z4933⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5169,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u72 Z1235 72),Z6558,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2272 108),(R Z7271 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3233⟩,⟨⟨(R u27 Z518 27),Z5461,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),(R Z6796 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2544 52),Z7536,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3380⟩,⟨⟨(R Z723 u80 80),Z5819,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1606,Z6916,Z1606,Z1606⟩,⟨(R u102 Z2798 102),Z7720,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3694⟩,⟨⟨(R u91 Z973 91),Z6100,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),Z7034,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2951 57),Z5047⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5190,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6655,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2351 u38 38),(R (R Z7323 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3269⟩,⟨⟨(R u16 Z582 16),Z5507,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1504,(R Z6819 u68 68),Z1504,Z1504⟩,⟨(R Z2593 u116 116),(R (R Z7573 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3469⟩,⟨⟨(R Z772 u80 80),Z5869,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z6957,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2857 u103 103),Z7761,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3754⟩,⟨⟨(R Z1036 u68 68),Z6237,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2134,(R (R Z7105 u21 21) u85 85),Z2134,Z2134⟩,(R u57 (R u27 Z3014 27) 57),Z5082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5116,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,Z6382,Z1135,Z1135⟩,⟨(R Z2195 u44 44),Z7185,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3166⟩,⟨⟨(R u1 Z411 1),Z5341,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1367 27),(R Z6726 u68 68),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2427,(R Z7376 u104 104),Z2427,Z2427⟩,Z3297⟩,⟨⟨(R u16 Z673 16),Z5734,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1536,(R Z6854 u68 68),Z1536,Z1536⟩,⟨(R u52 Z2660 52),(R (R Z7603 u21 21) u85 85),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3578⟩,⟨⟨(R u65 Z872 65),(R Z6009 u68 68),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1787 u36 36),Z6983,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2889,(R Z7811 u104 104),Z2889,Z2889⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5148 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z6426 u21 21) u85 85),Z1193,Z1193⟩,⟨(R u108 Z2259 108),Z7251,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3201⟩,⟨⟨Z495,Z5403,Z495,Z495⟩,⟨Z1394,(R Z6759 u68 68),Z1394,Z1394⟩,⟨(R u16 Z2455 16),(R Z7504 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3326⟩,⟨⟨Z703,(R Z5774 u36 36),Z703,Z703⟩,⟨(R u27 Z1571 27),Z6899,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2764,Z7649,Z2764,Z2764⟩,Z3642⟩,⟨⟨Z929,(R Z6072 u104 104),Z929,Z929⟩,⟨(R u102 (R u101 Z1937 101) 102),(R Z7010 u104 104),(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,(R u121 Z2939 121),Z4949⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5175,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1241 72),(R Z6569 u104 104),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z2281 37),Z7282,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3251⟩,⟨⟨(R u91 Z544 91),Z5474,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1469 u21 21),(R Z6804 u68 68),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u52 Z2557 52),(R Z7544 u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3386⟩,⟨⟨(R u16 Z729 16),Z5844,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1622 16),Z6923,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2814,Z7739,Z2814,Z2814⟩,Z3713⟩,⟨⟨(R u91 Z982 91),Z6129,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2019,Z7050,Z2019,Z2019⟩,(R u121 Z2974 121),Z5065⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5205,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1307,Z6666,Z1307,Z1307⟩,⟨(R u102 Z2369 102),(R (R Z7330 u21 21) u85 85),(R u102 Z2369 102),(R u102 Z2369 102)⟩,Z3273⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z5546 u36 36),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1509,(R Z6829 u68 68),Z1509,Z1509⟩,⟨(R u52 Z2604 52),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3475⟩,⟨⟨(R u16 Z778 16),(R Z5954 u68 68),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6962 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2861,Z7768,Z2861,Z2861⟩,Z3811⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z6254,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R Z2141 u44 44),Z7118,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 (R u91 Z3040 91) 121),Z5086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5093,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z6270,Z1108,Z1108⟩,⟨(R u108 Z2154 108),Z7135,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z322 u8 8),(R Z5273 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1344,(R Z6713 u68 68),Z1344,Z1344⟩,⟨Z2388,(R Z7354 u104 104),Z2388,Z2388⟩,Z3279⟩,⟨⟨Z643,Z5591,Z643,Z643⟩,⟨Z1517,(R Z6837 u68 68),Z1517,Z1517⟩,⟨(R Z2642 u116 116),(R (R Z7588 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3536⟩,⟨⟨(R u16 Z787 16),(R (R (R Z5978 u21 21) u68 68) u85 85),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6969 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2868,(R Z7775 u104 104),Z2868,Z2868⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5125,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,(R (R Z6405 u21 21) u85 85),Z1140,Z1140⟩,⟨(R u108 Z2203 108),(R (R Z7218 u21 21) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3180⟩,⟨⟨(R u65 Z441 65),(R Z5377 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),(R (R (R Z6735 u21 21) u68 68) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7390,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3308⟩,⟨⟨Z681,Z5747,Z681,Z681⟩,⟨Z1545,(R Z6872 u68 68),Z1545,Z1545⟩,⟨(R u52 (R Z2671 u36 36) 52),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3603⟩,⟨⟨Z898,Z6034,Z898,Z898⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6993 u104 104),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7835,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3891⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5154 u36 36),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1202,Z6509,Z1202,Z1202⟩,⟨(R u108 Z2265 108),(R Z7257 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3207⟩,⟨⟨Z504,Z5412,Z504,Z504⟩,⟨(R u91 Z1421 91),(R Z6770 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7525,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3355⟩,⟨⟨Z714,(R Z5783 u36 36),Z714,Z714⟩,⟨(R u91 Z1590 91),Z6907,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2777 u38 38),Z7692,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3663⟩,⟨⟨Z934,Z6081,Z934,Z934⟩,⟨(R (R u102 Z1957 102) u104 104),Z7022,(R (R u102 Z1957 102) u104 104),(R (R u102 Z1957 102) u104 104)⟩,(R u121 Z2944 121),Z4998⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5181,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u72 Z1247 72),Z6582,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2329,Z7310,Z2329,Z2329⟩,Z3260⟩,⟨⟨(R u91 Z555 91),Z5487,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1495 u85 85),(R (R (R Z6809 u21 21) u68 68) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2585,Z7556,Z2585,Z2585⟩,Z3420⟩,⟨⟨Z763,Z5850,Z763,Z763⟩,⟨Z1641,Z6930,Z1641,Z1641⟩,⟨Z2830,(R Z7746 u104 104),Z2830,Z2830⟩,Z3742⟩,⟨⟨(R u52 Z1002 52),(R Z6201 u104 104),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z2036 u8 8) u36 36),Z7090,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2979 121),Z5073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5099,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1112,Z6362,Z1112,Z1112⟩,⟨(R u108 Z2158 108),Z7158,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5316,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1350,(R (R (R Z6718 u21 21) u68 68) u85 85),Z1350,Z1350⟩,⟨Z2401,Z7360,Z2401,Z2401⟩,Z3283⟩,⟨⟨(R Z665 u69 69),Z5596,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1524,(R Z6843 u68 68),Z1524,Z1524⟩,⟨(R u52 Z2648 52),(R (R Z7594 u21 21) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3547⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z5990 u68 68),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u102 Z1749 102),(R Z6974 u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u52 Z2872 52),Z7788,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5135,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1170 u21 21),(R (R Z6411 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2251 108),(R (R Z7224 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3193⟩,⟨⟨Z455,Z5386,Z455,Z455⟩,⟨(R u91 Z1384 91),(R Z6746 u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u16 Z2439 16),(R (R Z7492 u21 21) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3312⟩,⟨⟨(R u16 Z685 16),Z5751,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1551,(R Z6877 u68 68),Z1551,Z1551⟩,⟨(R u37 Z2714 37),(R (R Z7622 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3620⟩,⟨⟨Z908,Z6061,Z908,Z908⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6999,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u121 Z2932 121),Z7846,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4573 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5162,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z1230 72),Z6549,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2269 108),(R Z7267 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3211⟩,⟨⟨Z509,Z5443,Z509,Z509⟩,⟨(R u91 Z1425 91),(R Z6777 u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),Z7530,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3375⟩,⟨⟨(R Z720 u80 80),Z5799,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1597 91),Z6912,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u102 Z2793 102),Z7702,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3690⟩,⟨⟨(R u91 Z967 91),Z6091,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1962 37),Z7028,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2948 57),Z5038⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5187,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6620 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z7319,Z2345,Z2345⟩,Z3265⟩,⟨⟨Z565,Z5496,Z565,Z565⟩,⟨Z1501,(R (R (R Z6815 u21 21) u68 68) u85 85),Z1501,Z1501⟩,⟨(R Z2590 u116 116),(R (R Z7568 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3446⟩,⟨⟨Z768,Z5854,Z768,Z768⟩,⟨Z1650,(R Z6951 u104 104),Z1650,Z1650⟩,⟨(R (R Z2853 u103 103) u117 117),Z7757,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3749⟩,⟨⟨Z1010,Z6214,Z1010,Z1010⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z7099 u21 21) u85 85) u104 104),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z2998,Z5079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5109,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1132,(R Z6372 u104 104),Z1132,Z1132⟩,⟨Z2170,(R (R Z7175 u21 21) u85 85),Z2170,Z2170⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z5328,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨Z1355,(R Z6722 u68 68),Z1355,Z1355⟩,⟨Z2406,(R Z7371 u104 104),Z2406,Z2406⟩,Z3291⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5689,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1529,(R Z6850 u68 68),Z1529,Z1529⟩,⟨(R u52 Z2654 52),(R (R Z7599 u21 21) u85 85),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3572⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z6005 u68 68),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1762 u97 97),Z6980,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u52 Z2876 52),(R Z7807 u104 104),(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5142,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1182,Z1182⟩,⟨(R u108 Z2256 108),Z7245,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3198⟩,⟨⟨Z486,Z5400,Z486,Z486⟩,⟨(R u91 Z1390 91),(R Z6755 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2449,(R (R Z7498 u21 21) u85 85),Z2449,Z2449⟩,Z3317⟩,⟨⟨Z689,(R Z5770 u36 36),Z689,Z689⟩,⟨(R u27 Z1559 27),Z6891,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2758,(R (R Z7631 u21 21) u85 85),Z2758,Z2758⟩,Z3637⟩,⟨⟨Z923,Z6066,Z923,Z923⟩,⟨(R u37 Z1885 37),Z7004,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2936 121),Z4937⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5171,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1236,Z6562,Z1236,Z1236⟩,⟨(R u108 Z2274 108),Z7278,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3239⟩,⟨⟨(R u27 Z522 27),Z5462,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),(R (R Z6798 u68 68) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2553 52),(R Z7540 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3382⟩,⟨⟨Z724,Z5841,Z724,Z724⟩,⟨(R u16 Z1609 16),(R (R Z6919 u21 21) u85 85),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2801 u117 117),Z7721,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3696⟩,⟨⟨(R u91 Z977 91),Z6106,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z7035,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2952 57),Z5048⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5191,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6656,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2353 u38 38),(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3270⟩,⟨⟨(R Z589 u44 44),Z5508,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1505,(R (R Z6821 u68 68) u104 104),Z1505,Z1505⟩,⟨Z2594,(R (R Z7575 u21 21) u85 85),Z2594,Z2594⟩,Z3470⟩,⟨⟨(R Z773 u80 80),Z5870,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z6959 u21 21) u85 85),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7762,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3756⟩,⟨⟨(R Z1037 u116 116),(R (R Z6241 u21 21) u85 85),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2135,(R (R Z7106 u21 21) u85 85),Z2135,Z2135⟩,(R u57 (R u27 Z3015 27) 57),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5120,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,Z6383,Z1136,Z1136⟩,⟨Z2196,(R (R Z7202 u21 21) u85 85),Z2196,Z2196⟩,Z3172⟩,⟨⟨(R u1 Z417 1),Z5352,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1368 27),(R Z6728 u68 68),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7383,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3299⟩,⟨⟨(R u16 Z674 16),Z5735,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1537,(R (R Z6860 u68 68) u104 104),Z1537,Z1537⟩,⟨(R u52 Z2662 52),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3579⟩,⟨⟨(R Z878 u85 85),(R Z6010 u68 68),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1788 u36 36),Z6986,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2894,(R Z7815 u104 104),Z2894,Z2894⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5150 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,(R (R Z6429 u21 21) u85 85),Z1194,Z1194⟩,⟨(R u108 Z2260 108),Z7252,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3202⟩,⟨⟨Z496,Z5404,Z496,Z496⟩,⟨(R u27 Z1397 27),(R Z6761 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2462 108),Z7506,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3341⟩,⟨⟨Z704,(R Z5775 u36 36),Z704,Z704⟩,⟨(R u91 Z1580 91),Z6901,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2766,(R Z7664 u104 104),Z2766,Z2766⟩,Z3644⟩,⟨⟨Z930,Z6077,Z930,Z930⟩,⟨(R u102 (R u101 Z1938 101) 102),(R Z7011 u104 104),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,(R u121 Z2940 121),(R Z4956 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5176,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1243 72),(R Z6570 u104 104),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u37 Z2284 37),Z7285,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3252⟩,⟨⟨(R u91 Z546 91),Z5475,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1470,(R Z6805 u68 68),Z1470,Z1470⟩,⟨Z2559,(R Z7545 u104 104),Z2559,Z2559⟩,Z3390⟩,⟨⟨(R u16 Z732 16),Z5845,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1626 16),(R Z6924 u104 104),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2815,Z7740,Z2815,Z2815⟩,Z3718⟩,⟨⟨Z985,Z6131,Z985,Z985⟩,⟨(R (R Z2032 u36 36) u38 38),Z7058,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2975 121),Z5066⟩⟩,⟨⟨⟨(R u102 (R u72 Z289 72) 102),(R Z5212 u36 36),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1324,Z6669,Z1324,Z1324⟩,⟨(R u102 Z2375 102),Z7343,(R u102 Z2375 102),(R u102 Z2375 102)⟩,Z3275⟩,⟨⟨Z618,(R Z5547 u36 36),Z618,Z618⟩,⟨Z1510,(R Z6830 u68 68),Z1510,Z1510⟩,⟨Z2632,(R (R Z7582 u21 21) u85 85),Z2632,Z2632⟩,Z3489⟩,⟨⟨(R u16 Z780 16),(R Z5962 u68 68),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2862,(R Z7770 u104 104),Z2862,Z2862⟩,Z3813⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z6257,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u108 Z2144 108),Z7125,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3041 91) 121),Z5089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5095,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1109,Z6282,Z1109,Z1109⟩,⟨(R u108 Z2155 108),Z7136,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z323 u8 8),Z5294,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1345,(R Z6714 u68 68),Z1345,Z1345⟩,⟨Z2389,Z7356,Z2389,Z2389⟩,Z3280⟩,⟨⟨Z645,Z5592,Z645,Z645⟩,⟨Z1518,(R Z6839 u68 68),Z1518,Z1518⟩,⟨(R Z2644 u116 116),(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3539⟩,⟨⟨(R u16 Z789 16),(R (R (R Z5980 u21 21) u68 68) u85 85),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6970 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2869,Z7782,Z2869,Z2869⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5127,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,(R (R Z6406 u21 21) u85 85),Z1141,Z1141⟩,⟨(R u108 Z2205 108),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3181⟩,⟨⟨(R u65 Z443 65),(R Z5378 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),(R Z6736 u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2435,Z7395,Z2435,Z2435⟩,Z3309⟩,⟨⟨(R u16 Z682 16),Z5748,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1547,(R Z6873 u68 68),Z1547,Z1547⟩,⟨(R u37 Z2703 37),(R (R Z7618 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3613⟩,⟨⟨Z904,Z6046,Z904,Z904⟩,⟨(R (R Z1814 u97 97) u103 103),Z6995,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u57 Z2928 57),Z7836,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4163⟩⟩,⟨⟨⟨Z88,(R Z5155 u36 36),Z88,Z88⟩,⟨(R Z1225 u8 8),Z6534,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2266 108),Z7259,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3208⟩,⟨⟨Z506,Z5431,Z506,Z506⟩,⟨(R u91 Z1422 91),(R (R Z6771 u68 68) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2490 57),Z7526,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3359⟩,⟨⟨Z716,(R Z5785 u36 36),Z716,Z716⟩,⟨(R u91 Z1591 91),Z6908,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2778 u38 38),Z7694,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3666⟩,⟨⟨Z935,Z6082,Z935,Z935⟩,⟨(R u37 Z1959 37),Z7024,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2945 121),Z5008⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5183,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1249,Z6590,Z1249,Z1249⟩,⟨Z2335,(R Z7312 u104 104),Z2335,Z2335⟩,Z3262⟩,⟨⟨(R u91 Z557 91),Z5488,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),Z1496,Z1496⟩,⟨Z2587,Z7560,Z2587,Z2587⟩,Z3433⟩,⟨⟨Z764,Z5851,Z764,Z764⟩,⟨Z1643,Z6931,Z1643,Z1643⟩,⟨Z2831,(R Z7747 u104 104),Z2831,Z2831⟩,Z3743⟩,⟨⟨(R u52 Z1005 52),(R Z6203 u104 104),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7092,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2980 121),Z5075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5100,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1113,Z6366,Z1113,Z1113⟩,⟨(R u108 Z2159 108),Z7160,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u72 Z382 72),Z5321,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1352,(R Z6719 u68 68),Z1352,Z1352⟩,⟨Z2403,Z7361,Z2403,Z2403⟩,Z3284⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5602,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1525,(R Z6845 u68 68),Z1525,Z1525⟩,⟨(R u52 Z2649 52),(R (R Z7595 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3550⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5991 u68 68),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u102 Z1750 102),Z6976,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2873,(R Z7803 u104 104),Z2873,Z2873⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5136,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1173,(R (R Z6414 u21 21) u85 85),Z1173,Z1173⟩,⟨(R u108 Z2253 108),(R (R Z7225 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3194⟩,⟨⟨Z459,Z5388,Z459,Z459⟩,⟨(R u91 Z1385 91),(R (R (R Z6751 u21 21) u68 68) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2443,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2443,Z2443⟩,Z3314⟩,⟨⟨(R u16 Z686 16),Z5752,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1552,(R Z6881 u68 68),Z1552,Z1552⟩,⟨Z2753,(R (R Z7624 u21 21) u85 85),Z2753,Z2753⟩,Z3632⟩,⟨⟨Z911,Z6062,Z911,Z911⟩,⟨(R u37 Z1879 37),Z7000,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2933 121),(R Z4575 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5165,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1232,Z6550,Z1232,Z1232⟩,⟨(R u108 Z2270 108),(R Z7269 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3219⟩,⟨⟨Z510,Z5448,Z510,Z510⟩,⟨(R u91 Z1426 91),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7531 u104 104),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3376⟩,⟨⟨(R Z721 u80 80),Z5805,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1598 91),Z6914,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u102 Z2795 102),(R Z7709 u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3691⟩,⟨⟨(R u91 Z970 91),Z6094,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1969 37),Z7029,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2949 57),Z5039⟩⟩,⟨⟨⟨Z247,Z5188,Z247,Z247⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6624 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2348,(R (R Z7321 u21 21) u85 85),Z2348,Z2348⟩,Z3266⟩,⟨⟨(R u16 Z570 16),Z5497,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1502,(R (R (R Z6816 u21 21) u68 68) u85 85),Z1502,Z1502⟩,⟨(R Z2591 u116 116),(R (R (R Z7570 u21 21) u85 85) u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3449⟩,⟨⟨Z770,Z5857,Z770,Z770⟩,⟨(R Z1653 u80 80),Z6953,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2855 u103 103) u117 117),Z7758,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3750⟩,⟨⟨Z1016,Z6222,Z1016,Z1016⟩,⟨Z2117,(R (R Z7101 u21 21) u85 85),Z2117,Z2117⟩,(R u57 (R u27 Z3003 27) 57),Z5080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5113,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,Z6377,Z1133,Z1133⟩,⟨(R Z2193 u44 44),Z7178,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z5337,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨Z1356,(R (R Z6723 u68 68) u104 104),Z1356,Z1356⟩,⟨Z2407,(R Z7372 u104 104),Z2407,Z2407⟩,Z3293⟩,⟨⟨Z671,(R Z5712 u36 36),Z671,Z671⟩,⟨Z1533,(R Z6851 u68 68),Z1533,Z1533⟩,⟨(R u52 Z2656 52),(R (R Z7600 u21 21) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3575⟩,⟨⟨(R u65 Z859 65),(R Z6006 u68 68),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,Z6981,Z1765,Z1765⟩,⟨(R u52 Z2878 52),(R Z7809 u104 104),(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5145,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1183,Z1183⟩,⟨(R u108 Z2257 108),Z7248,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3199⟩,⟨⟨Z488,Z5401,Z488,Z488⟩,⟨(R u91 Z1391 91),(R (R Z6756 u68 68) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u16 Z2450 16),(R (R Z7499 u21 21) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3321⟩,⟨⟨Z691,(R Z5771 u36 36),Z691,Z691⟩,⟨(R u27 Z1566 27),Z6892,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2760,(R Z7644 u104 104),Z2760,Z2760⟩,Z3639⟩,⟨⟨Z924,Z6067,Z924,Z924⟩,⟨(R (R u37 Z1888 37) u38 38),Z7006,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2937 121),Z4947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5172,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1237 72),Z6566,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2275 108),Z7280,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3245⟩,⟨⟨(R u27 Z531 27),Z5463,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1446,(R Z6800 u68 68),Z1446,Z1446⟩,⟨(R u52 Z2554 52),(R Z7541 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3384⟩,⟨⟨(R u16 Z726 16),Z5842,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u16 Z1616 16),Z6921,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2806,Z7735,Z2806,Z2806⟩,Z3707⟩,⟨⟨(R u91 Z979 91),(R (R Z6117 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),(R (R Z7040 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2954 57),Z5051⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5192,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6662,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2354 u38 38),(R (R Z7326 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3271⟩,⟨⟨(R u108 Z595 108),Z5509,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1506,(R Z6823 u68 68),Z1506,Z1506⟩,⟨(R u52 Z2597 52),(R (R Z7577 u21 21) u85 85),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3471⟩,⟨⟨(R Z774 u80 80),Z5871,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1657 u80 80),(R (R Z6960 u21 21) u85 85),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2859,Z7766,Z2859,Z2859⟩,Z3763⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R (R Z6242 u21 21) u85 85),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z2136,Z7108,Z2136,Z2136⟩,(R u121 (R u91 Z3029 91) 121),Z5084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5121,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,Z6390,Z1137,Z1137⟩,⟨(R u108 Z2197 108),Z7205,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3173⟩,⟨⟨(R u1 Z424 1),Z5369,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1369 27),(R Z6729 u68 68),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7385,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3303⟩,⟨⟨(R u16 Z675 16),Z5736,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1538,(R (R Z6861 u68 68) u104 104),Z1538,Z1538⟩,⟨(R u52 Z2665 52),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3593⟩,⟨⟨Z883,(R Z6018 u68 68),Z883,Z883⟩,⟨Z1799,Z6989,Z1799,Z1799⟩,⟨Z2900,(R Z7816 u104 104),Z2900,Z2900⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5151 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u85 85),(R (R Z6438 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2262 108),Z7254,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3203⟩,⟨⟨Z497,Z5405,Z497,Z497⟩,⟨(R u27 Z1398 27),(R Z6762 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2464,Z7509,Z2464,Z2464⟩,Z3351⟩,⟨⟨Z705,(R Z5776 u36 36),Z705,Z705⟩,⟨(R u91 Z1584 91),(R (R Z6904 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2768,(R Z7665 u104 104),Z2768,Z2768⟩,Z3645⟩,⟨⟨Z931,Z6078,Z931,Z931⟩,⟨(R u102 (R u101 Z1939 101) 102),(R Z7013 u104 104),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R u121 Z2941 121),Z4959⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5177,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1244 72),(R Z6572 u104 104),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u37 Z2285 37),Z7290,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3257⟩,⟨⟨(R u91 Z548 91),Z5479,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1476,(R (R (R Z6806 u21 21) u68 68) u85 85),Z1476,Z1476⟩,⟨Z2560,Z7552,Z2560,Z2560⟩,Z3413⟩,⟨⟨(R u16 Z733 16),Z5847,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1628,Z6926,Z1628,Z1628⟩,⟨Z2824,(R Z7742 u104 104),Z2824,Z2824⟩,Z3719⟩,⟨⟨Z989,Z6170,Z989,Z989⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7082 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2976 121),Z5067⟩⟩,⟨⟨⟨Z290,Z5214,Z290,Z290⟩,⟨Z1329,Z6670,Z1329,Z1329⟩,⟨(R Z2378 u109 109),Z7347,(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3276⟩,⟨⟨Z639,Z5568,Z639,Z639⟩,⟨Z1511,(R Z6833 u68 68),Z1511,Z1511⟩,⟨Z2633,(R (R Z7583 u21 21) u85 85),Z2633,Z2633⟩,Z3491⟩,⟨⟨(R u16 Z781 16),(R Z5966 u68 68),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6965 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2864 52),(R Z7771 u104 104),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3816⟩,⟨⟨Z1095,(R Z6261 u104 104),Z1095,Z1095⟩,⟨(R u108 Z2145 108),(R Z7129 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3052,Z5090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24018 ok24018)
