import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s16970 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 87964353036300) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 738678307067035680) (lf 33538124849165) (lf 33538124849165)) (lf 123710025162911) (lf 94568469331996)) (node (node (lf 1879244818) (lf 122057804054622) (lf 1879244818) (lf 1879244818)) (node (lf 1515687) (lf 103361475739708) (lf 1515687) (lf 1515687)) (lf 136905372803273) (lf 131955757547606)) (node (node (lf 103914654638235) (lf 78072707661836) (lf 103914654638235) (lf 103914654638235)) (lf 106115557073053) (lf 16712114357) (lf 9371810772940340330536)) (node (node (lf 125906229469349) (lf 7382859788) (lf 125906229469349) (lf 125906229469349)) (lf 127556839325832) (lf 70926889590897) (lf 131955624050800))) (node (node (node (lf 4765048839) (lf 135805256138764) (lf 4765048839) (lf 4765048839)) (node (lf 11879702671) (lf 1044923081460252704) (lf 11879702671) (lf 11879702671)) (lf 15101321377) (lf 14228455464)) (node (node (lf 2214797321) (lf 1044909887320064008) (lf 2214797321) (lf 2214797321)) (node (lf 4362543129) (lf 127550731649116) (lf 4362543129) (lf 4362543129)) (lf 558507933760831532) (lf 8265006119719660945432)) (node (node (lf 122606352326807) (lf 891800691847462924) (lf 122606352326807) (lf 122606352326807)) (lf 8523341855) (lf 8658034793) (lf 9297969755648862617644)) (node (node (lf 15503515811) (lf 8560027918612425900046) (lf 15503515811) (lf 15503515811)) (lf 14430150867) (lf 141303956119745) (lf 1135043458961997944))) (node (node (node (lf 92919001325703) (lf 135800021549082) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751783085) (lf 891802892347424804) (lf 106114751783085) (lf 106114751783085)) (lf 127558718603428) (lf 13423198254)) (node (node (lf 3320549056651515281418) (lf 8191093033839028895752) (lf 3320549056651515281418) (lf 3320549056651515281418)) (lf 11584834534455804051482) (lf 70926084186217) (lf 900812294920142876)) (node (node (lf 53330676293657) (lf 891809487940616204) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421857) (lf 70926889492573) (lf 9150620983040286703660)) (node (node (lf 97318121824393) (lf 1152999578523107342) (lf 97318121824393) (lf 97318121824393)) (lf 1108007568553853078) (lf 3391803) (lf 1144052858045317244))) (node (node (node (lf 24191134965770) (lf 1112497971423395888) (lf 24191134965770) (lf 24191134965770)) (node (lf 1482931) (lf 891809490490933296) (lf 1482931) (lf 1482931)) (lf 66527500754985) (lf 1736904)) (node (node (lf 1946378253) (lf 999873891315466248) (lf 1946378253) (lf 1946378253)) (lf 33539064438813) (lf 2023635) (lf 9371954881531346681884)) (node (node (lf 1008911880453079192) (lf 1044943972181000204) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9445602264933595480224) (lf 141304358756543) (lf 116561655889984)) (node (node (lf 8560118009301034107016) (lf 8191147086930162090010) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 68725987057693) (lf 3383707) (lf 1112479277041090568)))) (node (node (node (node (lf 1204357) (lf 98417296834572) (lf 1204357) (lf 1204357)) (node (lf 11879686309) (lf 792721501521838112) (lf 11879686309) (lf 11879686309)) (lf 1144037465621446814) (lf 123155772080156)) (node (node (lf 2080579607) (lf 12013387884) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 108859033878598) (lf 1466535) (lf 1466535)) (lf 9150634525732254580904) (lf 139653010145376)) (node (node (lf 12617777309) (lf 792718200033984524) (lf 12617777309) (lf 12617777309)) (lf 7084401006900703232156) (lf 16443547861) (lf 1080973873006903336)) (node (node (lf 6641602578041397330052) (lf 8559982882616152113166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6375989319) (lf 70926889525313) (lf 1008923977697722454))) (node (node (node (lf 13355786375) (lf 16576790540) (lf 13355786375) (lf 13355786375)) (node (lf 12819226767) (lf 1044923081728786464) (lf 12819226767) (lf 12819226767)) (lf 7181492323) (lf 139649252048936)) (node (node (lf 3825410057) (lf 6493893499862860808200) (lf 3825410057) (lf 3825410057)) (node (lf 8120639513) (lf 1153049056546488424) (lf 8120639513) (lf 8120639513)) (lf 69826438291503) (lf 1117002668952191000)) (node (node (lf 87421577519247) (lf 87968178241548) (lf 87421577519247) (lf 87421577519247)) (lf 17114341567) (lf 141303956185273) (lf 8412580083304722071596)) (node (node (lf 8486285992611741450374) (lf 792711605917188110) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1745106) (lf 9482761497348356702400) (lf 1026938377012543574))) (node (node (node (lf 110511187370117) (lf 1112479278651703328) (lf 110511187370117) (lf 110511187370117)) (node (lf 132504104607919) (lf 90167336206372) (lf 132504104607919) (lf 132504104607919)) (lf 1892455) (lf 14228602938)) (node (node (lf 102815008792731) (lf 8191147077034557440008) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 141303419314353) (lf 954857689471877148)) (node (node (lf 88521357631641) (lf 96764271394828) (lf 88521357631641) (lf 88521357631641)) (lf 106115557171377) (lf 114852675792889672658419772) (lf 7084387492795500675124)) (node (node (lf 97318121808009) (lf 1044913186124136462) (lf 97318121808009) (lf 97318121808009)) (lf 8120967193) (lf 3440961) (lf 9298240000213807661152))) (node (node (node (lf 351306060709052422) (lf 1112511165563125808) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 1482805) (lf 96764271755312) (lf 1482805) (lf 1482805)) (lf 540493534982881380) (lf 16107765872)) (node (node (lf 51129237069837) (lf 74774173548552) (lf 51129237069837) (lf 51129237069837)) (lf 68723839311925) (lf 2056371) (lf 9372062967922403770396)) (node (node (lf 1859747) (lf 122052099670028) (lf 1859747) (lf 1859747)) (lf 56080865017927) (lf 1153061708849987774) (lf 1144024269400817728)) (node (node (lf 102266259734690) (lf 891797395863027738) (lf 102266259734690) (lf 102266259734690)) (lf 68175962783772) (lf 1080987063388209163) (lf 74774038863880)))) (node (node (node (node (lf 1335443) (lf 135802974158860) (lf 1335443) (lf 1335443)) (node (lf 103365905588388) (lf 792721502729797664) (lf 103365905588388) (lf 103365905588388)) (lf 53332690051105) (lf 139648446742556)) (node (node (lf 14429659287) (lf 693629111150673928) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 108859034009670) (lf 2023615) (lf 2023615)) (lf 7449960547) (lf 136355548954736)) (node (node (lf 52228882915343) (lf 999883785980035084) (lf 52228882915343) (lf 52228882915343)) (lf 9298010295745849426076) (lf 1040503) (lf 1117009267095699496)) (node (node (lf 8412526040113556504708) (lf 6051252710184853962766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6375989263) (lf 70926620958785) (lf 1035953272043389028))) (node (node (node (lf 13355901063) (lf 1112479277443743758) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622125) (lf 7305703376888051138596) (lf 35737416622125) (lf 35737416622125)) (lf 1876069) (lf 123156845821996)) (node (node (lf 87971199107208) (lf 8191047997842755108872) (lf 87971199107208) (lf 87971199107208)) (lf 16711622837) (lf 4649083970762813587502) (lf 1117009266021957656)) (node (node (lf 122606218043535) (lf 846766893925957644) (lf 122606218043535) (lf 122606218043535)) (lf 12819226783) (lf 1121531563521933496) (lf 116561655726124)) (node (node (lf 57728185999397) (lf 846754801445732366) (lf 57728185999397) (lf 57728185999397)) (lf 1761367) (lf 3440943) (lf 1026943874570682464))) (node (node (node (lf 900812293645844612) (lf 1112511164489383968) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8855301943827497320616) (lf 1044925280886259748) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 128108608413863) (lf 138550948364346)) (node (node (lf 102265185861787) (lf 846751502910849032) (lf 102265185861787) (lf 102265185861787)) (lf 1548349) (lf 111830139851395718072385586) (lf 7084387479601361141788)) (node (node (lf 106113677893785) (lf 103360267517964) (lf 106113677893785) (lf 106113677893785)) (lf 141300197728417) (lf 140754468946164) (lf 116561655791668)) (node (node (lf 128104447385737) (lf 6051252716781923729434) (lf 128104447385737) (lf 128104447385737)) (lf 8053850136) (lf 3539315) (lf 9372063014101892137072))) (node (node (node (lf 11678236815) (lf 135802974339142) (lf 11678236815) (lf 11678236815)) (node (lf 134702591025317) (lf 999895881548021808) (lf 134702591025317) (lf 134702591025317)) (lf 136905372803303) (lf 14363033686)) (node (node (lf 6241394717) (lf 738668406630367244) (lf 6241394717) (lf 6241394717)) (lf 33538661785629) (lf 9224480056518695862450) (lf 963880282023968798)) (node (node (lf 450384154677518370) (lf 140746079043596) (lf 450384154677518370) (lf 450384154677518370)) (lf 127008023044231) (lf 70927023841393) (lf 1144030866470584384)) (node (node (lf 12483674274) (lf 1153006175592874010) (lf 12483674274) (lf 12483674274)) (lf 69825498701911) (lf 98966247473176) (lf 98415418392584)))) (node (node (node (node (lf 1006706695) (lf 16576643084) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585039) (lf 846764698124124192) (lf 61027123585039) (lf 61027123585039)) (lf 6510321697) (lf 125354929586206)) (node (node (lf 14429708439) (lf 846751500762972168) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 122053039210588) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68727060930605) (lf 139654620758136)) (node (node (lf 88521357615247) (lf 1153006175592333324) (lf 88521357615247) (lf 88521357615247)) (lf 4228341791) (lf 2023655) (lf 6862999537914772619308)) (node (node (lf 6912548903) (lf 6936714440123032567822) (lf 6912548903) (lf 6912548903)) (lf 1974497) (lf 141304358904001) (lf 1117019164847833190))) (node (node (node (lf 1610686470) (lf 98415821045774) (lf 1610686470) (lf 1610686470)) (node (lf 62126769446957) (lf 846766896073637924) (lf 62126769446957) (lf 62126769446957)) (lf 7315693605) (lf 136350985551916)) (node (node (lf 101165808427144) (lf 720650714417987592) (lf 101165808427144) (lf 101165808427144)) (lf 12416524441) (lf 62129856946225) (lf 9371954879332323426328)) (node (node (lf 1318945) (lf 1044925280483049484) (lf 1318945) (lf 1318945)) (lf 35738221944865) (lf 8523833403) (lf 8486529189186280128556)) (node (node (lf 89464347826474012186542088) (lf 999877188910809102) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 122609976631447) (lf 3408183) (lf 1080989269122482276))) (node (node (node (lf 122891) (lf 792723697793630244) (lf 122891) (lf 122891)) (node (lf 1080969475564863656) (lf 846773494217146416) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1108012517094375590) (lf 131954281152576)) (node (node (lf 2214830107) (lf 1044909887320719368) (lf 2214830107) (lf 2214830107)) (lf 68723839311931) (lf 2007251) (lf 1008922875233304604)) (node (node (lf 864779649745649816) (lf 103361475477516) (lf 864779649745649816) (lf 864779649745649816)) (lf 141300197630113) (lf 140754468896956) (lf 1117002671233892410)) (node (node (lf 128105521160329) (lf 8560009910810986151962) (lf 128105521160329) (lf 128105521160329)) (lf 6376087579) (lf 3375485) (lf 98415417589768))) (node (node (node (lf 10403111059) (lf 135805256138844) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 891816086486958140) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 136905372803301) (lf 16644735096)) (node (node (lf 4093878285) (lf 78071499702284) (lf 4093878285) (lf 4093878285)) (lf 103916399599773) (lf 8121131061) (lf 7084360464600666636328)) (node (node (lf 125905424130211) (lf 1153043558988234764) (lf 125905424130211) (lf 125905424130211)) (lf 15638012103) (lf 70927023808609) (lf 117661972889686)) (node (node (lf 59926672416805) (lf 6936714450018637217824) (lf 59926672416805) (lf 59926672416805)) (lf 4649011904371877396558) (lf 123155503644696) (lf 78073311641612))))) (node (node (node (node (node (lf 155655) (lf 98417028366348) (lf 155655) (lf 155655)) (node (lf 59927477723173) (lf 738678307201253408) (lf 59927477723173) (lf 59927477723173)) (lf 139653010940118) (lf 105563585773596)) (node (node (lf 3489857554) (lf 135804585082974) (lf 3489857554) (lf 3489857554)) (node (lf 1515671) (lf 1153024867290546236) (lf 1515671) (lf 1515671)) (lf 136905372803241) (lf 139652339056726)) (node (node (lf 10738704538) (lf 1152999578522468364) (lf 10738704538) (lf 10738704538)) (lf 139101174472877) (lf 16980549861) (lf 116561655693352)) (node (node (lf 125905424130181) (lf 140746079174668) (lf 125905424130181) (lf 125905424130181)) (lf 745551) (lf 70926889590881) (lf 136353670561912))) (node (node (node (lf 9597689991) (lf 12013371404) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 87968178733088) (lf 97318524477583) (lf 97318524477583)) (lf 141302345490593) (lf 123156577386536)) (node (node (lf 270361) (lf 74774038544392) (lf 270361) (lf 270361)) (node (lf 8120705081) (lf 7382859868) (lf 8120705081) (lf 8120705081)) (lf 558506284292014124) (lf 116561655562264)) (node (node (lf 105014166282383) (lf 87967104499724) (lf 105014166282383) (lf 105014166282383)) (lf 12953575611) (lf 8121032761) (lf 7084387488397454164012)) (node (node (lf 11745419399) (lf 738668411462385678) (lf 11745419399) (lf 11745419399)) (lf 14430134419) (lf 9482770506747171700928) (lf 1144050658216755320))) (node (node (node (lf 110511187370119) (lf 1112511164086730778) (lf 110511187370119) (lf 110511187370119)) (node (lf 132503030849709) (lf 999889283538714660) (lf 132503030849709) (lf 132503030849709)) (lf 1099005867797004452) (lf 14228504622)) (node (node (lf 3320675157441081655306) (lf 8560027915313891016712) (lf 3320675157441081655306) (lf 3320675157441081655306)) (lf 11585104751533025091634) (lf 62129722695729) (lf 6641602571436743295004)) (node (node (lf 432363708182921240) (lf 96763197653004) (lf 432363708182921240) (lf 432363708182921240)) (lf 106115691323553) (lf 70926889492541) (lf 9371981911925203976236)) (node (node (lf 128104984289447) (lf 8560289127390813863950) (lf 128104984289447) (lf 128104984289447)) (lf 8120967255) (lf 3522875) (lf 9371954913417183887446))) (node (node (node (lf 1171471) (lf 98418102599728) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 891809490625151024) (lf 1532083) (lf 1532083)) (lf 66528037642341) (lf 14362935382)) (node (node (lf 4093878299) (lf 999873891449683976) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 2023603) (lf 9150666010240467468316)) (node (node (lf 1008911880453062808) (lf 108858899480588) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9445602264933327044768) (lf 1153061709118619870) (lf 1008916280579457088)) (node (node (lf 11745468579) (lf 8560081968405024210970) (lf 11745468579) (lf 11745468579)) (lf 68176164135002) (lf 3539327) (lf 135798813589512)))) (node (node (node (node (lf 1335429) (lf 98418102239244) (lf 1335429) (lf 1335429)) (node (lf 12685025453) (lf 8191147090228696973344) (lf 12685025453) (lf 12685025453)) (lf 1843297) (lf 125354795368476)) (node (node (lf 10268893331) (lf 16576790636) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 1153030364848685126) (lf 1466519) (lf 1466519)) (lf 9150666052579047833768) (lf 131956697071716)) (node (node (lf 1302559) (lf 846761396367736844) (lf 1302559) (lf 1302559)) (lf 9298023808194401697964) (lf 16443547829) (lf 1117002670025932840)) (node (node (lf 8412526040113757855906) (lf 693632415188598798) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 7449731143) (lf 70926889394241) (lf 1117010368754810966))) (node (node (node (lf 10134610055) (lf 140749501890572) (lf 10134610055) (lf 10134610055)) (node (lf 855780697969049742) (lf 9445777888822361391136) (lf 855780697969049742) (lf 855780697969049742)) (lf 15504023779) (lf 105564659515436)) (node (node (lf 88520954929289) (lf 639585921125171208) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 140746079191148) (lf 12953526453) (lf 12953526453)) (lf 4649083970763082219598) (lf 963886878691082264)) (node (node (lf 105014032031887) (lf 87968312459276) (lf 105014032031887) (lf 105014032031887)) (lf 12819325103) (lf 1153058410315284712) (lf 8855301941074556616748)) (node (node (lf 1384489) (lf 8191147080333092323342) (lf 1384489) (lf 1384489)) (lf 16376307922) (lf 3440927) (lf 1117010369560117334))) (node (node (node (lf 110512261243017) (lf 792721498770374688) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833321) (lf 1153011673151012900) (lf 132503030833321) (lf 132503030833321)) (lf 61029942616135) (lf 123157785346106)) (node (node (lf 102815008776339) (lf 8560081958509419560968) (lf 102815008776339) (lf 102815008776339)) (lf 12685107355) (lf 16175145137) (lf 954858788983521308)) (node (node (lf 106113677910169) (lf 96764405612556) (lf 106113677910169) (lf 106113677910169)) (lf 141300197728441) (lf 114852675792889672658288700) (lf 954865387663999028)) (node (node (lf 128104984289445) (lf 1044913186258354190) (lf 128104984289445) (lf 128104984289445)) (lf 8053850198) (lf 3547567) (lf 9298276029010826690656))) (node (node (node (lf 2877899257575230226438) (lf 103366106251324) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 4094074917) (lf 96764405973040) (lf 4094074917) (lf 4094074917)) (lf 504460889471877160) (lf 16644636792)) (node (node (lf 51131384569883) (lf 1152996279988371464) (lf 51131384569883) (lf 51131384569883)) (lf 35738221912093) (lf 1859795) (lf 9372080982320913285148)) (node (node (lf 1351717) (lf 127550328897548) (lf 1351717) (lf 1351717)) (lf 47284235067398) (lf 1148555360443547838) (lf 1026937276158738496)) (node (node (lf 11678351522) (lf 1044919782925369370) (lf 11678351522) (lf 11678351522)) (lf 68176164134940) (lf 85772107743256) (lf 98415418376200)))) (node (node (node (node (lf 89070240841860) (lf 6174433292) (lf 89070240841860) (lf 89070240841860)) (node (lf 1433647) (lf 7305757417884556427296) (lf 1433647) (lf 1433647)) (lf 8657838175) (lf 14228373534)) (node (node (lf 10671546515) (lf 720650709317550088) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 1153030364848816198) (lf 1368215) (lf 1368215)) (lf 8255299691) (lf 138554572243056)) (node (node (lf 52228882882575) (lf 1044919782924828684) (lf 52228882882575) (lf 52228882882575)) (lf 9298023808193998979228) (lf 974951) (lf 8412724196293774934056)) (node (node (lf 8412526040113757855876) (lf 6936696425724523053070) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7449731087) (lf 141304359002361) (lf 1080989268317175908))) (node (node (node (lf 13356032135) (lf 135799216242702) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 792723700545093668) (lf 35737416622121) (lf 35737416622121)) (lf 7315726437) (lf 125355869110316)) (node (node (lf 101165808427158) (lf 693629116787933192) (lf 101165808427158) (lf 101165808427158)) (lf 12953526441) (lf 1974385) (lf 1144030863786229784)) (node (node (lf 122608365592719) (lf 891802890870751244) (lf 122608365592719) (lf 122608365592719)) (lf 17114325167) (lf 1153058410315186360) (lf 1035937877001551916)) (node (node (lf 57727112224777) (lf 8191201123528620867598) (lf 57727112224777) (lf 57727112224777)) (lf 6376054867) (lf 3391797) (lf 1080987070099226720))) (node (node (node (lf 900812294652502150) (lf 98417028988960) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1080961229026328744) (lf 9445777891021384646692) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1108013067185963174) (lf 14228652096)) (node (node (lf 102265051635858) (lf 846751504118808584) (lf 102265051635858) (lf 102265051635858)) (lf 35738222026805) (lf 2023669) (lf 116561655595036)) (node (node (lf 123705863938201) (lf 999902477677985804) (lf 123705863938201) (lf 123705863938201)) (lf 106115288670369) (lf 1153060609606975676) (lf 1080973873812209716)) (node (node (lf 101716705222793) (lf 6493974574551758274586) (lf 101716705222793) (lf 101716705222793)) (lf 6376104027) (lf 3408249) (lf 9372081028500401651824))) (node (node (node (lf 95668115988614) (lf 108863664521286) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859460773) (lf 999895881682239536) (lf 134702859460773) (lf 134702859460773)) (lf 132506789404841) (lf 15034122336)) (node (node (lf 33537319477261) (lf 792711602964119564) (lf 33537319477261) (lf 33537319477261)) (lf 68723570810925) (lf 2007157) (lf 1117009266424610846)) (node (node (lf 450388552724029474) (lf 1044957166320730124) (lf 450388552724029474) (lf 450388552724029474)) (lf 117661167575174) (lf 70927023841377) (lf 9150666030031676768320)) (node (node (lf 1417261) (lf 999883786920116250) (lf 1417261) (lf 1417261)) (lf 53332690001951) (lf 105563317338136) (lf 135798813736968)))) (node (node (node (node (lf 4764803079) (lf 122057803939852) (lf 4764803079) (lf 4764803079)) (node (lf 11142112670088899641358) (lf 846764698258341920) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 70925010313249) (lf 136350046027806)) (node (node (lf 14429642887) (lf 891787497707765768) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 122053173428316) (lf 4362543157) (lf 4362543157)) (lf 68726792429613) (lf 139654889193596)) (node (node (lf 105014166282395) (lf 738678302235164684) (lf 105014166282395) (lf 105014166282395)) (lf 8523341883) (lf 2023639) (lf 7084360466799689891884)) (node (node (lf 11745435815) (lf 7305649321597894688782) (lf 11745435815) (lf 11745435815)) (lf 16175079625) (lf 141304224751857) (lf 1117024662405972080))) (node (node (node (lf 2684428294) (lf 135799216390158) (lf 2684428294) (lf 2684428294)) (node (lf 62126769446953) (lf 8560136017098110894116) (lf 62126769446953) (lf 62126769446953)) (lf 134705812644005) (lf 138550008840236)) (node (node (lf 1269787) (lf 6493992579054663139336) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 70926084202601) (lf 9372026936926361485336)) (node (node (lf 35736342732825) (lf 90167201529868) (lf 35736342732825) (lf 35736342732825)) (lf 70922862469153) (lf 17114833147) (lf 8855464070661142249516)) (node (node (lf 97318121824421) (lf 1044913185855602702) (lf 97318121824421) (lf 97318121824421)) (lf 122609976533143) (lf 3424567) (lf 1080990368634110054))) (node (node (node (lf 221195) (lf 792723702357032996) (lf 221195) (lf 221195)) (node (lf 434227) (lf 891809489417191472) (lf 434227) (lf 434227)) (lf 1908841) (lf 136352327729216)) (node (node (lf 18143888236557) (lf 74774039199752) (lf 18143888236557) (lf 18143888236557)) (lf 33539064504365) (lf 2007219) (lf 1135023664799907868)) (node (node (lf 1008894837821505688) (lf 1153024867290284044) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 7121298999747529801888) (lf 2089087) (lf 1144024268998164538)) (node (node (lf 8560118009301034123428) (lf 720660610022637594) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 68725987057755) (lf 3391869) (lf 74774776741896))) (node (node (node (lf 14161240211) (lf 12013371484) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 999902477678247996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 132506789388489) (lf 16913170556)) (node (node (lf 6241361933) (lf 999877188910170124) (lf 6241361933) (lf 6241361933)) (lf 106115557138605) (lf 16980582645) (lf 954865386858692648)) (node (node (lf 125906229436579) (lf 127550597431308) (lf 125906229436579) (lf 125906229436579)) (lf 13490512009) (lf 70927023808577) (lf 123159531028576)) (node (node (lf 33538393350157) (lf 7305649331493499338784) (lf 33538393350157) (lf 33538393350157)) (lf 3542202753600629358622) (lf 125354526933016) (lf 135799215603724))))) (node (node (node (node (node (lf 286727) (lf 87968916439052) (lf 286727) (lf 286727)) (node (lf 59926403915789) (lf 9445471644047699640352) (lf 59926403915789) (lf 59926403915789)) (lf 123160269340830) (lf 13423050780)) (node (node (lf 3489890322) (lf 1153057309192093790) (lf 3489890322) (lf 3489890322)) (node (lf 2023609) (lf 1044943972181180486) (lf 2023609) (lf 2023609)) (lf 136904835670185) (lf 125359358771296)) (node (node (lf 103364831715482) (lf 720660604922314764) (lf 103364831715482) (lf 103364831715482)) (lf 103915996946589) (lf 16980549845) (lf 1026930677478359080)) (node (node (lf 99517413499013) (lf 140746079191052) (lf 99517413499013) (lf 99517413499013)) (lf 876635) (lf 70926889590849) (lf 138552693817468))) (node (node (node (lf 10134560903) (lf 16576774156) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155279) (lf 87968312950816) (lf 105015240155279) (lf 105015240155279)) (lf 17248821409) (lf 136350717116456)) (node (node (lf 204809) (lf 74774172762120) (lf 204809) (lf 204809)) (node (lf 3825541145) (lf 140746079174748) (lf 3825541145) (lf 3825541145)) (lf 558507933760782380) (lf 963880281621315608)) (node (node (lf 122606352326799) (lf 999887084514967564) (lf 122606352326799) (lf 122606352326799)) (lf 12953575599) (lf 113643749955258445950943288) (lf 8412553061706957799468)) (node (node (lf 15503581351) (lf 738668411596603406) (lf 15503581351) (lf 15503581351)) (lf 117661972979858) (lf 9482770506746634698944) (lf 1144052857240010876))) (node (node (node (lf 110512261111943) (lf 98416626335770) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751783081) (lf 1044925280483508260) (lf 106114751783081) (lf 106114751783081)) (lf 134155788370084) (lf 14228553780)) (node (node (lf 3320675158540593283082) (lf 738665113061720072) (lf 3320675158540593283082) (lf 3320675158540593283082)) (lf 94905178124558541550665754) (lf 70926084186161) (lf 6862963500321660567580)) (node (node (lf 432380750814494744) (lf 999895880608120844) (lf 432380750814494744) (lf 432380750814494744)) (lf 141300197744817) (lf 70926889361469) (lf 9298239971626505338924)) (node (node (lf 128104447402121) (lf 999877189850349582) (lf 128104447402121) (lf 128104447402121)) (lf 6510272537) (lf 3375425) (lf 8855464093750886432854))) (node (node (node (lf 207182076540174342) (lf 135801497944112) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 1466531) (lf 999895880608481328) (lf 1466531) (lf 1466531)) (lf 66527500738601) (lf 15034024032)) (node (node (lf 6241361947) (lf 1044909887589253128) (lf 6241361947) (lf 6241361947)) (lf 35738221977645) (lf 2056419) (lf 9298239962830412316700)) (node (node (lf 11208532131) (lf 108859033698316) (lf 11208532131) (lf 11208532131)) (lf 9445602263833815416992) (lf 1153061709118619838) (lf 1080973874617516096)) (node (node (lf 12550791341) (lf 792718204194914330) (lf 12550791341) (lf 12550791341)) (lf 52782799994908) (lf 109961363521547) (lf 1044933528968298504)))) (node (node (node (node (lf 1204359) (lf 103366105989132) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 8560081971703559094304) (lf 12684992677) (lf 12684992677)) (lf 6510338141) (lf 136349911810076)) (node (node (lf 10671562903) (lf 140749501890668) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 999907976175927366) (lf 1564839) (lf 1564839)) (lf 9150666052578913616040) (lf 136354743648356)) (node (node (lf 18144022454287) (lf 891797393312530444) (lf 18144022454287) (lf 18144022454287)) (lf 9298023808194401697948) (lf 16443416757) (lf 963886879764824104)) (node (node (lf 8412490009117514285188) (lf 693632415322816526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5302181903) (lf 70926621089889) (lf 1117015866312949856))) (node (node (node (lf 11208351879) (lf 1112477078420455438) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 87968313081888) (lf 1450033) (lf 1450033)) (lf 15504007331) (lf 13423181868)) (node (node (lf 101715631349897) (lf 639585921259388936) (lf 101715631349897) (lf 101715631349897)) (lf 12416622761) (lf 4132570630350539702318) (lf 1008922874964869144)) (node (node (lf 122606218076303) (lf 1153009474127265804) (lf 122606218076303) (lf 122606218076303)) (lf 12819325087) (lf 9445854497302812360888) (lf 9150449846254446313516)) (node (node (lf 26940786647049) (lf 8560081961807954444302) (lf 26940786647049) (lf 26940786647049)) (lf 16376307922) (lf 3375401) (lf 1135024768069632086))) (node (node (node (lf 756688309476966532) (lf 792721503333777440) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 132504104607917) (lf 999889284478255140) (lf 132504104607917) (lf 132504104607917)) (lf 61029942616103) (lf 125356808634426)) (node (node (lf 837756402579759250) (lf 792708308456046600) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845873339) (lf 17248952497) (lf 6862999529118679597084)) (node (node (lf 123705863954585) (lf 1153018270220419084) (lf 123705863954585) (lf 123705863954585)) (lf 106115557105825) (lf 141304224768189) (lf 8412553066105004310580)) (node (node (lf 101716168319113) (lf 9445777878926756741134) (lf 101716168319113) (lf 101716168319113)) (lf 6443155480) (lf 3482023) (lf 9150666049822886068324))) (node (node (node (lf 10604372102) (lf 135802303250492) (lf 10604372102) (lf 10604372102)) (node (lf 93091568025198314593337380) (lf 1153018270220779568) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 540493534982864936) (lf 16913072252)) (node (node (lf 2214830093) (lf 693632409685573644) (lf 2214830093) (lf 2214830093)) (lf 68723839311917) (lf 1859763) (lf 954855490582806558)) (node (node (lf 29140078370853) (lf 7248510988) (lf 29140078370853) (lf 29140078370853)) (lf 56080328089606) (lf 2105473) (lf 1080980471687282752)) (node (node (lf 12483674284) (lf 84669643849754) (lf 12483674284) (lf 12483674284)) (lf 1826911) (lf 92369177608216) (lf 74774777528328)))) (node (node (node (node (lf 11074084997) (lf 12013240332) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 846764697050382368) (lf 61026184060943) (lf 61026184060943)) (lf 6510338081) (lf 117658348077086)) (node (node (lf 14429642899) (lf 738665108095467528) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 1153030364848832582) (lf 2023591) (lf 2023591)) (lf 62129722712109) (lf 139654083887216)) (node (node (lf 52231030431759) (lf 84669643309068) (lf 52231030431759) (lf 52231030431759)) (lf 1564735) (lf 2040055) (lf 9150620980841263448104)) (node (node (lf 1368103) (lf 720654011879129102) (lf 1368103) (lf 1368103)) (lf 1843401) (lf 141304358969585) (lf 1117018065336205412))) (node (node (node (lf 1122313) (lf 1044933529370951694) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 8191147092427720228900) (lf 35737416605737) (lf 35737416605737)) (lf 59930430971941) (lf 126455380754476)) (node (node (lf 101165338640520) (lf 9445426594857286320136) (lf 101165338640520) (lf 101165338640520)) (lf 12953526425) (lf 62129856946281) (lf 8855446045267516456984)) (node (node (lf 8191210140627843104918) (lf 90166127788044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325151) (lf 8523849851) (lf 1144024268058640428)) (node (node (lf 57727649128457) (lf 8560136005003482988558) (lf 57727649128457) (lf 57727649128457)) (lf 6376054855) (lf 3473717) (lf 1117015867118256224))) (node (node (node (lf 900812294652502148) (lf 135800424333344) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1080969475564880044) (lf 7305757426680649449520) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 9076843046387410583718) (lf 125357211287616)) (node (node (lf 102265185853586) (lf 891787500258377736) (lf 102265185853586) (lf 102265185853586)) (lf 35738222026797) (lf 2056437) (lf 1035937875927810076)) (node (node (lf 123708011454621) (lf 1044938474622779404) (lf 123708011454621) (lf 123708011454621)) (lf 141300197695665) (lf 140754468946108) (lf 963886880570130484)) (node (node (lf 128105521225897) (lf 6936696432321592819738) (lf 128105521225897) (lf 128105521225897)) (lf 8255152219) (lf 3424633) (lf 9372081032898448162936))) (node (node (node (lf 1204243) (lf 135802974486598) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 9445732861622180626480) (lf 846777897163571364) (lf 846777897163571364)) (lf 136904835915945) (lf 15302557796)) (node (node (lf 51129505521677) (lf 846754799297871884) (lf 51129505521677) (lf 51129505521677)) (lf 106115557187765) (lf 8389599349) (lf 8412490009113151242280)) (node (node (lf 95119098552483) (lf 122053039210508) (lf 95119098552483) (lf 95119098552483)) (lf 126457260597382) (lf 70927023841345) (lf 9298239982621621616704)) (node (node (lf 33538393350181) (lf 999883787054333978) (lf 33538393350181) (lf 33538393350181)) (lf 69825498701855) (lf 13423018008) (lf 78068748238860)))) (node (node (node (node (lf 4764852231) (lf 135804584968204) (lf 4764852231) (lf 4764852231)) (node (lf 11879702695) (lf 891800694397911072) (lf 11879702695) (lf 11879702695)) (lf 8657838113) (lf 138549069316126)) (node (node (lf 1253401) (lf 74772964802568) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 1153043558988234844) (lf 3825639465) (lf 3825639465)) (lf 558507933760831588) (lf 900806797093486616)) (node (node (lf 122606352326811) (lf 792721498568917004) (lf 122606352326811) (lf 122606352326811)) (lf 4228243487) (lf 2039929) (lf 8412526040109193527340)) (node (node (lf 15503532199) (lf 738668410388643854) (lf 15503532199) (lf 15503532199)) (lf 16107962568) (lf 141304224751841) (lf 1135039060915486832))) (node (node (node (lf 21991843241990) (lf 1112492472388780058) (lf 21991843241990) (lf 21991843241990)) (node (lf 504430099387744296) (lf 846766897147379748) (lf 504430099387744296) (lf 504430099387744296)) (lf 134155989721314) (lf 139649520484396)) (node (node (lf 32437673631771) (lf 6936714436824497684488) (lf 32437673631771) (lf 32437673631771)) (lf 16711622809) (lf 62129856913457) (lf 9372062965723380514840)) (node (node (lf 53328528777241) (lf 1153011673150554124) (lf 53328528777241) (lf 53328528777241)) (lf 96718788228421268288241712) (lf 17114816699) (lf 9150611975841031946284)) (node (node (lf 92919941079177) (lf 78072574083086) (lf 92919941079177) (lf 92919941079177)) (lf 1108007568553951382) (lf 3522871) (lf 1135039061720793200))) (node (node (node (lf 1879154698) (lf 846775147242684452) (lf 1879154698) (lf 1879154698)) (node (lf 483379) (lf 8191246178216592326704) (lf 483379) (lf 483379)) (lf 66527500755045) (lf 138551351017536)) (node (node (lf 33537319477275) (lf 74774173417480) (lf 33537319477275) (lf 33537319477275)) (lf 33539064504349) (lf 2056439) (lf 9150593952646429409308)) (node (node (lf 8265006124671624773784) (lf 108857825738764) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9445602264933595545776) (lf 70927023726687) (lf 1117009268303659066)) (node (node (lf 8560081976655523119240) (lf 7305703371390492999706) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 53332555816989) (lf 3416479) (lf 135798812934152))) (node (node (node (lf 945853788618670227) (lf 16576774236) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515699) (lf 1044938474623041596) (lf 1515699) (lf 1515699)) (lf 136904835899561) (lf 17047388286)) (node (node (lf 6241624093) (lf 1044913185854963724) (lf 6241624093) (lf 6241624093)) (lf 106115557138589) (lf 16712114405) (lf 8265006128515753967656)) (node (node (lf 99517413531813) (lf 127550731649036) (lf 99517413531813) (lf 99517413531813)) (lf 128106595147913) (lf 70927023743041) (lf 125358554284132)) (node (node (lf 59927477755949) (lf 738678305993293856) (lf 59927477755949) (lf 59927477755949)) (lf 4649011904371877330974) (lf 131951596797976) (lf 98416625664012))))) (node (node (node (node (node (lf 1106053) (lf 135800423710732) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 7305703374689027883040) (lf 59927477723149) (lf 59927477723149)) (lf 139653010940062) (lf 14228357148)) (node (node (lf 3489890328) (lf 127555362193512) (lf 3489890328) (lf 3489890328)) (node (lf 1564851) (lf 108858899660870) (lf 1564851) (lf 1564851)) (lf 9150666052579048063144) (lf 131956428636256)) (node (node (lf 12617752730) (lf 738675003700232204) (lf 12617752730) (lf 12617752730)) (lf 139100905906333) (lf 16980549813) (lf 1035937876733116456)) (node (node (lf 125906229436549) (lf 693632414114856974) (lf 125906229436549) (lf 125906229436549)) (lf 58280156708874) (lf 70926889525345) (lf 139652205445246))) (node (node (node (lf 11208302727) (lf 12013387788) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 999887085454999584) (lf 11745419407) (lf 11745419407)) (lf 140752589668512) (lf 138549740404776)) (node (node (lf 2214797321) (lf 1152996279987568648) (lf 2214797321) (lf 2214797321)) (node (lf 8120639529) (lf 122053173543006) (lf 8120639529) (lf 8120639529)) (lf 69826438324327) (lf 1008916277895102488)) (node (node (lf 122608365609119) (lf 1044923081459761164) (lf 122608365609119) (lf 122608365609119)) (lf 12953575583) (lf 136905641238713) (lf 9297996777246626889772)) (node (node (lf 15503515783) (lf 9445471634152094990350) (lf 15503515783) (lf 15503515783)) (lf 16376307922) (lf 9482770504547611443392) (lf 1008923978503028822))) (node (node (node (lf 92919001325701) (lf 806234503990509600) (lf 92919001325701) (lf 92919001325701)) (node (lf 132503030849705) (lf 90167201988644) (lf 132503030849705) (lf 132503030849705)) (lf 134155989721252) (lf 125356405981236)) (node (node (lf 87421711769747) (lf 792708307382304776) (lf 87421711769747) (lf 87421711769747)) (lf 12819341499) (lf 17248952553) (lf 7084324429206577840156)) (node (node (lf 432380750814478360) (lf 1044931877552914444) (lf 432380750814478360) (lf 432380750814478360)) (lf 141300197744801) (lf 68726792364093) (lf 9372026947921477763116)) (node (node (lf 101716705222821) (lf 999877189984567310) (lf 101716705222821) (lf 101716705222821)) (lf 8120885273) (lf 3408193) (lf 9372026971011221946454))) (node (node (node (lf 351297264616030214) (lf 999897535378866224) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 1466515) (lf 1044931877553274928) (lf 1466515) (lf 1466515)) (lf 66528037642281) (lf 15302459492)) (node (node (lf 33537051025421) (lf 1044909887723470856) (lf 33537051025421) (lf 33537051025421)) (lf 35738221977629) (lf 2056403) (lf 9298275991627431346204)) (node (node (lf 1351843) (lf 1153030364848504844) (lf 1351843) (lf 1351843)) (lf 1630279) (lf 9445881521099733975230) (lf 1117002671636545600)) (node (node (lf 12550791331) (lf 846761398515499034) (lf 12550791331) (lf 12550791331)) (lf 558499136593936412) (lf 14228717579) (lf 1112516660436992008)))) (node (node (node (node (lf 1335431) (lf 108863664209932) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 792721502595579936) (lf 103915728511141) (lf 103915728511141)) (lf 70925010329693) (lf 138548935098396)) (node (node (lf 10268893319) (lf 639585914816921608) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 9445777909713082318918) (lf 1564823) (lf 1564823)) (lf 7449976939) (lf 138553766936676)) (node (node (lf 52229017165839) (lf 84668569567244) (lf 52229017165839) (lf 52229017165839)) (lf 9298023808194401632412) (lf 991351) (lf 1008922876038610984)) (node (node (lf 8412526037914533249156) (lf 9445426598155821203470) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7449862223) (lf 70926621089857) (lf 1135030264822464608))) (node (node (node (lf 13355835527) (lf 806234502782550030) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365801) (lf 6936768495413189017636) (lf 26941189365801) (lf 26941189365801)) (lf 126459139874978) (lf 14228488236)) (node (node (lf 828750302635278472) (lf 693629115579973640) (lf 828750302635278472) (lf 828750302635278472)) (lf 12416622745) (lf 4649083970763082022958) (lf 1026937273474383896)) (node (node (lf 122608365592731) (lf 792723697592205324) (lf 122608365592731) (lf 122608365592731)) (lf 17114325179) (lf 1153058410315284664) (lf 9298023798844391161900)) (node (node (lf 57727649128485) (lf 792711607125147662) (lf 57727649128485) (lf 57727649128485)) (lf 1999061) (lf 3457321) (lf 1144031967324389462))) (node (node (node (lf 900803497552822404) (lf 1112497970349654048) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 864788446912544936) (lf 9445732855025110859812) (lf 864788446912544936) (lf 864788446912544936)) (lf 128108608643271) (lf 136351925076026)) (node (node (lf 86871888846994) (lf 792708308590264328) (lf 86871888846994) (lf 86871888846994)) (lf 9224227824150620029082) (lf 140753663492272) (lf 7084360458003596869660)) (node (node (lf 123708011454623) (lf 891816085010481164) (lf 123708011454623) (lf 123708011454623)) (lf 141300197728433) (lf 141304224719037) (lf 8412580087702768582708)) (node (node (lf 128105521160357) (lf 1152999578523254798) (lf 128105521160357) (lf 128105521160357)) (lf 8053768216) (lf 3391859) (lf 9298276037806919712880))) (node (node (node (lf 11678113926) (lf 1112511166368432188) (lf 11678113926) (lf 11678113926)) (node (lf 103916265447589) (lf 8560289146082511536176) (lf 103916265447589) (lf 103916265447589)) (lf 128108608659625) (lf 17047289982)) (node (node (lf 4093911069) (lf 720654007852449804) (lf 4093911069) (lf 4093911069)) (lf 68723839311901) (lf 1728691) (lf 116561655611422)) (node (node (lf 55528894308389) (lf 7382728716) (lf 55528894308389) (lf 55528894308389)) (lf 127008023060679) (lf 70927023841401) (lf 1135023667215827008)) (node (node (lf 12483657890) (lf 84669778067482) (lf 12483657890) (lf 12483657890)) (lf 53332690034719) (lf 94568200896536) (lf 135798813720584)))) (node (node (node (node (lf 1105927) (lf 7986708492) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 8560136014899087638560) (lf 61026049777679) (lf 61026049777679)) (lf 8657838173) (lf 123155906297886)) (node (node (lf 10671546503) (lf 792708304429219848) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 1044957166320730204) (lf 2023575) (lf 2023575)) (lf 68726792478765) (lf 138555109113976)) (node (node (lf 86441664369572614550798358) (lf 84669777526796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592315) (lf 2089207) (lf 9371981909726180720680)) (node (node (lf 3154452519) (lf 720654012952870926) (lf 3154452519) (lf 3154452519)) (lf 1974473) (lf 141304358969537) (lf 1135032463845720164))) (node (node (node (lf 21991843241990) (lf 1112516660839645198) (lf 21991843241990) (lf 21991843241990)) (node (lf 62125695672361) (lf 792723701618835492) (lf 62125695672361) (lf 62125695672361)) (lf 7047258149) (lf 131952938975276)) (node (node (lf 828750302635278472) (lf 720650713344245768) (lf 828750302635278472) (lf 828750302635278472)) (lf 16711688377) (lf 70926084202605) (lf 9150593950447406153752)) (node (node (lf 8191210140077751713934) (lf 999889283538255884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1581121) (lf 8389615675) (lf 8486511174787770613804)) (node (node (lf 89464347826477860678582308) (lf 846754802653691918) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 122609976631495) (lf 3359031) (lf 1135030265627770976))) (node (node (node (lf 106507) (lf 135800424349728) (lf 106507) (lf 106507)) (node (lf 1080969475564880040) (lf 846773493143404592) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1108013067185733798) (lf 126456722931776)) (node (node (lf 1286173) (lf 999873890375925768) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 2007267) (lf 1117002669220626460)) (node (node (lf 123708011454617) (lf 103361341259788) (lf 123708011454617) (lf 123708011454617)) (lf 141300197695649) (lf 139105000128700) (lf 9298185932829023305780)) (node (node (lf 128104984289417) (lf 720660608948895770) (lf 128104984289417) (lf 128104984289417)) (lf 6241869851) (lf 3449251) (lf 74770213339144))) (node (node (node (lf 221203) (lf 1153057307581481030) (lf 221203) (lf 221203)) (node (lf 1098981675520925874) (lf 1044931877821808688) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 128108608430249) (lf 16107864176)) (node (node (lf 51131384602653) (lf 891790796242665484) (lf 51131384602653) (lf 51131384602653)) (lf 106115557187741) (lf 8121131109) (lf 9150359772062875484200)) (node (node (lf 99517145063587) (lf 122053173428236) (lf 99517145063587) (lf 99517145063587)) (lf 126458200121478) (lf 70927023808625) (lf 9298276011418640646208)) (node (node (lf 26941055082509) (lf 6493992592248802672672) (lf 26941055082509) (lf 26941055082509)) (lf 69825364418591) (lf 14228324376) (lf 98415820259340)))) (node (node (node (node (lf 4764917767) (lf 127555362160652) (lf 4764917767) (lf 4764917767)) (node (lf 12819243183) (lf 9445624766435030515744) (lf 12819243183) (lf 12819243183)) (lf 17248821471) (lf 139648580960286)) (node (node (lf 1677910025) (lf 999873890375270408) (lf 1677910025) (lf 1677910025)) (node (lf 8120639541) (lf 127550597431388) (lf 8120639541) (lf 8120639541)) (lf 504463088763568172) (lf 9150395792063801491480)) (node (node (lf 88521357582479) (lf 846764694902669324) (lf 88521357582479) (lf 88521357582479)) (lf 8523341871) (lf 8121131113) (lf 9150395803058917769260)) (node (node (lf 11745419427) (lf 8191093037137563779086) (lf 11745419427) (lf 11745419427)) (lf 49483795292178) (lf 141304224686305) (lf 1144046260170244208))) (node (node (node (lf 2684551177) (lf 98416626204698) (lf 2684551177) (lf 2684551177)) (node (lf 97318524526761) (lf 846766897281597476) (lf 97318524526761) (lf 97318524526761)) (lf 1099005867797004452) (lf 105564793733166)) (node (node (lf 50029859676187) (lf 738665111853760520) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 70926084202545) (lf 9372080980121890029592)) (node (node (lf 53330676293661) (lf 846773490995822604) (lf 53330676293661) (lf 53330676293661)) (lf 96718788228421268288241696) (lf 2072701) (lf 9298185928430976794668)) (node (node (lf 128104447402149) (lf 78072708300814) (lf 128104447402149) (lf 128104447402149)) (lf 1108003719927611542) (lf 3359035) (lf 1144046260975550576))) (node (node (node (lf 2952896522) (lf 98417297424420) (lf 2952896522) (lf 2952896522)) (node (lf 417827) (lf 8560181059691454447664) (lf 417827) (lf 417827)) (lf 57731273498665) (lf 139650862661696)) (node (node (lf 51129505521691) (lf 8560289124092278980616) (lf 51129505521691) (lf 51129505521691)) (lf 68723570860085) (lf 2023651) (lf 9298167905236374257692)) (node (node (lf 1008911880453079196) (lf 999907975236206604) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9445602264933595545760) (lf 115457138711704186634747966) (lf 9298185936127558189114)) (node (node (lf 8560118005452542083208) (lf 792718202986954778) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 68725718605853) (lf 3539325) (lf 806234502379896840))) (node (node (node (lf 3557007385) (lf 16576790620) (lf 3557007385) (lf 3557007385)) (node (lf 1564857) (lf 103361341521980) (lf 1564857) (lf 1564857)) (lf 128108474212521) (lf 123159664394326)) (node (node (lf 51131384569869) (lf 78072573444108) (lf 51131384569869) (lf 51131384569869)) (lf 139101174472885) (lf 16712114389) (lf 9150449844055423057960)) (node (node (lf 95119098552453) (lf 1153049056546455564) (lf 95119098552453) (lf 95119098552453)) (lf 15638012041) (lf 70927023611969) (lf 126458065911910)) (node (node (lf 59926672416781) (lf 8560027928508030550048) (lf 59926672416781) (lf 59926672416781)) (lf 4649007398023202455582) (lf 136349643374616) (lf 135800021008396))))))
set_option maxRecDepth 524288 in
private def p16970 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x88e036822300dd2e9e07a805c81e7089c0794ba5826204cc14c42238662088a5d1c3a3077d10462088b7a9743000c0404b9f84fe04d25cec02b005a0a62598c12b166100ce0198298967f059c59f4b9b814e17725ccc40f07c510be03b80e1010105a60b4842e971b14045c64b978a0209da5c8c3b517212e5610e81ea972704945834b6587b22d925c8c38b08960da25a5c393003a2d2a292c07701c2149225dc521097611b2041c26901052e3e1c58b4a971b0ac42974b8b802206325c4c1f300bd2d960708b64970f0ed43314b858b52169c5c1c53b0ad52e06197853d0ad52dfe036802b05312b361c98acc96fb06d401d40c187b203025bdc3d307c92ae60568ab896d30f4c5b44b7987620daa5bbc32b059d2dd603b80e501812dce14c80978126025c0094b71875219d25b7c49707d12db6275844496d70064052803696d310341f24b6780fa004a5b2c07701812d8e02d8b5096c30f4c1c34b5f854a01325aec48f16a12d6e02c8b59891e0e1a566c01915992d5e0eb82568b8f03ec02e45bb8b76171a5aac22100e1178e2e185e296a702ac0e04b5187ae0e1a5a7c0fb00c12d361eb80c380ee030a5a5c44b06d92d260d5803a95e7088412b46ab8032019a2eec0190071176e00c80688baf000c06245d1803a2cea0e9c215157907060e081d30531172e00e836a8b7f00bc036455f81ae0172292c05b0b7d078628b81e085830f24355425d84ba0b02287c50f0a491446288855e818b016c06240c380b6030a060c05b018109b612d826c80cb0164032406b80b201aa033c05900cd0a6e18b829a80c3015c03045c38b96170a13dc5d704f517062ee85da8b7717742e044d18ba2134213dc5bb04f52af61c6805915792b2628a8ac895bf0e8c579447d857611f23e7c5190f9d1106153844095b7145456f4ad98a2a2b6255ac51515b5158e28b856285430a8c150456b8a2e15aa2b2c5170ac914c628a85308a5b1454296452b8a2a14aa2b4c5170ad101f6133807c8a5f1454297427784c209da22ac51908a92ace28c8ab488b3146422c4ab18a322aca229c51908a5115e28c84568a9b146c55843bd8a360ef21e0c51b0781138e271854c968f088408c8070968b00bc5634b4380ae03840304555841215525a0c0190b9d2cfe104818c8447088c14c4b3d8aba12ba59dc3b506d52ce610f82a4836f065c0db4b37840a017a59ac09d0216056a152c0250549017602b805c854b009c14c41b7807600e415281b69667112c23445cf814a00e202ac1d700a7014c003805487cf151c1f345b984f613442e785b88327073c14c418b8326002c0c54b3182520a620ecc1d9053116f613d85cb0b792cbe246848b08561162594c12d165127564ea891f1216037c4a849d593aa036c07a89e693ab285407489d490d721ac4368298965b150432e4b2b80362c8a1c1c38307d12ca60678b27801a01b2079c229053103ae28d802b0781037607580f301ba03dc48740eb964e03fc0758904964f248c07389d6964b106c1f342cf84c60b3a1dfc51b077d2c8e05380389643059c0f74b1b83fa2c6a58fc52905312c76007818c9637151c2504b1988320f9258bc08d15f12c5605180809627105c1f14b11802a02b40e68054961f059c0c44b0d881e0f9a585c02300dd2c260fe81fb12c52c1e011806c960b146c28b84028a9f059c009454d851213b422944f18a9a153c2784b03841a059c0c64b0183fe017a1abc20f049d0d1e1a3835705312bfe133826500252bf60ce837495f7015c076805c95f3014402782b901652bde08f812305312bd615c80b695e702541de45678a2e159a578c261055e09da577c4250b512bb648e80e914112b96141827f026d14ce28a853295930af4564470181ea277a162c25d017a0b122f0c25d058916fe1ec8111018116de14783628b5b17842df447d8a2a11f429645ab8a2a1c020dbc1b704f616dc2d64117822e09ec57285aa95d703f44874ae98a2e14ec2b145cd84c20bfc155850704ed16be2e685ae8bab175c2ea45b38b66174a56ec0e512091f4627285508b6717742d947cf834a115a380c4fb0a591bfe27482988df3142c13c45598a2e0ccc2b4427984c209e2161c25d058515560b381ea84eb098413a44478ab213542aa444185460a7c37c442d8a2a2b721b2c519034210b422940b98882135c22340b181720a0c058436186ca09fc1b046fd8e021bf42bc86fe8ee71dcc3e785750fa10d161aa834505312b9e219846a95cb175c2dd4ae38a2a0aec29947cd886613043e641e183c20a3c2b443af85660ae40b043a9875213641d74ae189aa139c1d341e18a2e0ef4273856283bb077414081e095b70aec29846b195b61ac256fc2bd0a652b7615e85308e231c4438783c30e192b6e35686ab87861aaa56cc4fd0a552b5e0fb805e95ab130c569c433093d2b46155835e959f06cc01d4acd842a01a202fc05700bd2b2e00d803a959313ec297406980b201a2563c22100dd2b16007800b1587075c02845cf8bba173a560c4b9093d16de2f085b6957f07240284abd803a01a255dc1d100a12ae60558298833b14640ce829882f305e40c18012956f0ad40a880b2956b069422c4ab3833a114a357c3c907861abc3d48ab181220ef2557c1d503860a62556c03106ed0a6e14d82d306791a7e0ba817f00250a8614d82a10d3d) (q (ReplayFast.packedGroup 6 0x318e1c78c1e8b9f006c2e74c4d871e3132630c3b11841313e25c8c4e98bf0f5c07283e498bb299c52d844b14d52d7602d8b5c8813146c28b840898b70c4c0f2830c983b00540568c1c98b3066c0ed4c57891e16ca62ac48f07160e1a002c43903f20012629c0f107d5314605283cc989f07f42a384a1891e1282117c38b089610cc25c848f093e11ac11784ac989b123c60f4c4b89d610f2624c439086627fa623c0790025311613f80b28c4708ec3114c4384c2099426d84ed087a063a620c1cd037a0a6261fc08d0531032e04980ca987b123c24f4c3b835e11aa593c12d164e035261bc3d701be0f920dfc167186d064e0df8192987301e406a4c37859608340f44b6782ce2d9a60fc05b183d0cb621c81f9093d032e19680cb026930d6011801515fd30ce011802f070130c61128071064e09524ebc0e101da03ec4eb4b8b80122e2a5a4c01716922c72098c02b026130be1a68312844700b41114c2d844a01c2615c5190a3600bc1bb4a1581f603e450a4c29943603fc5124c278a9a13bc55c433584b20cd40b14c25869a0d644ad4c2386a6075412c4a2181f62882208c0f5082130861c58bc2983f0f641c34335813a0cd2188c26104c60c4260ec1cd00992dde0f78b7703d5306e07f8060983314841e84b7f824a01c257bcaf716fd305e28d80990531097e18580c90625096e15981de82e7097c12d8172967b0e3c59e4b6f811a02ca170c20700c10b5e17082d68e1708143854ac3870a2dba27cc37f15850a7e14f84f8824f108c09345d1871a1742353c1ff0d4d2b161bf8ac4982b083449c4b4d81ca2d32358c2af0d612b7e28d8ade88fb13f423e469b8d32197c2c2869a98270d3412c4c118726176a55fc02906f62afa607cb8d090d30360e8805298170f4c1fd4c098a1610f25fbc01517ed2fce1bf80550996075c5f9839c88df10ac2378ab096a7167456441c18382013c5a980508383009c0128ab90382014a163c20b058e087c0f44abf802a2afa541c2bd0a5d256e4ad8a8296fb00645be4c07814204e401a8c05816217da5d9c0d9176513fe27f852a98070f4c1c483869803006c5fe495b8b8e256a5ffc1f303d52ea6265839c8bc7053402745b387a62ea2288c1f700c10c6e18d85390586178c28844f989f216cc3d34bfd87122cea5fdc0fb01f223425fcc0910165152e29b854a93ab0384072896c81bb03744ea4af18a1a2bc2153c2a70a1d2b8e2418ae289f313e41364bf7839206325fac4fb0a552fce0ab825897e32b841784181855a142c0c0827897df1404158853097db03b40304beb856a02ca5f4c1a50455049e2b08127080d2f9e1d4867297cb2b6c571805297c70c041b04bad87a62eb25f0c01504de07340c44bdf853203cc16381e897bb0b2c06640c3857e030a5edc02f0b7e0dcc08583b107f509d6157827497b3028c0a14bd7805201425eac3a90cc116ae15e85aa963b001c58e4365801e0d941ba436d87160db25dac015167d2b3e1bd802906e9296604e840b02c128f60e48258945f0abc05a41ed859607b22e5c38d0b9528660118b17160d172e00e85cb00ce27261d88bd493470064567493982ce0b2c0f7436d80360db2498c53f093900fe0d9803e8f1701b40b0802b005a0d1a1d0c3a101320ef21d6c1190b7d0e9627584d7075901ee03d83a48e9304942df43498692071c12c4033806200ca397c5210f051c9e07c80ed14311c8e20e8413144d1c8601783728e370ad41af471981220efa363c3b10d8b0e342e546c389b6134c57b8b06866b06ac01f408b811601f2178c5050aa10bae19a856885d30ba44d0843313450ba621b843913910b9e1de82c085c30bac17882e10e910b7617382d70d860b4c36342d785ce0b5c16e871a85cf1b1438c82e70e450b7e100894885b30b64397872105a61c9a16cc2d90e460b7c38d42d985b20ba438c4137811a04da3c4c08f0116004a358c50d04f11aa6358893e8d4f081c1028a2e84031a9c52c8201146d1a9e0fd81f7147907d60fa893a8d4b24e421c897a80cb006403243c987921a9435383c30d511a961e383c50f190f263c486a507921e2a0bfc17f03b51ed600e838d00d5115622a87048f5707fc0fc81fd12611e9e27c8bb48bb316b42ec46b1840624ba160c6b105821eac1e287b485830b041e387a6802304040084bd5821610125e9c939148b171c5224bd18a8e0faa5e7c0f108212c661eb80df16312f36103805e8113022402f4bcb86620ccc2034bc9823a10125e3cb4d010a0b7c1f44bc58a8e0fa25bac3d716e90c7608c806c836f046458340898032176c033803b00720c74044822f036d004616580d3002207ba5e1c01b06d5158e2b4856304fe13542974799834a114a0cfc01315fe067c14c4123824601c23c8c5a70b4a13ec55a470b886a127a167c323059d1c1e017806e8e0b1e44385870708ba1c123c8c79908ca11843c847998f32117c3ca4b0d87a62c322dac3350ad516be2d785b4978303a41eb83e4977f038402e4bbd86d60f140404bbb824a01b20b8c35904b100160d68171000a00ea098c13100d92ee62a08bb788360faa5dac29f0a1d2ece03b8b14975f07e45d7432f8a7a0cbc2b245498b8215225d8c01b171d2c5e58b804e975f10e45604bad876a0fea5d5c09907812b062478ac083b3008c56341c5838a07625d4c38f070d) (ReplayFast.packedGroup 6 0x82c2c540bf80ca08145a289fb1762280a033c0bf00ba017c0f982070aaa019a05fcafb042601943f185db0726171c5124067966e01943f98afb132227e400c81ed00ae2744501848f0726019c05f83868fe72cdc0328afb042626442ed83931405125e24b805e8fc30984634449795f6081c0f980650fc21fcc24b8a17044206fc5df89d8892f132c0e584968fe72d043f1c0650b8e26523f0c1f3166e01944ff88471092132c5a089910442094c618806f00562aba3efc10102b11e465c28791156a13542b547c98396132412c468f86b2133412a406580be07cc03282210b1701bc00781ea88ef103c23b455f83e6125e110825286af0d341ab447787a60f8a1c1c43908662f4a188c20b0fbd09be2a087f284d31114244425189ce15420aec5030aa102160e48bb480cb017c2c587c902ba02140328251040e10cc4ad84c116821a3c24b8a8084a3081c2e38a7c80cb157c3e4858b03e6059c163815d010a09a41a6882f04a201941374251802a07245fb818904c209cc174825084df10cc0f9805704de237447584c1092d09be1a6882f02ce0b1c24783930b220e1c29f8311185e0c3c13782cb070615041eb88b487071f8c457829918c61f9c21088d684a300540e4825084d3162c3e4805d0b8e038460a89ea810b081c3e4815d010a26d44ad84330982125c4d8408583e605741a68383086611dc4e785910a7e1f8406b81011382263c03b8b4d010a0afc13447e1869a0c3c15f82cb13822d344c744978a8203ec3f0447787061304219820703e6162c23b84970a82157c29f8167058e0d34617830f062209bc165882f106626fc4c3829918c61f9c21089b888ef059c24e838508ee1fc407080c287071f240ae89cd1396123c25b8383093a15044dd43838f92162c4e58383137520be0dd87df843a093a347c5910a82234455f8b4b14f116ae24784b70939164624784b50939162e3e4815d00be0814103882f0b160d3451d895b147e1304247849d0a8228e22c5c82f040a017406b80b90cce162c2e38a4a8b1719543ef84c10d160e6c34281630b16164434785ab0d191f7e3ef84b714a1019600c85dd007602740d5815900ca093a417c205086629123efc68b14a60e6c52887df0d091f86561849c8fbf162c247849c8f9305743e4805f03e608142658bf3105e20c41a6825504b206ac5b5834d00ae1f843ef88bf043e2314557848f090a16cc4604831840e08145a088bc905f132c0f98bf3040e072c292825312b6084c223882f1822171c540482f91a6234425b85410d251fc610481ee8f93057426587c90fe207cc1028207134e20bc4188999069a095412c89a50426087c55784b7091e121459e899e890b108424247f18f9205745a787f0906f10841ce47f1933a27043f289be8f93132c0ae81cb0a4a1fc4103895b136e123c25b8057088e26c42a084170f9216cc21089b2894b10e425247f18996072c29287f100c11fce25b84a08fe303e45a789b08fcb10e425b8c3c8a4b0d34639415d82ba0d64266842508fe017c0f982590096157c0b143b98a2a145c2d342e989be10f2128cbe118e905761dc82e902ba0d6426684250a4a09440f9820504b2230c0d5843313122312128cb4f04a22362292c05f03e609640d58b6a82bb13340ae4495823a040416580d082bb0ee4174849508660d6421287e5169e07cc103825904aa05740d581c7037626243f987f111a6087c14c84850fce238c080852511651f9e4cd81628fcb1094219835900be07cc12c815d0356262446e425184a2123c46e425195a612d446e415d803200e402e803b013a035c0d5815d00ca094224ac05f03e60d6402b842504b209540d581c703762dac3f387e5043e23644738299091e12142d988de84d309a418542e9899a0ba219ac48f15a50ba61dc833505d20d6424a883700be07cc102842504b209540cd81df134a0aec24784b5126216a241bc9a1106b08145a74495866a017c102899c866b133441a843300be07cc1ac825904aa06ac0e381bb084a0cd42478495107220ec2368167043e14740f782990b4e12145c0433586b220d4219898d00be07cc12c81ab084a06ec0e3883703e60954456883910760cd410f8299090a2da44e3498d906a017c0f9843306b209640d5898c933702340af498d937e10944c4c48f106f12d4236849d0a3a14fc2d4433583e6035c19a48358772017c10381f306b2015c41a8837136a1334212816706920b1c12c89cb0376123c14c8485138616cc4dd44858242058404884048707123c10389b500ae126c07d8383070e0f5c60a898888ff133463e4477891e26dc60a898c87730d641dc84c903ae31da1dccc79133613241ac8c7f03e6081410387e10fbe22f42128c7d04aa096410f848508ee11fc55785a70b5205a429d84f10ad60ee4090840487bf015c1c384a307be018263fcb37169e22fa63ec425073931ee1bf839c98f3072c264835918ef017c0f9825898eb2ae45af4c73841e0962170c0ff05c112362158503091910ae246848b08561112032c10b04260192638c5290169266e2648425073a2cdc1bc835900be07cc12c81ab03962b2c5b5899a98df0d64264820904b12c962a08b2490e330ac4384c6d80462aea635c48f096a2b4a5e2c3d31789307e1c48c1e98d30aac14c4abb802a2aea633c3d718a9319605280e50101))) (q (q (ReplayFast.packedGroup 6 0xa843b987d30ee90a862bb857d0ae21dda0bfcacf06f600a41b9817f15760054588804f00a22bfc0558afd064a0cc4199832b054210940a9842107322f9456f854d0d3e004c26c84e702ee1544189808f0e6a256c396872a8543101c3cc823f89d615320bfc1c5159e06941bd82f3061a014c11f817f075e0cc4115417f85e60dec1868053047e08440e28acf034a00a41b98421073205fc1a08155029f053c3a2417f8e8e014c11f821105a20794014804f00120ea40d2813908820c1c1828be904fe0c54199817f08de116c23a8847054213dc16187730e9616243ea42c3867e17142d687590a720b0c29b87d489ef1f4c3ad833f0b9217142ea85ad0f4e143c29c84f70e991f4e2c7857b0fa5211e1d487608eeb15dc2b787748fa716143e9475b8eb60c5c19f85c50b5a0b0c29b87c08e9715f43b9444182b2034c4578331182d0c3617981c5159e069428c837b00520dcc05580ad08821d2c212842104da309c2a6832b09b2139c13c8551061a087c108474b834a0e74121822b064a211a220c1a5027205240a98ab7073a0ebc121822b04220c54199832b05a20c14203854d09d61e6422d84710cde0ea43b08679088215ec19f85c90b8a17542d687a70a721d2a4c7c37b00520dcc02781610012109421080d5077a041c26c84e704f2263a3a7c1a503ae08aa3a3c28b09de0ef21d7c39d075e11cc368474580a60564122822a8e5b15dc2be872c8e571cac3a285750e8d0bce1bd862c838b2b3c0d2851906f600a41b98b93160e265c08f83bd09d613bc55c8053038a114a176c2ed05e61d3a352c6a5086610dc49d46d1848e3162367c41517b11b362068c5e8b5f0ed42068c0a8a6703f45e2452b821203421d3c3a90c0d09b60ab82b517f106e613685af03710b96238852b0a66135c140845285bb11e456c42d789a6096a16ac4ef09b60e9a047c2dd05ae023c36682d50d9d023e17282db0da10236046808f00d9267e4a880e5121526764b488f9133717444ae49998ade19724cbc06f066201b24cac9951442249a4cac0f101da25aa29cc5390585264e00a818d055a31041528c4687470e8c04a807c93230994131820903d1263e2a8830a931b00bc1ba426784c6099c4c6430984c609841a6820f0611263608e80d48ffb017c411410d8fee04343fe498b84ca099c4c4c0470082004a3fec10b04c6099c06a87fc85d308240e482e89017171c405498780be202a445c88b126d03de07b8bd0887713c42d485a50a52158414c427184e210ec0c54273841e09ca498c22104160b2c0f440df87ae037c592492d8a8216aa475c2cb0211239e07e8bd091bf107c49648d9980225e246bc3a90bed234604883c0918b10dc54f47ff8ffe1ff414c47c78aba1f1a174c01505d1230e22586349117157449e47398e721bd4230873c81d30f4c07483e4911303844f348559112222c14c47df82321f7a429c85310aa0a62460c08d026922f61028060916f035406782f705f2096245ac5150a32134c26f82688dff137437f48af85722b940ac45098a120e9c456c4eb0885022e045805e837713341ac868f090a096410f81ba9093105c60c471b8a4210741e8453d823a10840af41c781da288a045c05d00ce171c07c8a7f1062071c0f9845b011620c42e3845b00ce02e4523843716e1071e29e871a8377071c0dd8298908f0cc40af483b85ee035241ccb7500ee317c0858a59010120ce014837b06e520c61a180670b8e2a7a417c293050202ca0d1c19f03460a623f9c0a50d451f8e57d899486870d0c02f84cb03ae07cc12c837f00a60cdc1ce840b013a019c2e387e301da051a3f1cbf314451f3616580d48687019c1a187cd15f622e23e6c3431682019c57d899686870d0c29ec06716821f0a1a1c4cb00ce22ac05289bd169e03ec5b481f30102271403a800300ee108401e898b0356047412c80d5080e0d0c1ac853d0ac91f0e2e388da8e37019c2e389bc8ccf2a5c2e88a848bb70ed4209855d0f85096e27083a680cf017c03381d900ca019c12d85db040a081c57d8993142e27e4333801d171e286a2edc25b00ce01940eb85db002a132c1bf84f900a611a4013802517121c6a3e4c2bd01651c6e174825304b20c941a2871a8cd32e3429784fd031d199e55f8a128bb7017c032825b040a081c57d89f8893314843e6449789b614ba234c5190a2a122a12dc25b00bd0d2614b828501650ba61308265031109ce1a787c884b7019c0ec81f300ce096c22d808b04b6116c05c8433040a019c0328afb13220ba41398acf0892280c2478591096a0e4c255879308d213342b78a0485d30dec139c27313f50b1e1bd8bd684e700745c78a0284b707cc033806504b60ba4045c1c9002a02140b382c717c206241308273087a137c2758b5f054a004c60a808a85d3072400a84cb06fe13e41a48053004a02ca12dc20500ca096c57d89fe84b7019c265837f03ae014c1ce825b16a6123212dc669093219b2127c017171d04fe5c6818a80cf2bec0328067017f171c45b4067892e116c03380bf00be07cc110807100de001c0078017005a00ac5a4803b0356093c0c483270fc2142c17440bf892e019c219845b017202fc02e805f03e604fc110806f04aa094c016825a827f199c1cd8685027a04fc01c8655002e092403740bf892e019c03280bf18d60184614858b8442) (ReplayFast.packedGroup 6 0x5261098a9703b62a6a041c065008a047c1c483b506d205242198c5d0046020a0a4ca67038a27aa060c14917fa018400181ff0182277a0a4ca65018707fc0304045823e008c5c98065015603ec03081ff040a21a443380451469004603280108127010c032814f012600460088b0114b5004603280fb00c207cc0ff8205040e2954518801102ce27740f783d70185024e0a7808f073a0dfc02180930292084c03e813700ca084c4d681db135d05261098abd0156019409b89aa81572da406b80aa826f07fc5a740ab881a0f4c1c483b5079a2cd41fd40938426024c05581db157a26fa055c6671375024e109807d1376076c4df4043829e010c049899d12ba23e40a4821312ba056c47c4093808625b4047839d06fe25ac219814f12ba206440a8b93160e008c0ec811f175625a44a183b50107130c3e280b9008b30740794043811e0e741bf814f042604dc100804301721a941d4804480fb1ed44e486c4808b1ee43d8840d008a2e4c4a28975098625ca022c07d0f6a1b1408583b1080a05644a2804512e901f647988fd098623fa021c14f011e0e741bf813700860a0413f8c1d004608aa022c43309861ee2021c08f073a0dfc022814f026e080410980930156010c041807d104220940ed88288107084c19283310666265c0af840701ae0f045b4815902aa25d203ec08f073a0dfc0a78137008a024c1d4804b008602ac04e801504022ae40cf816500ea2e8c0d281b700fa1364275843d0106063a0d2c1a5042606e20acc8fd0f6a17440858158837306e44a4897b130212f422587ba8373055447e897d00b21ed4247810b180605620aac1db120200743da8bfd021610144bb40938372024a022c01515fe0114621409382aa00545af82a50336024c620420192c625044b289610866130c2478baf158224b42c88b1b126607cc4b3853f129e00540b38be106a216a45f7853109fa064209bc21303b204dc4b0896311ee10cc4b284b5091e0e4c4968591095e259c29f855b06b2169209bc1d9042604dc47e88ff1202076e25a844b091e0e2c25641b9852e138428a82d7160a0b9a0adc10b0f690566202897282931b1c202413784262af2049c28303b6059c009809300f205840ad810706020bdc0f7408f826e0564020808f002a02740a483250662057c06b854f00ea02020a4c159026e262c123819b0082023c00a80ab1572138411581b716cd04de0478015072e079c18980510046009c09b808f002a0e5c02881e70292310c0ac80ad04862fdc0c4850b087a137c59c4149811e0e5c0e88abb099631b40f38313004e04de115832506620cac0af81ef01aa0834083408f82b202b41cb814f011e04dc0a484c7040214bc0dc8ab304d106e627584e50371080626c84d503731c640ca8402829304dc5c9808f02b202ac1cb814f0f9e02e41d48199011605241df84d9085a1df41c1870517a629dc54f81f7169d06661d48198832b0ccc2b2414988060cfc2ca8ada826f0564055814f0782023c1d480ad072e00d409b833f0a2a0664263847108f22e34564852f0ab20c1426d84f30dde0cc40a4814b157206543c286d30ec20bbc0dc419981721a943be4137826e07640454137826e02e40a787cf02b202ac1e0808f07520e5c01a833f17de10b4279820105a21c0c3bf819903731c0c3be877f0ea2117c0b7829d037108061088200826f0564055814f0782023c1d48397098e132c45a8559067e11c423c8b8d15920c3409b433f8ef61de41e18782862b140c3e88444862700240068050861b02ac1e080ad0912125c05683050dde046c0a482a500a2002406981e50596080639881e38d4e080209bc4c70ac605645648b8d08f20e5c04788b50156053c1e083a903c604dc37783058ef60c341f987030efa1d443c383050f090c363d4870d0f5e1d543d683f5060b05bc2b98a4e826f0cc409b42f396ea27ca161c9ed16ca2a620f3c00f001601420f1c0ad0a5e136c05580f2838b07fc5a1408f82b202b41cb80410336091c023898b0da2131c047822b064a0cc4199815f080e035c1d481c503c60bcc16181e712e10bce0f38a6c85870184150c1f703fe291a0f3c4130ef5078e5218a6515ae25a20e2c77b082e10344bc8a750a22293a047c0ad01562e4c0db8b07132e1b0c57b814902961bfc13c855109c201f400981e303ce0c4c047883d10da1b344374159872e053c029819b048e05540ac848304562e4c583811f07820f220bfc4ef077d05660a78155072e014c123819b04562e4c5838023023e0f0402780150da20aec1e44155864a0cc40b0414f80522b3c1bd8373034a07140a7839d02fe091c239822b02aa0c940ac417f959e0dec0a7817f03e607140d2802906e60144029800b02aa2fcc115832b03dd05560d285190f32138c2758ab9179615320a7c17f038a2b3c0d2851906f600a41b9842508420e6415082c302aa0c940a742c3959e0dec0148373084a10840f08519034a05fc1cc82a1009e005402981c502b21d3c05c8be505e60b0c182830d061f0ea43c0430d8752118c3be430587521e0a179c2f30f461e6c2be876685e70bcc2bd858f0f3d0bce3b485770ec90b0e5e9897f040a2aa20acc02906f6013c00a817f03e60a3c13f83310656263c0ac42a183e602b40a9826d184e1534199832b09b2139c2978551061e09dc047895b0d36)) (q (ReplayFast.packedGroup 6 0x1ff406684c7130e059441380f9103d05965808986819b017c14384e90aca033425988271056123c0b28213030206140bd8125080d0616247842102f50606143898704fa0d8c401882b067613a426d88150aa22cb20b2c987019a059458587d9104e20ac14384e90aca13b4144827d0e0e01c422c880f03020d8c401833b0cbe12a432b4181824a300440d4165819a209c247882b130e12cc0388165024a05ee59e881a82cb20ac143827d06c6200c19d863e819b03344c340f9891e2b52066c397019a03e410a805f104d03e6144828704561902066c05f0fed02f626d827d0a5d01260248a2e810b231c07d889680930ea413082af010a0bd417e82cf02960d0402486f9030e0594238834d06a2060417f80cd017a0bcc0c2886512860a9402880f90db20a8423d8a670a42183207cc0e101a2277a066c261055e021417a82fd059e052c1a080490df205ec0c3816508e203340c08710819b146c152801301a20e8a05ec08505f60a9c042804902ca11c41678351055e1be40c381810682052c17e82f505fe061406680bd0c0d033613080510626009c15280cd06de03e205ec6130cee19e432480bd08f603441f942a7846e18ba150c2a10dce161c37142a18b1a11ca14ac56f0c51096e1948566838f0ca42cb836281b3275c0e3890f01b2248a024c049145d05de4a685411291012604282fb00921ac428682af04c205dc059834104b62ae20bbc01502ed012615780490165071e0788adc8093021417e82ff02ae0614024415181ca2422024c085069a054417a80491286020c0de4049810a012417d862c82a311c404282fb0c5e021417e82ff030a0594024808505fa0bfc33286050cda05440a581c7093619d20a8c2fd05ea0b440a8849b01a20a320a8c68d0c9a18642c184f50a6e05442ec83f6851b27544f641658a020214157828d0a5d0126024808505f618ba024ca2f02ca11c414a8085009601241508a69128608145818a3285430abc042834d01650a5604282fd05fe06120b2c2af016a021416783410296055c14a82fb05fa0bd417f804b00920a845c58165019a0dbc07c87e08543021417d82cf02ae0bf417f862f030a06f615081bc852b0214157828d86a202ca0dec96d03f224d20bbc1bd02c903e620485150a360fc4421888502ee03e2111c295044509de44b8947036624ba0c2c1850c0d09d607280e112e105de0bb8275017a18242c1860e84eb19442c1864a82ef185c2c1861c81f3183432780bd0c3502be20b840d12f1021605780f9010a066c0bb8274810b17341578b970109054618c82c4810b2bc433d82af010a03e4146835b02ae2bc43398151055e021407c828d06ba15b41ad814b015e2bc41f082a70de61d7418c80bd05c614dc2f085c30bbe09dc27983f6854f05441f082af010a03e4146835d0ada0d6c0a58157052a02bc57884f505de0a9c232846704ee136428586af0f72166420342a78ada0f8427a82a70ba6170432483f785c6152a177c6ed0df60c6405e82e30a6e0bbc2a54151810a03e4157828d06b60544578860683d3183c308856f0c1903e607c808515e20fdc1b081510c0d05f62c185730dd105de0bb817d03d10f0e1e186d687ef09842378291068e0b3a1fac45b08a903e606b846f064e02bc06880f8830b061433d43f393d614844f843f187ee0fcc30f83f10c290fce1f983f50d0511be157846f0fc111c6157847088f315e437544758dba1b7c2b786e088e7160c3724085855e02d415782770a16021413a447182ae02ca0b2c165031911be269827688c303fc073884081f303e423080fb1111118607c899e87ef1a2433f83f70c2d0f0e36084610da90dbe28b83290fc10b3e15780b281f303e40718aea815f02bc13a418587c219ca057c2af064606141ad8167041202ba0d4c02d00d9061657882af04ee134c26c82610646055c16781e5030a05f43f0850102ce02d4152805103520dbc3398671078619e21b7c36f077d0b3e19182af04ee135426982cf0a16059c13089930169118e2a380fd0db502be1578277015e142c5fb43fb87f624fa220c541161910b608786ce87f7171c52b43c1876a104c1e543af81ca20e21b8c5610662101a075c5bf01d601b219fc5490ba50c366248a29086610dc500409b95be004c1b8809b078105be0b78bd2832b1084092813100e210140ca83be860b042c3e6408180ee038c04042f385e629b217bc077177a317a179c5c7129906562738195080d0bbe2ec85e085870984156829884e30ccc5c141cf839e09c214ec1670fe109a61bf8c6c812b02545d14201871e12c201bcba1006d06e60dc8956838b01dc63241b98b8e29fa0d2c3890b5d067e20683cc831f1c9c02e415b86f22ea20acc41f029105560788b14822f00a455d409f813e045a0a4c14912a5053e19d895a8293171c53d40e981320352060c37f0157131c63e4093812602ac3b885890f8102ae2b8857d0edd024e3de876d0aea1efa041c20d16410046008839517a9011658380230bc5010e10582588023010c0a782130022011404185c7157a26f2041c5c7150d01160088043029e2e4c0db8b07008a2a344f48a87081a03a2022cb930216011405582f2808b2e4c16140118086023c1ce837f029e084c0328093172606dc583810b1756004402280c10292055404180e1107d055643c81db10fd) (ReplayFast.packedGroup 6 0xed43e343b3877210ea1afc35f00b9070e08e81158202057a089c3f9022a044c1d981c287ef16ec12e42c9975603aa138c5a904e2169a08dc4d91159034608d82c901a10df61be811687e72d04464431981c225bc072891685bb03c45bd40c585ba2ba406240d182020342149c79b0f3e15bc3ce424d88320932144c5850631088e1448293044506563a4819482a7054c02943f18f1a1d8c2bd866e854b03841f841e7802a01440f382a482eb008c0368997002a0a0c14b808d012e05d45af43f192ba039448643e18556062a1e8c3d10cd90b761f082dd0b12163c34b42dd8cb6160432e42cd85ba069a13ac275059a171c48c43e78d221a542b78692867f196419f8692818b03141f3858f0afa1a621f3c6910af61a521f0c6930d22161432c41a78d36069c4cc865a852b189c14a862482fb11d40be84790dcd0f46335856f0cdd031632c865b0aee197a035c0c5000601aa09ac13500d90f0607d83c08243048420343c1881e2dea103c20703fe0fea12ac15f02c60ac412a435783920d5a0d0c1a108b10eae2e38aa28747059c04b436f87622f220e1c5230a3e16e2039c1c303aa01ca1afc49501c10d76264817080ef01dc61283ae86b702e43c9434185962c9a19fc5750d290ce604a80d4829f0ce40a74335979a0fea198c83b019d0ca65a5892684f709ec5164073974a01ca13dc067125503fe07f83e6834f15d42bd8696834306840d3801281b709ec06d870084f72bb40ef41b1836209ea124c20304910c9e5e7881c86470c8c54f8a69097a2a8a191c32314ce12d453543238972130c550431989ea0a8c19f850e85bf07f412241f5886e10e453b408f8372078c0fa82de808b2864022808e830f0ad40c341c7856e071a185c469165d0bd6155832305ea0d7a184c48109fd0bfe27d853b0aa10bf628283aa85f70bfc56842ef974e2a2a174c0e100b9038e2478383093d01de071807685b70a0c2db40ef85d203bc16d42b992e630044b042b185720ac20a8c0e102a2250a176c167041a2f82174ca1505b603f449142e381e2250a0f3c1cd002a014c0f382af03110b6e16d80ed01e2254216dca15123d0b660128c4685a70c9c1928070859f0ae43c4898901690b36070890e80e72e7403942c585560bec1ae405b80b6319a158c19b02dd023e1ce808f16150a9e29083c0851b01940dc40e181c203ec15389df16020a32153c0ed01c2077c07d806513d90a86031808a850f090c02f426581fa151c1f483850939098e1e98541173101de03b83d7178d093605183d083e3123c0f8424b83fe2b02124c1f907f50916494824383fe171c5114083859a020a120c82d1856213a09ac9970269077e4ed81df13a62c0448241f1896a1c2a0efc9db00ce241201bc0a5010e05b401b418782962dba0bdc33116e505be1988c3e82cb1404158827880931e24024410d82ca04344114165821a02f412182630fd60294045842f108a21ec59380fb16d22202086c0bd048603340b2816f00ce1f64401818706f20434390817b0e8d061e1218067101e090c0b28067100602f459587d882f716fc3908401073905be121806709b613b421e8187103e10cc0b7880d09d2136c1318261102a155c2a3873f0eae0b6c3af416f903e136c276843d030e090c066827d04c609840b7830b069e14b424c882a82df10cc29f8591104d05960c3824309da136c144828704fa0a2c0328165087a207c219816f03be0d3418480d7020205ea0efc261031620340ef8991104e0914176859083bf033413182610e4a1cec38e84c105a620ac1ac872882df207c26d84ed087a02f43ec8243019a0a2413e81df1012304c0d9816f0de905961218065030e09840f8818102c907c61218065019a061c27684db086211140e5852504b220341ac882b0a8616ac4134187848613b426d8187041211120c3c2430412061a0b2c809087205941bc847f03e1059605e824300ca1f64144828704fa0a2c4078c011036099c3ff881500b60f5c62a8164821b1fdc413810d07261aaa0f8c81509d2136c2a8882b0a821e5a0b2c1650485061e0f9824305120a1c13e82650516098c130818703e2090412484390c9a191c32a82d3101a171c435424980be20220c3c20b048506060e5818a817b060412181d909da136c12480bd0886092c0c38383019a12d4345424b83b220c440f40bd817a09261748242817b136c12180cd04fa0a2c1bf81d708560e7402980bd084a02ca0c0c1810485091e07d8b688487202c431418586fe20da066c0cd03e6099413181ee82f7205441c87fe82df05bc102820710b905be4048203101903360c282a1019a13b427484db050e09f413084cb099a138c443888d0aca14b40bd82a70e0e091c121843d058a062c0b7845d0e7105ee06684cb04fa136c266852d050e13a42b28249030a06e4446888709c60a840ec87eb02f613b422582c5049a092c107843f10be1c140d9839b0dfa1c5c2bd8714858b1ccc3a18741073615e439b4249819a061415081d90fd605ec12482a709962ec4443424985a20a84066826304c21c1c124824305b213a426d84cd0aa50a9e0c2887282df1cf437b871f0e82117c0b742a1819a06140c3c08b1045061606684cb030a019c40f418582f612cc19a418183b2022c413417b819a0a1c145828904fa21540b2c067104d03e62248200819b)))) (q (q (q (ReplayFast.packedGroup 6 0x944a28277128e24bc2068437047a109425d82f2847b1c4c284870e82ef05b411e8176848f29bc5a58a5c847b08f405c830d05c908f61238a3482ef299c5198a65086e174413a416d87260164012894507a60e1c2478948822f00dc0b68177064a045c566823d11290c9610a831586fe0044320417782da00dc0bb849b0b8e0612042cb41010a22f4466418594662cdc53441778842061406084b305e605dc18a831f882e2f9a18aca3314d2070e10287e482ef009449781771292123c21c849c82db00dc0b681c30407080c08bcad70b8e045a101c20305eb2b3411ecbaf1145080e5e98b7d1129070e0e181f195ae074c2e383a914820dec33041c3838602e45d786a5065a258c1bd845883872f4c17a849682db00dc0b681c3040608f446581f111990a3653389a3118d080e2e38a328387251c49789a3112d05b60e18203051a02e40b6830d86f60ea40fa877c82db0e4c0b68a7703ea123c10283de851b299c21b8b4b04eb296c105c37b075202e43be420394662f4c5a58a3106f60d940088bff169d070e4a38b4b05ea25020d8c49513c5045e08b8a3282af231c06acb0111b500de045803681a32d4448c408192c225ec02d891280ab2d2c4af4037804a0204116810d006e01541d48275099603441bc815b08fe20dc06a88a3130625d43f9847702ae1e042c4876081ab016424781b10b6625e2068c0d11146258c6008975084230840e283b117922452068c4cb075202041c980d10416035410184b70a821ef418a84390f71035624784cb084203545b180fd1232256c61281c2841712bc453842101ab12dc20b87b281a3123c265839300b210941ac828d01aa03445b0895e81a330045b180fd122205240688101170a058c3f38c7081ab132c1ac8425077212140938aaf08be095c06a848f07262d8c07e820b1215035608e8bc9012a079406a428d895e0ebc07e81c3051909d61c9805912f6123c07e838712aa2d8c1e9834d122625cc080853c840723644b341b1896e15043c08bf10f39054e5e481b1080d01561d4820309960dfc06081d7030a0e7402a831302a6055c0a68b57019e15643c086d30ec21e1c2be8274840702e4071c6a50ce900de012808104060ea401b89a3114500de22d80b9072601642478435096a1ee43be84cd07361ec40718387082e0f7401b88a68407116c0128b4b04060bd61bd81988407116c1c9805912c6080c2478b63070e0f4c237426f8ba224ca040c26f12760bd45e984cb061a0de423f83a9010224f2186c895091e0e4c4998c01126e10845b1890718c22f2217ac93b091e0e4c02c845b096a0ea405c819908661ee41cd849d070e0f6c3d8426f92760bd45e98bf3018207cc137893c85eb116c24484968497092c5148b011419092e186824b15ae283c10280e2847b2b344d1823c85cb05b453785d114bd05b60f8816c849727dc1258a00847b2cdc53b416d96962982087c1af0479038e25a80e2804b23e44b6802512862b3444e84b9042a123c1c981d312ba2b3c22484ac804b024440a88f9103201f409c816d0396132c5a0889d002a2afc562837f09f209644ae8c0d073a009c0128969076a234421383450616043c37882570a5205ea12cc4cb0396005455f8ac506fe13e4606839d004e107c18586690a4e2a0a0b6c8f900fa09640488abf090102460488943126a2ebc4b64091926a23e403e813905ca132c0b682f506f22e6c44e81d71066014c04883bd09b21f2421542f5933625a20b6c96d02da09665cd889c82db132c09c8ac506fe075c1ce841f12e212dc3f2870903e605b412c875305ea07ba172c96b126a0b944d1889c85cb24d44b6896b086a12d411682e5063e25741bd835a863f204c40b819685cb24d44b6896b086a12d426689710a422ccc4ae8acf06f60b9405c879484372d2c4b340bd82ce2c3c604818c809308b405e81c9002a08240b38455161e096412984df055601241928b5e83630cbc19c4197886e112c1c5848f096a086c0ed8b8f08d612ac2d8831f032e007c0d8423f847e2ac2101c6a512c2258c4998203129d0cb65a5897a822f2b3445f407d895223e4491807d09c2250c4b68117159a227208bc4b906f2045c19644e186f2132c23f897112da0ea4040c4b70f0101f649188f90952138444e895d159a250c2658acd128602941c98c0117862b2c4b483b1035610845e4807d121e084c040825304162542270c4a909ab0dfc5ea432d891e0cb449a44c9804e00943e4830a89872b344a244b192c617444ba44af9136174444f44a9895223e45a0889c8953120424fc37b17a9126e5a0889689332d2c4b14497969624ca244c37b157e0662241c4371875120647c896b16962572101c48f096a080c24f421b83b60e2c25a844b091e12ac18f8b8f003a008410d447987521dea1f4cc2b102109561ac81710772095207ec20301fa0fa223ac01502ce089c176817a88e71504629443b88762502238c7ab0d5109e6269827888df243424a895e88d3098c539445f955e0d721d7c89d075e2242146c28d1131048e112812288bb30044b2445987521df222acb3f18122c3a074cadf01d20ef2100c55d04010fa62a3843907d20e14251444395720582088cb01037101ae1ec811100d507ee0fd81ff037110fe5808a86887b0f5c488443b961206e40ff894e881f10dc0d7846c8803) (ReplayFast.packedGroup 6 0x21c2a08547053e093201bc43912590066031809100aa106401b845b00220ea403588950162028c356803d01e200645b488a7083e227a035c1d706fe014c265839d00c6024402a841908b601ac01e81d706fe0c4c02984cb073a10e40428c3707a624b407b8089012a22dc0c38042812b244420f8918811305644ad406b80c602441d48055127603c45b48937083e24f425b85410f7a2b24246403d81e2028c20c83e518a6021c1ea826b049a0a240a3403780c60154048841900220ea401b88a10162028c5e786ad113e107c42488a6806f00dc196848912c500de03180910752015420c80b90d4a1ec40088037132a2da44b98019083e25fa01bc6a501720ea425a819907361ee2014c37f099613e42648c0c803303c45dc4011807a171c01e80290032018c01b80111046228c4ba8acd07a610341f2894907c6035c104816703d607bc0448213057e260c0358545122a30540dc403d8272018c00c802900fa00f456688da807b018c0458b41119900a601e85c70051009e00a837d004d00a600c8063006e00444ba809506fa00a204ac0190022018c01b8015004e034201ec03d003204e40318037002201f453481d3012a0df421f4095802a009c21f403d8032018c01b8011157e022c25840298ba2258a00cc01100b2123c00c8029012a02bc2d9803c815f00640148095091e004402c85b30986227a04ac063027201f45a08156807b2c041f94029891e04e4031805900ca01f42d9813900c600dc01484cb00ca01f400881cb0a4a05244738c6f015d00a6031813900ca01f4247803700220e4c02c838707a625cc21984b5125a12744bc85470052052200cc063006e004400a8019012a13542478059004e16cc08e803c812b006409c8063006e004403e809506fa2c0453285d114b502560318019006e0054008802700c604e403e8b010129047658082468033123c09c8063006e004402c8abf00ca006403e85b3007b257c5a589728053083c1a68425099a1a3c292821f0f21009e1bd802910662b3c163823f009d00660e48abf002a03041bf84f9158a132c58880270cd20c2a008c03d002204e40318019169e0d7c0fd4011968200f409c8063003208b40088156807b018c09c80190b8e018c09c8019007a004609c8063002101ae1c8806a822f0e245d641138502088a054c28b02e900f60458b41118d004601e8215075200443214069802a00a4163837b10662b3c60e88370776133c09384e3033900f600c8055007a054c0e88015084209641bf80c1058e3034034809d085e277a01ec10d00aa005400c80a90116044c045803d022e02040d88334822f00f419a8081092a2d2c4ee411380520582054c10d00aa0054054802902d902a6054809594ce2d2c52d403d94c22d2c53b401980aa0064012803d159a025444884951132313c45140958102228a01ec215062a00f40b984e3159d00f604a826700790256210801502ce00f408e8bc900d20b642048095024e004c0138347088500f6012803d0102034624c897a81030e4c5ae403d92262d2c486401980aa043408b80810032126c210815a8033034444b8019004a225c2108947022612545e483fb0762029401e83cf08ca119c13289488227225c01281c51211034621080d1023a10242038113065e0a72068c0d10049044e10481ba81a310841d480d11146071448a40d1891e0e4c02c838707ae244c21984b50b2224b406883db099a1eca040c0250102126c21084cb160a072c10481670aaa087c5ca829d06ba308c1978121053102060898421070211fc0348081084211fc1d4877b082e086a08bc10d00aa045c0b9c37d005200540b6cabf02c30dec4198acf058e307441b83bb033a049c2674117821a009402a811702a7108412c80c1063e0bca08bc0a90227251c5a589408153072421080150412059c0248455099a137c272806901522dda07fc3d3081a03fa054c35705da0d3410781c902ce0c440bd81c9043a087c63a8ab903820d4c0b0839b1479022621284cd04a901a608e815280ab00dc02a80690b8e27f41a1808880d301a401b8025124a0f4c494808587262d6a034c03700aa01a41c980850686027c0b980f9141d027e5118b01141102165008b0100ce27da034c037004a021444989290032200440283ed07260164247838707ae1aac0348039042e0864054809e810b00dc48d802500aa24a41bf8baf08722474265839d125a237a02ac037010a015207cc243169d022656b8a08810b022c1254055806e246c4938b4b124201544d1889280ab249c56784490912247425e8482806f00dc08b808500aa171c56b8b01148d015602a808905ea08540608baf12ea17444b18acf0892260c25f82008113085449b8acd112a030449e888b097e09bc07c8ace810b00dc08b805508b60e4c0b68113010a02220b9c48f040a10e41ef40899176216c42c8088822701540b68185072603041798417022605cc41983b102ee0f4c2ae83f882ef20d4538417382e617440e18a6082e7070c538411381820bcc1bf8a350aba1744518883303c20ea43c3405582ee080c0bb81f1004a07745d7805507a610344bd839300b206bc25e843702e60e1c241840f0922124c289844d094e044c1fe405592e6015425e8acf0892120a0eec93707a60e4c02c8b59127505de0bb81dd0b8e0a3451941dd83ba)) (q (ReplayFast.packedGroup 6 0x150408b8ba9084211dc04a41178a8202bc0fc84c5094903f604b804306f20084060808f08fe0014057404382220084060808f01a206cc21b80d5012e2ebc25a892d009602bc23680bd0a7e0d6428e84cd15dd0086047802101a210dc105402190660dec06a80250042132c63d81d7012e014c07e826d00860412010c0d5015e007e5d78096800701ac0a98001876a0e2420683d317fa0da408b83f907960f341f180010006007c01083210a6a13d41548c03073e16f421484d080230044120415380221fe20a3c01111dd050e00888aa824300444d4411d802222a2088c01111f1043e00888ec820b004447a40dd802223da06ac0111201034600888fc8183004444740bd8022240a057c01111e502a600887fa812f004447f4095802223ea047c01111e101ae00887f480d300443fb40558cf20f1c2fb404580aa01640348a69002226a45858213008a0dfc1bd8a6703b6296a022c0111352011400a8943146622f40768151036e2822034c01100b2076404588f880c7132c63d405991b6015446380671139015602c806300aa01ac0348269091e023c56a896a811f01a4035808f002a2c1c0b380971616089c0118997186a01840778c1d036e2bdc230886a811f09a45858b07186a083423a851910e2230c43c406b802201aa034cbaf011d018e02c806300aa01a403c8a9f1616084c04a810f148d025603c8b0b004621f45838a9f10f60054022837b150e1f3c2258635015203cc23a896d183a063a047c05f126901e600889bc80d3004403489bc80d7017c47c406980b209a45238ad712d9018e25f822d00c625b41918aa504d203040de8bed1445018e00884bd137612fc4e080c111f200443f1405981aa227202ac01100aa016447c81ff137901665838b0b037a30d402c81fb03fe21f423a4059837a30d45858b0712da20640fe847512a1015646d81ff1139012e219859080930be45938102808307fc10288ba804f11c4047401d80d2009a008c01d00220eac02080630039010600e806b009600760248041002202f402a801d06f60ea402c807912de0344082840d12ed01e62cf8421015d016626684cb130a2fd4397897c803b25942e8897708420072024c049002201641d5406b80220eaa02cc04900b2018e580804100ca0044531807914d60e3407d8b4f040e2b0c5b1849513c90166024804b808201940088b41093e012c09b88dc8097004402c404980920044025806a803b00444b7801d071a010436283b11792245c18c82f6809700444c0804b00920104031894b12de037408288a516fa25f41bc84c7130a150404a410592de0dec0688417130a131c034819881bb0044024804b130225bc031894b12ee103406888a5015e2df4263897c81a30dec23c40638022056c266897d130a14844b78541082e1edc3e583090f1d012e024804b017a00441d58063011600445808a630ba2172c53940bd80960124008806b92ca00442e885cb12ed012e02480bd009601aa05ec049009601560088b411149012e1bd839c8093012c0208421084a01541508011009202f455385d1152102f60088b0108d20bca025c01100821084212804b015e01ae2e3801100d5012e0088027015e171c008804b149102be4b7898112ee098c4c2409f870a022204dc4d904a1025620b878e812313645b640898a822c4a020c011008224ac0208011144a018c0458a11008203e2043c54109821272042c3a90103036430340798022298c2e88a7280d72d0446e4041808201aa025caa3166e25ba024c0111536174454440418082004418c8103074d011e55181ff12dd010605188d700220124031822d010e01e404083a7075202c43298643046208cc317862105f2011c0258041162e30e457c4079830e2fac03c8330810303b4078896e80ab004402a897680fb041406e86028053107401440599682233a02ac5d112c9012657d801112962bec008896f15f600444c080110832012416e897680931064629853f0a8e15044ac8985099a107c1a785a90a3a093200cc95f04c6259a008c0630092015403e80110032027a02ac04900c60154008839300b2021404481df020603641eb83a90122025410686c901020912048c2df16b2026a044c01116820124042808900c6015400c83a9012202bc0e98a1c815f0044024806300aa2d040428089075200640488b0103a6248204dcc1b1251024600a821502ce018c56788330136024460a80958222247a048c2d105be042407786c90d9607945f4812f0a5502264498b011171021600880190092171c48e406b81de04241d340498092085400c801100c6028c04840498032004403183a915f600944a482e30832028c0448081128a2424024892f00d606fc109809080d704241fd86d900d6118a024c01900c600940408909091e028c20c8439010a0554024814281230ea432180870bed0226078842c810f20bc115828f188902161fd82490a8e128a03ac4b9005101ae20f8446809301d418240198542006405285dd003100a62fe85f5073617e200cc0191146018c012806b0832004400c80b10752028c35680f116d2227c20f8473114d006600c801100922afc0e480150051012600c81c9002a08b4086820902ce012405e84df053a07ac195839703cd01ae008801911262afc49085d1124a0964194403d82d603c4051841918a6) (ReplayFast.packedGroup 6 0x1cc2b48079013e024c00181d9002e109c13d80a7083a025435c85770afa1adc15b86a0813f000c02184b7012e109c0ad86870bfa0b241e28680812f000c049c3530fbe0ea42238092812b04e4053841d084e1ad2048c003008601e401d81d9002e025c04883790129024600181d9002e01e4021803b012e0e742138119075a03ac5c38090812f000c5528aab07a61034600838f15260de45ed4095811e02460338966811f000c045c1d91802005a008c003008601cc045802b0226076400b82991856004401d8c0110ed0046001802b0226010c039856901160a640478b470a36214c008885110ae12dc200408f811e00ae001802b025201b2047c00300e6022c08986ff0532000c28a8073008615a40ec8017014e023c048888300ce2072048c003185615746008874811f1aec35986bd0b020bc435f408b845a043203cc00300f22d52043c00318660e7203cc0030232000c0ec8043084e0e7403a838080ef0c9c40c4075968a000a039c003044a04ac038406b968e000a034c383118a291a032c0671439018e00b80a5007e02c446b40598bfa17cc11d85ec80af00fc02b81030109015e001803f164e23ac5944043800604b45aa40418b9e2482013c1e3004d00e61bd80168067028c38d403189f614c2001c0030116018c03c80630085005e00b8143000600c4580811c804b046408a40178066035c00b889d00b203c4072802500d62242019c017113a00cc5b4889e802f01943e1801700c200c4020401780b2005c3e18c15006200e44678069116500e6019803900ae01a4458405980ea016403b8073169d01de02c80311146225c627889880eb23a4019801711c6234c07f88a480e700c40fd82071199019600b80f5004a038406b806517f601ae18e8119001a2f72032c0fb0005015e018889701c200c40198b69119100e602b8c56806700e444e803f004a106401c8031112e00cc05880a300ea229201cc03f15f60092019c03f004a2bec45140318066228c0a187eb0fde00e447284cb11b601944708131006203ec557855f00c1019601988db02861fb43f48001168a235201cc03311d200cc01c88d50286093c563403980662d140a1403380ce019444e8033113e1f5c3ed8001168a226a019c06500ce1f743ec8039114e133420f839d0262044c0194039802e00fc012822100e204b406f803880c7171c001403f807e000c031805c80d30394061406381f6018a032c08b0005018e01f807900060194021cb01024100fe0ca8125084600fc145874902fe101201fc42316fe0dc42118125026210240d483470f162dfc5dd8007001a068c15e84051776003c0068007059e108c092815f01ae04c40d48749007e2e4c1df84eb0342010c03184c702360e041fa803f17a601a4035897b175e25f2035cad717a501a653b88bd128d018e63e83810122121a021c4e709b213342d48171060e155a01fc1250846102401f8749035204c40bf878b068e057c0938bbb001e001c0068b7f0262068c16782af031207941068b27020d00fe0928423080900f627d8550807725e42e38a9c80730ba44484033868a00c45a28221070201cc12b4031826630b2012c0bf1125007e40e881118021f7200ec5b50ad60ccc0384017808a2372001c025015e005c06e80d5012e000c11780d0800700740608111002e0374001809506fe00c426380bd082e007c0a3842108f1007e0888097003e116c01e4031803a03041bf80d5012e009405784b9061d0076088801701ba000c04a80d5012e006c02d810f1646051c210801c804b035400b80dd0716044404b801f0062009420f803301a20964060801b00b60dac08783b11792051c20c80f704e60412019c031099a035400b80dd0716025c247801f096a112c5d88c6b095a03040f982130392094a012c01701ba009406a403181aa005c06e8025012e044405e854101aa12dc00b80dd091e007c01880c1007e072c26584a103e612741b684310892303c0c04031803e096401f401d81aa005c06e838b16f22f2200bc097002e034421980d5091e0444043801f0062043c5d981c5028e030403b801c8063025c00b80d101aa04440258547020a31ac0f98939003d005e01883b106f2044403480a9011e0304021809500d600e41ba80bd002e131c031803b028e06ac093848b0a5200ca047c37d003d01ae01883b70776113c22883b106f2035404b811100d202a401c80bd098e107c031814708fe0d1c05783b3189e0412031c41901f900e6088841718a100c61bc80d50222025c00f806901520dcc0068031007202f425b85410086025420b84a107c607cc1eb85ab07d6043c21880d7019e2c74097819280730de401c80950087044404b80d518ae0ea42f34039906603041bc8373002e01a4054841f080615840198529007202741e4403f81a2044404b80bd0866027c043402189b2312a00fc097011e007c01f8147004203740888003012a0354116806b02a6065c01b80d1017a107c0318b2b018100fe01f8096804b02540018024807f035400f822d011e008406e806b02a600940018197012a034421080630182016c610836f021d007e057808f003e0352010c0210182010c0a380a7011e00840608117007e034208bc0210086051c08880c108320de407ec0a7079a0ec4591801706e5010e02183790222023c04b80fd017a))) (q (q (ReplayFast.packedGroup 6 0x245a00cc01b009e016c1e9840d07c600644b28379130202ac2a089848033006c027805b081a0f4c1c7801906f203da00cc963003212e462b8425098e17a202dc05b12da31344b7405b92ba00bc08a890e809f006c4af802f06f204544b489750156244401d83d70111006e1b381310716006c59d896912ea2ebc49b805b1222313c60a814880830104495806f124e0de40828929091e015c492838f0762249402780a50fe617941e683a1070e0fbc34e406f9252000425c8057124a03b422480bd076202940cf8922806b00d406b806f00ba208a037c10d05aa033433b84b9006a035c02e8826806b0b5413e828b04c2181c037803500fd01be276802315fe005426d806f007e0454222874702420b5415286710cea19841da810107062202037c27d0516098416a80b300de01fe322807f0bed01be16a8606805b00b405b806e826725cc6318912826311744bb412f95120ed454d412d802a02b408fc11f0099049631086730736109c33b834b0476194a090c0390209043e00a810f0202014205ac02300dd02c602882b1002d00d601a80b4809f00d40584017809e005a028c051002d0136026801680a7014c00b40ad815a005a08fc1cd002d043e0e8801682030dfc00b4015802a005a011c023002d012e09c804a809301240844047808e030a012c515004903b606f8ae681c3164c17f404f8046013a028c02300a10136011804c811f00fc04781de81bf06d400040bd805e0dda04ac1010129027e03a892903f2246a04cc2b30151025e2e380be812303b408f4079870604840484071872e043a000c001007e01c2000c00100f203045df80bc80f304945b481c501b90006000802f022a01c601a83a9014a3012000c5cf0002027a031c2eb0ab201c2000c079000201e401a809700c6026204bcb2b00ae033a03cc03f00f2173c04c40799802171c03c4001979e025c06f80e1000100761c780f680070074001412b8682000a094c2c9000501260248002800f001c21d412787d2000a092c00702a1048e09a800281b7001c06d4121800e07d208fc00705c5047600382da8237001c162411985a6000a08bc007038d045618e80028227001c1fd4111800e0bca046c08d0005043e4c68002820f265c00141058e42000a080cc2b000503fe598800281fb2f7c00140fb800e2f8a07bcbdb000503ce2df800281d72ca400140e5800e133a070c0071095037e003884c81bb001c4f0402d805a000a06ac007129103460038a68819f001c50540c3800e29aa060c007128502fe0038a08817b001c4ef40b7844e000a057c00706c102a60038362814f001c10840a38452000a04fc00714b502660038a5c812f001c5034095800e2182011c0230005024e003892e8123001c51b407180e2000a036c06d000501be0378002811f04b4001408b823e000a043c007128901f6003894a80f3001c4a04075800e2472039c007128d00be017800280cf07cc12f802680cb03cc001404b800e0d840a7807c804f001c0134025857a05ba00fc003005a066c0374011882a103449140078022001c174400d8c1200342f54011800600440ec8017000e24540e2896c8023000c110801100061c1c0398065045a043401f811303b20d4c00f8af6802301d4039807902c6035c001807300ca0094383803f0996019c00885410882012a03cc07300ca0e64012401180e6019401284cb002225aa03ac00300e21c1c0378073007e019401284cd0ad2132c116810d022607640a6814b003e2bdc15e8c330cde019c1f884130ae6012a032c123000500960018073045a0434089802515ee0a5c03a402580e600fc1a9808b004a10945c28529010d00960018073007e01e40458353088e15a45798003005e076400b81d5057630cc012806481172b1c00140798b16000a025c977009625ca03ac003045a0434089800705321ffc40c83e900b620a2039c05700e6001c4b4891116322492039c003000e0fb403985bf008600bc09a80990e420de40898aad08a6135c298822d021a1c1c615816f074a0e541604073811e01cc001800701162432039c92116322572035cc1f18c62592033c003099613340ec801700cb26144bf8bb112cd010e1418b9e804b0a4c01287a50aee1e82012c5710b021e8a008c00303b2005c033896f17622572006c1410c05001e0018b450006004400384cd00560764006813915ea02dc1aa8af2801b000c00384cd008600ac0398113045a0434012831d023210941ac8071001a021a012c025011e0194490402580f2289a008c00303b2005c05288d6801b09c41dc8b1e800f000c0088073008601d400384cb0ad207641108ac700e2003c08c8931084e111c00680ef021205f2006c4ff070203bc08486d2800f000c5a28043007600442658091000e259c01d8b9112fd001e0018011008600ec04884cb03b2005c049800700d62ec4515400780060044265811308ae0334015807310ee2a2c5498a1f151e0a64170831d06a6256c0068007001e009408087df059e03ec1cd8adb0785024e59582ee8123000c0ec801718022a52008c003168e000c00881d9016101e603389248023000c0488011008601cc2b4807903b2005c0498095012e109c391815b0592027c5138a99174e25d204fc55d0bb61ae40538a1c812b024c0218091154e26041e08aa28127000c02180910022) (ReplayFast.packedGroup 6 0x36009802300da02d40158035003a04e419b851502ca00940168031006e029c006859d18b6040c07f82bb072a014a006c0b50056008c0368013003a04e401a802500620cdc01d810301b2003201dc02d0a2a008c0368035003a0cdc07f8529057602e4029806100f20e5c02c81410c461a1a018c02b004601b4009801d027200d405a802d02ca14541d48057004e00ec2ce859b073a00e4080812908ae02e40188169008601ec278403b804e007409c833718b6019c0814037875218ba012c82f004900ce2dd829a8027007409c805700660054011806d0752059c00980c70c0e007409c8c1501dd00ce011806d00be048a015c01d0052015c0078971179e00ea014cafb003b001400e8041050e00a200ec02b003a03e4014402b804601b405a80350052201c01580b11252005448d8baf125500ae01481010072249c4908929045e24aa014c09700e900760228a24801f003c002810301b2015c01980050ada018c0f4808500dd003e016803f03e600f42b6802703da0b2c09580a300c607bc01f803d004e0b4401980050ada003c005806d003a00ac0238085056a01340008051052a0284014402b807e00cc01e806702ca00da00ec02b003a019c1568279058500f6002803d007e07cc019856d0092012c005805d034e011c00e83e08097012401e803f03e600cc2b6816700ba063400e81a6809300f401f81f30ada01240b38b8d032101262b68085001600540008033007e07cc2b6805d009201fc11c833e809300f401f81f30ada2b8c09f403d807e07cc019856d02ce017401e804b002a060c00082cd0091012e01f81f300962c3c01e856d02ce01745c68036809700f42b6803f03e6059c02e803308fa069a01ec56d009600f4002801c807b15b401f81f3161e0aac01e404b8ada00fc0f9816700ba00cc00a81830002013c02582b7052a08dc1f3847b07a1017619781ee809f00fc02582b7000200cc2b68295046e03941f3404b8ada00f60028046806f069c019c05d007e07cc01b80050066059c0208023002a01b40098b2100ae032a019c56d006a00fc0f9802d006e059c025805d007a0004087803300e5012e147829104fe03f4223403d8ada012c223802b005a00fc0f98037000a00d42b68083025601c401e85510532140c28381cf03160394027404b807e07cc2b6833b006e0014025808302060364301801d05f605740c5405d800a00fc02e800115f6090a02ec05d00d600fc002805d00fa0cec2b68065083a0222032c06505ae194a044c03700ba00fc002807d0676008c036810b020e005401a8145013a0134017801f00be0a6203ec243017d0176011806d007e001429f805d0486105c5e08477011e033a02ec53f083603d41f5403780ba022403e8093018200dc06a408980ba00fc002853f013e06f40788bb680bb01742b6809b05fa001401f808900a22e9c0de408981ae15b400080db00d603ac20b84270ce501ae02280c2809301240354085856e011a03fc0490cb901ae19f862704761972024c33f0b1215c432f403f800a01ac01f804880e3134c26e8550807f01c42b6807f007e018a03fc0710ada018c075808480e315b40388057084d01c61d4867d0ca615fc339406f8c22180c2ba860e80d701242b680fb023202bc023811b06060adc15a806b00ae0ea42b6842700fe05f2035c057008e0ad415b811d084e096c2738ae105cd0126035863d00de18ac2be857f0c6e0124318406f80d618f4002856d008e0adc31686390aee15e431b839b0c6101ae0358637072e18b2035c06b0c56163c2c4863901c218ea035c005022e18e4316858d072a18c2024c39b0c5900fe01f804880cb0a1414880a88053000411a85f3046e06b406f82b7055617fc2f88029053d01862fd86850c6604f40a080a70c160c0432a405f802a0e8a02dc023017205e400a804c80a3090c04f404f803a0312017c015023d001e0028007048600ba023c1190151008601a8107182e01b200ec119013100665b4843d07c900160028139007e00644b6800712ea008c206811518be245200cc0050b8e034402f81bd03f630545df89ec800b006401a80050002008c05a806d0216022c00e8533022606941318b69012a044406b842506a2058c0568064803b0004011806d0216045401f8b7501b9001609c8035000a008401180b5025a043c036808b003a01944148821045e049a00ec1370031001600c8139000a0074010c00703fe00ba00ec01907a61034011806d022a042c01081a5054a0c6401c801c80432da400c4005804207e45d78047000a008c036810b007e2dd44fa404782720454011802f80be001a010c03f160224da00cc1390032001c00c8b010001006601f8023008a01b408a810b0032040401c801b153627bc5508a89025e011c1ec8061054e0e245fe83ff01ce0c6c2eb401b808a25ba00cc02300da045405a80350032005400b8051013a0ac440c842f108100660118115008a292406189ef03f22d0c4b740078002015c020802100320ae400080570082006c01080071762258a003cbaf045e31ac0178933182a001a017c48f045e257c035890c804300bc08a802112da25d43668914804303cc045802f022a006c00c84b900b603b42198449017a0ef41d08021009e1ee202dc48f0265013e076844900e1006e4b7813101e6042c017811516ea)) (q (ReplayFast.packedGroup 4 0xc4bb800b003a0004001881d12ea021c0028017002a2ebc49b40058002000c4ba8087007204044af822f12e5000e002801100020074003801902020ea4002800d0012061c00140098002003c0268009002a016c071400f803a000400f8013005e0acc05c86a5001d0066002801b01b20062006c077100d001e015801d0002001c1d4800d0ef616840c3878300a61a8c00f82b3078e00843bc401b8002006a00ec00700d9002e00080b4800f008c000c0010016001a00bc0350161004e01a80fe8007000c329400f80061daa006c76100070074001800b8752301a001c00f0006004c01382d1001a0ea402b802300da00ac00e81390cf20a8c0058677047202443038103019202ec324831707ee0cf2005c4c7017219d403c80690d4a0e0c0fb84111499000e00683a90026015c01181070056007419b8003170a131c05c86730cea106403440038006023400e813901660abc02b8023020e01b446080bb006a02d41a482b108160ea400986450c5e003c0f280a705a21924005831700660972005c01d0272049433040038752007409c800302060202001c01d0006002c2f7813b0c01002e00180b503ca0e5400b800901a5000e00683a900ae008c036802b003a04e419b810901920e541cc8017001607bc18385a30006139c07480550cc5) (ReplayFast.packedGroup 0 0x2900ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16970 : (runProg 6 (evenMask 217) (s16970,get4 s16970 0) p16970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h72 h74 h85 h98 h102 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s16970 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6041 u70 70),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1112,(R Z7408 u118 118),Z1112,Z1112⟩,Z2415,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z6678 u118 118),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1380 91),(R (R Z7721 u110 110) u119 119),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2690,(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z700,(R (R Z6899 u70 70) u119 119),Z700,Z700⟩,Z1540,(R u121 Z2976 121),Z5372⟩,⟨⟨Z924,(R (R (R Z7034 u70 70) u118 118) u119 119),Z924,Z924⟩,(R (R Z1868 u98 98) u108 108),Z3275,(R (R Z5757 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6088 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1177 85),(R Z7475 u110 110),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u104 Z2470 104),(R (R (R Z4790 u8 8) u42 42) u72 72)⟩,⟨⟨(R u10 Z576 10),(R Z6727 u70 70),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1400 27),(R (R Z7838 u110 110) u119 119),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2777 u38 38) u182 182),Z5005⟩,⟨⟨Z757,(R Z6937 u70 70),Z757,Z757⟩,(R u27 Z1572 27),(R u44 Z3069 44),Z5441⟩,⟨⟨(R u91 Z977 91),Z7091,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2093 121),Z3309,(R Z5786 u36 36)⟩⟩,⟨⟨⟨Z175,(R Z6272 u110 110),Z175,Z175⟩,⟨Z1229,(R Z7533 u110 110),Z1229,Z1229⟩,(R (R Z2590 u98 98) u118 118),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z640 u141 141),Z6801,(R Z640 u141 141),(R Z640 u141 141)⟩,(R Z1468 u21 21),Z2870,(R Z5078 u36 36)⟩,⟨⟨Z796,(R Z6973 u70 70),Z796,Z796⟩,Z1635,Z3172,Z5500⟩,⟨⟨Z1021,(R Z7162 u110 110),Z1021,Z1021⟩,(R Z2221 u108 108),Z3591,(R Z5816 u42 42)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z6460,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7657 u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2656,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72)⟩,⟨⟨(R u10 Z676 10),(R Z6875 u118 118),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1508,(R u121 Z2937 121),Z5177⟩,⟨⟨(R Z828 u72 72),(R Z7005 u70 70),(R Z828 u72 72),(R Z828 u72 72)⟩,Z1656,Z3247,(R (R Z5708 u36 36) u42 42)⟩,⟨⟨Z1041,Z7338,Z1041,Z1041⟩,Z2345,Z3881,Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6046 u70 70),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1122 85),(R Z7428 u110 110),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2433 u103 103),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u27 Z518 27),(R (R Z6702 u118 118) u119 119),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),(R (R Z7785 u110 110) u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2697,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),(R Z6920 u70 70),(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,Z1547,(R u121 Z2980 121),(R Z5378 u36 36)⟩,⟨⟨Z930,Z7064,Z930,Z930⟩,(R u37 Z1969 37),Z3279,(R Z5761 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6096 u70 70) u119 119),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1188 85),(R Z7483 u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u57 Z2499 57),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R u44 Z585 44),Z6736,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1404 27),(R Z7850 u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2824,(R Z5018 u36 36)⟩,⟨⟨Z761,(R (R Z6943 u70 70) u118 118),Z761,Z761⟩,(R u91 Z1586 91),Z3096,Z5458⟩,⟨⟨Z985,(R Z7112 u110 110),Z985,Z985⟩,(R (R (R (R Z2165 u74 74) u98 98) u108 108) u110 110),Z3316,(R Z5790 u42 42)⟩⟩,⟨⟨⟨Z182,Z6296,Z182,Z182⟩,⟨Z1236,(R (R Z7555 u110 110) u119 119),Z1236,Z1236⟩,Z2594,(R (R (R Z4840 u8 8) u42 42) u72 72)⟩,⟨⟨Z647,Z6824,Z647,Z647⟩,Z1476,Z2903,(R Z5093 u42 42)⟩,⟨⟨Z804,(R (R Z6979 u70 70) u118 118),Z804,Z804⟩,Z1643,Z3180,Z5587⟩,⟨⟨Z1027,(R Z7167 u118 118),Z1027,Z1027⟩,(R u44 Z2242 44),Z3616,Z5848⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u135 135),Z6476,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1307,(R (R Z7675 u110 110) u118 118),Z1307,Z1307⟩,(R (R Z2668 u36 36) u180 180),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨Z680,(R (R Z6881 u118 118) u119 119),Z680,Z680⟩,Z1513,(R u121 Z2941 121),Z5191⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7022 u70 70) u110 110),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R (R Z1786 u33 33) u36 36) u163 163),(R Z3262 u119 119),(R Z5716 u36 36)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7367 u118 118),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R (R (R Z2354 u38 38) u42 42) u174 174),Z4657,(R Z6017 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6068 u70 70),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z7432 u119 119),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,Z2439,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),(R Z6715 u70 70),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),(R (R Z7794 u118 118) u119 119),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u37 Z2712 37),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z739,(R Z6927 u70 70),Z739,Z739⟩,Z1551,(R u57 (R u27 Z3012 27) 57),(R Z5387 u42 42)⟩,⟨⟨Z934,Z7068,Z934,Z934⟩,(R u37 Z1973 37),Z3283,(R Z5774 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6116,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1203,Z7503,Z1203,Z1203⟩,Z2541,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6774,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R u91 Z1424 91),(R Z2831 u183 183),(R Z5026 u42 42)⟩,⟨⟨Z768,(R Z6948 u70 70),Z768,Z768⟩,(R u91 Z1596 91),(R Z3102 u108 108),(R (R Z5464 u36 36) u42 42)⟩,⟨⟨Z1004,(R Z7122 u110 110),Z1004,Z1004⟩,Z2170,Z3539,(R Z5796 u42 42)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6332,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1249,(R Z7562 u119 119),Z1249,Z1249⟩,Z2630,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6833 u110 110),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1500,(R u57 Z2929 57),Z5127⟩,⟨⟨Z815,(R (R Z6986 u70 70) u110 110),Z815,Z815⟩,Z1648,(R (R Z3205 u110 110) u118 118),(R (R Z5608 u36 36) u42 42)⟩,⟨⟨Z1031,Z7293,Z1031,Z1031⟩,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z3841,Z5870⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z6580 u110 110),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1348,(R Z7679 u118 118),Z1348,Z1348⟩,Z2678,(R (R (R Z4868 u8 8) u42 42) u72 72)⟩,⟨⟨(R u10 Z684 10),(R Z6887 u70 70),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1517,(R u121 Z2945 121),(R Z5269 u36 36)⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R (R Z7026 u70 70) u110 110),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,Z1811,Z3266,(R Z5724 u42 42)⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z7387 u110 110),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,Z2388,(R (R Z4738 u8 8) u72 72),(R Z6022 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z6080 u70 70) u110 110),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1168,(R Z7441 u118 118),Z1168,Z1168⟩,(R u44 Z2448 44),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R Z6720 u70 70),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),(R (R Z7834 u110 110) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2768,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z752,(R Z6931 u70 70),Z752,Z752⟩,(R u27 Z1565 27),(R u121 (R u91 Z3040 91) 121),Z5431⟩,⟨⟨(R u27 Z945 27),Z7084,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u104 (R u102 Z2051 102) 104),Z3299,(R Z5780 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R Z6162 u119 119),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1216,(R Z7516 u110 110),Z1216,Z1216⟩,(R u34 Z2560 34),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z6790 u118 118),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R u91 Z1428 91),Z2863,Z5041⟩,⟨⟨Z777,(R Z6955 u70 70),Z777,Z777⟩,Z1620,(R u57 Z3118 57),Z5494⟩,⟨⟨Z1013,(R Z7158 u110 110),Z1013,Z1013⟩,Z2209,Z3574,(R Z5803 u42 42)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6353,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1253 u72 72),(R Z7640 u118 118),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R Z2646 u119 119),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R u10 Z672 10),(R Z6870 u110 110),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1504,(R u121 Z2933 121),(R Z5158 u42 42)⟩,⟨⟨(R Z824 u72 72),(R (R Z6990 u70 70) u119 119),(R Z824 u72 72),(R Z824 u72 72)⟩,Z1652,(R (R Z3210 u110 110) u118 118),(R Z5669 u36 36)⟩,⟨⟨Z1035,Z7303,Z1035,Z1035⟩,(R u37 Z2291 37),Z3873,(R Z5954 u70 70)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z6660 u110 110),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1357 u74 74),(R Z7699 u110 110),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2684,(R (R (R Z4873 u8 8) u42 42) u72 72)⟩,⟨⟨(R u10 Z688 10),(R (R Z6895 u70 70) u110 110),(R u10 Z688 10),(R u10 Z688 10)⟩,Z1534,(R u57 Z2950 57),Z5341⟩,⟨⟨Z913,(R Z7030 u70 70),Z913,Z913⟩,(R u104 Z1850 104),Z3270,(R (R Z5753 u36 36) u42 42)⟩,⟨⟨Z1108,Z7400,Z1108,Z1108⟩,(R Z2403 u175 175),(R (R Z4744 u8 8) u72 72),(R Z6031 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6042 u70 70),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1113,(R Z7409 u119 119),Z1113,Z1113⟩,(R (R Z2429 u103 103) u109 109),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z6680 u118 118),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1381 91),(R Z7722 u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2691,(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R Z6900 u70 70),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,Z1541,(R u121 Z2977 121),(R (R Z5373 u36 36) u42 42)⟩,⟨⟨Z925,(R (R Z7035 u70 70) u118 118),Z925,Z925⟩,(R u37 Z1879 37),Z3276,(R (R Z5758 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6090 u70 70) u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,(R (R Z7476 u110 110) u118 118),Z1180,Z1180⟩,Z2471,(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z6728 u70 70) u118 118),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1401 27),(R (R (R Z7840 u110 110) u118 118) u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2778 u38 38) u182 182),(R (R Z5012 u36 36) u42 42)⟩,⟨⟨Z758,(R (R Z6940 u70 70) u110 110),Z758,Z758⟩,(R u91 Z1580 91),(R u44 Z3072 44),Z5443⟩,⟨⟨(R u91 Z979 91),(R Z7092 u118 118),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u121 Z2106 121),Z3312,(R Z5787 u36 36)⟩⟩,⟨⟨⟨Z176,Z6276,Z176,Z176⟩,⟨Z1231,(R Z7552 u110 110),Z1231,Z1231⟩,(R Z2591 u98 98),(R (R (R Z4817 u8 8) u42 42) u72 72)⟩,⟨⟨(R Z643 u141 141),Z6802,(R Z643 u141 141),(R Z643 u141 141)⟩,(R Z1469 u21 21),Z2872,Z5089⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R Z6976 u70 70) u110 110),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,Z1640,Z3173,Z5502⟩,⟨⟨Z1022,Z7163,Z1022,Z1022⟩,(R u44 Z2229 44),Z3596,Z5822⟩⟩,⟨⟨⟨Z300,(R Z6470 u110 110),Z300,Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7658 u119 119),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2658,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z677 10),(R Z6876 u119 119),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1510,(R u121 Z2938 121),Z5187⟩,⟨⟨(R Z829 u72 72),(R (R Z7006 u70 70) u118 118),(R Z829 u72 72),(R Z829 u72 72)⟩,Z1657,(R Z3258 u119 119),(R Z5710 u36 36)⟩,⟨⟨(R u85 Z1069 85),Z7339,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R (R Z2350 u38 38) u42 42) u174 174),Z3886,(R Z6008 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6054 u70 70),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1123 85),Z7429,(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2435,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),(R (R Z6704 u118 118) u119 119),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z7786 u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2698,(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z724,(R Z6921 u70 70),Z724,Z724⟩,Z1548,(R u121 Z2981 121),(R Z5379 u36 36)⟩,⟨⟨Z931,(R Z7065 u118 118),Z931,Z931⟩,(R u37 Z1970 37),Z3280,(R Z5765 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6098 u70 70),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u119 119),Z7485,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u121 Z2516 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z596,(R Z6745 u118 118),Z596,Z596⟩,⟨(R u91 Z1421 91),(R (R Z7852 u118 118) u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2827 u183 183),(R Z5021 u42 42)⟩,⟨⟨Z764,(R (R Z6944 u70 70) u119 119),Z764,Z764⟩,(R u91 Z1590 91),(R Z3099 u108 108),Z5460⟩,⟨⟨Z989,Z7113,Z989,Z989⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3463,(R Z5793 u42 42)⟩⟩,⟨⟨⟨Z187,Z6301,Z187,Z187⟩,⟨Z1240,(R Z7556 u110 110),Z1240,Z1240⟩,Z2600,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z656,Z6825,Z656,Z656⟩,(R u85 Z1481 85),(R u104 Z2904 104),(R Z5106 u42 42)⟩,⟨⟨Z809,(R (R Z6980 u70 70) u119 119),Z809,Z809⟩,Z1645,Z3181,(R Z5589 u42 42)⟩,⟨⟨Z1028,(R Z7168 u119 119),Z1028,Z1028⟩,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z3620,Z5850⟩⟩,⟨⟨⟨(R Z326 u135 135),(R Z6510 u110 110),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R u10 Z1324 10),(R (R Z7676 u110 110) u119 119),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R (R Z2670 u36 36) u180 180),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨Z681,(R Z6883 u119 119),Z681,Z681⟩,Z1514,(R u121 Z2942 121),Z5192⟩,⟨⟨Z883,(R (R Z7023 u70 70) u110 110),Z883,Z883⟩,(R (R (R Z1787 u33 33) u36 36) u163 163),(R Z3263 u119 119),(R Z5719 u42 42)⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z7384 u110 110),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R Z4733 u8 8) u72 72),(R Z6018 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6077 u70 70) u110 110),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1148,Z7435,Z1148,Z1148⟩,(R u44 Z2441 44),(R (R (R Z4775 u8 8) u42 42) u72 72)⟩,⟨⟨(R u91 Z550 91),(R Z6716 u70 70),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),(R Z7795 u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u37 Z2714 37),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z742,(R Z6928 u70 70),Z742,Z742⟩,Z1552,(R u57 (R u27 Z3014 27) 57),Z5397⟩,⟨⟨Z935,Z7071,Z935,Z935⟩,(R u37 Z1974 37),Z3291,(R Z5775 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6148 u110 110),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,(R Z7506 u110 110),Z1206,Z1206⟩,(R u34 Z2553 34),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z6777 u119 119),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R u91 Z1425 91),Z2859,(R Z5028 u42 42)⟩,⟨⟨Z770,(R Z6950 u70 70),Z770,Z770⟩,(R u91 Z1597 91),(R Z3103 u108 108),(R Z5468 u36 36)⟩,⟨⟨Z1005,Z7123,Z1005,Z1005⟩,(R u44 Z2171 44),Z3564,(R Z5798 u42 42)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z6338 u118 118),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1250 u72 72),Z7563,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R Z2642 u119 119),(R (R (R Z4850 u8 8) u42 42) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6837 u119 119),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1501,(R u121 Z2930 121),(R (R Z5148 u36 36) u42 42)⟩,⟨⟨Z816,(R Z6987 u70 70),Z816,Z816⟩,Z1649,(R Z3206 u118 118),(R Z5613 u36 36)⟩,⟨⟨Z1032,Z7295,Z1032,Z1032⟩,(R u37 Z2278 37),Z3859,Z5871⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R Z6590 u118 118),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1351,(R Z7680 u119 119),Z1351,Z1351⟩,Z2680,(R (R (R Z4869 u8 8) u42 42) u72 72)⟩,⟨⟨Z685,(R Z6889 u70 70),Z685,Z685⟩,Z1518,Z2946,(R Z5282 u42 42)⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R Z7027 u70 70),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,(R (R Z1813 u97 97) u103 103),Z3267,Z5747⟩,⟨⟨Z1095,(R Z7389 u118 118),Z1095,Z1095⟩,Z2389,(R (R Z4740 u8 8) u72 72),(R Z6024 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6082 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1169 u21 21),(R Z7442 u119 119),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2451,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u91 Z558 91),(R Z6722 u70 70),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R (R Z7835 u110 110) u119 119),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2771,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z753,(R Z6932 u70 70),Z753,Z753⟩,(R u27 Z1566 27),(R u121 (R u91 Z3041 91) 121),Z5432⟩,⟨⟨(R u91 Z967 91),Z7086,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u104 Z2054 104),Z3301,(R Z5783 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z6164 u119 119),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1219,Z7518,Z1219,Z1219⟩,Z2582,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z618,Z6794,Z618,Z618⟩,(R u91 Z1429 91),Z2864,Z5053⟩,⟨⟨Z789,(R (R Z6956 u70 70) u118 118),Z789,Z789⟩,Z1626,(R u121 Z3132 121),Z5495⟩,⟨⟨Z1016,(R Z7159 u110 110),Z1016,Z1016⟩,Z2214,Z3575,(R Z5807 u42 42)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6355,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7654 u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2647,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z673,(R (R Z6871 u110 110) u118 118),Z673,Z673⟩,Z1505,(R u121 Z2934 121),(R Z5163 u42 42)⟩,⟨⟨(R Z825 u72 72),(R Z6991 u70 70),(R Z825 u72 72),(R Z825 u72 72)⟩,Z1653,Z3211,(R Z5671 u36 36)⟩,⟨⟨Z1037,(R Z7304 u118 118),Z1037,Z1037⟩,Z2332,Z3874,(R Z5955 u70 70)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z6662 u110 110) u118 118),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),(R Z7718 u110 110),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2685,(R (R (R Z4874 u8 8) u42 42) u72 72)⟩,⟨⟨(R u10 Z689 10),(R Z6896 u70 70),(R u10 Z689 10),(R u10 Z689 10)⟩,Z1537,(R u121 Z2973 121),(R Z5354 u42 42)⟩,⟨⟨Z918,(R (R Z7031 u70 70) u118 118),Z918,Z918⟩,(R u104 Z1851 104),Z3271,(R (R Z5754 u36 36) u42 42)⟩,⟨⟨Z1109,Z7402,Z1109,Z1109⟩,(R Z2404 u175 175),(R (R Z4745 u8 8) u72 72),(R Z6032 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6043 u70 70),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,Z7410,Z1114,Z1114⟩,(R (R Z2430 u103 103) u109 109),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z6688,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1382 91),(R Z7783 u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2693,(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z6917 u70 70),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,Z1543,(R u121 Z2978 121),(R Z5376 u36 36)⟩,⟨⟨Z926,(R (R Z7036 u70 70) u119 119),Z926,Z926⟩,(R u37 Z1885 37),Z3277,(R (R Z5759 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6092 u70 70) u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1182,(R (R Z7477 u110 110) u119 119),Z1182,Z1182⟩,(R u104 Z2481 104),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z6729 u70 70) u119 119),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1402 27),(R (R Z7841 u110 110) u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R Z2779 u38 38) u182 182),(R Z5013 u36 36)⟩,⟨⟨Z759,(R Z6941 u70 70),Z759,Z759⟩,(R u91 Z1584 91),Z3074,Z5448⟩,⟨⟨(R u91 Z980 91),(R Z7093 u119 119),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R Z2112 u97 97) u109 109),Z3314,(R Z5788 u36 36)⟩⟩,⟨⟨⟨Z177,(R Z6282 u118 118),Z177,Z177⟩,⟨Z1232,(R Z7553 u110 110),Z1232,Z1232⟩,(R (R Z2592 u98 98) u118 118),(R (R (R Z4829 u8 8) u42 42) u72 72)⟩,⟨⟨(R Z644 u141 141),(R Z6804 u119 119),(R Z644 u141 141),(R Z644 u141 141)⟩,Z1470,Z2874,Z5090⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R Z6977 u70 70),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,Z1641,Z3174,Z5504⟩,⟨⟨Z1025,(R Z7164 u118 118),Z1025,Z1025⟩,(R u44 Z2230 44),Z3614,Z5824⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u135 135),(R Z6472 u110 110),(R (R Z321 u8 8) u135 135),(R (R Z321 u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7673 u110 110),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2662,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z678 10),(R Z6878 u118 118),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1511,(R u121 Z2939 121),Z5188⟩,⟨⟨(R u65 Z859 65),(R (R Z7007 u70 70) u119 119),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1658,(R Z3259 u119 119),(R Z5713 u36 36)⟩,⟨⟨(R u85 Z1070 85),(R Z7341 u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R (R Z2351 u38 38) u42 42) u174 174),(R Z4081 u36 36),Z6014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6058 u70 70),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1126 85),Z7430,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u44 Z2436 44),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R Z6706 u118 118),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z7788 u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2699,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z726,(R Z6923 u70 70),Z726,Z726⟩,Z1549,(R u121 Z2982 121),(R Z5382 u42 42)⟩,⟨⟨Z932,(R Z7066 u119 119),Z932,Z932⟩,(R u37 Z1971 37),Z3281,(R Z5771 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6112,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R (R Z7486 u118 118) u119 119),Z1201,Z1201⟩,(R u121 Z2529 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z608,(R Z6746 u119 119),Z608,Z608⟩,(R u91 Z1422 91),(R Z2829 u183 183),(R Z5022 u42 42)⟩,⟨⟨Z765,(R Z6945 u70 70),Z765,Z765⟩,(R u91 Z1591 91),Z3100,Z5461⟩,⟨⟨Z1001,Z7114,Z1001,Z1001⟩,(R (R (R Z2168 u74 74) u98 98) u110 110),Z3508,(R Z5794 u42 42)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6303,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1242,(R Z7558 u118 118),Z1242,Z1242⟩,Z2601,(R (R Z4843 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),(R Z6826 u118 118),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1482 85),(R u104 Z2905 104),Z5115⟩,⟨⟨Z810,(R Z6981 u70 70),Z810,Z810⟩,Z1646,Z3188,Z5592⟩,⟨⟨Z1029,Z7169,Z1029,Z1029⟩,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z3830,Z5857⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R Z6512 u110 110),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1329,(R Z7677 u110 110),Z1329,Z1329⟩,(R (R Z2673 u36 36) u180 180),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z682 10),(R Z6885 u70 70),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1515,(R u121 Z2943 121),(R Z5199 u42 42)⟩,⟨⟨Z894,(R (R (R Z7024 u70 70) u110 110) u118 118),Z894,Z894⟩,(R (R (R Z1788 u33 33) u36 36) u163 163),Z3264,(R Z5721 u42 42)⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z7385 u110 110) u118 118),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,Z2382,(R (R Z4735 u8 8) u72 72),(R Z6019 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6078 u70 70) u110 110),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,(R Z7438 u110 110),Z1158,Z1158⟩,(R u44 Z2442 44),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),(R Z6717 u70 70),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),(R Z7796 u119 119),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2757,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z744,(R (R Z6929 u70 70) u118 118),Z744,Z744⟩,Z1553,(R u121 (R u91 Z3029 91) 121),Z5409⟩,⟨⟨Z936,(R Z7076 u110 110),Z936,Z936⟩,(R u104 (R u102 Z2048 102) 104),Z3295,(R Z5776 u36 36)⟩⟩,⟨⟨⟨Z141,Z6154,Z141,Z141⟩,⟨Z1212,Z7507,Z1212,Z1212⟩,Z2554,(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6778,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u91 Z1426 91),Z2860,Z5038⟩,⟨⟨Z773,(R (R Z6953 u70 70) u110 110),Z773,Z773⟩,(R u91 Z1598 91),(R u57 Z3106 57),(R Z5472 u36 36)⟩,⟨⟨Z1008,Z7124,Z1008,Z1008⟩,(R u44 Z2175 44),Z3568,(R Z5799 u42 42)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6340 u118 118),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1251 u72 72),Z7634,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2644,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6853 u118 118),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1502,(R u121 Z2931 121),(R Z5152 u36 36)⟩,⟨⟨Z819,(R Z6988 u70 70),Z819,Z819⟩,Z1650,(R (R Z3208 u110 110) u118 118),(R Z5617 u42 42)⟩,⟨⟨Z1033,Z7296,Z1033,Z1033⟩,(R u37 Z2284 37),Z3860,Z5872⟩⟩,⟨⟨⟨Z406,(R Z6596 u119 119),Z406,Z406⟩,⟨(R Z1354 u74 74),Z7681,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2682,(R (R (R Z4870 u8 8) u42 42) u72 72)⟩,⟨⟨Z686,(R Z6890 u70 70),Z686,Z686⟩,Z1527,(R u57 Z2947 57),Z5321⟩,⟨⟨Z910,(R (R Z7028 u70 70) u118 118),Z910,Z910⟩,(R (R Z1814 u97 97) u103 103),Z3268,Z5748⟩,⟨⟨Z1106,(R Z7390 u119 119),Z1106,Z1106⟩,Z2392,(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z6029 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z6084 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1175 85),(R Z7458 u118 118),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u44 Z2454 44),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z565,(R (R Z6725 u70 70) u110 110),Z565,Z565⟩,⟨(R u27 Z1396 27),(R Z7836 u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2774 u38 38) u182 182),(R Z4927 u36 36)⟩,⟨⟨Z754,(R Z6934 u70 70),Z754,Z754⟩,(R u27 Z1570 27),Z3052,Z5437⟩,⟨⟨(R u91 Z971 91),(R Z7089 u110 110),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u104 (R (R Z2062 u72 72) u103 103) 104),Z3302,(R Z5784 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z6252,(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R (R Z1224 u8 8) u152 152),(R Z7519 u118 118),(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,(R (R Z2588 u98 98) u118 118),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z621,Z6795,Z621,Z621⟩,(R u91 Z1430 91),Z2866,Z5055⟩,⟨⟨Z790,(R Z6958 u70 70),Z790,Z790⟩,Z1628,(R u121 Z3144 121),Z5496⟩,⟨⟨Z1018,(R (R Z7160 u110 110) u118 118),Z1018,Z1018⟩,(R Z2219 u108 108),Z3579,(R Z5812 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z6358,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7655,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2649,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z674,(R (R Z6872 u110 110) u119 119),Z674,Z674⟩,Z1506,(R u121 Z2935 121),Z5175⟩,⟨⟨Z826,(R (R Z7003 u70 70) u110 110),Z826,Z826⟩,Z1654,Z3219,(R Z5677 u42 42)⟩,⟨⟨Z1038,Z7334,Z1038,Z1038⟩,Z2333,Z3875,(R Z5956 u70 70)⟩⟩,⟨⟨⟨(R Z455 u74 74),(R (R Z6664 u110 110) u118 118),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1378 91),(R Z7719 u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2688,(R (R (R Z4875 u8 8) u42 42) u72 72)⟩,⟨⟨(R u10 Z690 10),(R Z6897 u70 70),(R u10 Z690 10),(R u10 Z690 10)⟩,Z1538,(R u121 Z2974 121),Z5366⟩,⟨⟨Z920,(R (R Z7032 u70 70) u119 119),Z920,Z920⟩,Z1854,Z3273,(R (R Z5755 u36 36) u42 42)⟩,⟨⟨Z1110,(R Z7405 u110 110),Z1110,Z1110⟩,(R Z2406 u175 175),(R (R Z4747 u8 8) u72 72),(R Z6038 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6044 u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1115,Z7425,Z1115,Z1115⟩,(R (R Z2432 u103 103) u109 109),(R (R (R Z4759 u8 8) u42 42) u72 72)⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z6690 u118 118),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1383 91),(R (R Z7784 u110 110) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2695,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R Z6918 u70 70),(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,Z1546,(R u121 Z2979 121),(R Z5377 u36 36)⟩,⟨⟨Z929,(R Z7062 u110 110),Z929,Z929⟩,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z3278,(R (R Z5760 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6094 u70 70) u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1186 85),(R Z7480 u118 118),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R (R Z2484 u108 108) u110 110),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),(R Z6730 u70 70),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1403 27),(R (R Z7846 u118 118) u119 119),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2817,(R Z5014 u36 36)⟩,⟨⟨Z760,(R Z6942 u70 70),Z760,Z760⟩,(R u91 Z1585 91),Z3093,Z5452⟩,⟨⟨(R u91 Z982 91),Z7094,(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3315,(R Z5789 u42 42)⟩⟩,⟨⟨⟨Z181,Z6294,Z181,Z181⟩,⟨Z1234,(R (R Z7554 u110 110) u118 118),Z1234,Z1234⟩,(R (R Z2593 u98 98) u118 118),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨Z645,(R Z6823 u110 110),Z645,Z645⟩,(R u85 Z1475 85),(R u104 Z2902 104),Z5091⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z6978 u70 70),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,Z1642,Z3178,Z5505⟩,⟨⟨Z1026,(R Z7165 u119 119),Z1026,Z1026⟩,(R u44 Z2233 44),Z3615,Z5834⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u135 135),Z6474,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7674 u110 110),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2665,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨Z679,(R Z6879 u119 119),Z679,Z679⟩,Z1512,(R u121 Z2940 121),Z5190⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7008 u70 70),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1765,Z3260,(R Z5714 u36 36)⟩,⟨⟨(R u85 Z1079 85),(R Z7347 u110 110),(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R (R Z2353 u38 38) u174 174),(R (R Z4553 u36 36) u42 42),Z6016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6066 u70 70),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,(R Z7431 u118 118),Z1132,Z1132⟩,Z2438,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R Z6713 u70 70),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),Z7793,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u37 Z2703 37),(R (R Z4892 u8 8) u72 72)⟩,⟨⟨Z733,(R (R Z6926 u70 70) u110 110),Z733,Z733⟩,Z1550,(R u57 (R u27 Z3003 27) 57),(R Z5383 u42 42)⟩,⟨⟨Z933,Z7067,Z933,Z933⟩,(R u37 Z1972 37),Z3282,(R Z5772 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6114,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,Z7501,Z1202,Z1202⟩,(R (R Z2537 u97 97) u117 117),(R (R (R Z4804 u8 8) u42 42) u72 72)⟩,⟨⟨(R Z612 u74 74),(R Z6773 u110 110),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u91 Z1423 91),(R Z2830 u183 183),(R Z5023 u42 42)⟩,⟨⟨Z766,(R Z6947 u70 70),Z766,Z766⟩,(R u91 Z1592 91),(R Z3101 u108 108),Z5462⟩,⟨⟨Z1002,(R Z7116 u119 119),Z1002,Z1002⟩,(R (R (R (R Z2169 u74 74) u98 98) u108 108) u110 110),Z3512,(R Z5795 u42 42)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6316,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1248 u72 72),Z7560,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2623,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6827 u119 119),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1496,(R (R Z2907 u118 118) u119 119),Z5116⟩,⟨⟨Z813,(R Z6983 u70 70),Z813,Z813⟩,Z1647,Z3197,Z5602⟩,⟨⟨Z1030,(R Z7172 u119 119),Z1030,Z1030⟩,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z3835,Z5869⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z6516,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1344,Z7678,Z1344,Z1344⟩,Z2677,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z683 10),(R Z6886 u70 70),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1516,(R u121 Z2944 121),(R (R Z5268 u36 36) u42 42)⟩,⟨⟨Z898,(R (R (R Z7025 u70 70) u110 110) u119 119),Z898,Z898⟩,Z1799,Z3265,(R Z5723 u42 42)⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z7386 u110 110) u119 119),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,Z2386,(R (R Z4736 u8 8) u72 72),(R Z6020 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z6079 u70 70) u110 110),Z88,Z88⟩,⟨Z1167,Z7440,Z1167,Z1167⟩,(R u44 Z2447 44),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R Z6719 u70 70),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),(R Z7833 u110 110),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2762,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z747,(R (R Z6930 u70 70) u119 119),Z747,Z747⟩,(R u27 Z1554 27),(R u121 (R u91 Z3038 91) 121),Z5411⟩,⟨⟨(R u27 Z941 27),(R Z7079 u118 118),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u104 (R u102 Z2049 102) 104),Z3297,(R Z5777 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z6156,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1214,(R Z7509 u118 118),Z1214,Z1214⟩,(R u34 Z2557 34),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R Z616 u108 108),(R Z6787 u110 110),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u91 Z1427 91),Z2861,Z5039⟩,⟨⟨Z776,(R Z6954 u70 70),Z776,Z776⟩,Z1606,(R u57 Z3112 57),Z5489⟩,⟨⟨Z1011,(R Z7126 u119 119),Z1011,Z1011⟩,Z2207,Z3572,(R Z5800 u42 42)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6344 u119 119),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1252 u72 72),(R Z7637 u110 110),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R Z2645 u119 119),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z671,(R Z6869 u110 110),Z671,Z671⟩,Z1503,(R u121 Z2932 121),(R Z5154 u36 36)⟩,⟨⟨Z822,(R (R Z6989 u70 70) u118 118),Z822,Z822⟩,Z1651,(R (R Z3209 u110 110) u118 118),Z5641⟩,⟨⟨Z1034,(R Z7301 u110 110),Z1034,Z1034⟩,(R u37 Z2285 37),Z3861,(R Z5953 u70 70)⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z6600,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1356 u74 74),(R Z7682 u118 118),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2683,(R (R (R Z4872 u8 8) u42 42) u72 72)⟩,⟨⟨Z687,(R Z6892 u70 70),Z687,Z687⟩,Z1529,(R u57 Z2948 57),Z5324⟩,⟨⟨Z911,(R (R Z7029 u70 70) u119 119),Z911,Z911⟩,(R (R Z1817 u97 97) u103 103),Z3269,Z5750⟩,⟨⟨Z1107,Z7399,Z1107,Z1107⟩,Z2401,(R (R (R Z4742 u8 8) u42 42) u72 72),(R Z6030 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z6086 u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1176 85),Z7460,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u104 Z2469 104),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u10 Z567 10),(R Z6726 u70 70),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1398 27),(R (R Z7837 u110 110) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2776 u38 38) u182 182),Z4988⟩,⟨⟨Z755,(R Z6935 u70 70),Z755,Z755⟩,(R u27 Z1571 27),(R u44 Z3066 44),Z5440⟩,⟨⟨(R u91 Z973 91),Z7090,(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R (R Z2086 u33 33) u42 42) u169 169),Z3304,(R Z5785 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z6270 u110 110),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1228,(R Z7520 u119 119),Z1228,Z1228⟩,(R Z2589 u118 118),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z622,(R Z6800 u110 110),Z622,Z622⟩,Z1447,Z2868,Z5056⟩,⟨⟨Z793,(R Z6971 u70 70),Z793,Z793⟩,Z1629,Z3158,Z5497⟩,⟨⟨Z1019,(R (R Z7161 u110 110) u119 119),Z1019,Z1019⟩,(R Z2220 u108 108),Z3589,(R Z5813 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R Z6390 u118 118),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7656,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2651,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z675,Z6874,Z675,Z675⟩,Z1507,(R u121 Z2936 121),Z5176⟩,⟨⟨(R Z827 u72 72),(R Z7004 u70 70),(R Z827 u72 72),(R Z827 u72 72)⟩,Z1655,Z3233,Z5696⟩,⟨⟨Z1039,(R Z7337 u110 110),Z1039,Z1039⟩,Z2339,Z3879,Z5974⟩⟩,⟨⟨⟨(R u10 Z471 10),(R (R Z6668 u110 110) u119 119),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1379 91),(R (R Z7720 u110 110) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2689,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z691,(R (R Z6898 u70 70) u118 118),Z691,Z691⟩,Z1539,(R u121 Z2975 121),Z5370⟩,⟨⟨Z921,(R Z7033 u70 70),Z921,Z921⟩,(R u104 Z1863 104),Z3274,(R (R Z5756 u36 36) u42 42)⟩,⟨⟨Z1111,Z7407,Z1111,Z1111⟩,(R Z2408 u175 175),(R (R Z4748 u8 8) u72 72),(R Z6040 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16970 ok16970)
