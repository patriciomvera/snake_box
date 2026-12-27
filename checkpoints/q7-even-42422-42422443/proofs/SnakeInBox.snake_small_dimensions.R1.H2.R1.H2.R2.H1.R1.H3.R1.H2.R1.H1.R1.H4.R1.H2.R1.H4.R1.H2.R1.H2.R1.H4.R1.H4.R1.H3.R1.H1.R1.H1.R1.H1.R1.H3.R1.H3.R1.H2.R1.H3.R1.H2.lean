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
private def s39164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 8560009910810986151962) (lf 57349)) (node (lf 10699552943005363372067) (lf 105564659515436) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4362592303) (lf 8265006138411358617658) (lf 4362592303) (lf 4362592303)) (node (lf 9003056068993060733092) (lf 1071977669606621276) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 110512261111941) (lf 3277149) (lf 7231916398394055458848) (lf 110512261111941)) (node (lf 128104447385737) (lf 7084252369413516525592) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430052487) (lf 1112485874110955528) (lf 14430052487) (lf 14430052487)) (node (lf 69826438291503) (lf 8191093033839028895752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893319) (lf 14362435670) (lf 127555160834096) (lf 10268893319)) (node (lf 11879702697) (lf 1117002669220626460) (lf 11879702697) (lf 11879702697)) (node (lf 6510272537) (lf 999877190588547086) (lf 6510272537) (lf 6510272537)) (node (lf 16443416757) (lf 8707556834106585333772) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832345229) (lf 1135030260728823904) (lf 8707863109667572662340) (lf 14832345229)) (node (lf 16711622809) (lf 9150593959243499175976) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 990882084149420068) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358756543) (lf 9445804899425009385484) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204359) (lf 3309861) (lf 130852219371546) (lf 1204359)) (node (lf 125905424130211) (lf 139649654702126) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819226783) (lf 1135030264822464608) (lf 12819226783) (lf 12819226783)) (node (lf 1621353597059760168) (lf 5682227753418909384712) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1206980094170578948) (lf 3178861) (lf 8191345248612301635616) (lf 1206980094170578948)) (node (lf 59926672416781) (lf 7896161310237346398232) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012041) (lf 1044909888327450632) (lf 15638012041) (lf 15638012041)) (node (lf 16040960177) (lf 8560081958509419560968) (lf 16040960177) (lf 16040960177))) (node (node (lf 12416458905) (lf 109961632899100) (lf 140750642741316) (lf 12416458905)) (node (lf 1482805) (lf 9298185919634883772444) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 12013748250) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 6936714439023520940044) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357582479) (lf 123155503644696) (lf 8707908159957497610334) (lf 88521357582479)) (node (lf 68723839311931) (lf 9371756731943835041836) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313249) (lf 13154803780) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889394241) (lf 8707583856803861233678) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 8707745992987516633114) (lf 13221568645)) (node (lf 3154452519) (lf 125357211287616) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 9298185957018279116896) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835670185) (lf 6936615357632695353352) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95668115988618) (lf 3473779) (lf 122056797306916) (lf 95668115988618)) (node (lf 1062946280693858444) (lf 8486258964412544385052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 1112479277309526028) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 8707854069482969071624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6862900449933387776138) (lf 109962437615656) (lf 7231970450385677025328) (lf 6862900449933387776138)) (node (lf 1564857) (lf 8264916056523206393896) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 738678307805233184) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732019293) (lf 7231916387398939181068) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627843072142) (lf 136349911810076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570745373) (lf 8486457131592242069548) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369789603) (lf 17181335680) (lf 15369789603) (lf 15369789603)) (node (lf 17249050849) (lf 127552879132686) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 6936714450018637217824) (lf 10134610055)) (node (lf 57727649128485) (lf 139652339056726) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602263833815416992) (lf 1112466082901360648) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639370194860933164) (lf 8781343808202534502408) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12147957893) (lf 3211649) (lf 8707745998485074772004) (lf 12147957893)) (node (lf 1071961176731410598) (lf 7084360458003596869660) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832804051) (lf 1153019920293822476) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 6493893502061884063756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478164998020239958042) (lf 963875882702389312) (lf 8781713125362212110384) (lf 10478164998020239958042)) (node (lf 3825639449) (lf 9150449844055423057960) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 1044923081459916832) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 8781532961585907662860) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521357631641) (lf 94569274638376) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472885) (lf 9298276000423524368428) (lf 139101174472885) (lf 139101174472885)) (node (lf 107598678058756990325784612) (lf 1112516663926652988) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227913) (lf 8707745986390446866446) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286727) (lf 3522845) (lf 6936714446720102334490) (lf 286727)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 8486457139288823463994) (lf 4228341791) (lf 4228341791)) (node (lf 13208400238713586335782) (lf 1062971565098647603) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 900812293645844612) (lf 3211615) (lf 8707655924293503942688) (lf 900812293645844612)) (node (lf 6789194545579406164104) (lf 8412471985918548705304) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14362935430) (lf 882780298319126536) (lf 14362935430) (lf 14362935430)) (node (lf 13503584176538449985582) (lf 96766150443016) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10671546503) (lf 16912572540) (lf 107764756545596) (lf 10671546503)) (node (lf 12953460909) (lf 9150539909450900865052) (lf 12953460909) (lf 12953460909)) (node (lf 8120868889) (lf 1112516660839645198) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 87970325725196) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 1135043453861691459) (lf 9445777908613570691140) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 9298185926231953539112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621479582) (lf 1062939679261089828) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881521099733975230) (lf 6936669404126758780942) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3178801) (lf 8191147086930162090010) (lf 1335443)) (node (lf 125905692598437) (lf 138550545711156) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356260897) (lf 1117019164847833190) (lf 35738356260897) (lf 35738356260897)) (node (lf 128108608659625) (lf 6493884492663606050824) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 774704907278172292) (lf 3309933) (lf 9445723845626832846880) (lf 774704907278172292)) (node (lf 59927477723149) (lf 9150548914451132366872) (lf 59927477723149) (lf 59927477723149)) (node (lf 876611) (lf 1071955126732570632) (lf 876611) (lf 876611)) (node (lf 1958065) (lf 8117414143935113560072) (lf 1958065) (lf 1958065))) (node (node (lf 1269787) (lf 1035913685531148316) (lf 130856648556636) (lf 1269787)) (node (lf 11363716797751741530148) (lf 9372062967922403770396) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 1112492472388780058) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 8560027917512914272268) (lf 17114833147) (lf 17114833147))) (node (node (lf 122608365609119) (lf 86871887822876) (lf 9445795937305731367006) (lf 122608365609119)) (node (lf 33539064438813) (lf 9150422824656682041388) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212065) (lf 14898937907) (lf 123710025212065) (lf 123710025212065)) (node (lf 14167680482238152835136) (lf 6493992582353198022670) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1351813) (lf 3522875) (lf 8560280126788628873242) (lf 1351813)) (node (lf 11342766215) (lf 14228717652) (lf 11342766215) (lf 11342766215)) (node (lf 106115557105825) (lf 9372081019704308629600) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449960547) (lf 8559928836122088685576) (lf 7449960547) (lf 7449960547))) (node (node (lf 1269907) (lf 3187075) (lf 7231916400593078714404) (lf 1269907)) (node (lf 1433647) (lf 6641602571436743295004) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 846775145632071692) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 8707863076682223829000) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 1116985075893731368) (lf 8560172052492199690288) (lf 8043618172539877081226)) (node (lf 1564851) (lf 9371720700947792756776) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 10738393120) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366109) (lf 8707655913298387664908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 53328528793629) (lf 94568603549726) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714830349899516968988) (lf 9371909854331165917228) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1053968771944571042) (lf 1112510066051481648) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141303956119745) (lf 7231916388498450808846) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1368199) (lf 3195211) (lf 8560027928508030550048) (lf 1368199)) (node (lf 57727649128457) (lf 139653010145376) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 693629117391912968) (lf 1613893) (lf 1613893)) (node (lf 15906726117) (lf 6493974564656153624584) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295474309) (lf 10201686040) (lf 8707854084876131860516) (lf 14295474309)) (node (lf 1450033) (lf 7822257242551085383708) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 1112477078420455438) (lf 16443482325) (lf 16443482325)) (node (lf 8389566549) (lf 8559928838321111941132) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361549) (lf 1144019867797536832) (lf 9445615774628938547260) (lf 10537361549)) (node (lf 8120705081) (lf 1026930677478359080) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451359) (lf 11006271524) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345131228) (lf 8707854071681992327180) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123708011454623) (lf 105564391079976) (lf 123708011454623) (lf 123708011454623)) (node (lf 103915996946589) (lf 1026930677881012270) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 990899676335603763) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178765) (lf 8781641049076476379150) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3244321) (lf 8781388854094412939290) (lf 548883)) (node (lf 55528894308389) (lf 139649520484396) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341855) (lf 9298185936127558189114) (lf 8523341855) (lf 8523341855)) (node (lf 16040911075) (lf 1062977067421630568) (lf 16040911075) (lf 16040911075))) (node (node (lf 106507) (lf 3514795) (lf 8707709967489032486944) (lf 106507)) (node (lf 8560118009301034123400) (lf 7084324427007554584600) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15638012101) (lf 990866690986631176) (lf 15638012101) (lf 15638012101)) (node (lf 16040943791) (lf 122054918258696) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143619768329) (lf 864774700667502616) (lf 129754989428796) (lf 18143619768329)) (node (lf 434227) (lf 9371909845535072895004) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 1112518859862933518) (lf 6376104027) (lf 6376104027)) (node (lf 2023639) (lf 8117288045344570212364) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915343) (lf 86871619387416) (lf 8560289170271767347292) (lf 52228882915343)) (node (lf 1126004373065261234) (lf 9372062974519473537064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338141) (lf 1112519960850972708) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841401) (lf 8707556835206096961550) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483101701) (lf 3326257) (lf 7231970438291049119770) (lf 2483101701)) (node (lf 125906229502117) (lf 123157785346106) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567457) (lf 9150548947436481200212) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835915977) (lf 8190984947447971807240) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3260783) (lf 8781695102167609573408) (lf 1171471)) (node (lf 103915728511117) (lf 8412426952121298173980) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794187) (lf 806222408020246540) (lf 1794187) (lf 1794187)) (node (lf 2105581) (lf 8117450172732132589576) (lf 2105581) (lf 2105581))) (node (node (lf 85232590831888008332066826) (lf 864777999202385950) (lf 130856782774366) (lf 85232590831888008332066826)) (node (lf 12685058213) (lf 8264916051025648255006) (lf 12685058213) (lf 12685058213)) (node (lf 68725987057755) (lf 999883785980239898) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114816747) (lf 103363488743436) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606218076303) (lf 102265050841116) (lf 9445804952201567518828) (lf 122606218076303)) (node (lf 35738221977629) (lf 8265006130714777223212) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 15570231400) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 8707601871202370748430) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 8781650062872800903194) (lf 1006706695)) (node (lf 11745419399) (lf 16644636792) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 9298276031209849946212) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846266603) (lf 6051225685288554807304) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537345171) (lf 3416479) (lf 8781442902787499622436) (lf 10537345171)) (node (lf 61027123601455) (lf 7822194192156302082076) (lf 61027123601455) (lf 61027123601455)) (node (lf 1744981) (lf 1112510063635562508) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 8781695088973470040072) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521691) (lf 1008900883859898412) (lf 8560280138883256778800) (lf 51129505521691)) (node (lf 1564823) (lf 8412499016312405999656) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 846764694902824992) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180253) (lf 8117414146134136815628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 53328528777241) (lf 105563719991326) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472891) (lf 9298167914032467279916) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162520101) (lf 1112518862144634928) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227907) (lf 8707655914397899292686) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188972292462395396) (lf 3342667) (lf 103364830920736) (lf 1188972292462395396)) (node (lf 92919941079177) (lf 139653278580836) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910645915652) (lf 806234502379896840) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639725) (lf 8560009900915381501960) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519273106) (lf 11543863340) (lf 8781695104366632828964) (lf 954862087519273106)) (node (lf 35737416605737) (lf 9150422815860589019164) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038163) (lf 9530433550) (lf 14967038163) (lf 14967038163)) (node (lf 16712114405) (lf 6051225687487578062860) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730843) (lf 138551887888451) (lf 8707863105269526151228) (lf 121508719730843)) (node (lf 12416622761) (lf 1144024267790204968) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186910) (lf 792723702357032996) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9445872510601273245884) (lf 8707863078881247084556) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 864779649745649816) (lf 125355600674856) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084401006900703232156) (lf 9150611976940543574062) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108474179749) (lf 1044942877702815812) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293453) (lf 8707908115977032499214) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3391779) (lf 120956614574106) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 123156980039726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 9371954901322555981888) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 1112519965682810988) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171595) (lf 3408231) (lf 8560172043696106668064) (lf 1171595)) (node (lf 26941055082509) (lf 9150359763266782461976) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012041) (lf 999873892053663752) (lf 15638012041) (lf 15638012041)) (node (lf 140203773485231) (lf 140746616209416) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805780631) (lf 1134990678310223896) (lf 122058944790596) (lf 10805780631)) (node (lf 1482931) (lf 9298167905236374257692) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 1152999578523328526) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 8781370831999322030092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521357615255) (lf 102264782405656) (lf 8781695135152958406748) (lf 88521357615255)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 16577331248) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808577) (lf 7231844330904412749838) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630814725) (lf 3473717) (lf 8781496940485470027802) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 13423345728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268288241696) (lf 9298185950421209350228) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835899593) (lf 9445363544462503018504) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105864873598986) (lf 3482023) (lf 96768029491236) (lf 9961593105864873598986)) (node (lf 130303739076749) (lf 900812294920142876) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 806232303625043980) (lf 6375989263) (lf 6375989263)) (node (lf 17248886961) (lf 8781532959386884407304) (lf 17248886961) (lf 17248886961))) (node (node (lf 87421711769747) (lf 1134993976845107230) (lf 140753058660456) (lf 87421711769747)) (node (lf 466983) (lf 8412670147600688250910) (lf 466983) (lf 466983)) (node (lf 68725987057693) (lf 1071941381091909658) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 127552744914956) (lf 16846119099) (lf 16846119099))) (node (node (lf 7010483411371519295630) (lf 117658213859356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311901) (lf 9371810775139363586092) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 15972810803) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249067201) (lf 103363622961166) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9445795899922336022554) (lf 9597689991)) (node (lf 1384489) (lf 125358553464916) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545776) (lf 135798813253640) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1941613) (lf 7231817306008113594376) (lf 1941613) (lf 1941613))) (node (node (lf 14295474323) (lf 3383707) (lf 8707709969688055742500) (lf 14295474323)) (node (lf 105015240155279) (lf 9150359765465805717532) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241820741) (lf 1062947927746248716) (lf 6241820741) (lf 6241820741)) (node (lf 2056371) (lf 9445804897225986129928) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477261) (lf 109962840858670) (lf 8707863098672456384560) (lf 33537319477261)) (node (lf 2023575) (lf 7822257249148155150376) (lf 2023575) (lf 2023575)) (node (lf 1008927827197329564) (lf 1112496870838009888) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719037) (lf 8117450174931155845132) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10625756950164884652056) (lf 123155906297886) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 9298185928430976794668) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745918533) (lf 990895278289027123) (lf 64328745918533) (lf 64328745918533)) (node (lf 3547567) (lf 8781496933888400261134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325703) (lf 3342681) (lf 127554087092256) (lf 92919001325703)) (node (lf 101716705222821) (lf 139654620758136) (lf 101716705222821) (lf 101716705222821)) (node (lf 125357748953220) (lf 12013600776) (lf 125357748953220) (lf 125357748953220)) (node (lf 1135037413930598572) (lf 6493992579054663139336) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2080579607) (lf 12483387450) (lf 103365904662576) (lf 2080579607)) (node (lf 1369129474381430824) (lf 9150449837458353291292) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6510272597) (lf 882803942785318926) (lf 6510272597) (lf 6510272597)) (node (lf 16980549845) (lf 7231817308207136849932) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914654638221) (lf 1008923973604081750) (lf 8707854102468317904964) (lf 103914654638221)) (node (lf 12953526425) (lf 9150539916047970631720) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 882795691481915428) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711704186634747966) (lf 8781695091172493295628) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1008911880453079192) (lf 139649252048936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298010295745849426076) (lf 8265006135112823734324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705543946405) (lf 1112518863486812228) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244303) (lf 6051252716781923729434) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 8707583863400931000346) (lf 155653)) (node (lf 11208532131) (lf 13423181868) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 9298023806540972556346) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 1071977665580089436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 110512261243017) (lf 3293533) (lf 8117360113933724549152) (lf 110512261243017)) (node (lf 101716705222793) (lf 900805697581842456) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794311) (lf 846751500763291656) (lf 15503794311) (lf 15503794311)) (node (lf 13503584176538450182222) (lf 8707601867903835865096) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429659287) (lf 15033524320) (lf 129754184122416) (lf 14429659287)) (node (lf 12953460911) (lf 1135017067730141212) (lf 12953460911) (lf 12953460911)) (node (lf 8120885273) (lf 1044913185855266830) (lf 8120885273) (lf 8120885273)) (node (lf 991351) (lf 8781343810401557757964) (lf 991351) (lf 991351))) (node (node (lf 14832607389) (lf 1135030259721961539) (lf 8781650085962545086532) (lf 14832607389)) (node (lf 9150449853405299277976) (lf 9298167911833444024360) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 990890335318802468) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 6051225688587089690638) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335431) (lf 3326245) (lf 140747824168986) (lf 1335431)) (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 1144037464077221984) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598311464) (lf 5903588682303826657288) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1206988890263601156) (lf 3195245) (lf 8560280130087163756576) (lf 1206988890263601156)) (node (lf 33538124849165) (lf 8265096191712208519192) (lf 33538124849165) (lf 33538124849165)) (node (lf 745551) (lf 1112516660436992008) (lf 745551) (lf 745551)) (node (lf 1958121) (lf 8707655911099364409352) (lf 1958121) (lf 1958121))) (node (node (lf 12416393353) (lf 109961632309276) (lf 122060555403356) (lf 12416393353)) (node (lf 11363464596172608782372) (lf 9150620974244193681436) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14967070931) (lf 16577151002) (lf 14967070931) (lf 14967070931)) (node (lf 8389615675) (lf 7231862344203410636812) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606352326807) (lf 136349643374616) (lf 8781695136252470034526) (lf 122606352326807)) (node (lf 33539064504365) (lf 7084387488397454164012) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838113) (lf 14764703795) (lf 8657838113) (lf 8657838113)) (node (lf 70926620958785) (lf 8781370833098833657870) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1155205) (lf 3473719) (lf 8781532969282489057306) (lf 1155205)) (node (lf 6912548903) (lf 136352327729216) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 9298194964217533874272) (lf 141300197744817) (lf 141300197744817)) (node (lf 9150634525732254580904) (lf 7231763262812585050120) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 783713206178758790) (lf 3252619) (lf 127554355527716) (lf 783713206178758790)) (node (lf 1062952877965025420) (lf 9150341751067296202780) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14430150867) (lf 12013633548) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 8781641045777941495816) (lf 2023669) (lf 2023669))) (node (node (lf 8043492070650799079562) (lf 954855485616750603) (lf 8707709976285125509168) (lf 8043492070650799079562)) (node (lf 1515687) (lf 8412490009113151242280) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 1112479278651703328) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 8117360102938608271372) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191210140077751713934) (lf 138548935098396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95507501207548606221221916) (lf 9150539918246993887276) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 846775148047990832) (lf 15772475619) (lf 15772475619)) (node (lf 17249050817) (lf 129751902421006) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7231862355198526914592) (lf 11208351879)) (node (lf 31338833158153) (lf 125359358771296) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 806222407751811080) (lf 565315) (lf 565315)) (node (lf 1639378441399517228) (lf 9445426594857286320136) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14295441541) (lf 3277185) (lf 8781532974780047196196) (lf 14295441541)) (node (lf 1071953480082833550) (lf 9297969746852769595420) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295916741) (lf 693632411363393550) (lf 14295916741) (lf 14295916741)) (node (lf 8389599349) (lf 6936615359831718608908) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805813403) (lf 1008911878976176192) (lf 8117450201319434911804) (lf 10805813403)) (node (lf 8120639541) (lf 9371810772940340330536) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 1044923082466983968) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 9445615748240659480588) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677910173) (lf 95668786282536) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557073053) (lf 9372062976718496792620) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108474425541) (lf 1071960072789655603) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260681) (lf 8781532962685419290638) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3440927) (lf 7231862351899992031258) (lf 548871)) (node (lf 55528088969251) (lf 125355869110316) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341883) (lf 9150539925943575281722) (lf 8523341883) (lf 8523341883)) (node (lf 15638257891) (lf 1112518865231642718) (lf 15638257891) (lf 15638257891))) (node (node (lf 7379454317793297612932) (lf 3277151) (lf 7231970441589584003104) (lf 7379454317793297612932)) (node (lf 8560118009301034123428) (lf 9150341748868272947224) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15436677254) (lf 882803942382665736) (lf 15436677254) (lf 15436677254)) (node (lf 13503584176538181550126) (lf 103363220307976) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429708439) (lf 17046790270) (lf 120958896275516) (lf 14429708439)) (node (lf 12953460905) (lf 9298113862040845713436) (lf 12953460905) (lf 12953460905)) (node (lf 8120967193) (lf 1062927584633184270) (lf 8120967193) (lf 8120967193)) (node (lf 2040055) (lf 6493974566855176880140) (lf 2040055) (lf 2040055))) (node (node (lf 18144022454287) (lf 1144050654123114616) (lf 8781713136357328388164) (lf 18144022454287)) (node (lf 105016045559963) (lf 9298194933431208296488) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621446814) (lf 1062947929356861476) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881518900173848766) (lf 7231817309306648477710) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 729663413244969092) (lf 3211569) (lf 8560081968405024210970) (lf 729663413244969092)) (node (lf 125906229469349) (lf 105565599039546) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356162593) (lf 1135043458961997944) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712016103) (lf 6936606350433440595976) (lf 16712016103) (lf 16712016103))) (node (node (lf 85771370446980) (lf 3342701) (lf 8560289137286418513952) (lf 85771370446980)) (node (lf 103915728511141) (lf 9150593950447406153752) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 1112519958971924488) (lf 876635) (lf 876635)) (node (lf 17248919785) (lf 8560136001704948105224) (lf 17248919785) (lf 17248919785))) (node (node (lf 32437673631771) (lf 1116978478823964700) (lf 140752253354076) (lf 32437673631771)) (node (lf 103916265447589) (lf 9372080982320913285148) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119067) (lf 1112496870435356698) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 8707601870102859120652) (lf 16980599019) (lf 16980599019))) (node (node (lf 87421577519247) (lf 92369446043676) (lf 9445804944504986124382) (lf 87421577519247)) (node (lf 68723570860077) (lf 9297996777246626889772) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821471) (lf 16577708126) (lf 17248821471) (lf 17248821471)) (node (lf 14167680481138641207360) (lf 6936714440123032567822) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1613957) (lf 3277117) (lf 8707854079378573721626) (lf 1613957)) (node (lf 15503532199) (lf 15034024032) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 9150621013826612281444) (lf 141300197728433) (lf 141300197728433)) (node (lf 8255299691) (lf 8707502788712033533960) (lf 8255299691) (lf 8255299691))) (node (node (lf 1728659) (lf 3219847) (lf 8117360116132747804708) (lf 1728659)) (node (lf 26941189316623) (lf 6862963500321660567580) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1112492471449255948) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 8781650052977196253192) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 810742500255236140) (lf 8707746005082144538672) (lf 1286173)) (node (lf 1466535) (lf 6641611585233067819048) (lf 1466535) (lf 1466535)) (node (lf 121510733455517) (lf 16577200160) (lf 121510733455517) (lf 121510733455517)) (node (lf 68726792364093) (lf 8781442889593360089100) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 35736342749209) (lf 95668115193886) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187765) (lf 8412724198492798189612) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 1044931877552939056) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 8117360104038119899150) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122313) (lf 3244363) (lf 8707601881097975398432) (lf 1122313)) (node (lf 57728185999369) (lf 126459138850916) (lf 57728185999369) (lf 57728185999369)) (node (lf 1459221260487139394) (lf 720650710592782344) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16980484331) (lf 6936696422425988169736) (lf 16980484331) (lf 16980484331))) (node (node (lf 14295670941) (lf 10470121500) (lf 8781641061171104284708) (lf 14295670941)) (node (lf 26941189365801) (lf 8264979100320919928860) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416773) (lf 806234502782550030) (lf 16443416773) (lf 16443416773)) (node (lf 8389566517) (lf 8707502790911056789516) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861595) (lf 123158725222496) (lf 8560280145480326545468) (lf 12684861595)) (node (lf 3825541145) (lf 1035937876733116456) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 12013830180) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131196) (lf 8781641047976964751372) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 106113677893785) (lf 13423149096) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971885) (lf 1035937877135769646) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132933) (lf 990899678147739716) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 8560289127390813863950) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3277089) (lf 96767358402586) (lf 548899)) (node (lf 55528894341157) (lf 105564793733166) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575611) (lf 9298194943326812946490) (lf 12953575611) (lf 12953575611)) (node (lf 16040911015) (lf 1071984262649856104) (lf 16040911015) (lf 16040911015))) (node (node (lf 122891) (lf 3375461) (lf 8781496943784004911136) (lf 122891)) (node (lf 8560118009301034107016) (lf 7822194189957278826520) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13490495625) (lf 990866692798906376) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 127552476479496) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910025) (lf 963853892469833752) (lf 130854501072956) (lf 1677910025)) (node (lf 483379) (lf 8412724189696705167388) (lf 483379) (lf 483379)) (node (lf 6241869907) (lf 1071955127135223822) (lf 6241869907) (lf 6241869907)) (node (lf 8658034793) (lf 8191075021639542636556) (lf 8658034793) (lf 8658034793))) (node (node (lf 52231030431759) (lf 92369177608216) (lf 8707863122861712195676) (lf 52231030431759)) (node (lf 9224227824150620029082) (lf 9372080988917983051816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 1153019921904435236) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 6051252710184853962766) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 8117414153830718210074) (lf 4630585349)) (node (lf 125906229436549) (lf 125356808634426) (lf 125906229436549) (lf 125906229436549)) (node (lf 35737953509409) (lf 8412724220483030745172) (lf 35737953509409) (lf 35737953509409)) (node (lf 16712016101) (lf 8559919828922833928200) (lf 16712016101) (lf 16712016101))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 9445777888822361391136) (lf 9961448981879698046982)) (node (lf 130304007577741) (lf 9371657643955939688476) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925259) (lf 806229005090111500) (lf 1925259) (lf 1925259)) (node (lf 17248919729) (lf 8191237149027105013768) (lf 17248919729) (lf 17248919729))) (node (node (lf 85232590957989897477251082) (lf 963857191004717086) (lf 140752387571806) (lf 85232590957989897477251082)) (node (lf 16443220149) (lf 9371720695450234617886) (lf 16443220149) (lf 16443220149)) (node (lf 68725718605853) (lf 1112511164086730778) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816731) (lf 107761535320076) (lf 17114816731) (lf 17114816731))) (node (node (lf 122608365592731) (lf 105563585773596) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311925) (lf 8412580083304722071596) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101304993) (lf 16577790056) (lf 15101304993) (lf 15101304993)) (node (lf 17249067257) (lf 8781388847497343172622) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 8707908122574102265882) (lf 1543577607)) (node (lf 15503581351) (lf 16913072252) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695649) (lf 9372063007504822370404) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040943843) (lf 84671522357256) (lf 16040943843) (lf 16040943843))) (node (node (lf 12147957907) (lf 3441021) (lf 7231970443788607258660) (lf 12147957907)) (node (lf 61026184060943) (lf 8264916049926136627228) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820755) (lf 1112511163147206668) (lf 6241820755) (lf 6241820755)) (node (lf 2023603) (lf 9445777875628221857800) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025421) (lf 1116987274916986924) (lf 8707854091473201627184) (lf 33537051025421)) (node (lf 2023615) (lf 9150368779262130241576) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 1112492472791433248) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180221) (lf 8560136003903971360780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 53330676293661) (lf 13423067166) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665325) (lf 9371954890327439704108) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971973) (lf 1071955129416925232) (lf 59930430971973) (lf 59930430971973)) (node (lf 3252619) (lf 8781442890692871716878) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098481635332) (lf 3211609) (lf 107762877497376) (lf 9740061028098481635332)) (node (lf 128104447402149) (lf 136354877866086) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377215173) (lf 738665113665699848) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980484325) (lf 8707583853505326350344) (lf 16980484325) (lf 16980484325))) (node (node (lf 954862087250788484) (lf 11678081070) (lf 8781713118765142343716) (lf 954862087250788484)) (node (lf 11215908654132681343016) (lf 9297996768450533867548) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134423) (lf 16577052686) (lf 14430134423) (lf 14430134423)) (node (lf 16712114389) (lf 84671790792716) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805813389) (lf 1008922874092453972) (lf 8781695117560772362300) (lf 10805813389)) (node (lf 12416622745) (lf 7896161319033439420456) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664121374) (lf 1112485875990003748) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 8781650055176219508748) (lf 2089087) (lf 2089087))) (node (node (lf 1008894837821505688) (lf 126455112319016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401697964) (lf 9371972905825460846638) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079493) (lf 1044942873676283972) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326221) (lf 8781695092272004923406) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3457315) (lf 122056126218266) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 126455514972206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 1026937276695609428) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 1153051258992459884) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1269899) (lf 3457383) (lf 8707745996286051516448) (lf 1269899)) (node (lf 59926672416805) (lf 9297933715856727310360) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012101) (lf 1112511162878771208) (lf 15638012101) (lf 15638012101)) (node (lf 140203773452463) (lf 7231916385199915925512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893321) (lf 756690508633669660) (lf 127556503011396) (lf 10268893321)) (node (lf 1532083) (lf 9371954881531346681884) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 720660606197432346) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 9445453618654073847820) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357615247) (lf 105563317338136) (lf 8781713149551467921500) (lf 88521357615247)) (node (lf 35738222026805) (lf 8264952087519248678956) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329633) (lf 12616958003) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023611969) (lf 8117288046444081840142) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 8117450182627737239578) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 116561118134336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421873) (lf 9298194957620464107604) (lf 106115691421873) (lf 106115691421873)) (node (lf 16712016073) (lf 6051171642093026263048) (lf 16712016073) (lf 16712016073))) (node (node (lf 96217938911367) (lf 3359091) (lf 103365099356196) (lf 96217938911367)) (node (lf 130304812884109) (lf 7822176177757792567324) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 720652914179440652) (lf 7449731087) (lf 7449731087)) (node (lf 1908913) (lf 9445615746041636225032) (lf 1908913) (lf 1908913))) (node (node (lf 102815008792731) (lf 1144001176099864606) (lf 130857722298476) (lf 102815008792731)) (node (lf 516135) (lf 9150539910550412492830) (lf 516135) (lf 516135)) (node (lf 68725718556701) (lf 1153006175592538138) (lf 68725718556701) (lf 68725718556701)) (node (lf 9372081034554964132026) (lf 129751768203276) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191075032088930599054) (lf 123155772080156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33538661785629) (lf 1035937877001551916) (lf 33538661785629) (lf 33538661785629)) (node (lf 6913040483) (lf 15973376110) (lf 6913040483) (lf 6913040483)) (node (lf 17249050873) (lf 107761669537806) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 9445804907121590779930) (lf 10134560903)) (node (lf 22542605918217) (lf 138552693194836) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545760) (lf 135800021213210) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68726792478821) (lf 8117261021547782684680) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10537345157) (lf 3408255) (lf 8781496945983028166692) (lf 10537345157)) (node (lf 131403519221903) (lf 9297933718055750565916) (lf 131403519221903) (lf 131403519221903)) (node (lf 7852499029) (lf 1112518859728715788) (lf 7852499029) (lf 7852499029)) (node (lf 1859795) (lf 5682236762817187397644) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521677) (lf 1116988374428614702) (lf 8781650074967428808752) (lf 51129505521677)) (node (lf 9076653869361316282518) (lf 9297996775047603634216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520860) (lf 990879885126164512) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 8191237151226128269324) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10625756967207516225564) (lf 136350046027806) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 9371972904725949218860) (lf 139100906021021) (lf 139100906021021)) (node (lf 64328745918501) (lf 1112510066856788028) (lf 64328745918501) (lf 64328745918501)) (node (lf 3383707) (lf 8117450176030667472910) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187370119) (lf 3178845) (lf 129753110380576) (lf 110511187370119)) (node (lf 97318121808009) (lf 139654889193596) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276696404100) (lf 9127780360) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1957999) (lf 6936714436824497684488) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 12886040640) (lf 107763951239216) (lf 2080563219)) (node (lf 1369129474381414440) (lf 9298023790048298139676) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120885333) (lf 882783600276701198) (lf 8120885333) (lf 8120885333)) (node (lf 16980549813) (lf 8117261023746805940236) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682637) (lf 1117010364661170262) (lf 8781641078763290329156) (lf 121506840682637)) (node (lf 16711688377) (lf 9298113868637915480104) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 882803944261713956) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 9445777877827245113356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1008911880453062808) (lf 95669054717996) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808193998979228) (lf 9298023803242437673012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041039229124) (lf 1071964475467087940) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260687) (lf 87971265249306) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 90170288537626) (lf 548869)) (node (lf 15235063971) (lf 116559775957036) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 1035937877941076026) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 1112519964609069148) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 756688309476966532) (lf 3342685) (lf 8191147090228696973344) (lf 756688309476966532)) (node (lf 128104984289417) (lf 7822176175558769311768) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503908999) (lf 846775145363636232) (lf 15503908999) (lf 15503908999)) (node (lf 13503584176538450182190) (lf 8781388844198808289288) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10671546515) (lf 15301959780) (lf 130853695766576) (lf 10671546515)) (node (lf 106114751766697) (lf 8412670146501176623132) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967253) (lf 1044933529370951694) (lf 8120967253) (lf 8120967253)) (node (lf 1040503) (lf 9445426597056309575692) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730829) (lf 1144037459983581280) (lf 8707908145663846449220) (lf 121508719730829)) (node (lf 1531963) (lf 9371954888128416448552) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 990882085961695268) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099734106334) (lf 84671925010446) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204363) (lf 3375401) (lf 7231916395095520575514) (lf 1204363)) (node (lf 125906229436579) (lf 105565196386356) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 1035953272043389028) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843598295080) (lf 6051162634893771505672) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1206988891270258698) (lf 3244397) (lf 8707854082677108604960) (lf 1206988891270258698)) (node (lf 59927477723173) (lf 9150539907251877609496) (lf 59927477723173) (lf 59927477723173)) (node (lf 876623) (lf 1062947927477813256) (lf 876623) (lf 876623)) (node (lf 16040927409) (lf 8781442887394336833544) (lf 16040927409) (lf 16040927409))) (node (node (lf 101715631349897) (lf 954848892238331932) (lf 127558113624156) (lf 101715631349897)) (node (lf 93091568025198314593337380) (lf 9298194926834138529820) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 792718200235491354) (lf 16846151899) (lf 16846151899)) (node (lf 8523833435) (lf 8117306059743079727116) (lf 8523833435) (lf 8523833435))) (node (node (lf 105014166282383) (lf 138548666662936) (lf 9445777922907221852254) (lf 105014166282383)) (node (lf 33539064504349) (lf 7822257251347178405932) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321437) (lf 14765416540) (lf 15101321437) (lf 15101321437)) (node (lf 14167680482238421467232) (lf 9445453619753585475598) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 9445615755937240875034) (lf 11074117765)) (node (lf 11342766243) (lf 138551351017536) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 9298276029010826690656) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 8117206978352254140424) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3408249) (lf 129753378816036) (lf 1204243)) (node (lf 1062952877763625100) (lf 9297915703657241051164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698586323) (lf 16577036300) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 9445723832432693313544) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 954855489308098600) (lf 8117450194722365145136) (lf 8043618172539944263818)) (node (lf 1515671) (lf 8486276985408123666472) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441811996) (lf 10737836064) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492541) (lf 8191147079233580695564) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1318945) (lf 139648446742556) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 9298113870836938735660) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504007331) (lf 1112496871911751728) (lf 15504007331) (lf 15504007331)) (node (lf 141304224555201) (lf 130851414065166) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1171591) (lf 3342661) (lf 8117306070738196004896) (lf 1171591)) (node (lf 57727112224777) (lf 136354475212896) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 1112467182413004808) (lf 680003) (lf 680003)) (node (lf 13429788191944845590572) (lf 6051252706886319079432) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295670937) (lf 3309953) (lf 9445615761434799013924) (lf 14295670937)) (node (lf 1071961176731410574) (lf 7084387479601361141788) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134705007206597) (lf 806232303759261710) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 7231763265011608305676) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914654638235) (lf 1116998270033264704) (lf 8560172059089269456956) (lf 103914654638235)) (node (lf 4362543145) (lf 954873083440300072) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 1153009474127421472) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664395965) (lf 8191345237617185357836) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123705863954589) (lf 98967321215016) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472877) (lf 9372080991117006307372) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681093) (lf 1071960077420576828) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293449) (lf 9445615749340171108366) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 8560027925209495666714) (lf 155659)) (node (lf 29140078370853) (lf 136350985551916) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 8486511182484352008250) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 1071978769118249054) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294652502150) (lf 3318163) (lf 8117414157129253093408) (lf 900812294652502150)) (node (lf 8560081976655523119240) (lf 6641602569237720039448) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15436791942) (lf 882780301741817864) (lf 15436791942) (lf 15436791942)) (node (lf 16040943847) (lf 107761266884616) (lf 16040943847) (lf 16040943847))) (node (node (lf 14429642887) (lf 711652313336627224) (lf 122058407919676) (lf 14429642887)) (node (lf 864788446912544936) (lf 8265105201110486532124) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549291054145634328) (lf 1062947927880466446) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2089207) (lf 6936696424625011425292) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165851) (lf 1144050653250650179) (lf 9445795923012080205892) (lf 52229017165851)) (node (lf 138001394393243) (lf 9371981909726180720680) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144036915530088606) (lf 1112518861339328548) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9408965512754617893054) (lf 8191048001141289992206) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3244337) (lf 8707655920994969059354) (lf 1089541)) (node (lf 125905424130181) (lf 13423296570) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221944865) (lf 1144050658216755320) (lf 35738221944865) (lf 35738221944865)) (node (lf 15638257865) (lf 7231754255613330292744) (lf 15638257865) (lf 15638257865))) (node (node (lf 94567463469188) (lf 3162479) (lf 8707863089876363362336) (lf 94567463469188)) (node (lf 97318390243469) (lf 7895918118056491204636) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328519692063621130) (lf 1153019920025387016) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1941737) (lf 8707709954294892953608) (lf 1941737) (lf 1941737))) (node (node (lf 50029859676187) (lf 1134992877333479452) (lf 127558247841886) (lf 50029859676187)) (node (lf 12685090997) (lf 7822176178857304195102) (lf 12685090997) (lf 12685090997)) (node (lf 9224371956933029675162) (lf 990876586591281178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 9445471633052583362572) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218076311) (lf 94568469331996) (lf 8781713156148537688168) (lf 122606218076311)) (node (lf 68723570860061) (lf 900825490133614636) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321377) (lf 15570108467) (lf 15101321377) (lf 15101321377)) (node (lf 17249067261) (lf 7231862345302922264590) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13221798021) (lf 3309885) (lf 8781641055673546145818) (lf 13221798021)) (node (lf 11745419427) (lf 15302459492) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728417) (lf 9298194966416557129828) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040960235) (lf 8781289765007005958152) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403111059) (lf 3375485) (lf 8191147092427720228900) (lf 10403111059)) (node (lf 61026184060967) (lf 7084324429206577840156) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698569875) (lf 882803942651101196) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 9445732839631948070920) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236557) (lf 837764098019508268) (lf 8781532981377116962864) (lf 18143888236557)) (node (lf 1466519) (lf 900815594260381736) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 792721498770374688) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 9445525676248111906828) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53328528793625) (lf 98966650126366) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187757) (lf 8486511174787770613804) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930430972003) (lf 1044931878560006192) (lf 59930430972003) (lf 59930430972003)) (node (lf 9482770506747171569856) (lf 8191147080333092323342) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9740061028098481635332) (lf 3260747) (lf 9445471644047699640352) (lf 9740061028098481635332)) (node (lf 89464347826477860678582308) (lf 136354743648356) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1459212463387459588) (lf 720650715156185096) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906726061) (lf 7231844327605877866504) (lf 15906726061) (lf 15906726061))) (node (node (lf 810733705035399300) (lf 10469531676) (lf 8560289139485441769508) (lf 810733705035399300)) (node (lf 35737416622125) (lf 8412553052910864777244) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364932) (lf 9529876494) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564533) (lf 9445372553860781031436) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345243) (lf 136352864755832) (lf 8707854098070271393852) (lf 14832345243)) (node (lf 8120639529) (lf 1117002670025932840) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 792723697793630244) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345000124) (lf 9445723834631716569100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123708011454621) (lf 116559507521576) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905971869) (lf 1117002670428586030) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132901) (lf 1112510067393658948) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244301) (lf 8707863079980758712334) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 103364428267546) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 13423198254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394278) (lf 1153049059969204328) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 221195) (lf 3457381) (lf 8117450185926272122912) (lf 221195)) (node (lf 1417261) (lf 8264916047727113371672) (lf 1417261) (lf 1417261)) (node (lf 1908937) (lf 999873890375589896) (lf 1908937) (lf 1908937)) (node (lf 17114718383) (lf 129751499767816) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797321) (lf 1008889888743620632) (lf 140750105870396) (lf 2214797321)) (node (lf 417827) (lf 8486511165991677591580) (lf 417827) (lf 417827)) (node (lf 8255152219) (lf 1152999578522771470) (lf 8255152219) (lf 8255152219)) (node (lf 113643749955258445950943288) (lf 8560009903114404757516) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614550765582) (lf 94568200896536) (lf 8781650099156684619868) (lf 86441664369572614550765582)) (node (lf 1126003273486450842) (lf 900815594528817196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051105) (lf 11811577904) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841345) (lf 87970459942926) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 8560136011600552755226) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 136351925076026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862469153) (lf 8486511196778003169364) (lf 70922862469153) (lf 70922862469153)) (node (lf 15638241481) (lf 8707493781512778776584) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 9445795903220870905888) (lf 9961593097067773902854)) (node (lf 103915460010125) (lf 6346436651858344083484) (lf 103915460010125) (lf 103915460010125)) (node (lf 15705260170) (lf 1112473779751305228) (lf 15705260170) (lf 15705260170)) (node (lf 1941681) (lf 8560172030501967134728) (lf 1941681) (lf 1941681))) (node (node (lf 85232590957988797898440714) (lf 1008893187278503966) (lf 129757942218856) (lf 85232590957988797898440714)) (node (lf 16443154597) (lf 1008916278297755678) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057749) (lf 1044919782925033498) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816699) (lf 120955675049996) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606218043535) (lf 13423050780) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221912093) (lf 9150449846254446313516) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474209) (lf 15839158380) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358969537) (lf 9445471634152094990350) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 8781695098869074690074) (lf 2617319431)) (node (lf 15503515783) (lf 17047289982) (lf 15503515783) (lf 15503515783)) (node (lf 141300197630113) (lf 9372081021903331885156) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846282987) (lf 6493947543058389352456) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295441555) (lf 3539325) (lf 8117414159328276348964) (lf 14295441555)) (node (lf 61026049777679) (lf 8412490002516081475612) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933445) (lf 1044933529236733964) (lf 5704933445) (lf 5704933445)) (node (lf 2056419) (lf 8781713103371979554824) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 1135001673426501676) (lf 8781641067768174051376) (lf 51129237069837)) (node (lf 1368215) (lf 9371729708147047514152) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 882793492458659872) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 8707709956493916209164) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 53330676293657) (lf 116558836432926) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 8486529189186280128556) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971941) (lf 1112519961656279088) (lf 59930430971941) (lf 59930430971941)) (node (lf 3318163) (lf 7231970431693979353102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972293469052934) (lf 3227993) (lf 120957017227296) (lf 1188972293469052934)) (node (lf 97318121824393) (lf 138553901154406) (lf 97318121824393) (lf 97318121824393)) (node (lf 125358554284229) (lf 1112479277041090568) (lf 125358554284229) (lf 125358554284229)) (node (lf 15906676909) (lf 9445453616455050592264) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087519223940) (lf 11677491246) (lf 9445795905419894161444) (lf 954862087519223940)) (node (lf 1369121227842879528) (lf 900825489059872796) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967038103) (lf 1112485874513608718) (lf 14967038103) (lf 14967038103)) (node (lf 16712114357) (lf 6493947545257412608012) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684894365) (lf 1117009265149542484) (lf 8191345268403510935620) (lf 12684894365)) (node (lf 16711622837) (lf 8265096200508301541416) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 846775147242684452) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023726687) (lf 9445732841830971326476) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8265006124671624773784) (lf 136350717116456) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401697948) (lf 7084387492795500675124) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081079461) (lf 1112516664463523908) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162383) (lf 9445777878926756741134) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 127553684439066) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 136351119769646) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325087) (lf 1117009269243183188) (lf 12819325087) (lf 12819325087)) (node (lf 66527500754985) (lf 1153052358504087662) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 3211625) (lf 8781532972581023940640) (lf 1155085)) (node (lf 33538393350157) (lf 7084387477402337886232) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 1044909887320383496) (lf 13490495625) (lf 13490495625)) (node (lf 17248936173) (lf 8117360100739585015816) (lf 17248936173) (lf 17248936173))) (node (node (lf 88520954929289) (lf 774704907143184412) (lf 129755526299716) (lf 88520954929289)) (node (lf 1466531) (lf 8486529180390187106332) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 738675004706947098) (lf 14832853203) (lf 14832853203)) (node (lf 1121531563521933496) (lf 90169349013516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014166282395) (lf 13423018008) (lf 9445795936206219739228) (lf 105014166282395)) (node (lf 35738222026797) (lf 9150395803058917769260) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838173) (lf 12617932860) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590881) (lf 8191075022739054264334) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122437) (lf 3359031) (lf 8191237158922709663770) (lf 1122437)) (node (lf 8412526040113556504708) (lf 117660629778496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421857) (lf 9150593984532266614870) (lf 106115691421857) (lf 106115691421857)) (node (lf 16712016041) (lf 78074452492296) (lf 16712016041) (lf 16712016041))) (node (node (lf 86871016292486) (lf 3391859) (lf 107763145932836) (lf 86871016292486)) (node (lf 846773498580074636) (lf 8264898035527627112476) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1843401) (lf 1112477078286237708) (lf 1843401) (lf 1843401)) (node (lf 2105521) (lf 8191345235418162102280) (lf 2105521) (lf 2105521))) (node (node (lf 120407194837147) (lf 783718703467708456) (lf 140753327095916) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 9371954882630858309662) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 738678303241830432) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 130851279847436) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 125354795368476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 1117002670294368300) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 16577839214) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751841) (lf 120955809267726) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 90170691190816) (lf 11208302727)) (node (lf 26940786663433) (lf 139652204838996) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595480224) (lf 135805256138803) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 68726792429613) (lf 8191047997842755108872) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147990681) (lf 3441023) (lf 8117450188125295378468) (lf 12147990681)) (node (lf 131403384938639) (lf 9371720694350722990108) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 1071955127001006092) (lf 7852433477) (lf 7852433477)) (node (lf 1859763) (lf 6051171644292049518604) (lf 1859763) (lf 1859763))) (node (node (lf 51131384602653) (lf 954865384912748602) (lf 8707908134668730171440) (lf 51131384602653)) (node (lf 4362543157) (lf 900825489865179176) (lf 4362543157) (lf 4362543157)) (node (lf 1135028616763703452) (lf 990879886938439712) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653501) (lf 8560172032700990390284) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10625756967207516225560) (lf 138549069316126) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138605) (lf 9150620983040286703660) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162274341) (lf 999902477677985843) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178761) (lf 8191237152325639897102) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325701) (lf 3195229) (lf 130852622024736) (lf 92919001325701)) (node (lf 101716168319113) (lf 6346382606463792283672) (lf 101716168319113) (lf 101716168319113)) (node (lf 125358554259588) (lf 16577003528) (lf 125358554259588) (lf 125358554259588)) (node (lf 69826438324327) (lf 7231862342004387381256) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268893331) (lf 1638539) (lf 120958090969136) (lf 10268893331)) (node (lf 106114751783085) (lf 9371810766343270563868) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167513) (lf 990890333842407438) (lf 5839167513) (lf 5839167513)) (node (lf 16443547861) (lf 8191048000041778364428) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719763613) (lf 1144031962425442390) (lf 9445723865418042146884) (lf 121508719763613)) (node (lf 12416524441) (lf 8265105207707556298792) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 882795694904606756) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 8781713105571002810380) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 98967589650476) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 1026930678283665460) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 1153029268759904324) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293455) (lf 6936696432321592819738) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155655) (lf 3490077) (lf 6493992588950267789338) (lf 155655)) (node (lf 1017911383462019235) (lf 117659287601196) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341807) (lf 8412670162993851039802) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 1044957171353976926) (lf 1892455) (lf 1892455))) (node (node (lf 900803497552822404) (lf 3162463) (lf 8560081971703559094304) (lf 900803497552822404)) (node (lf 128105521160329) (lf 8264898033328603856920) (lf 128105521160329) (lf 128105521160329)) (node (lf 15436792008) (lf 846751504722788360) (lf 15436792008) (lf 15436792008)) (node (lf 13503516619794991923246) (lf 9445471630853560107016) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429642899) (lf 16644137080) (lf 140749300564016) (lf 14429642899)) (node (lf 11879686313) (lf 8486457122796149047324) (lf 11879686313) (lf 11879686313)) (node (lf 6510256153) (lf 1044913186862333966) (lf 6510256153) (lf 6510256153)) (node (lf 974951) (lf 6051252709085342334988) (lf 974951) (lf 974951))) (node (node (lf 8117414157133615939724) (lf 1135043454868357240) (lf 8781695121958818873412) (lf 8117414157133615939724)) (node (lf 11585104751533025091634) (lf 9150611973642008690728) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1008928926708973726) (lf 1044925280483172388) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881521099734106302) (lf 6493947546356924235790) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335435) (lf 3457321) (lf 8117360110635189665818) (lf 1335435)) (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 1117018065336205412) (lf 1581121) (lf 1581121)) (node (lf 15638257893) (lf 76974940848136) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887652997285959254020) (lf 3260781) (lf 8781641058972081029152) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 8265105198911463276568) (lf 59926403915789) (lf 59926403915789)) (node (lf 745539) (lf 1112518859460280328) (lf 745539) (lf 745539)) (node (lf 2105583) (lf 7231970428395444469768) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278472) (lf 1008892087766876188) (lf 129757136912476) (lf 828750302635278472)) (node (lf 11363716799950966136882) (lf 9298275991627431346204) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 846761396367941658) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 8191093036038052151308) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606352326799) (lf 139648178307096) (lf 8781713150650979549278) (lf 122606352326799)) (node (lf 68723570860085) (lf 8264979109117012951084) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 16577691740) (lf 141302345490653) (lf 141302345490653)) (node (lf 14167680482238421270592) (lf 90169483231246) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 8191345245313766752282) (lf 13221601413)) (node (lf 11745435815) (lf 139650862661696) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171361) (lf 9372063005305799114848) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449976939) (lf 8190993954647226564616) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237139) (lf 3449251) (lf 130852890460196) (lf 1237139)) (node (lf 8707709976289488437388) (lf 6420241642551826022428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 1112485874379390988) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8560289124092278980616) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 1008898684836642856) (lf 8191237171017337569328) (lf 8043618171440365453450)) (node (lf 2023609) (lf 9150359772062875484200) (lf 2023609) (lf 2023609)) (node (lf 123709890977949) (lf 12013797408) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889361469) (lf 8560081960708442816524) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 35736342749213) (lf 92369580261406) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714816837451367415836) (lf 8265105209906579554348) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772442787) (lf 990888681219186736) (lf 15772442787) (lf 15772442787)) (node (lf 17249018049) (lf 140747018862606) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1237127) (lf 3162443) (lf 8191093047033168429088) (lf 1237127)) (node (lf 31339370061833) (lf 138553498501216) (lf 31339370061833) (lf 31339370061833)) (node (lf 811075) (lf 693629112828510216) (lf 811075) (lf 811075)) (node (lf 1639378441399468076) (lf 87970057289736) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 12147990661) (lf 13422911555) (lf 8191345250811324891172) (lf 12147990661)) (node (lf 8781505959783715618958) (lf 900822190524940316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804037) (lf 720654013691068430) (lf 14832804037) (lf 14832804037)) (node (lf 8121131061) (lf 8190993956846249820172) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682651) (lf 1135012668542779456) (lf 8781532987974186729532) (lf 121506840682651)) (node (lf 4362543129) (lf 1008916278968844328) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 1153057305031344160) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104127525053) (lf 8560280119092047478796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 106113677910169) (lf 102265856147496) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472861) (lf 8412580084404233699374) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 1112519962461585468) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326217) (lf 8707854072781503954958) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 8707601877799440515098) (lf 286739)) (node (lf 55528357437477) (lf 138550008840236) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341871) (lf 8486529196882861523002) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 1153057309192093790) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294652502148) (lf 3342687) (lf 8560136014899087638560) (lf 900812294652502148)) (node (lf 8560118005452542083208) (lf 6862963498122637312024) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646789) (lf 1112496869227397128) (lf 1646789) (lf 1646789)) (node (lf 17114718443) (lf 120955406614536) (lf 17114718443) (lf 17114718443))) (node (node (lf 1253401) (lf 774702708119928856) (lf 127555966140476) (lf 1253401)) (node (lf 1466419) (lf 9150548916650155622428) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1062927585371848718) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 7231844329804901122060) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165839) (lf 85772107743256) (lf 9445804930211334963268) (lf 52229017165839)) (node (lf 855787295844221082) (lf 9298275998224501112872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 1071955128611618852) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 8559982882616152113166) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3309873) (lf 8781442897289941483546) (lf 872488965)) (node (lf 99517413499013) (lf 116560715481146) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567473) (lf 8265105231896812109908) (lf 70922862567473) (lf 70922862567473)) (node (lf 15638257833) (lf 8117197971152999383048) (lf 15638257833) (lf 15638257833))) (node (node (lf 94568470126730) (lf 3211631) (lf 8707908125872637149216) (lf 94568470126730)) (node (lf 130304007577765) (lf 8264852999531353325596) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 1153057303420731400) (lf 1925339) (lf 1925339)) (node (lf 15906709681) (lf 8781496930589865377800) (lf 15906709681) (lf 15906709681))) (node (node (lf 85231410240267290920763402) (lf 783713205909569566) (lf 129757271130206) (lf 85231410240267290920763402)) (node (lf 12416622757) (lf 7895981169550786134046) (lf 12416622757) (lf 12416622757)) (node (lf 1810525) (lf 1112510064575086618) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 96766418878476) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014032031887) (lf 95667980976156) (lf 9445804950002544263272) (lf 105014032031887)) (node (lf 35738221977645) (lf 7896071249239915102252) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490593) (lf 15570722920) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002337) (lf 8560027918612425900046) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8707863086577828479002) (lf 1105927)) (node (lf 15503515811) (lf 15436677222) (lf 15503515811) (lf 15503515811)) (node (lf 106115288670369) (lf 9371981942711529554020) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 9445372551661757775880) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161240211) (lf 3391869) (lf 8707655926492527198244) (lf 14161240211)) (node (lf 34637904994319) (lf 900814493943431196) (lf 34637904994319) (lf 34637904994319)) (node (lf 981902380739747986) (lf 1112496869495832588) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023651) (lf 8707908112678497615880) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477275) (lf 864785695783780396) (lf 8191345257408394657840) (lf 33537319477275)) (node (lf 1564839) (lf 8264925063722461151272) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 1112485875721568288) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658288700) (lf 7231970430594467725324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 53330676293663) (lf 102265185058846) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 9150593961442522431532) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520133) (lf 1112516663121346608) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162371) (lf 8560081961807954444302) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188963496369373188) (lf 3293515) (lf 96767761055776) (lf 1188963496369373188)) (node (lf 97318121824421) (lf 138553766936676) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459221259480481796) (lf 738665109102297096) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127639781) (lf 8117288043145546956808) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 954848893111255172) (lf 10604339230) (lf 8707863092075386617892) (lf 954848893111255172)) (node (lf 35737416622121) (lf 8486340029205837201436) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 12013649934) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 5903651734897633214476) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914386186381) (lf 138551888011388) (lf 8781641074365243818044) (lf 103914386186381)) (node (lf 12953526453) (lf 1135017068535447592) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 806241101328810020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513899808129212) (lf 8560289126291302236172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 123708011454617) (lf 123156577386536) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905906333) (lf 8486529190285791756334) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705812644037) (lf 1044942872669356083) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260685) (lf 9445732842930482954254) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 107762474844186) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 116559910174766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 9298167925027583557696) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 1071986465699643500) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 3359079) (lf 8191237162221244547104) (lf 1155211)) (node (lf 33538393350181) (lf 8412490000317058220056) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646729) (lf 999897532694511624) (lf 1646729) (lf 1646729)) (node (lf 131407411994799) (lf 130851011411976) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3825410057) (lf 1116976279800709144) (lf 120959433146436) (lf 3825410057)) (node (lf 417811) (lf 9150593952646429409308) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 1153019920428040206) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284712) (lf 8707583855704349605900) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86441664369572064459407374) (lf 98966247473176) (lf 8707908158857985982556) (lf 86441664369572064459407374)) (node (lf 1126004372998078618) (lf 6862999537914772619308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838175) (lf 12013928496) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 6493974567954688507918) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 8707709964190497603610) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 138550948364346) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268288241712) (lf 9150593983432754987092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241449) (lf 8781280757807751200776) (lf 15638241449) (lf 15638241449))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 9445804910420125663264) (lf 9961593105863866925062)) (node (lf 130304812884133) (lf 6862945485923151052828) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 720652909616037900) (lf 7449862223) (lf 7449862223)) (node (lf 2105577) (lf 8707745983091911983112) (lf 2105577) (lf 2105577))) (node (node (lf 85232590957989897410068490) (lf 1116979578335592478) (lf 130857453863016) (lf 85232590957989897410068490)) (node (lf 9002857885867424759972) (lf 1026930676807270430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555767837) (lf 1112518860668239898) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 122055186694156) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365592719) (lf 116558702215196) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311917) (lf 9298023798844391161900) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821409) (lf 16577822828) (lf 17248821409) (lf 17248821409)) (node (lf 17249067233) (lf 96766553096206) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 8781713113267584204826) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 123159530176596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7121298999747529801888) (lf 9298276032309361573990) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1126030764565946594) (lf 6936669400828223897608) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 12147990675) (lf 3359103) (lf 8560136017098110894116) (lf 12147990675)) (node (lf 97318524477583) (lf 8486276978811053899804) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 1112516660705427468) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056403) (lf 9445795890026731372552) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569883) (lf 1144008872681259052) (lf 8560289146082511536176) (lf 51131384569883)) (node (lf 2023591) (lf 900822191330246696) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520916) (lf 882793495881351200) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 8781496932788888633356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10625612834976808796184) (lf 117658348077086) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 9150611975841031946284) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731139018789) (lf 1112496872717058108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 8560136005003482988558) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188972293469052932) (lf 3277145) (lf 122056528871456) (lf 1188972293469052932)) (node (lf 128104447402121) (lf 138555109113976) (lf 128104447402121) (lf 128104447402121)) (node (lf 116561655931012) (lf 9127223304) (lf 116561655931012) (lf 116561655931012)) (node (lf 16980484269) (lf 90169080578056) (lf 16980484269) (lf 16980484269))) (node (node (lf 954862087519273092) (lf 12080734260) (lf 9445804912619148918820) (lf 954862087519273092)) (node (lf 1369129474381430828) (lf 8265006121918684200988) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951382) (lf 882783596854009870) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 6936669403027247153164) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832378013) (lf 1135023663659057236) (lf 8560280149878373056580) (lf 14832378013)) (node (lf 12953526441) (lf 8412670153098246389800) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862875) (lf 1112492473059868708) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711704186634747998) (lf 8707908114877520871436) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1008911880453079196) (lf 138549740404776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401632412) (lf 9297996781644673400884) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497435301) (lf 1062957276212330564) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211535) (lf 9445795893325266255886) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 129752707727386) (lf 1138823)) (node (lf 99517145063587) (lf 138550143057966) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 1117015866312949856) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 5239505895649074839560) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 24740957888517) (lf 3309929) (lf 9445615759235775758368) (lf 24740957888517)) (node (lf 59927477755949) (lf 8264979098121896673304) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595131529) (lf 1044933528968298504) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958125) (lf 8191147077034557440008) (lf 1958125) (lf 1958125))) (node (node (lf 10805780617) (lf 837755301926486044) (lf 130855037943876) (lf 10805780617)) (node (lf 1466515) (lf 9150611967044938924060) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 10335182874) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315186360) (lf 6493992581253686394892) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606352326811) (lf 117657945423896) (lf 9445804943405474496604) (lf 122606352326811)) (node (lf 35738222026781) (lf 9297969755648862617644) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321697) (lf 16577429564) (lf 6510321697) (lf 6510321697)) (node (lf 70926889590849) (lf 8560009904213916385294) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 8560172040397571784730) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 123158187999296) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744829) (lf 9150612004428334268512) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638012073) (lf 6493893499862860808200) (lf 15638012073) (lf 15638012073))) (node (node (lf 95667109314694) (lf 3424627) (lf 120957285662756) (lf 95667109314694)) (node (lf 1062952877965025444) (lf 8412471988117571960860) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1835208) (lf 806234502648332300) (lf 1835208) (lf 1835208)) (node (lf 1153052362330144944) (lf 8560280116893024223240) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 120409073901723) (lf 109962438205480) (lf 140753461313646) (lf 120409073901723)) (node (lf 1515699) (lf 900814494748737576) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 806234503990509600) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889607277) (lf 140746884644876) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8191210140627843104910) (lf 126454307012636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810909) (lf 8265096202707324796972) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772459235) (lf 17180917811) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751809) (lf 122055320911886) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1122439) (lf 3227973) (lf 6493992592248802672672) (lf 1122439)) (node (lf 26940786647049) (lf 123159664394326) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933327044768) (lf 806221308240166920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1639378441399517284) (lf 8707556831907562078216) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14295474329) (lf 3539327) (lf 8191237164420267802660) (lf 14295474329)) (node (lf 131404458745999) (lf 6862999529118679597084) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 1112519959240359948) (lf 121510330785989) (lf 121510330785989)) (node (lf 1728691) (lf 78074720927756) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569869) (lf 1135009370007896122) (lf 8781695110963702595632) (lf 51131384569869)) (node (lf 3825639465) (lf 8265006128515753967656) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232471708) (lf 1112510064977739808) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224522429) (lf 8707745985290935238668) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10625756967207516209176) (lf 139648580960286) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138589) (lf 9371981911925203976236) (lf 106115557138589) (lf 106115557138589)) (node (lf 107598678076773038304280612) (lf 1044938474622779443) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 8560172033800502018062) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370117) (lf 3244381) (lf 140748226822176) (lf 110511187370117)) (node (lf 128105521160357) (lf 6862891440528599253016) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503909065) (lf 806241099449761800) (lf 15503909065) (lf 15503909065)) (node (lf 69826438291535) (lf 8117306057544056471560) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671562903) (lf 14228217940) (lf 122057602613296) (lf 10671562903)) (node (lf 11879702701) (lf 1035937875927810076) (lf 11879702701) (lf 11879702701)) (node (lf 8120967255) (lf 1112510063769780238) (lf 8120967255) (lf 8120967255)) (node (lf 16443547829) (lf 8559982881516640485388) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684861581) (lf 1117015862219309152) (lf 8560289157077627813956) (lf 12684861581)) (node (lf 16711622825) (lf 8412724196293774934056) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 1112496871106445348) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887647) (lf 9445795892225754628108) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6644080675) (lf 102266124582956) (lf 6644080675) (lf 6644080675)) (node (lf 4362592315) (lf 9298167918430513791028) (lf 4362592315) (lf 4362592315)) (node (lf 8707908163813707907236) (lf 1112511168515915868) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326223) (lf 8117288053041151606810) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p39164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244e3c0929b096224d42c49028921b07341bc81c508be106495447819226073494d873d038a026c00f8099121a06ec95180ff03720d4c1a78781082e24463e686a70d6e049c38e86c70c2a125c245490da53612c448685890b3243fa486c90d25362aa43dc8930921b4a6c25890290b12073c3dc88fa839b4a6c93d890d248e07343dc89111227168c8834911a536240a486d27b253607144868911122a25e4489896325161ed4281897e92274a6c554927a922349ec48681c5253625844898aa912224a2c3da84ff122d258693d81d50b46142c280910712f61ed44b0490da53612c42c3890ca4f74a6c0e284b10136026493d8585037624368148933126a1404486527ba4f64a6c0e284b124fa4aae2c49298a4fb026c04c8417021606e293dd29b0e7a0714258809b0032009404c81cd03764a8c2c2871124f61f3435b871d0de61bd4079527b8e22007c88389690e3e1254315848a839b07344b1927b122907360e6927d122107360ea81cca5534a6c0e284b1220e4a2c2c49029126a1e4c49d5299838a026c04c81bb25314a9e25888eb0ab64a7a480c50312014a7e04d8097253e3bd4952c15b204d0e261898388a547026c04c92a1868a0d040dc528b81360264945529f829a05447a1529d91b2235a94dc4bd11f94a6647790298136026494c902903163f3294cc09b013206340c78f8692cb498c4b252978e160dfc38c52958a320644098529386a2117a948d28101454a3e04d809901fe03740dc88f7083a105c47c91b311f52176465885ca51b1d9c2ad528b882e117c1a281b8a51347043f4528788c64a0e01b928301414a1623180a3250711b4940c7f3109e2192487c95112a6142c4874aa9838a026c0138019003e026494081bb0b0610940dc8aa912060754474528191de073c481527f91de072c4744837918e20da422c8d9108949f60e7890ca4f7072c0ea8934923326040ea8918a4ef23ac93b88ee906b23ec483879912151f5e3eb8835064d49ae9328326a4971c2c92552698dee19cc3b45267882e117a8e5c6f724cd262e04b926892d325a44c5482584da0cf48e58824a4270cf4909880a92d349ac4b45273883e49ca193c311064d49e638687290f0949de0e388faa493154c0f6809b012e492293ac6730edd209e45c8826a4e7026c18d8735072d49c67848f3502a23bca937c6770edd25a64b487a3130949b637b876c839b0734498526b8f2e1e644b152698cee0b0a933c6730ed5499692788c4a4c7498c4c0879f12c5498e3ce87a312cd49864a8879d12a9497e07f8425037106fe07f8417037106ee0dd8351037d49760ec925b8fd64966465880ea4af1bdc33985fb0daa1da2923c425248d215e37d876c8fb31f6442b5255a0923d9c0a690a2a4a716f42fd5247813602640859246913722e444d48bb8e161bd41ba87188fb71f6c45d86c0a4a3214c927c8d11069493639a8788907b1f6c41e833c912f236444b524b8dde1c62924c3e7030d491e2c181c2a48b0c6419b524381323e9c16990c6a48342e488182a71e5d48fe15490f8880f101c91ec723070f0c4c1c349878f42261a172c7290f0d0b8e171834f05c948ee0bb81fa95272a642828a92a473080c12b47718a42050a3b7c7710d8a1dba91bc7110206130c27b494986360e3a4a2c947129214144a24b73867a472c42846058e162dca2ffc70f049e171430a44618bfe1b1c302445d88c20d0422e4b6196c62d7c3cb8b60a46b05dc2738558a4671bf42fd523186fa0a42917c04523e505ce0b9922d812e010c055522b824e06a41ad522986f2079c093445188a2110c1ad5227a3e2174c44fc8630c421f563ea889e815b025c15c8045015948968f79223a3e24886452921f9186217a90ec34f08b1486e0218181015548661bd871ea42f2e04385921690e721744658872a42f2a1c5be8b80a42b011c23c5213918e2102907c70b241d484604b80470159483e1bf871e9317262c4bf879b12c90a4e14983510f15483631288a3119622722bec7110d1e12d4264857d0e6613dc1a88788a4171b1436b84eca4130ab4056520786fa4816081812685271c3427b86d70f090a36146834305252aa607f80fd0b0e2a96258802a95472a8c5528aa909f22aaa5bec3810e3d2dce1c0871c954f2a9c5be84fb16e92a9e27f850516e52a8e5508aa709f62a8a550c4ff0a0a2a82901c099017d480612985bd0c291bc63788716a3ff042c2c1842509ee1b5c3c451fd806a0a648fdc0a323f30bd48fbc7eb119620aa8fac099017a02fc0448087021610841be822ca3e7025c05651f188c6174c019846e8fa7028c3f687d310be11ba8f7c5d30cc147b63f791eb916622028f4c4630bba00e423751e78062099403851e58c9a12d28f1c11f01d947864318821911a20828efc2d3016d477631385fd0d3e18528edc527096946ee01a91bb014547663a586648147024405151d78dde1c6a05bc093016d475601c82610bae085a8e9c089010e47461be828aa39f0de422f51cd91a222f28e5c8d91079472613d8088a38f0a0404451c58fd2470e46487f4823b04741ad51c1919220028dfc80311961fda8dec8a9111a1fc28ddc2170fda207e461881e81b714d4374874e81a3034406d802a845b1c3c125835a84430884116802aa373092c30a51b7820613da8dac067091946ce1ae839b086d) (ReplayFast.packedGroup 6 0x21ac05a812d09594dae16b835a916b223445a45ef8bc617bc37053698eea1a229b3c177023e07ea9aec11f26b94d96227935ea6c7012411c47d3806e0a9c2ee87d2a6c3024c3ef87f700de02d4087818903e54d7e02d805d06b54d769ae80eea537025c94d436ba4f601bc1b58824a6bb0084042535ba44219829accf4f0ba63d4a3f3c84f0fcd023e15390ba811b023400b808ea6af1d2c2a051cd822a167c0ef427f867a1b048e6883e847f09fc1ad4237847e007411b40bf8132018c16e80bea6ab1314296535383560d6a9a8c51d0dc14d3e01b87d2a69b1dbc5224287850e0d6a401c8cb1005204e03a87e38fc6204a92cc02901e521f692c887ca6970b0c11f53318132149c0d893309ffb3ff47868ef702a23d427fecffd029a056c8194ffda11a05547fe534985423cc29a3c7df268b09a403a53438fbe1fae46587eaa68310d451c533f886a445299ec4350e86291299dc2a122214ce69778a3ea66f013423c5169a2c61d0c8b4529f81364a7a440c8811166218299ac51b0ab14cce2838542a663050c01080bca65f4cbc7b281571df94cbe0a9815f208d4cb6399838ea6571d2c3315329805e09a405191f705f549fe017927e971f2e3c5c1879717254c9e8fb82f6a64b0de49728126a6470164990c03d01094c7e963855aa63b1c4c7b74393863610741c9531b8fd6232c3ef9319822a01ba7ffcfff02b2053c0ae8efa9fff3ffc0af81571ddd3ffe78881531ffd4c5e3a58a44a62b291c51f879714854c4e2d08540a6230c6c1c9530f8e9644a2986d2b503ad4c2e0b6855aa61310b417b4831909e20c2983c1f703e60de422c5305865e08d2981c01725f54c0626186e0a5ff045403648bd917a1b0297ec02304714bee0118234a5f30b240c480c0a5ef172c33047e391661f8a97ac0370ba61f4a979c59f0a7d4bc621a92ef897a28e2976c26925d7045403a52e9831a16643f0c11503b101de46187e100eb01dc0008074a5cf136494352e586a2115a416c7e1118620b2914c0ff24514b8e3f792b503bd4b86025847ca5bf091c17052dd90ba203a1c8c31b0721200640088c91019245628d8914a437025c90d4817909e205a96dc4b525b3195432986e08183026406052d7885a076a96ac2c315994b4e04d84b4a5a3167429e52cf82ee1562966c5b3097d4b2e08780eea593153425a52358b5248d2963c72f07214b162cc811503bd4b0e1bc8456a583164c2a052bf823e021a95ec59903b54aee24e8aa8909722cc42547f3909e1fca95cc10f01d94ade02c9202a56b22cc40952b3919621f2958c51b0b114abe28d85a70b114ab637c876aa547025c95152ab82ba1502954c09b01921dc2953c0992547016405e529f8192149c0a1529b82f602aa94cc02f01451636388870d0b194a3e388870d0b094a2e1a586dd0c29227e44f846ea4ff02843f487eb1192232c40087df0262001c038527d82fa07ea93dc02f00e120164598804a3fb09848fe5277a48e028a931c2ab0619497e3a582a902be198c8de80a4a49b22a44414453888a114c1ad5249863e0c740155247a37a198a8fdc25f0429475e017826923f546ce08781d50116096417d482f911a20ba814c2870246022a554c04b09ce11da4c3c1a1034a0d6a4b3d1bd0cc122a644688a892cb0df40934963895e161a347c68f0969258608384f68f131c3420f924c871f1c343c4433786360f4c19b838f0092088c49cc0c9005524de04d890186362402498c06f0feb1fd446487dc923f2594931898712fd246678581552105245e1a28341038524562d4855a92270144488c0a3121b1fac46587df00dd21c643884ac920310741c748fb8832116238dc70b0e3523e603888f791861f82474c9070f3a240a38fc70b06f618ec38f48d78e161c7a0e7c1cf123e0eac48e41cf875a0f044a641bf837e242446b81cf038a0f9c47b845c91af235c0e781c511f223a447bc8f7039e07143d888a3253123e695388f7837e242446b81cf038a1f14474d28b11dd235e0e781bf038a0064012902911ae23ac0e4929f1212240c2d3854f08ba0f8407a48d7a052073c0df88d7038a228c48483e70f62117246bc1cf037e492448448a38962162493e8584839f06fc0e78908906b1fdc3dec8cb1145073e0e781c511ee4a8c3de8835038a026c04c84b10376161408581b9083a0ff42b0890311f6242c47c81d303aa1c1439388eb11d21dec46f87d9251d20d63c788d912d11ef60df890911ae23dc04d81c5013206ec2bd92a3039e20d488387bd120e240447448358f1e20d446cc70b23ad235e0e7890b11ee071404d809901fe06e420e88f90e4e1c140df890907fa0d4c0dd8561121a441c3bd85a711ae4a7c46c88eb10a24a3a486c78f039a20d247bc1cf11ee23ec88381bf09622434814858d12161e64388927f120e0734484490d927624e43cc89370e16073493f48f7839e12c495588fb24fe1e3c0df81c50136025c94c88ef24ee24242d38403030e0f6c3de80df01ba0e6447c890711fe23dc1b486e523661e069288326839f06fc0e2809b01321e043d687b712ce26040e7891924be24e23c0d29b220e168c5548962839b0e048eb41bfa5361e040df896315521e0494d81bf12c607140e6873d0136007c04c898512261e5495180ff0372441c1a9834f122106fe0e281cd0136026448687b9037e)) (q (ReplayFast.packedGroup 6 0x521e02c936b04ea521aa44c7f3014d521e0919322a90b191c330487388da21cc286428784ee0a1aa41c4b7107d4dae05e936b24055206a0e80a6a8ff106c1c8547d85ba0b7c1ad547b89c2506aa3cc4fd03b151de0da81b706b54dae210936aa7a316549e8547582da51ce0648146a8e312d40a38737072151be28d8556a8db1f7c3f5937ea8d706240615469819613c42675467844a00aaa32c3410379518e0c6851902615186030806306b54d4e0d79352a8bf506c25a48018a2e062c098880103b15176028931a900b145c0c588050261516e091935ea8b3008c11d5457a5b25112a2ac1890169514e0c78599289251460ec944fa56a1feaa26c7dd23865122a25c06906b5512625c818f0169511e05a91c501411d863b084e90ab9511604d91daa8871074427544186e6049aa1fc115270950f601b85d32877507405054398b2614f2a1bc03b015550d615c8045015150ce14c80a2a8071bd4a0154318bd62582a17c03d010d50b61bb828aa857136446354298972064405c542781360324076821f00555096076870101dd508e0d392a6a84316d42ad541f806e0a642eb80a3283b4a04237541b8ca2193c370541981da03bca0bc7012489505608f9382a8271f543125411a6a21b8432884b4a81f210c444540d8db613daa05c4b9250d502612c8070a80f012c23c5405a73e1fd403653ed89724fb2a01c3750e35500614689eaa7ff00a411c53fd8bee4cda07bc02f0532097c94c87f10fda208447b921f24f601d42368009021e134410a832101e303dc00d80f0a7f70a6412f9299268649ea9fcc02f04ca4f2c9b7927a8cdf19bc25a53f78a521b829fad34301454fce0cd939ca7e3012411c802901dd4fbe20d884ea7db064405a53eb8bee4df29f4c7eb014d4f1e02093c6a7cf09d404253e5856648429f1c04d0bee11f29f0c41f0e6a1e3244ac5bd0c29177e2ef889510d10cf644d833ca7bf02f4030835aa7bb12349edc4c309ed4f663578600a73f12ec9cf53d784d201c49ead36f08d94f4e28b8134a7a3144429f411d824a04729d8c51127614f3e3f980a0a79b1fa405053cb8bae11ba9e4c033243e4e5a156c045055a02a29e3c493278b017c04353c3a43e11b29e0c77f0b090e4e39c8392a77f0414084802aa77b470c05a4805900a1fec05a53bb90ba143c2ac93b989a211b29dbc7430ccd4ed637e8602a767183424353b18b2214fa9d7c5cb08f14eb623b93ab8dfa17f29d4c05f00554e9e3a18662a74b4d7c04253a3907e216c23653a1808e02aa9cfc05123bd4e760b19380a73714444385399806e4e5e26c846ca72b080c01553938a2e04ca9c8c4e30dc1237e3be83871093212446f538f89561502941c16325054e362f485f90dc14dc60249370a71722d434353898082017c2498088a70f470428b8131002220fa9c1c03f27054e16028806ea70709ec04253818192050a9b2c44126c94dfe01780a0a643047c990537d8096139c23e537b85b6480a98fc03708d94bd62488aa8a5cf014405a52c785424a6294ac11902420d6a943c051016d4a0e06480eea4571624904c735083e0e428fac1911122477600380b4a05300a40764aa18c8e0b4c34448e58c1a122a13ac27505060d6a471c0650179234602887e9238602da44cc899111a1d3a100c20110d10dae017836a919f0c6c98f489f88c6227a465c0ff2455232602c91f4918f024494148c38b7a4772460c29f269122fe04892e6917b118c97a48b981224a1a3e9c4630fa522ce01e90289123025494a42938e1a0a4a42cc09724111c562858aa08c131c1c304446d88c611b2238c46308e111ae231846a88df118c23747038e061c523bdc7050ef51dde38287768efb1c143be47798e0a1de209bc095026d04be04a812e826b025409a4133812a04ca098c095026102e604980b886470c44191432586220c92194c311065102ce04980b2816b024c05a40a181220282052c0910149029e04880a6909f0c6c963484990b22122404c85910111b0646386c09037231c40d4823909e208a3ffc84f0ffd210e4658842903b232c40e48079122201a100c8b90401225645c8894915b234445e47d191a21f42446c8d1119d211e4688846910f2234472484d911a213243bc8b311c521d64598876802b230c00a486f918621d241fc8c9107d1f3e46487ce90db2324456486b9192221a360c8bf0d8121a646086c0895b21b4256486790d612b2421c8690959210643784ac907f219c256433d90860cf240dc8410679206641f833c8403206c10047d19032080200ac7d100291f3e3e78014a517026c04c81ba92c3010423c41cd8e16073238fc7c70e3d132e265896085cb1c34172477181361dc28ffc70d23fd2df63858b7c8de31c2c37852198e164862900c70f2401051604d81448283026c0a041478136051a0a4c09b0291030e04c80c28f0b1c343c2439786360e5a1cac31b07291e36386878c8f0f1c343c341438136050a057c097015d02a604b80a88e3b1c2c38e47198e161c6238bc70b0e2d1e2e386878aa3731c3c8dc46158e1e1852103c31d040d02f604c80bc8157025c05551b78e2246da27bc71109ed1b4e369928aa6f313442ac53778d1215cc9bac8b1111722cc44553738e2618929b8c35b02420cbc076536f90ba1f7a9a8c51f26a14db612c85cb0471217e42f88c30ff2) (q (ReplayFast.packedGroup 6 0x4dc2304c5bb0c11579e1f2876eabcb063cac3464b8c8e192c2ef55e3857602baaf0c51702a204c2aefc15d0b2a14449ab54af8a2221ac8e185952892063c02794aeabbb01449fc55db895e19ac2ae55d984be01c2aebc5a5097d575615080a2aba710d4194537982964de2ae8d1f10ba6573a440c46d110214f2ae7c8631152197aae6c4c32b97042c27b55c98336238aae3c48f08ed57160ad95c38a824f3e9e78884aab7556c05355c182aa22fa0d3c1a711c556fe08a899490ff21fcaded21f08d556ee94480a0a9cb146c2d394e4ab73056cadbd55b0149512e033944aab6b054c8fa55b3808e11f241ec055107956c6014801d01e549660249259047956be5e78509177d56b6019943e904f168c2cb90ac8653168c0ef426d84da209c19455ab8722051aad4c14d2a61569e032848888b70de422d55a586a20d0409349b9938226dc27d89b8a8b3005ca2c491180a200bc48855a3938214144dd55a1809203ccacfc02904755676a2c8084ab3718fc1465599873a2892acbc0770fd956560c892e6ab27096403a55918546029aac7c619149d05ee0bd80aeab1b060c078558b8a9e1be43b44fafab163eb47d785d31f61562eac585d70bba3fc2ac5cfe10baa3f7aac4c24b01112e6607180d500552e5e27b8500959b080c258803f00ba00aa564d38d0777013423e43b5876a0eec1d48bf4874b2e5c1cf8ac907362b321cfcb97073e0e945cc4bab85522eaaac3c051277a01c2ac2d1352b070aa488755819de60aa480f4b9795962e5c1d88ba2aae30a7491f9102a287450c7aad5711ea9450e8a1923f1e5d450e8a18f48aaff3ab40a98e5e97570a8c8624b9faafe2edc5cf839b175555feabf8ba3074e2e62abfc3a107662e5aabec44d03ed03f608080fd005555ee01b80a29263014449880b6aaf31a4c245557799d60144638557582fa55ce3af855eaae30a848a153e98bba17547ae51f5a382470c25c91f48e2b50a438a87f700064fa2a1dc03728755596083802aa28755948a182a3219d559614e829921b13d56ab28f55052e3caaab7ca09140e13fc506556d820a00aa794cf290bba3ddaab5c051016555a6390951d0e9e223446d556784d20984741556585420a6c14f8f20a9531b9ca545563908a2332942c037250955860288070aabf054c05253d780ce122a61ec04901d930de06380ec986300cc9eb4c2f9f9e3b8445e8fc8954718c438e48918ba617546bd4715a85246fc448450195461c54617850109fa30da617cc310a0e30f238ac5090e2a140c617538b809203c40778319271555761508662a96752cc3f751dda3ba04c2aadd1ed0a7d556628b815125e5555e1209298aaab1084170555385ee20ac41487eb2386028c00080b2a92b0b4ca4a5551829a0a84052554f82aa26eaaa6c10901fe021aaa5c03729fd55268f58544aa8f00eca5145738eea15ca923d247014d55164408542aa87125c25f55418242113c0fd553f89b254f623688810a7d506608f803d08821124227941926be031c9f3553b833602f2175c19b254d09060178051250e02d493d806f081a03e4175824106d554e60919537865a03b2a9ac7f10ffa028c00080b4aa670554a98c037014154be043808901fe09d2a96c6932a57094c30a55298a4e0512a93c02b249209341ad472b8e561cb425a5525802e008c11e42df85be548e0d280c0aa43126402f88e4a9bf00d42ea94dea69f118c9a7551f80ca480aa8ec7210ef130a684a87432135309e3ca840508713096347878696d730945b68b6b0c322da2612cc270c3e18746124c279852186c613551b8e520e3aa8cc49508ea11dc3139517802e122a960c5112581545628d84b4aa2700d4a88c2a70145543e212878caa1b15642af850f0e7a258e41f88a10cc5216602288589073258c2c284250f0d209e4138838a94b52949c0550b8a36161aa84c1670a421562a83c4af0ab14e462759390aa0b149ca81c1692701540601794ff82b60282a7ec73d0ab54ef69de87dca9f71344a7cc1550a2e14faa7bc4ad29eb47ac29e54f382c6067c9c054f1854e4442a77c0150fd953b60d380bca9374ec4288949aa9d71b6c32b54e98ca2193c27284df0dc1539e0c485889047208c45554e58eb6155aa71c7bd0cc1538601794df8cc253768de80a2a9b7145c42154d9838e0bdaa6bd1c3105153562de848aa9a7169c2ad54d18c1e0d6aa67c527038153360199396a997216c96542318dfe08c29c5c0c706b521069c58840a9930024038546b859251aaa63c3910e6e12d28f0d1e1042d531601994c389b24bcc440846ca9831f9c03854bfa6d652f60da80bca9771494291949ca97322a442054b78072177423854b58a2e4bca965c03308da4b2c03754b3a3d64bca965c4d12595514e979887b10fe470490f8131000611b2118c231248950c608a9452893f127ca1854b1836e4a8aa57c56f09de1222a56c2d30171232602f848b119212228efc4bb23bd52ae3a185a10a8952a61b18702a94f0d5417047358ab6156437c872b0dc1107e39a841f0f0d529620e8146a9470acc8f94b7396e610daa50c7e303b1527e2958529293b17942f986e0a93747ac2565499a7a25124a4bc7ff110952560c584bb0172524e3439491916a1ff2a47c18b25cd514e0289452a5e71364979548d849e1714103548b8bba52129e1c4d12785) (ReplayFast.packedGroup 6 0x54c6a856d78eb6156ab6acc591b455b1629081670ab55afe39e855c8433175c10c56bd886a0bdaa19c41505cd35363b396ba98bb50cc14c821b8fe2208410d4c59a732216c8e08c5d1a3e5af401e939910ca1fcca98814b2a96216c8e18c591b7212ec2348d4d05a602e40c48d45023e586a6a6d6bd273221943f9954b08c600dc0498317062a216c3e7804f2382317462c84971a995af69cc8463006e024c18b831510b61f3cb0cc05118ed353601e92bf0112346c6a682852967026c0649613005550ae288856ea7f31cdc32b536d82b652ccaa54d8781260c5c18a8d86833300f4a798163023e586c0ce8199257e07026efc0150ff136262c985729b0f00543fc91de9a6b0124b624c5d82aa4f4a62cc0931b12316424b96d30a5e11a4231936d29de54c402787f110422134a908d3518ba4afc01e80c92c1e12246b086130c22361c6ef816b09e64fe26c3d4cb1b9647240448d8704b20a8cb5f53f9819200f41878313062254e41ad838b028e2b7c295852906661b82279c10309e658629b6c15b2a42017c95f8d6098b33624b69803708c6024c187936d18b2319c64e80c9092a239400b804f00d253bc0a5815f02b6320c63593f92d725b2a9b6c46301260c5c18a805126d936262318d892855532e14e96bca7f300841878c5918ce320c63596b92895362601b846301260c5c18a8d89009e4db63e7885b272d36260ad814b2da600dc2318093062e0c54b6a8d892dae319c02893f929961f3c68e80290fd21f7442d80a300e211bc14a936c9b1300dc2318093062e0c540248c7700a24fe43e787dd10b601c48f882691b121a846b656d78192052c01b8c772997118c0498317062a01443e787dd29955b5624b92bf1a895b4e0aa953325124f4ab68c03d023e4a0a9e9c31706264f4aa77c317062a00dca779530ad9f067422081f6ad9b125c96646298b7a18a48dc56cba52a54dab64c51b2d8f16a42ac55fd809257f2b62c3312d024a5461e421b862a0c4401a821aa6f34c7c9bc9530ad87011c05452a982da4aa2b60c49d12c147ee18a831123f55afe18a8311006a0852b5ec3130622056421683c2a9170a6ca4556bb8a4205c42ae56b982ca0e2c0ce8140ad6f0aec8f948cf8b4a233a95fc03d257d472601f91c8ad6b4a9caaa92b6ad67217445756b18bae27c2b57d28510b621948e187e704815ab60289360ad57034c01553c9a7921fb2b54c4d125095a9e0289448ad4b013c98c56a382b622fab50c2a1117958a6b1487eca89b0144a269318a98309a4a6091f0ad3f1bcc38b569d8a0a27bab4dd2b30f7a14fcb4cc4ab0cc117c624d85f0ad2f0b1450145f18be24cdab4ac5cb08e953ce29394f28bd7126c2f58478a95f12e4a5756938082124c23b4393827e0e4a8f0d1e108dd5a462878866ad1f03240a4568d805e50fab45c4b901695306a608864a9071444a41568980b24deab43c49b280d5a1614c80a6aa9b0164953954d256d49960f3845a8ef3102c393838710921de2192c32524ca52a2b41c0c902815a060349394acff1c8c3a743278dda0c9ab3ec09b012e3ff67ff8ffc8e0712c445181e70b110db61b6870290672114419566f866208f2469c74f2cde234ab3dc6eb064d18f631e920e864b1b9c192567986de59de37d9244a9e303fc09350bba17653c4798567581fe06e2b39c17d2cc559c63778716acdf20dc193566d88461e2a3bdc7950e421deab35c3f52cd3106c1cb53e7804e0064a01920f0475068e0d181a927cd599e0a89602ac2b12ecb0a56658d561c6a494c61d1251544601b9511250252daafac5172bea4a2405256638ebe156aa36c02f00a251b40385661892a2392b2fc6f506ea1c724c0c3750dea4912425c84b0fdd25de36a85fa92e725dc4c0853b12e5597625885b30ab14a360be928c92ef597429b853912ed597649285351259596e90f88669267158c2b3893291f7240c01547b586f61ed447d5659947e1c7c532554d8842021c044954d0246091c1ad565782964e028fbc2fb23ee0292b2ac6f30c094dd634593750ad9594e5288b7d241e0232447c7ff111d59461f1845cac9f02e4a6b82f6ac9b056c052564b85ea0d9417b5649806a50cab23c7650dc158ee28d963aac8b097c14c82faac87066c0b2814101820e2c170483d80a620f293fc09124fd5906029806cac7f0194015563d8ebe57e2b1dc5a50b1158e60b4922cac6f4e7c1699632ab2b12e4aca563584d20be2b19d4d705e958ae022962aac63011415a91f2ac5f06bc0649470ac5b10b40ae91ccac570ad40545605885e5812b14c8f725d5589e2d684beac4b1f0c0fd56238c3227d23ebc8190dda1f5ab0ad615016d588602f8088ac3f043c0ef561d85b6547a9ded3bd00dd586e064939d0a521dc4b0cd42509da03bab0bc77514a94bf600b92fcac2b1ff445a8688ac27008c2ff848aac23125cb07c05f09155836528960b897a2992b04c71314a1581e01d91f2ac0b1d1c1e2527d889249f21e3c3c30f420f1ab01c18b03b6203c4068803238602e405984a3000e04c2b00c0cd0332050aaffc15d25ad57f61988234abf705ac99855f982ea11341fd55f784e2080c11a55f582aa04c2af9d1ed014957c62fa85e70dc14dde05e920303120b249bb55ef83ca238aaf6c74b0c8e491a304c2430c1157ae0248331047600a418e95e98406)))) (q (q (ReplayFast.packedGroup 6 0x1572b0dc8a90cc915be0c685190add581617d95f78f7a20aaaefc0c902d630f2aedc5210289349e04a8d26ab27149cb47556d8bba0a6c33055558e6a12d2a77c8e32aaa547aa76c41708ad532e0b49682a97b10d417d548782ba1654aef887d25ad51d643688a0a8cf1484a3a54098b4210c40ed53ff8466519a9e8c01b27fd4dae18c831d04794a2613c9281865e08da92cc04f28124bf28dfc57f0919424e24a86149ff35a3c0c34de3806e05546e38ddda3da029a6ecc0612979371e28b81550a8136fe19881751b5311241fd48c9809236a411b9525047a09bc13c88c9063a4f7a6d4c319065e36526d1c06326d5366e16c80c09b2b019447181a126d5361e387871100ca12326b2d5db0cf13546849815f214d34ee26184ec9a73029c940846c91930b640d280c28507145c2888e5c81030204a8f82d905ae238c02c8099007a57dc99192490246521cb3c822d8e1e1232040d51f05b2238cb448059050a0a0c464808109161224369810b0459232614182852a3e0b6416b88e32d12016404c9249119259e4246870f0bfe55b2698c15b27a1349e28c883e9a4b0cc492c8237021e564a68dc2372a4a0c0490143c784f25b921e1c519031a04ca1c9c31906360fe2189c31f0636051a188c10501fe30f20ccd06502aa3fe200ac19919da5bdc01b846301220c5418b8015052a028c3f487cf009e47043f8884d1042346c18983111a4a0f0c2d9812f017a19dc358928509a2157c2ab814b0a1e0e4c09a8a311a4e0f1c69d43c3802a0a5401b80a30fe22084b7b83c31a4b0a5415b82e90d5a46fa68dcda3002a0a5462ec4d925090f0e6a283c31b35212e0d880bc89e71344adb43c3806e5baa00ac199002a33b2187c0a710960f0a097c16703361dc401080bc802b04bc34f86b10d6a0c3c6ca8317062600dc00a94ed017a06240cd81a50f163174279829d02a64a2405144f38d6a3774b178de309e6445262ecd271a7634e4698829d09e500561878317062a00dc2318091009e00543f696f0861f04bc35a831706260c5401b8463012231742d9876702fa157c2ad84d1098a12bc28785210a3e11b4942867910b647043e7804f017a062409b8d2505320c3a62ed6d3025e1ad40cd80bd0192018c34f9642825f5bdc0978313062200dc3588c5d01421fc44268d9b053a532c1e1842f1ac931760978c5d2db2354468d8d698a4237626a8c12f2da9317609786b51b8e5bdc62e803701421fc442683131ad2354414e96050d6235926b4c03701421fc442694cb1b3531760af961b1aa104be35a812f0b9653bc6ca943b18ba347c0a68d4498bb172c62e8767006e05c429096bb0ab613442c785b10b4a11c443188871ad217b46d68d451b7e36a438984350f521dd46c354efadea04be01b846301225bdcb7987670cf25be435686b1095e35146df84352dfa347c0a6812f014253bc0c487f1009e4a9c061882f18ee0b24b1a56fd82e25aec2ad84bd2d3e5822b79c0372de61fb490f846d09b2368ab7dc0c902d6012419880f4adf31ab46d653f78a564fdab69cd1f2da6368ab7bc6b51b295bd62e58037283a5bce6d1954b1a895bc635a80372c5e028ab77c4d101e15bb62578678ac5f365414e8d9a9bb30264954816d2c5d371e01b8dd91b8e356cb75c29d2996212c05156e9833a5b9eb409370825f0c5c1898037029a56ec09756e5865608dab70c6ff24895b6e36286d50c014f7e4c393deadab05646cd56798e22042c1ad561b82b2056c6ec56198ece05f448a5369896e4da2ab6c059013209d4040956cabef046c99144f38eea2842083c10709e5478601c91e0abeb058cb0d55ed855257b2402c1511009509e0249426900305444005387812a4e1aaf2c1552be90ed625c95e4873f0ed41cf54df854e537aac4c0332631497e048925e91871c3c46151fb806247ea192c363064925ce0a58972a7cf1bc49f3555f8552557aab8c3992ae148fe150923eaa7300f4a9c408f8552023a9e5c039279555d601893ca8fa30c543e853f98b8e4fe2932c41724c91dee01f95f6880b10143bd46098c361822551c6f315454d6e2da9574a3ab4d6c23751c787c259e262dc04708ed132e38884ca8333066401b84630d6a31dc0288c5b1b0f1a7c6dc4199833200dc35686b51b0e0a5415b80a30fe220848dfc3151b2a36b48ea8d689b0f361c35a86ad006e118c34f8db918b6013cb0884970b7a185401e95889b0f0664b6a87670cf21ad4326864f03321ab46ca8dad237e58446b485ff237257f268ec331046d316e6c38d94861f0c3c68e8c5b2be146fe2eb8c5c9a5b46fc09b4c5d806e317210dca79148e1e7c53d41999b3600dc2318093062e0c5410d829d01461fa43e796190436366c01b829d01461fc442694cb2dc2066210dc21b1b29316601f91c68333086c6cd96db18b200dc2318093062e0c546968dc7053a028c3f887e9109a1f3ca65804f00a2356c648849708d202c40cc421b8436366cb6a96db006e118c0498317062a31dc68f80510a421f3ca7787e910b605649bc85b31a895b8e29084b4adc35b346a2421b84365b7e02f84972391086e3578d9b1ad236b42eb821a9273026c49c421b806e0a8c10d80a2adbb03fc0e056dbadb6054c6cd56dbadb6118c04994ef00a231646d196cd18ed5b6e18b83132db235140c5953125134a2409756d9829a) (q (ReplayFast.packedGroup 6 0x229413d93c326b9435e01b864709765cbc45592470fe64a64be085b32a19384e35480372efa08241748d1d1b6236b489b827b2f6a3a4a6f3c12d0d7a00dc6f38e130ba611bc43188a921ae3f1a8d7c73d2f91435e33387451f71384e35d8fc09bcf04b46ba86bb006e0aac0ba83311b521cf47e082418ba65c7c237412d9aea1aec35e829505525f1c12095830d5204b216ad365270504b688a82d52f86113c22080370ba611bc43188a910b601240488463025a384c6f28de71d5e047c13d93a49c275f1439e90d6825b00dc2e9846f10c622a442e885b0122118ca1e911300a2470c32384bb2f8a20fc9b080b50e86143c0f485b3025a4e7481942d5806e174c23788650fce216c43188a9222a118cbe191c301220b5470990d71d5e047c13d81fb097a023286bc64709765f1441f87430a1e5f24b6f8ea89c27196439e876f2f8a16cc9b38eae84835f1c6ba82410d52174c14a833102ea36a439e803708de218c45497c510ca1f9c42d91c308920b5474b8049023e09ec97d938284831aa401b86bd0d7635d4be397cb08de21848f5886311522174224829502ea0cc46d4873d0412197c25286471c2646bc6dc824121ad5f2e224829502ea0cc41f8831b1b521cbc02486590b9608dc11e826f1b6600a461e80f5252a562c20e81f6af8f0aa4be38fb8af9316cc2ad57c7806e1aec6ba8fc10ba611bc43188a9052a05d41988da90e7a5f143548fc4af8b191c32f4bb38e7a2ecc6d4879f11762f5abe1c14b28790b56028938524f6043c12c81f105aa0c329dec051277935d635e86bb1aea5e9abe0ceab02be3afa6bacd7521b735dc9a750d79da2047c0fd858f0b6616b48cc91a30e861364288853c9aef1774be04d758cb211a423082a705525f0c86b85d3006e11bc43287e710ba35d46bb943b149a052c25e86a92f8a436ca0c84bb2d5a39eabe1c0372f8611bc43287e702ea1124153865908d21184be2865908d2118425e8a4caf8b29040fd8a63021e047c9c28b7d1d0e1e8c53657c3854e5f062e990c2ae9b0cc4ba657bf8052007407a42418fbe1fdc1205491a9224da2bdec31906360fc2a86c0370122118c3238663248e22940a5921f27725432bddc0c926e15d36ba695fcaf730aa47dc4285807a0a14bd057b79a3a3ee2b74c5212c025ba2bdac0f925315ba60bb8049013614849ce80c92dd15ece02f91c8af6303946d457ad823e5eb2bd7c6cf0bf534761558d1caf5b017c9c140f9897601443f487ed238623dc05a80b701f201baa6ec03729b95eae3239224af530aac6df57a78fa63e9abd2c09110c6216c43288a9107e1fcc3328533014d5e8e3e98e76af431264b1055ed806e13640af8d38881b057caf6436b82aa51b216ac189059255aa07cc0f9081a0b541b5579f8fd621749bc579d82b64c4ab1ac14d031a58d2989c74326255e6e01b85570ab613440a58d38af331c143838682af2f14840b8855aaf2b361c0328099007a4924aa655df8662577ab17c16d2c5d51be2d2946eaf27029c2e5941caf23500c60f55eb82ea57aabc7d7710fd11a1612f95972c91101630484050d0951e627c9478af1b05340ec578b8c925dc2b1ec3312c795e260a9814d212155ce0c19572a3df191c8f755db82ce576a100c31504015e0e0bb855eab770534add9782af0f081401557858a420522bc1c14d28c547e68fc95d48c9705f42af46498c92192abc0c5cb1a495dfe1b7835aaefb172c9a7577b85324312bbcc06509165ddea8f825329dd5dd6bb8885aaee71364aa294ccaee312dc693576f819613b2bb6d24d0ccd5dae0c488e2aed302f401080ed06de07c2bb3c32f01e15d96388870d0b155d8e14f874b0ccd0a1e143811d01195d8628c8843115d5d7e3a581570a815d763d882e4aeb71bec2af575989961232babc41505c15d563239482ada71d2cb6957538e7a157aba8c18925515d3e26191b701d91e9e3a287a6ae9b00a461e54c9806647a42ee829b23c3097c43291e10fce5322ba5c1512e93145ca6257478f961172b9ec5a12e795526aa48860ae8b12d4ba1c73707295d06309848cae7f2174a66573d886a1d0c3d5573b90ca1f9c9755205899603d4077837324095ce610285c8ae6f53348935735a99a45b2b99c14f03bd534e28d94d2ae6310d43ba87a6ae5f191c331572d8c8e3a5ab95c23b005203d2b94c0f5005208f2b93c4d91d8151ce0b49472ae4b0cbcad057198c8e5c62b91c42d029e5b5428381d68adf02542b756fd82465bf22b7c519281e15bab90c00323825782a53c351294d5c7e43188a90ccd41a62ee85d320d15c762ee96f4ae37136487e57198072177414d91d4ae2f0c6418e823aae2b0d141455713863e0c64079571180065782b87c6450cc55c360bf80a8ae170c6418e86cb0dba17ec11d5709807a046c06380eeae0f0d3c0de5705a5523c02138c27d04e20d6ab81c4e90dc15c060b58146adff03fc1ad56fd865e30f2984c29f26115be60c696d4adef060c2ac56f58c8e4752a29c4d90a2e0544a2956f389b2295aa68c4d920e922ce24c88b329a2122ab78c41b05c14c1601f827d26094be697c82f6add700a411a56d986625632b6ac14f25ad4cae14f932a8a7f145c29f56d383be21f42a249638c8e258ab47d6050ccd14fe0a8853eac8703fc0668770ac6b10d42cd81da847f09cc11f562f8a42) (ReplayFast.packedGroup 6 0x560e1ea80f4aa1b017c04254f183a241eaa6ec8650fce4c62a5ac1d122214dc601b937104b25582a3bc1d12269516e3b386788da31b44276531b83a23f0a2b9c4bb0a3206442b9421d8ece35920e8c21d117a0744b6f931a85b700f402f84972c22021c35489b50bfe034210ec1d1043a0b6cb6f85d30cb211a42308d68a84700f4044945b01194fc645e9078a6f710740e052b988de11b42e584d127e1347613d82ab006e11a42148d1d02965e4a931c16b2701496618c831d0469384e08d93a49ad3125c5264365892e588216dc1d12dbe0a9c931421d850a074616d88bd043a07441548e8a843b0b6c10e88bc85af0c44093421d86ca087401b82db0ba611bc43091eb10c61f5442d861705ae07442348d691d1e056c709827904de49643548e96a4b331e463e84630122191ca418e9128ee238a709c2ab0cb211a4214816b296a394a6b4c2ab0c2e19640c186bd085209649b98e98865711bc23685cb09a20caa520c4d128dd0d9616b803705b6174c23788650fe607441b2954b1d1d0d9615481d11d160b5c14a82db0c2e08740e8812d0cb211a40c1842904de09e4a1e814d1ca631f463c95df28ce4aa4b21838b11960702195c04905560cc40c19728861b05640ad8ea885b7074435d8e9285af0744709421daf46074632c803708d20d9430b91f110ca1fcc3f3942303a20874a80943d117a052c0ac814d052a0b5c0609203002e008c027806300c2496493d8259061a08d420b93830dfe5eba16bc2950c2e19642348d69060210a210ec3652846074410e8037025a547c1e382da843b04b410e86a920f90876154829523e2218c45a88a90ba604b4be2951f20e2238c39e86470d7a087483f8743030641d210ecd4b1a8e0b5c16486bd060641fc1fd9369065651dc83b41d186ca508c8f888650fce174c30b8659006e11a4230821d287a293425e8a6303a2074c0378a41009e0c0c901421d806e0d948f888650fe6508ca6e80a702960f1c3f388631042174c096905d20fa09949bd821d0042005c0278321257201caa6ec12d28870a9c82e5423a3e221943f386170cb211a4a1e88bd02960a54154942329ba56b4a218fb8a9bb47c443287e7117a0aa4a11812d1f2a41c48f888650fce014493d8259117a0a54a1e814b0c2e19642348428a88710a412c92eaa8471f4c096905d2b5a5e9a6d6c8d90e361bcc2ae4825a552519ca21962e86cb508c35d931b1b5a209401b80a30fda23dc94284d1269e172c69287ef256a1f4c17488e303120d92a11cdad0d76209401b811512263f02a0ac8f72b594e0e18c977e9b5b04b432c803708d2118c14a8dad26361aecac29383282a0284a1d88c70fda172c26888f71a4950560a5814d02b6407489295df255206ac4b28428a707196498d86bb2b0a36b414a812d1f8250549c1825928d950560a5814d02b64dc480e912504f2577ca7892a89ad340546b4910aa70750ec2e5803701421fb447b82a92b5a5eda9b8c0371a3a0cc4afe85cb005211bc61e8865021e1f9c9c2531b8fa6498e35d90c29b634c6c0504dad825a1aec83c43659b6236b41b2910e9a4b0aac6924825825a41e2214c04906623474afe8029040a48cc07a436582b20454ac492eb03ae014c02a836508522092878c1150b460534806c1d9200b496c0504e13825a399a16dc2db20f936f63c883249767043caef48c98ee64c543cc879b14c906960b281f0825b04b4b0e81a4878f191c2e991d4834b0f1c0d286bd227d0f1e09681a50d76191c01b846311c6066c17585d308de216c1e384b71a4e1af481143c7834e1af489942eb8d7a44e20d2c12d034a0164a0a812d034a4adc16482eb2d12508c35d8659006e11a42318461078e4034709846f10c6219445487f3014e052c5d98666878f024415392fb2182401432393c2834b04b4b0e812d006e4e0c0d288c924c6174c23788631152199c3a283c70e8a0b5c16c8dbd1b76444c9ef844905560cac87852638d7644da4c3c1632f7523260d29383025a547c01b96f50b9604b417f8d8711910f1e90180c100c636f46dd9113078e261a878c73d0e860fec0be9128878f09e487841a585520a549c1812d0d76069c6c388e32a3e01940d281a105ae498c6dd91131b2a0f1c44a848d099605d49b85263825a547c16488e30336069c15482950d7600dc04884630c8e53742e9846f24c6218c39e8743116a4da48869123089216cc325817d2f6207eaa6ed12d203a4f0e25b976126d14e0e9c186bb0cb211a4230812d006e4f0c709846f10c6219445487f30cce029c3a2814b1766480c0608021002e018c03081a51b7a36ec88996cb06b52ece3a2878f222611245d953c3806e4e8e6bb96f4a1db1cf4bcd4bb385fe2eca806c03708c6191cb7a85dd0ba643b4806978f01454e0e15386bb025a069ca8f92fb1cee430486182c90c8e4da4b5991f0a6cb1d14b97535d85560f1a97dc2a7218d498e01b846f24425f12878c44924c5435ea6e86609c2717742e990f092cf4a6432389669bcf1d0cb9749678bba259a256c4ad1aeb47ac2a14ca38dae1da264fc7752c29196e6518c9f06b504b66ba86bb0d7a04b46f388bd0d524d3c7099139006e024423190d70e7a196c3a2874322e645ac25d81770b665f24bc1850f09a24e8a86bc03721ae052c05387f111525cbc89b50d7806e012489b972f21ae))) (q (ReplayFast.packedGroup 6 0x5e60bc95e282cf059cc0058298c9a5452428c11f2e2520f641e8850ac7f0c7418f80992c7d609e2488478b04b0c6c18c876702fa0fe2c11cd97053235aa41bc83711b960866dd82d319dd607e15b83f2b03b134c36054d7a9ae0bcac0dd807053a3672c0cc04d056e602ab5bc0432d6d605e14b8d9cb02b0c6c18c8a25944a28ac1d38a44b02732a412f8d8ea753025c9d45811812e011c924580f854e36d2bc2c31b063e5e129d4c03b2751533e1a4834d06360c7c0a094cf06256036a338d20b0170c7418c85f704796026025802ab00f0d2c1a4833f069a55fa9d4c31d063e4ea2c02cafb074e2b92c01c1713003148418957ff81de0dcc07a57fdacbe2e5abfdc14d2ff5539ea738f26a943528403a57fba3825dc40089462ae0303241c69700af8f0574be357f980ca212abfbd4830fd15fd61549276afe71cf493b57f189a25bea9b2c2a926c95fbe27b94eb8dae53aabf6c5cb0cbd5fae9ed855cafd3170c30a57e78fde47ac2cf8544afcb060c2ae57e383a23a32bf0c14d207540a681495fcafbf0de409356478086591abeed3f909695f6e47b9588afb30e140a457d785665f5602191f2afa706c4ac957d181925c02989c51702a24c4aa44d48911555f3e3a59114af9b1d0cbe257c78e961512bdec5bf0cad5eb63988656af1f506ca2d578982d24e82411c8230cc15e069d0803d010e037c62d5591806a5642b9ac5bf0cae1b142fe5729a70e21eab93d0bd054e3ccab8fc5d517a95c365cd8b4104222f2ab74c2a9054e434ab67d109054642f2b23c2b12e1932d62eb9196996732d4659835aab033dbc3898f74aaff3314661835aaa5f1b3c10354e78eea3cb2a2acf53029e3c525eacbd5168618745eb537182b65c7a0ccc15b03314d860ad96b2a63705348264e179c2e38641ad41a583360692965c77514d14ae601b87eb10ba0284237846d02965f1a944c0ff037945c63b39796a2db1d7cbcb47558eaa591a5d5c6c70cad023e0478baaa1b305d4848c33107e140de27080cb01dd400e198804925110cae37e84ed0db6180216bc32b2f1e0b5a756c4311227168c0ed42d7a6360b5c1958913250a0744b9380372596028a4dcc9b902a6057c82549b9a06e05548b6491383a226e474a803703a2244c08a907a9b7f5e2481b8159200526e694284d103a200dc0bb85b32d8e1af42ac855f0a42147428f876b0dde1bec078810f236e244cabf89b89a3b1344b6342db82ee5ba216bc32b28ee185c16d8d1d1d5a0b6c15594770c2e0b5c75682db28ee0aac6df4ead85b60caca3b86171a3a074419582db0556392c01b80a3250a1fb426888f7243e5e042374db1a99e051a692c3e901e52eae5d59110960f1dcca7349bf95762c1c30e8b0884df09e4137835a865736c4b6f832a918f26ac30d89be8657436498d832b03a23a5401b80a10fda23dc0e88051263241ea195d4770c2e0a5498d8db121b20b5c0e888c70656233e467815902be4292467d09102b645b2463ce7302b23ab2195c1d121b25e240a58db126360a5401b832b02b241ea195c051212240dca33852125521074467917103820ed4a2480ff04b24ae43fb42d783a200dc23182d7065650ec05088c70b961fb426888f71a4a5c9a195c3310092074401b814b06564dc43ef885d251311bc23685cb09a25ca2195ce7302b63b0216bc33103a200dc2348183065610a4432825904f21fcc3f39561014239cc0a68e5f25520b5caef50d99b625eb4a3b8295263636c46df81d121b24a2474a803701424b2e3f6921f03a25cda944c1d125123b040af8eaca51301240e8928903a2057c893528980a200dc234916d2e6a055442d8865206e470c3f394f3270a45c408784b928aa57d286cd477263636c414a81d102ee3a5486c8051009200dca1d80a128da172c3f6825911ee487c9e892caa1b305dc14a8dbf03a200dc02890d90b9611bc42e85b30d524d8425d913aa1b305dc14a8617013a4a242d986bd11ae44441e08153227a560438994672d9e213c53b4dbf8c2e11a40ba84491b7e0cc4be6842907e209bc39790d900925ef4014823d0dee54babdec0f50df254be35e8768a1b305d4224833107e25ef40e88037065621943f39371194e16cc0fb927d083a4a526d8c2db03a25f4486c42db83a251dc98d97cf1b62185c234846105b6175c6b442db83a251dc98d97cf1b62185c231952f118e0b6c26c90e885b7060c47582daaa5f07446c58d8d2f9e41aca3b931b1b6200f40a5815b029a43a480780c928ce4aa4a9c841d26be125ca9753798b4a5e7a6d8cdb12bba3a526d8c0371d0641ac0288db102b605348749379201d5f461519110a1b307445d590d8af9f5edc98d947703a23a540e895dd21895f3613d84288a87145c2a157cb80be125c24457c78b9613446b24251aa4e09441ad57c39f720a8c7d357c19d160a8c73b57bb94060c2451c57b780be125c95f57b582aa47d2b63c51b02ee5b1abd8c3852b255ebe0ba844903f55e9e3a392c0af2712bc2ae578f807a125c1b2830714050b5608f82d528315dfe01b977da8ba0282bb0c4b927794de60288037255214840c4811526324ef43ef84b90fd6217489785a526f14cd62d29334ae3f053482556f582c603b295cc85d25715b2e12695fca8ef1ad435d9476ad6705547fd5689a14a055480155e183165782b0ac4990115) (q (ReplayFast.packedGroup 6 0x7049968105028d154e2a983e70edd62a6c5f90cb315239fac5fd8bf22a2097c75f58bf84c2099474e56478bba17548bb54a38b7e17ec362865684db486c136964729461d143a586bd225562ee17f951ea947010ca51921b04da591c89387470d7a44f2b23c0432946591c888826d2436442c3a186bd2229418684785d520c11bb63769098a71f1b6c36a852ca4a34acc3de938e9aeb35d4453506988d241a437690ae90ff136443f854494eb145cbb94a6f8db61b1c27646ed8dda41ac2eb909a8ddb174c2ea906284db1bb41364327a4a20c9a376d21b2c8e010ca5186bd0edd1906265848500550d7e035812684db09b453b96392c8e025cc5d8395146d09b61368a5284230844861426d90b2591c4c08a2905d20d7c31c826d0dda29ba1afc8592c8e010c8f994a306be0c1c4fb435f86be1904537861b14ea1af4354862a8c83118435e988a86bf260451490c3042229bc247846084db185c32086390c6227dc5378a7506be0844121826cb17b1af435d88d6b177010c8f98309148a1af4055964702e6294c25e8a670f46445483f839b03aa28a406e89a4b17325241c880c90a5651c2c5bc2bf23e5530601994c0aa0752eca2f54a183165282400c1511002062c00181d90fc650faa63c5272a0651cc0d995ab298d62d633584b4b167052c45c54a984ca51b29bdc04b093a5b0423b86fd2976138ca2f4d35ad7234d2944c04b293a11e2033d2a928ce05b4033937aa47b053491e526bab4a4a2291ed1f50fd256a25fbc18d029a4974ad44845908a102a5e4c41708b12f1ebcf87de88cf119c0ff87ce966714ac29485ee898f131c2628146966355843ef885d2ae9261616e93528e9b1c8c3a68389aac60e224bec3712ced25e618c837106b524ee204923c8f671eccc394935877a0eac5fa46e78dce49aca544933926626144bc856b126924ce499897d0aca24ea597cb2f178e2cc42b58bd2965f2f24597856316652f262b2856717910e761ce83b7075e2fdac58c34306aa049ac57c4d10a7962b6020849300be022ac4cd8993157097cc54c2692185626675582611cf555c6ab89898b0cf1e64c335835892e5e52b71c09b2dc5424e12990929b2b361c6ca4aa189762a82a52c0c92949602e026980a8817102cc1a4851807a2142a34c52328d161ee085987aa6ef12dc9bb4d3582ea34d2a38c09b28e14dd625b93748e6b12bc39a58a78e6212d203bc26900ed62962cf95b6ae43584401d862f06c94bce0c5859f09b2145c979953d2e4221eac51c0c9294a34a2b29c7132ca55176a2e9500b143138c2f7589f800e5622c4ec0bf05be4f7ac4dc5ab221922ce02f88b2900b055425d818b270e1fa4a7f800100062012c4cd23f2221625ea79903098b3017c62c55d980625762a5cc64729725212c4ac6db0bf9624e14d8216b123011c2f5573fa73e5cfc3fb588f809617aaaaec6472ab947f616991fcafcf13640ad97e72a95623635e85b8b0770a9c323983ab1171bc4b4f92e0b1134e7cc43c7f52689621624792ccb107139cc40c04b2b8d52b625d94acaea31ad416b4329886a0454194530da61a1fea9ead75127791dc69ea9384819b1c4c88a406780ce0334244810b0ee161fe243987da7ae4f6ac3dc57b27b55f3e3a197ceaef70a84bbd587987e20fecc3bc72f072d07c608f817503e156460af9590b0eb00d405158738d2a61c62118786803b008c00e8088b0df0a6415090e8b0db60dc170586b8db646dac34c42105cd619e3c88797182d1b7e1a686df09ed3ca6c2f8f28b0cb0a9c15090c8b0c7617cc30d11d0baa3c8ac2fc5d30bae3caab19d633016d5f6e01e95f4aa5b5f6c3fc53998fda487c9cc540dab4e019424588e32406042ca06952cb09714840b68558ae031a5c12997e8a93334c40ad9499110a00043f994fead7714acb8054d5ad82124c02f94d530954e569ca96baa8431d6ca1055b38b9656cac2ec43103bd616e30893aab0b301044b084770dfa60f62df85fcaa53194402f9693307a130c2444ff99ff254a291ac51b2469615e02f848b0c520222b7bc5a52ded615624e9626b0a7005c034889508f103e63f491c3273e03e20b7c16f266161460bf922ca657191c99546f38de61c72c27c1b10b115376a66803300a25372c26c5a314315e76150964d0fe21fbc45491eb274e12acbce53798a364de2c25d6c127565a4ac24c8e3097e15ecad358478b4a146c3b398458306156aba2c45d14010e561ca87392e89610e01780a6ab5705bcb155583814a1fc43f788a923d64e3e9c78664a72b060c064958328cd18ae315871711ae1b1c1a186148c6718cc3784d2981925bf404d86d11a5200fc9af95ab02364e541ad55ab8192482ca1295df09da1314ad546d18d861b42694c6df0d9613b2572c1551a510e962fb96c0873f0e941cf8ae515be0e745704ae5875e0e8c572566f809259ba080c0ff020202f2c20c791148960fe4648a68b07b5274b60583b8e8649dac1cc7131ea560de9018421017960d639383868aef15dc25a51e180724784237583382aa0282c18c0510316201400193bcad170144b45582f8de61c6ac16c64d223d5ece24997b2b057019424556f5807a5bd2c12c31b063e066c0b18140adeb0c6418f811f2de9600636586df06320c7c27680f4a3c700f48f1464b8ece192a63fc26504c231faaf1c2b73049) (ReplayFast.packedGroup 6 0x16f422d834f0c2a1a84207422d819a28cc37f861706e61154359822d0b7a103e48285fa845b037439d80e50f86157c3dc86b308aa110c0668681055a0dcc0698303013e0c2c1168413024e020403d8c2d24723ff40dc9383137e1c44bb28aad0a0a354a066c73b01ba104c1818309013e0c2c0728a710ee625bc066878f0f86103a4bbcaa90abe1f0c8e5867312ed2bb622095a492df1a04072873b14662bb48e4837301a603741198309013e104c4b74a718e761a0451980dd06e6034c11984130612027c18580e514e22bb48e4896f824e11549ff8617096211dc2ac871324ae44540e7896e95db1c3c12a93830882017cad24a7194aa1ee4066ca7115da033455ccab90c3a2bfa576cc050c3a2d5a538cb3f0c3a2eea066c3a901991cee1b98a7103de017c09344cf899e1cec3704a7183de0dcc3408127097a4722519c4130d020c2404f830b045a039418c92fd01c2037411c82ad04062b545388a3303de1f2c22d84bd23925692519ca6314661e5c576850516092bb61848aed222a0ea45054aed88aa11443e1855f155d2b56386841927052ade3cb879d18a9027e2098a350612027c5064a73985a06e24bac41708825a0c7fe409f86e608b453680d312ea027c03d8a5092eb241cc62409f94a2037404f89c0918f07bc093409f86e61a0411680dd14da034c11282ad021e0ea46cf8f311d16027c48398c5009e01bc3ef885d08de44244828441177908b61858373045a25d446389058926049a463c3090d0201244ba84bd0d02172c11c820312ea08b4482841314e6499422d83530832105406e85cb25fa030c9e897870472039418c82ad02822b54463975b156d2b5630b85ff08fe1a8456a8aed1e66174c8888f01029e3c5a576c58b05ae36fc5768b2f05524422576d10d02b2425a56ac58b155a2b5416b911895ab3d6c2e98f70956f231c55ad3510ab1231e7fe88c694e708b4340841301ca0c64228870f01ba1acc3e182ad0abe2abc5768c11199652d46eb422d8d0211042e583090459293e3c88b8492f725ec55b8ac507562ad24bdc58b265e2cbc1e083a916b525d6528861f13d508b697e80e10472080c9c18711045925165b29382920b172c3408019004e0c2411c468181ca0dcc18c96e1248a26048e380dd0d861a0400f8027096224142ae89450616293cb3e83030882095c94a494581ca471c34080dd096215741b996e1120a260418580dd01ca293cb3e81ef128a187c4bf897512da13e423f897a949f24ac30f891a8d030dcc92286c70d86037407091c713025b8430b841301ca0c64527938308a210643408295061629cc30a948d2d56120c23d86a1015242ec047986315a929ce5398b23181e2c746258c4d189e0ea45c5c79122292c8e61a8a6c94e7304488a8a730c36588a539ca730c3e2e2c3c88b8c8d030c2c06e80d3082e05041b980e1238e2604b70868106125234b55848314051a062208617061202a45ea868115da1ad488885d520c23c840a6900895db2b6430c8ad6949f0dcc92286c306320d3ca2580e101ba0dccb70898101a60c640728413238e4914361956316ca0c24054834f0d8a2bb45278b230d03304c30c861f0d01304e5f08ad9075a2ea2591c303021e2c8c0f394190186304c35a911098a32d0430f8bce982717547908e7b12223eaa591c3090c2e116c3e586b30abe44442ea906121aa3c840ad98da949f0c0c60890bb0d42293c359845a949f043c0f781e728325e0c22a80c3222a1e1c5918a4f171e187c30d8c56949f445430b8a4f0e26485c3c98b90949f186c1078a4f21a92c8e6098ac39646186c5614c138c2e60e430f97c328da5f02608cc1107560f0455b861f15e1304660883a9158a187c5934c119826186c5ad4aed86122bb40f7845517aa314456acad507820ea46084c5197aa445485d86a10f0e30fc61a8a6a987f314c6288793187d30d630e89f095db0c2422d87cb0d66157c0938081185a2bb485d8a0a985b36c40a04aed9ffe2b565908aed07562b525b2c24f16c930761d590ba977b0dcc18c944b2d552d9612a96aa968b14ec29c8a56949f14ec29c8c348d032b045a283c11715103e5b28a4f0c3a2c045f68c2d183a307c5de8c2b0a72103c34086e91abd2d964fa89f3169a2d9c55c8b6f16e22cfc5b2840f0d0214dc3718d5f878255a2209c0dd0825354e557910d19a637fc7058b1185521d2cac14aaf955e32f4668815d19952abe5578ddb02b2357a557c15b02be354a209c41331712ab65568aaf161a15ac58d4aaf8ace15945884aad955e2ab42b18ab2b1c7018c05e58e1b1be26ec29a89b6b1bf270c52d853714cd6376c6e829d05524562c6ecf45053e3dc2c6dcad315b614d456858c5a7fe5b82b55c0e12d55558e12498c48817558c20558d9aa561232965c59725955f6e08f97daa8bb00bca2e58d78e86294aabcd5792ef163562d586bea6671344c404dc78a2e4ccc6e358d38b3a1d0c6e352c18e864b02c68c487091216f412a86e1112a14ac32ac6550969633e2758ac8aaf30194abc951eaec3063cbb058cd8d624442c65d4771ea55076019941d25316326a80815b25c5631e0c794ac92fb44240e88f30844f089c4be58c5848a00aac61c5c1005563063988784b17f060c10e58b38a361d6ca72855b09a262caa44c037291247ba0a3c09923c904163c484250376))))) (q (q (q (ReplayFast.packedGroup 6 0x17cb55444581ba039411680cd06e6049c222896e88a70dcc06d80dd045a03341a983190dea2604111871b08a6049c35588eb2d551aae03d89b48887007439640db924a03741168ad5003a104c06d86ab0e5a03944af855f0886211429a90fc908b0dcc56d8505164e1bd479791012cca55c2355c413045a249406e801d15aa036c072895f0d560a74396855f08863cd429a89c28d5708b406e89ac81b703944df86ab15b62b4456e8acb15b21c8c3c89115108a233406d89768d5728cc3558a2c946743e49a491108d571aac8874a2da22a275e4e189c50f2227024dfc3730dea1f1c38d46398c72597a4becaf1164e0eac56c49778f962b4a4bacb490c3e2f6a4b7c9b72806568a4a2c5051381249e3ce87931651249606e922c88872bac2218b188f732ae4580476d937a270430f89aa8c870374321472d83de5d1a321c413019a105cb41422d819a105c209814b2d0608b40f7872d019a052ca1b95a4845b052c0668417082608b4b4186430e5b1cb43b6814f02a63c223b6cef302b23fea396cf31202a053483846af89621562352c6a50a6e14e461c46a5986614ec6204643829648b22e4c2050dc115ae0a58b4531bd159672d8e2f02a63aa22b1cb750a762e0a116c41315aa03341a98417088a08b4a01814b2d0603942b287030ad6158c2e486430e56215a321ca5b0c63141453b45c98b920eb451785051469172629c911520661e740958a348ad7500c5188a6514d21624292885714ce0eb45c5456582965a0c2b2817308a1159622091b70d921b5c3b685651462295c4ec8a67025614ec1d690328acb158c2b38a790a0a29722b1c9d508b714144ed44418ad611044ef856313ad1146997910c845b052c07283730632157c37d9677045a081455a422d81ca08b496744418aca159c530422d86e6052c072855f2cee1beca839403063212c4396851d26a25aac3b595f10b92120c5258a490a0a2942066c373003a115c9c1841303ce07acb4181ef0e161c4422c8ad501ca0334220822d2436157c3ad8ccb058655c4ab744419a465d940a981570882369c388921b0abe1d6c66d8cc705860a7c597444199a6486c6ff40cdaeca1c44066422d82e6190a066caad1b55027e0f380cc803b11041b9801d01ca5b8497080dd245a08b404f86b5223626f4a3b895487530ea4495444387562b4a220c0dd003a471c0728373082608b4184830b0d72110c46386a50d5e49143628981245a049c220878708a2116c5788b27183a2b6222dc45b0f3a13e63cb8b2a88b74454282895e88a32bac58c8c1d15a5110e07097a085fb2c5c58c87911635073e0349740803b08b406e81cf28060bf400e89c085fb037411680e5136d0076282801d045a03744dd401d897a00720e7c7cb05fa0dcc072822d01ba007422a812700f6110c04f83a92d56080c35c81ce87532494282892685fb0074070837308aa049c041807b05fa039411680dd0f960ea217ec3190e16597c31c84510c62080c17e86b287530c64584892b162e5aac27c8203161e1c4422842fd85fa095a116c22d0296104cb41946703ce0ea2116c3090296241404f86bb0d0207bc22a814b01ca116c3dc822d1dfe3d4c0ab8f6688b70c2c04f86bb0d0207bc07084410612052c07292e108b6632ca3b8eff19ae055c9c18f670d66471c2af422d845a443a482c0e101511ace10182388c87190c3598ae51bb51ace0af81531a5d190e1ab835319a232cc0ab8cca8c1f05447c443a98296104c1b9831901a648b44ba8aaf137e4e0a00ec8fd0826037400e8427136a5eec1d48a2c855b1f1c45d422d82a6057c82441cf9b664e0a00ec1cf01ba0dcc922809f0826039400e822d03de079c22a9683222a0ab435d8f5312ee40d48b5859d2a9d08b61b981cf0826491406e82ad013e0c2435d86b50d7a3d4c93295852d061a044d6401d86e6073c18492450616027c9b18203003a08b45769382845b1c2c38786431bc1073e37f896f01c20c2406e80a901ca11ec04f8413039e08b47a9916b0c1e4994359897d2221183eb41903502aa26d2116c6c30df61bd437f896f01c20c2406e80a9066a0c2c20986b90d5e190c9329683045a3ff4482422d888225120e7c6c30df61bd437f896f01c20c2406e80a901a60c2c20983730632073c4ba9383137e08b43078642937f5a0c0f38da3019908b637d86ff013e104c06e80e501c211ec18480a9039e116c07080dd015208b24b7c6ff01ca1bec1858309013e104c1b980e101ba0cd4a33921b1aca157c0f789050d025e84093495f95a22ba41d58b0a92ab3ca47ae492d84ea049a482c1cf21762b3a13ac27528451ceea3b911a8ad729a452f856b13b11a0634094551dfd1a06340903502b24002340c153029a423a22dd03f22ca054c7ae440f881e45a4888440f8e8e1d148bc43c185524472116d4771e71027e30b965f013d073e5818ae707562b3a066c41714e5027e35a80e51466037439d80cd045a1ee404f81cf0d020ab41b9841306060c24185831908b61dbc389840f222a25d41e093830c3a1c4455347b98abe472c28f85588b17162c556910c88b70d5c1a7944b24710f0622d850517820f0461d445b98860eb4606440f937e141458a861d1579073e37f80dd06e60c2430b841301ca1c3c207844127062d9425885590e26445493a81cf12aa257c1d4892c881f) (ReplayFast.packedGroup 6 0xec0544563a6e25a2221fd44320f506661b9843f03de049c03f801d07c20f7c1ee84b30ac610fc0f7807d00f60f2c1b9831901c2034c1988537013e5a0c4da815b03320a9cb444563941e26b429d8a048a6f1f2c29b4539aac60a2a29bc08108be0d4caa644b380fe293400e83e107ba01fc5018539096510fe21f801d07ba110400e83df07c2114429b45398cba294a29bc43f00fe00741f08a4b14a612cc32e856714d912ce03e807b224d10fe03f83898dea1c2c00e83730632597c38d844d087e049c9c18277284501fe38f807e81073ca4c30895480ff00741ee837300fe125c463844080ff158c259807d00f600741ee83df07c214e429b856b010601fc1c480a90b163db47a18f690892197478883310b463c941078b828b1701f403d801d066242fc15391268ad701f403d801d07ba0f7c1b9812701c20cc422480a92196454c1538f428713158c29c853700fa43f400e83df00f614e404184490876034c19883cb0102027c61683e10712298c2b3c50514b114e61b98497118d14de00e83df07c2114203cc6a500f1110ec6d853708862f4229bc53b0a722efa241c537090614e429a8aba8a6f2dec5c185371589158e03e807b003a0f741ef83e101c20cc405485630ace133ec3784ce8acf12f42284563897a1102259c07d00f600741ee83df07c2112c07083310f9612cc22080a908b61144267cf6905363c92259c3dd07be02a419892410881120e2b18abc888714dc5e24441941228342828a0484e7105c13981b888275c9c88e438994ee27d453684130cba083c807407d81a601f2139c08108bd01f603e801d07be0f8413985a5236e1324bf54273871209cc387961084e70074139841907be0e2456a83e101ca11041b9831926be2d942464273803a0ccc00e83e107be039422083892f260f2c18c827301c2017c221445baef64902221c02b0b8a1232220c4b10ab90e2603e81ef288109ce9a884ce81b75d94220407d803a0f7c1f080e50abd01ee00e83dd07be01ec072821c80f700741f083dd00fa036c22182730cf212fc327807b0662081cb5540db86320dcc00e83e107960f7c1ee807d15aa110c06d96ed0f96500cb5b83312fa21a7c35a86ad097a0a2c33c97e916d6430c1c482ada4aa0ab477f815b20010ab6156925481b75bb40f781e7087a0474226814501b61102221c07d15aa00741f083dd2dda0f7c1e5944103de079c21e844d028a036c9c184418e161c442208d331c1e110c209440986ae368a03ec6b500f90db6bf09094855b05440aa8f1480fb01f400e83e107ba0f7c1e5839906e61ab4156836d01ca087407080d30662102404f822d80c608b2204c34f019a196422898a9135627dc4f689f513de279c4e386e50f3a1024095874c88a738a47a382651e3d11462b598e0888b1c4c77f44438886111409589bb0f3a270a222ca370f3a28c2221c9d90f3a2772209c9c1146a04ac4ed4389935626f410789ac86db0dcc1a780cd2a8509ce2598678845b0d3c1ab822c849342847b2814d208d08c62ce85911ee908b604c821faa4e480a06dd6ed0b1101f6072801d07ba0f7c125821d00fa036c13b8083055a4494528958f1499036e00e830b01b60cc4acd40db8492092c245407d803a0f7c1b983e1069e0c2c066807d31c103360f787cb08bd01f600e83e106160d3c1b9807d08be1f2c2b5407d803a0f840f7856a80f32c8458285351625007600e837300f20d3c22b81ef00fa0394122824901c2034c066802b11f6241c28288fe819b2604139965e80fb0dcc00e8079069e115c0f581e703de116420980e500fa0334b3b87b104060384069968300d223ec01580970e06242c35788ef0ace1142066c373003a01e41a784590f8e033406d8413146a0dcc00e8079069e115c0f784130a0a28c206dc0cd06e6007403c834f08ae07bc03e84590f1e079c10f853b0dd20eb406d88d5101207140b0812b08b6276210fc373003a01e41a7845703de299c31880cd81ca296c1b9801d00f20d3c22b81eb03de03942af8a5700fa0dcc00e8079069e115c0f581e70826039429c80cd1676302c09583ad2d0640ca066c07d0a720dcc00e8079069e11643c7845703ce104c07286e3019a087c30e822d075a43e4134811f1d5108b6072895d16ca302210fc78f0a721b8c1b688c5111a28bc06dc3ad2cfd03365968b59081204ac1d68723071259fa03ec07d003a01e41b9834f08ae07ac0f780e5088626ea03ec373003a01e41a787c708b101e606d86172cbe036c06e80d3045a0074066861706e60a2c918807d00f2020c10f89210055033606d80dd045a03343b64225844a2b0c58f4225844a2afc30c8ac0844b187430f8b1c819b190c49280dd08a6039400e872d0abe036c30b80d3045a033420b835315aa104c1b98231088a120c34e82250902162c4be897b0c3a2bbc59283ab15ad08961b996e1044a5aaa34ec92b1252246a241c6ff063216f444a848308fe1a34c6284b1099d11161b986ff2dc208cc00e872d01b6185c06e822d01ca11dc3dc9253112a1a7422e811f0889114e00e845281b70dcc06d86fb0d561efc38d46ab803a036c229c6ab08a6037411680e5137614144db46ab83de1f1422e4453845a03744e04443928a26da06dc453045a249406d8443003a1114355811f058e2116358845c8d57039411180dd0752)) (q (ReplayFast.packedGroup 6 0x185c1a5834907be0b9c36c86cb067e32a465282d30d621e1c38c8cad0c7e12f450c8a1d0f2e28821d4c6e50c2e09241ef83a90c0618e4654863118be190e3238661114222ac8e187f323be0004051463984d201443738cdd3042475a301cd1318c6180c6588443a5320f2e8de948487531b9430b83df0cb209241a5834905ce1b7436583cb0752172c2fd86753022013c247844318c609a45a6444398f209a431c43cb8c2e0f7c1e584430c8617546c795770dcd190e1ef86590c2e1b2c36e85fd079660845a844438cb2185c36586dd0bfa344c6318647244a1a9467c42b599de0f7c36986ad0c4e181c12482b527521a74b608db507be36ec16984bb0c8e1a1c45787eb0f7a190c65f948b19990ad663c83490db20f7c36986b70f0e1ab4124834b05ce0cfc1a682b51c2e38743818cdd25321fa48e187f1115219d422192872ad64e9c25c81890dd11c0e36983490d5a0d341a5833f1c2e189c31683a9242a604c6c78dfb0bba27c2372c6e50d6e36ba372c6e50dff1ab46d746e58dca0f7c252c4950d7d0ad602882d30dce129417b825f273e1fdc3fe87eb0f7a22d494c82b51b26362c21a8de7154234fc6c1879b0b66286215ac2b50c8e2a8437f8ce125ee0ea237fc7952e5d0ad670d8cd9085e011488882b524b11bd61698a14894b01441a486d90f0e0d2c19f834d105620a43de91c3273e55ac05b8e171c3a062425284b9274e1ba6706963b1c011b961ef834906960b9c33a8a148d5f05fca1b46ab858227ea124c3df06960cfc35582492c220a4233ad8211b2d18fe5f58b9517da19d430c8be884930f7c35582590db21b2c1a4833f0c6e1adc35686af050218fc6e98e1d19521b9422c876b04923792372cdd30dca337494c87f1105e608417a46e5808a0ad49b5463f9b2e0f7c355863f0d6e122c027825906960d2417386e48dcf0b4c25d96328dcb0d2436c87873042286c510867f2c6633ba357c34b067e584414446ab8c5e1b4a34ec03f2e2d114618c831f23c5110e3238dba8817102c3a7436386c61b9a1efc69f1b6a1aa422886a308861a9c1ef833f06960a4436e86cb0d3a1aacb1885fd1ade31fc2ea89f08d57441c36c86cb06920cfc18d831908b21dac6e1874504ae605234ec33f0d961c641a582910db20d2418c86ab2c6211643b5869d04d227d44f289e913ee0ecc3cf91148d571b7436583cb0bfa27c4448848f13d51a9624792148d3b32b41248c84890722445358a0b14da0c1c30e844088a34ea4221c6a91b2e1144353869f0d5236d4241844304b2601c18d8dc11a8e5e7421a8da505f620ac3f595513019110e35186a90d3e1a9c22884831b6a0d2c1a4833f069a110c01f970b093a11dcabf8dc11a8e5e742738da4888735ac351869f08a236d436586dd0bfa5b043548daf04c2110a321d5d530ea00dc6bd44839b6a1b643658349067e0c6418f803d10a25bd408f84d101da052c0bb81750ed211642418ce104923322241c0a50fde34846d291eb1b821d0c2a144518d4e1a7c35486a308a236d419f834b0522120c63c833f0d961c646d782691b82330c96393290fe210d44548d470cce4edc3cf87a11b4a16cc5c04639ac660bd425294e3105518c62e5834b06920cfc1a6865b0baa174c638847b1915120e2418dae8c07172c68285d50ba633ac23d8cf88c0316942b3c51b3089120e2e585d50ba635ac6d0847b809a5c5a228c6a91b2d110e44882c1168511064fa89f30c3227c21efc6a31b5d0f2ec55834b06920cfc1a6865b04c231c21d4c0452e2d0e2625e8aaa84e7123cabc425794520e6c51b4249885e6052116c7f101c222a426897530ccd01ee2f99502803b01ec1b9801d024d01f65328a670f2229a200ec01d07ba0f7c482801d089201f4241838907ba0f7c1f080e5066208b203dc11f003a0cc403d422ba1f60a84799407b81ca120c00e807b2ae608ac225838907ba0f7c1f0822d88a210ec220422b803a0f741ef856680f70074198807a81c300dc948847080f701ec37f80e50c060384b49860081c300741e583dd00f60dcc221860307be11ec06980e101ca08ac18c86cf0db616f42e0822d04e6095c20c805f003a0f7c1f084830abe0e2401583a912e6228c8db89330491095e18c938326be095a30fc6693079180e070822b2f41036e38680da845701ec1b9822a890701ec1b981ef0f96120c115c22b061618dc22f834f0515171629397d08a6f1e444fc44b3a7b2180a241c4bd03de0dcc09380e12c4111eeb6196b708c1110e20a830308bd0e2603d8639071110ee79a90fd053242fa1b6c36d1eb1066620c838e82570a8487e409f9e9a1d0c7a4407b81ca01ea03fc443041e120a03dc0e1003a0f741ef80a9096601fc23d8331033201ec1f0809f025610ec0f7845088773c5c78785dd1e0d04ae00e83df09660f8422887cb06e600741f083cb07be0f7403d807f03320cc4070847b096602a404f812b038a0c64069822d0a6e10ec49645378a6e3c8c77c8f5f1ec63d040a8829b0e862b6a29bc9b502a23c042ee8ef08257336c66085dd199d027e00e83e107be12cc03c81ef01c20f74054807f08f6034c0cc83cb06e60c640938537013e5a0c2e28f0f1dde13645828b390256301a2e2ca5909b23be4772815103162ac2116d683013e08b49a9458b9ed23d642ee8f248ad7490414d8f1c8acf) (q (ReplayFast.packedGroup 6 0x10fc78448298322565428c8d2c843b0a8410e907a8feb032c3fa48099b0e33a23fac04903060cc427080f48deb148c25a421d843a0a6482e869f0bda41e42e585f720e600dc23788630faa1bd473382690c4a1c4c358907e8deb41f46a58d4705d200fc24b954d1f2a0b8c37a421d853a0a6414a821d20e2417483a86b120fe167435690790d6241fc389869f066259bc11b920f2c16584a3b0c76116521e6c58b47618f321e8c58d421da0e2060ca2d8d4b1a8e0874257876128f51f1e2d398b28f63123c9fe476d89720b4c3ba868a8e9b60dc0de472d80a25302034c0690c26122a37fc51127620ee429e46e98e96533426c95488dbb0144ab087f523bd1b66306987e8d7314449db87430b2653d4453467584ca2cc232dc2a7253118dea0988628c6300dc0aa862d8a2e54f223ec04b08fa51a403d461d8e96570a30dc26520d51866c24940c8bfb0dec38c442186620124b9543ed88425bfa1f0c3ed10ad0a1e3d883e108b104ee09d8900821b0434ab2427789a256ca08ec0ef01e60cc40c340898112017402d82868113021c0448277023911ee32384bb10e1110630b947687bf125c4e94393854e56da185d1c52d150a3e8e19594849305340c589a8847b1c4c08a89a284274de43ef421186960cfc148970a841f0c2c10786ff042608446da829b1ad5084e10986ad0725084e1088213078e0924108829506960d2419f831d069a0c641ef8637051e08f21efc211052a0d2c1a4833f063a0d3418c8235051f0114abf4249851e084414a834b067e0a4412443c784220a5401f925905020e4e6d7820f8c2e0f1c34f86d32c22084414a83c7051e083cc11980b0616368404e981b0c2e0d2c19f8319052208dc2e586732876052c1c943c7851e365c107821104270a846da420f8c2e0d2c1a4833f069a083c109957f04220a3c14a834b067e581c14882491ad50c2e1478d968427083c6b580ad1985083e107828f0422605c6cb420f8616601c0bc8617067e0c2c35883490db21a7c3c3828f04220a541a582e10da60824145831b0632117c1f98673041e0f1c33a420f863211ec107821316950f1e30b830b0d3e1b4c147833f0696082414586cb0d621c641a482e1256e31fc220430b9b6a0a3c108829b1b2d0a3e1368cc304221ad4c0786b51b6a1af435a86d90d960a3c3b4828f0d6a1aec10882951ad6092418585fd04220a5418d831903060fc2147c26d0d6a1aec108829506360c646b5824906160fcc66182a91b39092636e86cb063a0c6411a8237009a17ea108c28f078e09241ef86dd0db21b2c1a4833f06321aec35a86bd0da6384470d87870e32547c15a830105fe17ec30d8237042218645ea461b97762f7c5ee84bd0f2e2f322fec6d90d961ad435e876a890700bc93b428f84920f1c14786b90cb202641ef86dd0db21b2c18d83192a3e0c0c17f865709060fcc1f892c90ed1120e32c86d90d960c6c18c876b0e590ac603295a70c5a1232147c3c7049262ec12483c701020a3c90882b0851f0f1c1ef86d30cb21b74365828f056a17ea147c33f0d96092435e8719078e0f7c369808106960c6468d828f0422120c70a971f1b2508465eb8b47173a2f7430d8210890709241e3808106960cfc18c8d1b051e0d2436c83df0d7a1e1c2418bdb17422d244ba8210890709241e3808106960cfc18c8d1b051e1b2c35e871907be1b4c37486470cb21dd43c88797090618c42fe8b6b097a31422fec31b0632430c66a8e0700625c3492397d30b5a16941564483867e1b2c38c86d917aa2f645e58e070b4a1da21e3c24907be0f1c35d86d32c2111ee19f86cb0e322d445f38bf117e62fbc3cc861d1c29110e4689298878f0f1cc038c790492120c2fe847b0b961ba422185fd04921aec19f86cb0d7a1c641a486d907be1e1c35a8e1b091e5eec528879914a917f612486b5078e17f488e82d719b117f612486bb078e17f46f881d119a917f637486470bfa48946d045fd84921ad41e38c8b05ae317a241c2490d761ad41e386e90e9a196c241911d0f8e362c68695dd19b1120e12486bb067e0f7c36986cb0d7a1c6435a86dd0bfa1ba41e3874d0906196e1a58349067e0d347088df10cb633544b390c28e9b092435d86b500961b2c36e85fd0967123c23c43c784921b7436583c710b21aec24792150d6a17f21e3c2490d760ac612483df0dba1b64365834b06920cfc36983c7191637c435a86bd10b217ec6fb87870e3237f41478d7b2e3e2dac1328309056212f43b586e4878f092436e86cb0eda082425986b506960cfc3b68209051e00e4365874d0e320d2436c83df0f0e1b4c37482491012175c5b58bd5078e12f418482b10f8e386c3b582650dc9202601c971d1c211db612486b510121db442c90c2901321646c547c78d6a32923b6c6e90492191c912885918e11d3635e824888f7013423d830726d51ba61ef8dba84930924374951e8e5b2e7c6ce470385c20302374c34b06920f7c17046e596c22e3c3ca879f0f42311a34ec037078d18fe2ca942a8c734da4a3a8de68c072adc61f42b5891e60aa124cd97056a584412443a981be0232124c2b50dca185c124834b06920f7c17386d90d960cfc1d486031a1a318c35882690f0e1c6468b867516aa18fc5a984bd0f2e2d3a301c6e504920d2c1a483df05ce180c134867513c5180e1d482b50dca) (ReplayFast.packedGroup 6 0x407a2fbd6bb27225bea2e4d3e309d6138ca0d85f70b9131560ad815922dd314ec3692028ec31d8457b4c5182be0554c4b910c989f0a748844c4d853a444a625c2f1147d312614e910a9887047caef4c418fd621748018c3f829654c261dd2a91de530e6a728c3589d251ea619c7f52df65aecb814c2d8312062cb824c2589ce24b44124c1d856e516a1c6c1750841059628b975e828b05941c681449833006cacf4c138ca22faa269c4db09a622b2608d53926bd303e740849f21dd303612c836a98174efc0e04c0989b23f2a603c17728413016a798ef097e753cc8034aa582be5e9a33ac0330ce913362668aa497b72f6c8164bf1a7a6338a5f7d76727152ee62e98bb897db53cc72a4beb8a4a12d2207c40f22f92f9e22e8bdd14712f960c490ff2a0a404a5f1d631221d2f860408fbc97bf205cb16427784ee5f1a2c6c35906a606e42c64185830a48b25eecbc1220e10c487c4bdb819223348ac45ef89c65aec2f74bd98e964aaa5ebc4d12f8d2f560b48bcd81922f2ea529470978b10b4b994bc39d0254147284bc1885a4cfa307c15d0c1d2efe0ae81511cad197e04a94da8a6314c432f4bbd8e5614b22e4c2b70b9219e25ddc2a120dd2ee626c846a976f09c49d248238f7a5fb2254c6450cc1004e00984a91046085a5d0d47721292e76a3b9072972b1d0c3d24b8d805e00cc7874b8b8a2e219a5bdc15f26ad08e611c8237040a1c043704b6b819260225b2c1632d0525869d6896096c3064425c8155288d193e32784b496b70874abd4b59813614ac96d4b578dfa4c025aad7cb2c225b04b498629246e62b2152c74b05490cde064804328e6050ca5281c112be03fc0849425066e03b253bc7950f3229da2a8c5510a9e0fea519c6471465204e08a881323992d4e1f5958c96a3124ca94944491a713bcbe547899a9a2092375c41f30521e2212ac6eb11a5093e127825500550e3e99698a7071d2d3676882611d092d2e2d9855e923324640a692a4923324647fd4b47891e1224c298486968b62ac8ab826904ca43321ffc35d07fd2cfe04c82e2967710b49714b3982fe3f5a598c34525c92cbe1a3835308b126060ba8980965b52dc910956c96570fbc9374b29853e41ea592c6b70d5a1dba591c34706a6115a578c7c315e114c6298884296433b3c755874b1d7d2c7e2eb85dd22b907be0f791ce963b00dca404b1b82fe02aa1ffc3b32cf50e1e39183ff07420e1a58cc24730d10e9e1d38362962b3d3c3a58f5896273c443a58f0c907312bc41c42d588a20b52514c081145116d60be85b4850f106414348ef8b4e23ba066c379019924d61db893491ff146cb7b47c5806e11ba203c3ab080d154e3e285528bfb1bbc2fe44c9899223fa587c4192eb903e601780f896170484bb44b0982a24bca16dc16705b52c160ae9408960706447fd4b018af606f257fc63b2d3d2bce37d872f07aa1daa578c30908b92bbe39491ca95db05548bb43c19e660f048844aeb84564472574d69f16fa03ca172c42505c928767dd8a1d21f52b965729141086a422a572c42f0862420256ec34324392b6eb678f3295b337742a04ad782aa40c256ac2a1227924c6017893095a709a436e4ad18a0e14245c04acf8dee17ea32ac4d90c6108be29286548447088c117802a840f00acc6193ff040d2b2e1a29292958b60141cd83b315e52b0e04d852123c92b06a2792d6957f155c075855a957b03c4bb780ec9577012419882b702ea40a255cd44509ed2ade0288c30910314442c988808f7f145cae145fd8f7e17f255ac5252be12ac688a829d220d2abe7e794771fbd24ce079893313012ab615086e705a600048fc4aab89224eca4f2c37d13c92aa620b81e308ad2a4e54985070a162f0a553d30500525bf23cfc79f0f322e4a539c527309d219eade8866898b13142764a71882e10540604a6b8d22547a113c3eb044d0c161bb830508b1298e1b783dd08ad298628d855a94bb629c6124a5ba8c2030a52cc025003203b252bc36f07ba1162526d2a129d9292601a82a3014528de27084e925b528d68bc964721b928ce9cf82d30976524a517c42d02b247da516c2991e6528a695b82472d692876169911e94370a54b03845b8ad6116c79d495d946655c414f8f2e8ad7116c2b5494592ba2512152c51702ae0a94bb685409417136444049f3853231724f3c037273257524f2c24707d9278e2e586b88c6f18dc23849db806e57524e3c2b72f1d239647293b3002e48122aec51f0e5615722e4c7530ec64f8c2fb84e30b9224924e1c331056e0fea2dac5b52cc527068e18647107e002c8ef49bf8bae227a4dbc77513f126ae2688c3092fb4d44aaa497b8e221c3c24349778ece1d7c35f4975a6de4d124b9c295257125be6238c490f3e30624b3c6112e71137e9a884df25b5257e1a28341038125764ae8bb70f222ed24aec7990f2a2f824a2cbe517721e7c5f149339a4a03ba496c04b09ce4e52495c5292be124a624b9856924b0adcb3749218a221d0ca1c490b84be00c436e49078e564ab2482c34f06820a4247fc57f2b9518be31791b891f7105c0e048ef8a3659ca0bdd29b02f6234600b82ff240523362938142918f1d0cbb692c0918b123c30c48a389a25a5244ac64729bd190e1508642912305b429092a9294a0702446c05f2c2921c6020985690a30a6c12f9636887f)))) (q (q (ReplayFast.packedGroup 6 0xd6a70bce1724c5494e99582d3115620c49844d4b8e961774a5b8d4b10c612acb0d4d4baa8a52da24cc4992c1e017c6a54ac182ba1654560524580b20264a5892b7245a0b8496f9323049a03427fcc5271ff1490613085d52d1d2b060c78ac1318d48760be851b122a16a49478754a42f145c23d5211a04e3f5c8a7520585862a4a8fcc03f04e202128fbc7450e8e454a116c2a704594796bd294b6a3c70b6c81251dd854e22f28e8c29d2675034e0698c18a39f0a8402b80a2a38b4714a56443d887a0fd420e81f0a3970b4c79e48c1918255c479d51c9a84a131407751bf8f8258920e7c1cf09965a025e8cbd12851015e3f880570fd145a62178afca2830a7499380a4a21f2df4a01920f0de2567286ac5d5276d42eeb5496d8845b1774116506985a644a2830c447087a0d6a6a9c1552bca000c6a94c078a36301a823c10f007e223258ec5d31639090601b8240a067136427c5029806a5a122b6c5030ad92b5e56b916302a640ea56bc15f15ad40260b68e0ea00300cca26400f854e003caf2422d845a55ea02bc82f116a470c02b4fff81925e1c5d84c0b98164aa27ebd5b50fd2557a7a6d595201d3c860c184209ddf16647094e1d8a4205c470b92a89c3700dc0c7829d085a056405187ef256a4af270bd4a52dba577a605c521013601240b694a5181538562cc96f89c2712e428c814f1c252236140888c9c27357cb6a4b2d8c8e2cb268bc3591a2d383e9c094a52e120702706c4d92931381e3fb8005108530ce2318c33318d37fe0178e8c8ad315a44e04dfd82c607ca6f8c06529de5ddcbac96808ad32a842b494ac9bcb39242ea8e3a9bc309842ea989299a362ac6684ddd89965d3c07a4b7b82be57cc5bd44938d926252239d6932d8248449c4849308e5376e0c794869baf045448844938452124a6e9c6472fed371e28885910e9614f26e1c51119c1370601795c4911f223ca15400f801e46ea6dfd2d912cd3546a4686409a734ebc3214d2383165b5262cc49918b125f627484e112f9104601f8281023e223219ec4910c1a61f4555424388e65a4a02bc2a10c8e0b4c25d8643155a477c55094ad2c961a1c121860900ae104419e4c55a95a30ce3ff847a982f58d492d95a8982b63043c287330969300e0ad912897ff043c4464bfb95ba53ba57ec29d264e55ea185c30b25312a963a38afc949329248f68aa497f356545e8c88f0ae52b7e3d284fb0ad92a4e5498ade979336cc96989488acb02742b24bb1b00630ca5a6d8ab1699246604e8918973f31546a849098de224222e4d8190b912d5e3888b5688130d2c20446eba4e61baa5b5c09b16d52bc61f28af0850f0dbc1434a2f813663424aec65912b9270604989c0823b012408e456b8cb215aa438c29d145d11ce239887088f7024c23d46038b1e180a204c35508112e6e04d94c68ddb41a43764b8fa77e070a593c0d718312bf60af95c295f710d4b014ae3983230f2570cbd317621e545e84adfab5e2a52562cac51fba425c0c5903c958b2c0c7cc818d1f152ad636b920b172d2ac62ce86548a47148c55a4a7986ee348a484c8bb241e08da474c8e91211232698a88c9307e1e8c53c401b81ae006cb754a778a1228124ffc3a313fd293e57e8afb0f222be2512cac515be2b8c1d08ae08437086c53b9841148527de0f98bc903f514de4fb853713e9288e5c78a4f1701261e212838e924f2ac479f44f9806e34e217ec2fd124e13e4593496f94a629443c88a54926b00a4af443bd8092026c0649681130d0ede4b79867188a1e5460a43b3875e0edc88a43af9192086a1d1c3af074656621d7ca23075e28aa12bca2504ae0e841d98a22873b0e745cf893517f60e8c60143b797360edc5ff83af182d0ede1de83b717f12e6e5cd8bd107662ec21cec427073a2e7a6ddc0c90092628c07a4297852e44226d9c73907212e0e5c18b5e9b630194a8f88e30d2646fa6d7c04302d202a24b9c9732531369694a80f09b4753349b795d893ff27f44ff839b14012e0e5c18795170936863f688f72ac1367e9e49298960b1d1c582843103125f641e24d9da9e6394a6c1c86b1b05364e0aa851724fd360e277856c9adf04547844d6b80a2479a3a6c74d0179124ea9084929acb145ca614d318a2e3382697c7ef23d64ad43f4886b02b6063c25c8d2f1a61357e407880d1006470c8ee4d53800e511a6a6c03d1271352e01e948d1271351e0c792d69a670d0c22b4d2fa8f218fa61bc32d0515124e24993c7271201a48e8411980920cc40ba8119186d2ede0bb811f007e14840649601294a5bf45db4cd199a238ca696d1ed2761136e26d981c9a4b175c58e4d23856e5b92690c51702aa556a68dc03f023e5b440b195f5033a34a268bc03d1c252c0e0c78b029a274f9c4b64cf982aa371a5b2c19b16c933a621a85a103b50dae132836a8dff164437f4ce3886a0bdca3581da99c3056cc524cd199a2098471247af8f5e546a409c26902ba10b44094cdb8136527c25a4cd9b13243e266bc02102813356389960c99a362ac2294ccd867e0d2c14892588bef36642fb4cc181360324107804d05560cc42fb97870bd254922b2ce5302aa159265fce8b02be3a3a659c1551ca532c61508e88995b3a2414e8e8a94b7094452d4ca989ce2092214c2ab08513216ba690f898ff0cc40ba8c3c98bf0b5c88e4c57829a) (q (ReplayFast.packedGroup 6 0x19ec77e82d3137e46dc36b851d05c6195c25a809b251624ba4dfc60b0c0e16944df82d3097619eca8a86450d0e22dc3ff94ad03125eb4958516d8b6245b277ed6df1e5d30ee61d8ede97fb25645fe4c3badbe00fc0e2867b2f9658442ff82e31482190404d81bf25160b4c497c92f166f063c59b4a41892e575a3d4c4350e261dd43d449bf8cf606fc59f82d312b111ae235873d148108369cc820d137e3b7a5f4cf5b25723d8a5b4d761277a2cde0c58efc937f389c08a84bb1e3a00c49de8189031630ea1a8ce3523d238b2106d39927ce3b7c10686ad041a3cbc16984bb2c220d4435b8607137e3cec323829b0d0e22bc45b87bd106255b4b5e8f62937f0b4c25d8f2b1e5a191c34388b71062286cb5e420d841a3b7a40ec2610536207400086e6841b3ce433d820d25762cdcb0886071e3a09844df4b37807a365c66381bf2f96584424b96130c82146c58cd515186a62d4a3749bf9e6600e44df420da57619ecb08805f092e584c3038d4d041a430c7ae8f471eee3bfc0c58834841b3534230867b041a0b4ca078261281a3ca4b8c8b6917d230b458c8b36a81b3d7ca068ef8a81f3cac778940d8c8e5252106c03d08c23d240df8f1f1e822c7c3238039113e083412c96ab0115502625f85b10d7d207613082d3053620729ffc52120114f9e14293e38cf64f429ecc5a514c14f4601e97cb2c22017c24b8365285e575c8ead86b23712ff6be59611092e584caeb8640841b47545fe820d113d4ea69cf8115310d090e12196c0a7330b5483a81731e6a0b5616a93988913169499a890714c10d46b6086272c210b569df82d483eb01240bb84e10912377491b84f7065e0cc41a8810b08b207d2244c97b0912121c00f860b12f9161e9d48586a78f165c4b58c151845327e1698647193d4efe24a92cc85cb16ccbe482e5161e07da8d7c4a1259931867b18c611e810b5616a91af20e94eee02f8497010e584c06851af82e63cd416ac2d527313b7638e87cc85ab05cc79c82d51dbe3b749e9826900661b7276ec2d331065b340bb85b31c5a4e7c13487fd0ff220bc47b82f900ea109c08781fa98c310bc7a742d585aa5b34c4181771dc238a47a08093097629b476e8f4885ab05dc2d9954105aa3ba4c4186b5259a1af47728eeb317a3bb42e986470e264f1c9ec960a94db174c8d742d58976024c16a81770b6629b471998830d6a3d747bb84630066191cb5693bb108529b625d82d502ee16ccaa098830d6a1af4c5e8a6d277e00ccb56885d23e24f42536d8831c6a38e471687130ba631842308a6c85ab0ba416a53d98b2e3b9a5e8c59717a1207637382f50012207441553d3af6e389a735c4bb1cd54f4690d8f3aa35f118c32391af23e1318623184bb02ee5edc6308e351c720b6c32385d31c424f1c7188e6b8b2e39aa9e3d335122a134439e95cf08d5311e623897f18294efe90d8f328ae7165c2b951af90c6216c454883f2f8a143c8d753afb0aa2d5231bc2610bae18da9d6d7b329a94ea617285849dbb1ad479742d58b66486c797936702ee486c66282d494673cac76e8a331c494e96b519154a733486c78452bf809e4afa9c5d6131a994e260c497b0834734ac0d15383852a400a214c16b08513ffe04d8ffea3ef43e48fb9106966b063459a431182d60c42735c5191cd54e067b78bb91ec94b069609114903b20746f0487f8ba621fa6a5c15d09b2352a3bdc4d90a190b2e0b5877a8347083c01e81a284ff0b2c13f4c11878207c60c18428834711240f88175023e06a460881a2a6eb062cbc653719a9a3fea6a9c18b1aa530460108c1089a7134c40c4d5f9abe57fa9b7d66f0c5257f29b5d49922614d5e490915aa693012c06f84769b3b05546ce4569a38615a2755ceab0baa39ea99fd631211d4be614a82f12d86052c8e651c580ae4b1a89bcfc105a644da628cc5122c52c2e9848ea895fb10b457e4a21ab52062c8e24725817a005c5854707829a394a382c60726e91a2e3ba8a208c934be40eb45df8ece31322ddc68b0c92210c34486870e4a16ec2ef468b8e0a1c1c3454e6b8126191ca078572979b14840b68bcc977f2efc7548e6f029e396a5dfd29b177e39aa99dc1531ca54cbea3b8e32a65b025c60981b102de5f4ca3f80c0a64f43e491f815921114c8ea53874ca62b054c45c5305917e0554817530185b2548a771d0530bae403a555caab1dc54bde0d48396a5e70994b9d52e582fa5b22969c2db1cb14996117926515914b260c59451291d4af69de818b20314ae65fc8ef8a55b0d54b83419f833e576a955cb032d154a9620d83909b7f13449f14ac995924e342758dbf27214a8608a9088a53705740ab8ffaa5271324948d777091949fe3f588032e2253fa66dc77526e92f264bd85f28e731cdc39c48cb87e20dcc0fd45f38be6336a1c8c3910e6e2f22327c0ef2ffe62c4465447d982611f43279390a4eb138c27b4bcb8a4e2f2a932c4e328d1498e9fb939ca4b343049fe912e99b7506c66d461b8c3642ba92bc2a922252dee1548b7aa4ab5efcb37509184b25d326ddc16b13692aae1548ede8923124490a85e318b6025c555833d045e2d5a694c4e309d6515a5eac52717a9112e22590908e731ce425a476386620adcb7d816b0ef634a453793f707161d8c1fc4835a91620d4a56477b866236ea188c331154e498ca52877b0622) (ReplayFast.packedGroup 6 0x251c5a796712432304c3d98b828a630a3478f8e253156123c3588b670b3a3cb223dd85508f63014485985508f63014028828d0b5a12ec04984531e8e3d2432385d5091e2d9c4a091e70fbe1ef42984c05b0aa38a471a881d1c6511ee78f8e251e564e7c3ff86dd000a301423d4c5185aa000c5ca8c511923242c87e4c519d3a47f475f4b95a19639fc5c5c02f0db92276c5481a3006a115444e82992c6d22768a8889522a5115674e8ec1192632448e741a3a1d2432c6c28d81238a39fa039c2d500e6227435d81a308aa1ad45c582d722363144bdb86bd223a164432382a70baa5214a7088a71d7621dc3898775172931468c08647054e1754a7097b71d652e2e16b90bc88ab1ad45c541a38d6a16b45c58d6305ae00d42d686b529e612ec0d19185207e191c1538155014e1fc43f488a9270e379c0c491892f6e115475a81f9021e24420d1c6b5006a53cc2b0911d081a191c15385d5290a538445587f3014e055462881a31965358e25d82d721c2191cbdb8e7d2562497c0ba90d297172e2c6b1812d112a45da6b1c2d722f12e2e874812d21b92556389960a913b1aec1a886b50096197e2478ee72b8d0d46247962680e71ad40018f1d23de5edc039865f1e7601cc32384bb01261aec7b78f5d12aa0d4232fc6170cbe38d47af8265299a3ca443187d50d7a18943898f7e8cbf185c25d80930c8e4fa432f82651afa227423184d910ce144479b489d8d7a3d8a32fce2d1c620d4623184d91ac501ce25d809329e616b435d80731eba3ddc4aa8eff08c613643238b8a80e7197c71a8f5f1e020144018826508c61364794851706a21f7c44e8073021e5ebc88881572a7a142c312465f8976024c32393e90cbe09946be86bd1ec63c1423184d9171535f63898d7c8cbf38b4231920c86a3217432f8351299a3d7a32fc85d0976024c323920d0cbe533477c520d9c5a388426c85dd171547be025848f2b8e1aecb138ee788f24eac2de844a9afb4834be64d638a22219a602c5170a2230147934cf9acb652da646c74b19f201ba16acd63191a4efc97a852f05aa3b9c82e86ad006e47bc6be907aa3df1f4c8444ee7a5ea41ca646d3bf25ea185c2978b9d05a916ee26a84dd0b75322674d8c89191a473c75b4d638a5e0b5477391ef20f2620c82e8d61a0e6507c83748298dda35e401a88291aaf358c6b090af239e421a414c6ed1af200d46aa941f21120a9c4144d559aae355484d91cf210147be29782d531063b6c29782d523de620c82e95dd20e547be33d93d11ccd3b9e29782d51dce620c8f7802f25721b7488095dd21f54ae601786dd217147bec4191ef2f6e3a24749941f1d1947bebdb8e769dcf16cc0bb852f05aa12ecc4186b523de4ac401782d72d5a3b9c88e52b1805e0b5cb5690e10fd6028cb7484492f5e07dc08781891dd947bebdb988305ae3a32776c02f27793bae45d969f01e135f632185dd1aae35548e74d79a0be190c8354c739afa35e486491cf21c11b76c5586dc98df39e47418c7318de473a774c775134d3b9e3f5865a9dcb225483d4def9bde473c8c24edba8ee4262735d21b000534cea198415882a34ca344c68904da404a64fc10d09ed30b6018805104be50125fcc18b13a52da61cc81c50316272c5268a129557191c14f9224875350dcb03849d2d265b0411483a8925f10b40c5814f125d26fe14f93092bee47ba497d30d295922360c093a0905300e49d1468983164ef2235c051125d000e0018f348897122cc3f80172b8d08362e5982680074e641068edf00061ab44468003089611ac3448115137e4fac41449bf822a40047a298891edd1a267198e291c62631c3fe88870d121ea63588e388d1316643d4446b8cf61694aeb82e30d621ab4247846b00a2045441495890fba470c9cf8f2e88d738a471c82d33099112e35a8003911a19ec0018e1f1dd604542258ee108d63b9c34484950d6e23f47768c152c2d1a26774826900ea1f7c42e91f125163b92235ce1f1dc2071408a85a52bae11ac77486b71dda10d42d18a3f13422b2cbef446b84d201d43ef846b091e3b92225c6bb0006112c7738eeb0c8e223470f81c50cf63ba49458ee508c647c442d977118163b6a225c6bb00063bac323888d1c3e045477498831dca11ac91287df00ea09640f88aaa800722340018689137e17c424a86b7097e163c2258b6897d33d047af8f5b193e3d8a5b4ce351c5238c471c864705a65244c6349bf911a000c344867b251612ec0e2867b137e0454414803318162da24dfc1c50cf638d47148e311c5a30cc28c8c0b1c411a26aeb8495091e1a2402884bb022a30b4414cf4131123d72344c4bb1c6a38cc7148e2d0c8e11ac16987f7115e1a24a568773031258ea001c6bb0005112e08a84bb038a19ec6058b6900662fa2001c9bf0976071433d928b1cd604546058b69000600cc7ad8ef90b3250c45fc88290296053c7b183851e9e0aac2254e6b8cf626fc945888d038a38d47188e2d08c6302c7108e6b0d7a38e2605c09b0a42302cbee9466a517123c99b804d168e571c2f484c31dfb13dc61dc3550c2a4f5a4dfc6bb310612ec4df8051022a3ccc616c0332b124ef43ef8189031630b423592a91dfd26fe4468e2688d7174c3de885d08d65f12497d52d273d03f607e8126911b3b7c61d86ad18765844305803f111a5f2c25096df038a))) (q (ReplayFast.packedGroup 6 0x3fea195c2d72129090e8329063006e136423688650fe608c45ad86b520bd08c683182d710510676044801305aa12ec039905d20ea067483782d3043a47f42218e708347635425f419d8d6a00d40ce90af30761af4859419d806a12ec44a8e730c3652a4ac3814b0ac6062494f40898026000c7838f1501123c3c0ce86751c45067678a8f0f0bae00e4b0886071e1e3c5401e836504b2227a044cf151e0e022478582d304c206744858e22833b32e465e867b2d8253542f294bb2c2211f4a9586291279022678a80731c46022435a8f16811309942ea8d7d0d7a3c6a039c67b0485004e16a80730026068c195836b046211ec04484d92e7e5edc0ce8b2d0d5a3a520cec0892e7e39da044c2d30976022485e829908863a32044c2d309421adc43b90df1afe35ec8728bd1201600f4bed819d011111ee23d80350e0a242c51982992af61fc4454948b116a1adc44586ad2c224674303876c91171ab48c9470588f600d46f48deb239e1ab48bc447ba1ba36046c28037239e1ab487442318656000c382823108f61eceb9f8e268463000c16986b704623ccc26c8b2d0f661444be596110d5a13bc3038cdb1efd1ece3568f708e0b0b4c7938f230a221644b9f8e250d6e539cbe587052c210dae16a80730026068c195861709763cbc87e97b706d643ec35684bb09b2440c3d4c463006a191c15385dd23c90dae8648e791ae235b426c96af29990cae19597b706d61ea4445432baf6e0cac87d90b922025774744432b851a000c7a284531e8e3c7c7a08e2909b216442eb94cd10c61f5419585b726e6441a195cb7f06562dd20d1c01300e60b540d187b32f6e25ac4e08adf2e7e27cc73b4adf806e42fc4858a338d5a11524e0c2d30976270401a829908861ab464449c19cfa00bc3568c7292d7000c4b584d92e7e389459686ad1c6925ae23d8f228f67068c009807305aa1ecc4b590fb21fa53ccae0901292d712ec049800312473d047148463299a216ca798ef50a2e20fc32386ad1e911ece2d68683894212fa0d1c01300e60b540d197b706d61a0c3d4c6dd1216507c74946dd85320b4c25d91fd08863ad2341cb95171639f42f1cd9d117d0dae001836b08f600e448584d9165a38cc71a86370e261ea21b5cf2309b20daa23dc90b1c590dae79190c3156e38920d1c01300e60b54bdb81a308f6178ca79836b2b823954aee902a86d73a6c8a4836b2049178e8a291512bba3a7223dd0cb2192083645f815517e5068e7a38f1f1e8219d4714401380e60b5425d81a300261b7423d82d30bc6083414c87b312461444b2484430fd2470cbda89c1295a06243568e5f194e329402586832739248e2f1988f006a242c22a47b385320b4c25d84431d210836c4782d309761ecc10646839666609a2f1c2d309365b04b4986b70b961bf42f1864310ee127c020806b181e36346c590f517a20224807819d24c511ee36e82d500e6068c009820f08f625ac87f90fd0d6e623c88387751246440c24d84bb0c8e0a9c32d87f129c222d42e58683304e181ca8b496b8936432c8668e791ae614442c88051005e2d84803804b304e11dc2f585ef219e2dec87c46dd80e6068c00984bb0dba0b4c23d888b053247f42218e92928f043493a48b188863b1a445cb8b1ced21deb2487e923864afc8ef46dd85aa01cc0d180130cf643f423d828d091e584c5a390ff0dba3a24880885184ca27aa36ece7900a200bc5b0804b200e11dc04d86398986327a009c0030dba004c23d8877311e0b4c35b8851121638d471c8647053618e2428ce3110a23dc243bc013311e000c7a285910a22004c24d84bb1e92191c35b9107013e1dd422586070d0622bc45892b3111621dc56f892080271b74001847b051a004c485828d0cf6114c7a28591128e16dc8838775091e2d1c1498b70928f123c5b340138cf638c47148e330a2216441698261002638d44a385b71c721dd42478b4708961c162778704928f38c433d8b4f0d6259b471c87751709004e13084bb01260a6c2ea94b9000a004a36ecf1f08f6389424785310d5a123c78f8a330c0e112a298c28d315627aa23dc67b275d068e03982d530aa11ec35b86ad034614c436e8035128e242c883983b2205251e24d89232c921fa48e191df009e122c3139686924700d4751983b220d1b7635698550976083436e82d30f675dec22146ddb0aa1ab4106802f0d6e433c88386470e86116c93b420d9cf231bc741802d041a190a298c1a30b5a1ab435b98551e3a14c436e88511e751b762d686b70d5a126c0d19107013e16744b58c210e5649a43b486f908e914c625d8e291c6a38e4323829b274e22848e1886d138252b4550850f160d068e35698550006068c01a8c9108a911eec2a8073051a314423d85310dba1ecc48585ad220209944a347b3b0aa1ecc8fe8e928f67615474446ddb0aa4ae473b45318a621b7448585310dba158488080350976099444a94a92b0e052c0aa818917b51b76c2a86dd23fa59247678ca1193a015a36ed8551d4222547514531b0aa12ec0498531005e1b7486794f30c8e497c80390f90a2e0554c1981750fd2123c491883e8a6339e46378e83005a123c69c447bb0aa0a342d6847b0a621ecc4859855051a11ec2d68453128f123c3588b670b3a441a4a0c713220d1ecec2a85ad1c5238cc16982610d6238e42ce87131702) (q (ReplayFast.packedGroup 6 0x16cc0e280b10026022433d844d0ebe4d6c2da97970a3e0cc427483f5072e4f841a08edc88835edc0e280b10a564e6420784410ae73ac407c914488835edc0e280b10a564e64207923f0882004c2b980f91b8a43e47eb91e28ae7323c7538e9b05b60b4c72c933b0e29103e22080b1038a4e64009852b2f6e103c15586bd121215cc8bb917d0b2e33522b9c449011212ec33d85b302fa49f40fb810f03123bb475a8b591d75103e22080b1038a4e64323852b2f6e1af42b98eb122c6103c01797f48ae70714058852b011219ec2d9817710ee15cc5829165222a2d663ba85970e26311a2b9c177038a02c4009852b097622245ac8c8f05b63aec2b98e5896b300bcb564b058f7a1fac154936525323aea3d9c1c50162178e0098411038a02c4009803f011219ec043c49700be5f2cb08836523aa021a220c1c5016214ac88c808982e60222072d32b0e9635d2044d7b7038a02c404487b3041203942208b050cb200542dd85e3038a02c43d98089041203942208b050cb200545ac85bb806e118c16984bb01264e7c56987f70ffa217445a846f0b764c7a5accb0501ca071405887b308825edc5ac96191d1d2d661698e8f1d161f1c8b48e98969f191c3434b05838a02c43d98441006e039416980892f6e12ec582939f08861fdc14a8c4123a12c1601b8e9518f631dc8e7444188821ab40e280b10f66039416982e90a565edc25d8e8d15d6110a220c1c501621ecc072852b2f6e3a340178ad3223503e60178ad31be637ba072c0e501f2136422086b5038a02c43d9803701124c7c43287e7160a039407c81c501621ecc22086b52b825edc5f640f98882083c0e280b101121ecc29597b70d5a03e2220c0b1038a1eccbdb80e52ea2110426c803701124c7c43287e71d122c1602888bf250a01bc93d814b02be0a5408782591909110605881c50f66039429597b7041e022407c8441160a014487e8b33806e16b428d81772d8e5e7c26887df250a01bc93d82952ae22c1e0879090960b02c40e287b301ca14acbdb820f011203e42208e8881cb5edc0e280b1011214ac3d9820f01c92b7e50e84428ad312ec2b447638b921d8a31bc0390c6d28ce0b58e169197111c4654a2faa8e49124f9c29b24810cde0b4833693830464af54973806a60ea49ac03f221d248e1a68d169183166cb9841a98dae06a243bcb7d1dd5112e247844a90bf0ba47aa46cb85d223022c3c6cb10ed10261a1840889eb057458244e592f628ba26fc7eb12e50ece3e683b288ff139426f433781360cda11cd717047109be3238f3c83531b345ac40f981ca082425d85ad2ea206a475091511b9a372c28d979f01f21f7c3fb955683535d442d68e8929e606a487e90130a36586496790f909a24c520d4d4f30976024c0d4817714da440a0d4c05108c612ec049902722a6191c8f8885f2879039607290fb0d6a16b4746802f03524424206911c835353cc15584492f5205d486c872f25ee07da072d0fb0cf6445c02485ad0a36575c35e81772d8e4a3cbe4954105ca161cb1d84f508fe12040d4835b04de24d491c830305fe07ec07282348f6714ac491800313821ecc7994923800614ac25d8093138227cc35d892293e73cbca7986b51e663cec00184bb0126191c43385171de5219e26c846310ce20fc2e9885b299a4cba4e0c4972c4d25ae91f9298927b00bc569452b8a5608c2445c72b0ed121de36186c90d8a633a382d69f0de20eea376c5f1251519d62ce83b68c7349e43c287330aad186e288859116f514ae2f8867b06a24a2a16ac16303ed05162958144846308c4356819d05aa004c31c905d006a41d425d86751aaa186c83d467585aa004c118819d0e0a18e616a8013011208c424d84bf0d6e16e223dc87b27610dae02598270bde571a195c4630976024c3238cf88463022400982d5033a0cac118867520b908c619582310cf60dac23d849700be1ad4b098639215642642c884d90c624dc231cc03523fa420484284d90a221644a9e8d4d123111ee35a847a86d7419483390630b221364318836a890b125c02f938a865708c431c832b20ea00d433d848f168e584c22584851cce41dc0288b6116d63fea31cc67b20ca34fc833832b1cca01440178b611ff6012c2478b472b8e11e42618bc8865719ec5aa423184623b9483c42318cf64194118906716aa123c5a38e652c2601440178b611ff6012c04d86392b8d022600982d501120cac376819c8edb21943f98b5b20dd1bb635684bb0dda00d43828d550eda186c8448829843a31723b6cd5b1aba42948e790828e0b1bb430b87050eda12ec30d90728edb51dc84d47058c2e2e82376d0631a8234f48358037239e074482f443f81f61f3a195c089311e0b540098089033a0cac35b907520f600d4c1d907e86570cac35b906520da41ac73286470e8600bc21f927686571adcb609693093e172c35d8d7904860cac321907a865700d41078d4f2112441c32382a70e86491c20689190bde43e2121d0a50c86420a0cec0131e11022600982d501120674121832b0ceb19d423d86ed2132421cb9f8e708ddb47f473495dd210119d676d90732bba399a195c2d5002602240ce824306561ad46b0907888f7428c84a941f21050cae41486ed08f60caa30dc4d90f5111ee01a867b05ae426c153948511561fcc053815506d7125c02f803d2966) (ReplayFast.packedGroup 6 0x210e39d80f88f6706ec4e945bba8b630d4c5f452b8d6a14ac07c80b105ae447444a90bc8a57185c33d804b091e2d1cae3847909c64eac2de85bf09164f5c00f84f7096a15d425f42ab8d6a0aac07c80b100260c5616b907285571ad4c4180f9013a02c411885f10556004c33d848f2c264cdc2e5907b005e01ac323907529c2103414a90710e6e57f46068ffa8557004c73380f9013a02c4b6f823081f309b407c8315055602c42dd8002855714ac9f282aa8a5703e41558315041e12ec0588003022a167c295804b0cf617ac2478b472b8e25ec23c84c30be63bca18ac26d06290aae13682aa8e5f4e3499b45bba9ba3cca155c0f90162000c18a94dd1e6616ec058800301f201ac009867b062a04542cf85f10e5e0aac2478b47081e584c90395fc8e6f3304aef8359068e049a397c0f90b760c542f884bb0162000c08a859f0a56083c026867b091e571c9458b47266e17a45ab8ef30192511439787372b251cbe293818903661bd40a594708e2b149c91595928deb514497345bb8d7612ec07c80b1000608c408a859f0a56537433d8f33022a012c24795c7168e11e426884e309de4eac28685bd0b7e21e49eb87e7157250fc0188ef08a570544964440f933a12f44d040f981f2216471396df01f309b407c82851c4d0c5ec4d911481f309b407c8e270d6a3ca42348461007a02c400184d90a5e19ec24b961106ca306c53791b8862b004c78440f984da3ccc13680731c4d022637a807a80df05440c597290a7d00561c585c5311a12fa009c0b1038a03e400a8317013a004c38a85bb006e13640448051299a5cfc45c886502be1f9c87c927b00de09640878aba811300542dd84d9062e00dc0e280b1013a004c295852f0092022418a8569029632ccc00809b019231f469a8cbe811319ec0588089038a0c5c04e8013081e3a422ddc715038a02c418b809d002614ac00a852f01f212ec33d8a1d0b7600bc94387f70fd60284c19814b02be0124c0085e315a61ab488d45e38092371481290f90136032408c96b92dcd16ee18a81c501620c5c04e852b1d190c560e280b1062a0c5a2b4d3cf27610c5e00a80f9038a02c438a8569062e02b42958f2f2e7e3cca2b4c0f9062e02b47138569062f071405881730339005607c8659038a02c49cc809d002608242f180150e2a1cbc18b85bb21f90c5e39783171d1d1cbe07c8715016207149cc85e3002a027400982090cb2022439785bb0d5a05dc2d990ff22021ac443b91070f4b165c389960b183d1cbe0588089038a4e6418b80f9013a004c748872f05a631f435882db1d322f44729472f862e3a2438ac6b501f1178e2f186ad01f1178e07c81c501624e6404e852b062e1c5435a872f0bc64512397c67b016203e40e2809d0a56004c50e872f005e1e945698df50d620b6c8c48bd1207d1e9633d80b101f207142958013143a371435882db220e2f44812472f8cf602c407c81c5013a14ac0098a1d191e1ac475d8bd125a51c5618b81c501624e6404e852b01f20224759802f0d6a451c56986ad22fd178e758893d22ed0c5e0e280b127320c5604e85e283eb245c4fb40f982e603e40fa87b3062a0c5cb9f8e94862f07d488180f9062e15ce05882d6862f07d479d43158f6607d40e280b10026082407c8463011212ec0499399006e15cc31c871500a216ec9cf8315062e377a38ac1f50f663a5231cc0b105ae454c6e88ea302ee064416d902c8323014401b81910616511c7769587052a054c08782592e9a44422b9c0b11d9238242dd82d722b115a6044867b081f316401f808683eb0714058801301f2118c04484bb0126191c3d9840f03ea13642b480370ae6526ca41815f0fd2216caea94cd041e43e46408cb3077b046406496b9077915ce01b90ff2e7e1c522b4c0f9038a02c400987b3081e07d426c864708c6022425d8093088214442c8948329ee216c3a18bb9299a38e435b8e32888338c4b9f8f4483eb03e40e280b1273200dc2b9856901f211042b990fd041e022433d85b30d6e441c2cb8775092a07d431c8c228ae702c40e29399006e022425d857305a60a842218715993232548e74573811243fa220c0f9016207149cc8037088215cc2b4d5d50fe21fa445a85688ae703e474490fd0976024c0bb8a6d2201110605881c5273203e404484bb08820b4c15088bd1161110625d80931d3e453c8ab817714d9103e35d80b1038a03e409693990a5e1ecc32380890976024c43385111ede4e042e9886311525f3435e8f7481f305cc0e280b10a56447407c840f038a02c429597b709763a3422082d30542110a220c1c5016214ac87d40f9881e03e40e280b10a565edc0448e2d00a21adc5f4440f8d7603e632381c5016214acbdb8089081e11042b98e8d01f243ea2b9c4bb01263d6c7168f411eba14449cf8e0715a51106207852f038a02c4009844108920aac35e81752f520cc486c872f0ed21be437b92548883110420781c5016214ac04485730a2216445bd91088ae7191c92f910c8883103c32381c50162004c29580890976024c33d8f5b1eba14442c8844105561af47b189090e861dd438987a511c2210c4c49279131911060e280b10a5602247ad85910a2214bc32384bb01262c5435e8f630ede1dd438987a511c2210c4c184bd12e1103e0e280b10a565edc33d9399081e15cc22086bf02fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d43f588312a6a536405247ff833a1aac79980f9033a1aac746911d05420b4c25d964d0fe222d4397cb4f0c0e5842355c0b10d56000c39787f90b96190c3ff92bb224d1fe624793368e5f02c435580030e5e535403987f90b96190c3ffc0f931063b023fcd37d2d822272397c04b304e4bd42e58643224d1bd616980730cf602c417182c30d9627ea355c59f05a601cc33d80b105c6286425e8a148d13494c7158c83190e0a8402b964c8bef062c29f9497295915ae05882d30cf611ae171845b0d550676039819d08d643ea239c09d016239aa235c07308e6084a0cec073033a11ac87d85f700e606fc6cb867b257637242b545f780e603e4c418e9c88d7067403981bf1b2e03e433d846b198e3d04714856ba6f62d52235c19d00e643ec03981bf1b2e084cb4984d1293243fc6cc937a876b12740df8d9716aa25ec9bd421380e603e4744419d833a1cbc03980f921fa4aec744419d80e63cbc03981bf1b2e03e433d819d04260ed42c3846b1d46374481696c12d2620142f484e30c8a1b845f58b5488d7191c402901284270674397815b0b3e01cc07c910304265b0474442138bd2172c6cb8b110bee43e20cec0f900e6084c235819d076911ae24e849b1d4639e444a8ea0842701cc10983b5009611dc22d84d119c2145c80943b5a296409432388048427056c2cf852f00e606fc07c867b033a012c23c847708b61344b268ce10fde143c8f584b50a8a16fcb9a86570d6e5aec8fb419d9d36452c86488950932452207cc013033a03e423e419d833a0144ac487df10ba1fac01984bb022a4ef40c5818920025374235821300e602c42b583b5000515ae48895310f8a4c7c14a814b02b2172c26890f9317e453c94f90268427084c2b580f9833a004c25d80b105a65cfc07c93988ad7004c109847d80e641ba109c19d00a256243ef885d0fd600cc25d8115277a062c0c4900129ba11ac039801304260ed61da92a92a0a453a1dac19d08d600cc25d81150d11084e01980b1000654c494c814b052a4c9c5ed90030ad5067600983b520e60674109847d076a242c05680130cf6350c69f804684271bd42f8847d273e1fdc3de87ff033a02c410983b52732004c3fc8ad32f12001483d92171ff51fe699f932b215d1bd623e83b50026242c82e4047808e17ac04b86a5091e571c5a3961309c6043403d84f688fb004c03983b520dd06761da821300e619ec058819d0be2123c94584bf27fa63521dac4bb022a0ed44c6847d273e1fec95a86f514da50d415c8983022a60c4b16888c8deb11f49cf87fd105e26341da811514da2c1416996310dea2f343fc892f22112c16536847d273e1fec95a898d076a58b4b18910894db11f408a8c2d076a42f24c6c3b504263cca4c1d6b71b5e06048b1892f20752236b5b8daf20611fe6818930920811bd68bc930922c511f639783b5822a1fe44c19891076a4ea461680ad21850ed63fc8983015a01cc6cb87f91306624404b821300d612ec42186f521963724c5480312b0e0ed40c5914f08fa149c81346f5822a12ecc18859f00e65adc87c815d28622f9437a47f993061fe42f8888d131a0b4c9d4939f0ffa20bc5369197261258c48b54a6da73e1fec95a93a92c5a2f8a4c6c98d111a01cc87e498d822a12ecc18859f00d601cc009963121f2057437a81892c62103cad29013131305a406481431b66532a3fcc983008e0454109884313124ea49cf8c2d0fee1fe43fd90c30f7a23dc95a982700ea172c85f92f9290a43124c4c07321fa045403984bb306242e425d80312ec22f949de4983842626242f8898327523ce24c4c06b00e602c400981150cf6260c16993a9185a430c24d899d142a5694c5882e69307084c498c0731e5d210e058873b8a5e39aa109c073002600bc109873b108642046aa8ad30d5a4262421c09d016208c49f588428e77084c03980b1005e12ec33d81152ec224c450e807325ea1cec24793fd00d60a34aeb8b4513d525c624795d68e77123c039867b0e75238635690c28e774bd4a04421380e6004c25d873b11c2084c84048e1813a02c411887b11087027405882310be200bc03980131aae2b4c837473b80e612ec08a945d12620b4c87e472f80e643ea109c2d301f3087422140739086084c03980f901625d4474642aba47a394a039d8830426210c7478843042601cc07c82ab2d463a32039c213108601cc35a8e9480e7084c039884301f20aac3238c7d1d1e497c4028e8b1982394a109c2ab022a03e401784bb04261cbca1f9761277a1f7c0c5873b202e4de480d473b8426262407c472fb106084a175c48f09e21cba109c2ab022a03e401784bb11c25174a1f9761277a1f7c89181890fd6149cb2b80a080e703e41558073005e045417589832ec21ceca1f90c1042642f239dc0f900e61aec4c1873b12e2577435a911c93130aac08a802f09764f524c1d88305d525c60e8889522352386017945d022a4af2175c2ab00e603e447082eb0d6a24f6a2e912691c3517485f42eb81f21aec44a912512e60baa43cc1150b3e6322433c09d02b60db2421c06b2dbe01ca1e5c3cb014914ae0ac82a90e8a491a039c0f90a5601cc43c80f90a56219c0398e8f1d2639dc421988f1d29210e4b986b71d3101ce03986bb108522c69fb84b490cf219c142852b01f24bd443cd4771d19219e2958e932576) (ReplayFast.packedGroup 6 0x13642fb832b00de0b4c25d84551e02403caa5815b05321fc4adb9611116a12ac303868688ab01cc33d80b105c601cc04982d3065601bc22a911102d6286c1608ac702b63cea22ac09305a601cc009867b01620e6421682c710be1152299c15d117111565008d3313f50cae03780f91d2901be22a80b100de14bc04e8e6a80df01bc22a819d012603e4039867b01620caca1b816902fe0b8c88582d3016210b44df8b692e424122195c2d3065620d4a568e7f0ffa58c44178b0a865706240c5818f1cb6541475e406f88aa0674049864708d203e400984bb0b3e13640378533165a494c33d832b286e05a40bf901486570cacb188e5717364432195c043012e31c463a8e511d022f0c73d816901925aec293864f065612d222ac19d0126191c16984bb016211542978003006e276c32182a1155a2bf493b88050fe217645a78aa1105e182439096bd1131115604982d3097602c422a856b00060a84402872e8ad7067404986470976167c26c806f0ad63bcc32382d3097600dc15088052f32347c8e7456b833a024c22a803d08d201cc344816b0ad60b2c19885271bba5f2a344c6f5012514ce2888c3288ab067407c8073016214cc001803708a914ce0ce8647012603e425d859f09b201bc2998e2118ce31a4355453381f2024c344819d09b2167c03980b105a6118c33d80c902d65aec44788cd03120b8c62a89af1432285c29985ab2b16287a447c0f90d1205ac0ce84d9165a01cc058801305a619ec4478a3305c6143c4d78c3302b638c2447c0f91c4a223c74046ab806e473a049c6ab243601cc0ce86ab012603e4751943722a61b9e58481692059024e355921b033a01ccb8d86ab00e6024cb039437052a05fc87c90fd0c8e167c3a597c7110622a433140938d56024c021819d0c8e01cc0df8d9708d203e400984bb0cf6320474e859f00de39540b495050192149c32784b50dbb482c195ca6f0cad024e04e80b101261cec0a5819d01f201cca1b8e9f1d3a144426c815d065643e4b158e788127486c021819d01f201cc33d809309b2021c74e4093812612ec039819d0c8e010c23180f90cf61b74043d721010d1b7674f949b1d391aae039910301621aac2978003042601cc0df8d970dba169428d84b5251e1b9c0a5814d02b24cd487c901312fa0324a5285c72a724d7c6a646e780e61aac36e8647016214bc001819d006e1b9c26888ff28de48fcbf946e79172067236ec0b10d5614bc001819d0c8e118c03984bb01261b740a5814d02b243e437390b90bba0a9ca8995110fe21fa426888a9107e199428796be8dcf01cc00980b11c3a404a36ec0b10d5614bc001819d0c8e084c2318073002612ec049943d2a621fa43f7883f256a143c3e990b90dba134480490ff0b32063c91e81d9208e40aa36ec19d0d5602c429788b900051aae0398f2f00e643f4352d6a3033b03e435586dd113a1a943738843033a486c758903b092e5f2caa1857b17f1067635586dd0dce0674b5b82d300e6004c33d80b10b3e0b8c50c85ab178222da421d6b717a920760648bca8dcf067435586dd113a1a9407c807300261b9c40e46a58cf6210c33d80971826010c35295c7168e17941078b569087123c5a3897b0dbe011a373d6b705a619ec05886e7286e05a41718ac50376272a373cea715823aca36ec6ab033a1b743739117108622749f14843833a1aac3738842916f1174509489d8d5a1aaa421c0f91d191b76355819d0dce1b743568f330cf61aac0ce80f91d1a584424b9613113a442415b936e8dbb067435586e70dba210c799859f0d5606740ad803d05a619ec24b805f2c2624e435888b720162bec87248b789760a648fe8d53207d210e0ce86ab0b3e1b9c42186dc913b0b4c418488f82b6167c0c798c7293222343fd92b528f1210e16988430d6212647b18ef9086a599a446c4bb031e223cc63484380be584401e82d302b61ac4a469121127210d4b0190169063056c21691408dbb067435586e701f238b473e86ad0db917aeb4984e3093a5b0402585eb2c222d544bd86d32402256403d46e785a601cc33d86e70fff012c2f5848f2b8e2d1cb09897b08f2138c086820f00f64f6a373cb3f11e51aae0ce80f909761aac37387ff1d6e50dc0a5816902fe0604820911122f2062c28b859f1abd1ffe37386ab01f21ffc40ece8d286e060488b47ff8dce1aac0ce82d301f201cc33d80b10b3e494c3ff96311d4e50dc0b482e3206223d40c5851718a91ffe92982d31d1a50dc0b4817f2062434cb33881d17821adc8b246e78d56067416980f90dce58c490d83a90ffe3b04888859f085a2b040ae96031d922e6c72f47ff875217c490d963105a603e425d867b0ffe3aa4216829f2c9e06240c5928b2a0a396a3ffc59f0c8e17c402180f9097619ecae3928b09a22e6c0378e528dcf1aac0ce87ff2c0e50dc24e829526925e04046804f04b21b9a3ffc19d0d561ffc04e884301f23a3a3ffc2d301f2167c3ff88312c0e50dc24e829502fe4d24bc09111011a013c216825929ae477a418c0f90b3e3a543ffc7ff2c0e50dcb609693093a0a540a585cb09a25e04b4d804f0fee477a3ffd2530c8e12ec3ff8e93103a39da3ffc0430936609c62d84d100de3a2c63e8c790bde394a355c19d01f21aac3ff911d0162000c16984bb054220145a786072c223a32402c8af116e)) (q (ReplayFast.packedGroup 6 0x620c05a8243800640bc752817122a902d600180b504864134165cec304eb0534138c02f2ef9090e00182432a023a5a121c59f013a1fa43f687ef238223dc8f580f900de578429f810f04630314268811c81f3000cb468e60816b000c07c87ef23d61fb447b82310d7602d2118c04b0006167c0ad82310486093e999853e8487000c73090111ad64152118c49b0d6e11dc268853f2956416a0b8c1150b3e01ba086c17121f102d600190eb1d8635ac8cc405ba4ba029200ac09b021a005402d82432dbe371412782432dbe371401e820f0192167c0ad823121f248fc5bd964d0946143c28887f10fd21fbc8a3884d23864ad427a91070b561dfc9e08589021606240d981d9016a09c4087804f092e022a118c52f013a5bec1658aeb09a2143c670405b802a043402d86a921f5016e01e820f0192026c35496c12d264aec27584e300b6432c6e4951328ae4b643f4914f096a470c9fb9449009e630a02dd69309d61344b6085cb093a1aa401e80c90136167c0ad8b11293243e40b595390d462584c2c85390e3a16f48ed87b922ad00560868003002a447c2f88484802b04340018015229a016c8bd828527a1016e871859f02b61aec8c384610baa26f4588816b22cd0056107809b00065b04b4992bb0b96134400a8dd522aa167c0ad8b11293243e48ad85ef2e6a476a00ad2bb093a5b0401e80c90136027414289610d9e630c02d92fb04ea0054b4b410d8136043411882d30622371474d945d049f093c8a243119d120454a2e8911247e24b409542d3846204341698e9b30ca375a169c6a31b2e081a118c003021a3a948a68c2528ba4552086c10d0d5208c2127c521179a2ec432984b48487083c0d4c587091e62040d4897b09c62b22118c003223e000c39b8231048632a476142438006045492b89108463000c2cf815b28ba3abc1548b112c9a172c3f783bb23d62f5a103c04b091e62044bd847909d6138ca2b985b0895043635480030d76043408a92fb1221043604d8eb9168e012c247988108f2584c2719735021a2ae207cd5131d0a54048754093892a25ec1b54073852a0c4491f406f831649fc407937480af47b4b2640138cb64d0c6b54003800602c40499399013a08c407c8073002619ec024805705c6399c03782d320ea125c3568bfc80af000c05880932732027411880f900e6004c103805700de0b4c25d96110c0e41cc5ad87f1116a2d3c83d40579cd231ac6368e731cda015c5ad4207840e5b0495d85cb0485081e7348e730c86172c3fc40938126081c109c67b0339081e00180f90026399a0ced4370086025cb9093ba812701bc0018013016208c40498f09000603e4009821d1cce0e9462e90728127000c03780f900263c24733907b1a9235148e78643006e172cb60907280df004c23e800380de01cc009867b0162000cb5b820701260b8c23990fd05a640640c589cb149a284c3588bc0812701bc00196b7008601cc009867b0162167c171821305a606740498086833b067426c859f042617dc10380f91ca5084e103819d00e62c24809420780de000c0ce8469002604160588daf02d2486cb5b9437108603240b48043066e4724ad296dd1311000e037819d00e6004c33d80b1020a0b4c109800314420b8c1039019049e40543b3818327b206ec80d818f1395093e1698afc840f067408280b10426000c169806f01f201cc009809b01920c4c0b596bb299e0cac01e824f0a42519c9549171294a1694b6e81c101da0d541ac805b040e0f4c2dd424f8162004c03980f900de04141698213033a000c18996bb065605aca678da70ec6093a195c67b05c63a3c8b885b10b4a1e1474c868b1d210c4e5e682d315fa442a127d0bf283e12648924213820a06742cf84d90bee1a9477986a50426041404d80c902d60cac01e953906263cdc29388cd294a06b4abf824f2c210cae35280f91c4d084e2cf810505a601cc009867b01621a9417182130626024c19543138b3e0c4a195c6a51e6d084e2cf82d300e6004c04982128627234c4464213833a03e40398e2b15821102082c06f033a01cc00980b104260c4c001832b020a43f43b3818327b2404c91e90fe820b02c4064816b2a7243f40b58521255245c43b394a50b621694883810508be36b410d432b81620c4c001819d042601cc19590fd202648f452090fe86570c4c0398bcd21f90c4e3528930812715ac50c85ab17b901be0588313013a1cec189806f01260b4c07c84bb06563b04a1b960702d205fc14a904b2222062c216964e86570c4c037809305a6067403980130cf602c42cf84d90bee0cac22a838b2c624444171842d158215ac827445586560c4c03982bfa86e581c0bf82be871705a4a1b4313833a024c058838b0a5e000c510806f01f2115480f8521255205b41898189295a1fdc3f5957b052a474474a8db7062111560ce809301620e2c2978003144201bc1698455201e507c14c964920a61fc441786b72d7a416222ad2a9031252b43fb87eb2ef655ea1c5c06f224e01bc049819d0b3e13642fb901f08aa0cac037819d08d2004c05880c90a66444419882cb02d65becb5d95df2a72149c2948acd299e1b4453786e102361be41ad838b2d0623ec1fa4533833a13642cf806f01260b4c03980130cf602c41cc842d158214cc7b882e30ad7286450985ab08b91156049859f033a) (q (ReplayFast.packedGroup 6 0x4b642c786890aee3b0482591970ac6045413494a08aef12fc35382a10c6623f46eb822f0aee3b14934896e8d133d9cb048f6c8d0f09c41108499816211f60b594cf3102123c4bd8d290a7109c6c4182208453088495d912704420b4c00792bb1e6a0a8424e897b2d824aec02583650a7208a410788f124c90886007822108fa12643438ec11ed2158c13846878d0e3cd415089db117a1fb447b95ad0d463afa24cc6a30932465c7608f6922f2507c02890e92fe230c224cc4990d0f3d642798eb08933126415089db117a1fb4a0a8ebe893338bc01995ad29921f7c792885d27725bea23ec0b1021a003c351849908fa4474058810d03061a1c47f84d118ae22e2343c0b1037609242c6d04f2002397a23ecf5f1c6a3ddc23e8051135623fa24cc0b103061a8c24c82a10b1a18440c58275029a322c64788eb135206ec28d8a3711fd18466eb8e588b1b0a844ed88bd0fda50547494499830602c42c681bb166e11cc4e984990c223d6a2c6c0b10a36169447f86a70b1a13a4270820f25b6240c2d18f3e893302c40dd8b370932274c3968e310c23166430842218d0e088489346878442003c79a91172a42184e15088bd2249041e01e96112f961c3c309810709ee0d6c29494a48443003c17482208cb7274c308c4bd13b1088601e96112f96017ca9084970e1e184c30891d303060cc46ee820f09750436290980302e204341104277a5661d2c13b92508c9f1f8c0eb46438e965f9a304c16510fa348a2fbc18b0f9627622eac3ef07d227741ff89cc8b7b29a43bc8a308b1300f408d9709284a34ea2c3c2c30d9628022b9cd2f2c9915ae2d193388a73123c1b54533a56a574a295c42d2da513ce1508dd689970534a1e417f978211745d6410d8b4a4a3a007c17f2436003c0868f2e8977060c3fa875527b1128e0c58ef288e7125423988e4893338cc8008f6e88fb38d48008f7082e3026c290816d2552519ca5281c12dba0d6451b817101e258bc2d88af288e7125436c42eb822a26420bfc00f00060bac086817f22aa3d2cb1c8b09205d05fe08690fd001e0bac0868f2f08e605fc373943682ff2c242cf94372a42052c0bf816921f240ac3a5887e88e70bac08694dd1d111156a6e8e2685d70bac08690fc88834934a5542eb85d6043400191050d4e61445ee845d23ee4d321c9c11510010bae086800f1e82000c7a5859f0d463d1c35391073116335213dd391310108ae025849b304e628423b410d801e1aa4136801580063cf2007c00f021a09ec8a5822b22a60bac0019161037e125cb08801501624564033923d20590bae007810d04f6452c1159153000645846e88d971d46400413a9159044240b213dc10d001e08ac8a992bb021a003c11591531d460454017976112e24562115c00f021a08acb51914a8457003c086800322c237440df8d9704565a4c268949922b208bc13d97cb05d6535213dc00322c206fcb4984d12932456411796c11ba2365cc50422b801e0434a2e8ea2821b02c416b800f0006043414293ad0d52462a086c22b021a003cc4182751d6d08ae086800f0006620c6fb8df92316410475b8115005e5d848c082218b4a05c6290809b146e612a095c0031daa05c48cd410d801e1aec08686a9000646b48c5919b2d2612742cf84d12932469c52585ab2ca646c2086c00f127a3a52039ce5f28ba412a007c003001e08ac11081bf025601cc0a695a9247a50f43f792b5021a455c8af95150d1a5842086c6b70d46441c2d19611007a4dd4305862f17fd01ce007822b044204ac001810d04f601cc0df961120261484189c68d096901ce1078dd5205e457c2908073117909ee23484611aee35a2118d0d123ba457a086c22b2a4208c41108003205e003c1158221025614840018dd5037e083c01b96112f9612d435b860b0c8a441c13d85a509e21cd4295810c84f7003c1158221025602c460542318456003c11080032a421f4c868412b84625a8c8a8812b117908c6a908003274908ae007822b0ae63a2413d851b046109ee02895890fbe5e7c2d28231a00243fa115c00f006e088411596a31d3a014408a95890fbe09c4488885d02964e0c993422b84561f4c865422ba9ba1364a888e78844315cc007408d89b25442007c09d011a088413d83130d52003c11581bf029a02943f4961123ea451c00ac68d2a29003e1108015011a09ec18986a90316053404e91450b3e145c037810f092e017ca90803d0116452412c800f21922bac118400f8baa003a189c221002a405a13dc0150442405c13a8e8c8443023413d86a9037e083c169969309c61274b6080412f96017c4bd9265236e132c110808a85a75484a6a427bb106023413d814d05a61aa418981bf041e167c1888c81091e49941b5c4bf06571a9c2dc4231abca08c4adb42d3829a1aa4169831384e23a72169c14d0b3e145c1888e7905a66202188c14d022a00bc802937485a70a9c279427b802a4064a2e8e52811b005404680b58006447a046c0b500060b4c188814d220a127413d808d269226d2188d6df205d0b4e05a92bb2d26134400182d3205e24648aa90d10b3e145c1c942d3a5765a4c268849d000602c4142985905a6062c3d9818b097e163c188810f285e023400f8307096a15e497d89c88623062c0a6806f00b60a9c87542d38006404482682a719c223f428784b4816b) (ReplayFast.packedGroup 6 0x52bc89840b3800601cc0bf82eb024e031405881bb001e27644ea82e30b71000640691c3101e1fac05c80b309720004828919530663dca171c00305c6272423982ed09b227442fb904285c70f8c1eb83ef13a2273c4ee85d510660e1a0c2c00300e605fc09380c5016206ec00781851351071e9f083d307b20f344ef89cd13ba27441ff88372a39061617480b105c606144e5412782d648b409395df02d605fc039800f05d202c4160845b08d626b40c2d1cb02b641a2093c16b2d76032404d8073001e02c41ea81850b8a23340d69229024e259419681c70092476c32b93f90b7e08ea0e3c2e90582116c2358a0105de27820c2c0b100e6003c17483d52b4a62c4173816b02fe000cb6e81852df613440e391cb26d641a20e3c003139626bc0c781c7232a3dcc43c8eca830b0ba4160845b030a27221ead6bb013601cc1ea96c108fa5ef48ed447d87aa01cc5aa43d5ad76026c0bf807307aa29bc23e865723b511f691b97ca87ab00f40b580c902fe01cc00782e92df603d423e85c507a60f5422d89ad05d2116c058846b140a283c29d906888fb05ac0588e0f0a5246dcbe54473a3360a847b543d18af65f2a175c5990b3e46520c2c18f226105fe0c2817e84af3a5c800913082ff01cc00782e9016205fc12b81bb000603140c183d104920bac82843d19ee60bae2cc865a84af060c9ec875f094a575a117d05b235648f48c74181a08622f482a417f8306003c17480b128ce4aa48b6817f07a2499c9ec895e82ff5aeca33809b030601cc00782e902fe16948ed93d90cae4fe41ec85bf2cde116c4d68a0903a628020bfc073001e0ba405881830a4252948b692a90006387444896dd12be116c160810b1b5a06040bf8baf0a062ed20c0ca9102ff10d489f40c58316063c8284073801e0ba40398473001e01cc0bf80c50d4e0bac5ea8181012e08bc3b78bc1022a01ac916899b01ba569498882570ad64452175c00f00e61a9c175417f80e6003c174817f08e71a9c22e417f82fe11cc039800f0d4e11f20c0c0970302122223ecbc124360aac99c447380e6003c174943703021a9c5e0845d08e628fc2d1859f225511ce039800f05d21a9c22e8bc125dd0c4e04b95432c225f2c2ba831282ff01cc0bf800e85d72f0417543df85d21b2c96a42eb85d2161a155c5a30b3e3b12127c1871ffa26ca0bfc2e90d960b0c12786a72e890316007807302fe0f7c15580c52f1202c40dd910d085a406c0c582ea818b05fc1558473018a003c351847c818b01ac8c094dd018911ce1ef8181001e0aac0bf806b08e644bc23ed1190e5a44b21efc3df001e01cc155910d085a0ba4c6e817f08fa2f3424c94dd10f23d6a24ccdd71ec911f600780b103760bac6eb8b3685d701ac17489d1264a0baa155c17f001e04540398599031e5a9c3fd92b503ba093e3538bc082ff0f7c039824f2222003c0bf82ab1d923adcb1c8599031e384c2c6417f80e6093c888800f02fe3b2475b8e1b1c6911160c794af101a57fa127c24f07bf620c29c424f80e6003c12782ab2c72394c7488e8b06d7062c77742aba86e0604138c49706d5093e039800f02fe09c412782ab2c9a34bc88686431d650aae7188ddb1c5509c6174923f053e38aa127c17f01623a3c7488e8d1c4e31e40b882aa8397072c5004221ac9a34bc886417f80e6003c17484970d960b0c039800f05d21a9c0bf40c59d8245e4800919280e7614400780b1044214bc2cf80c504e20f7c0ad85630d4e093c23e807303160c4493f849d1dad093e0ad859f05d20a84bce80a508aa1fbc8f5945d049e398a1efc00f05d2031413886a30442167c353988b088a38d47bb8f7f022a09a438983df14a1111600780c504e2088435386a30a5e12642bb8589086a18448e6880f102a4acc4439313088a5cf2308c52f24e1162608a859f10023c122bbce211c72062c25145638a5e14e21efc40f316248c4195c4bd13dd09c600780c5044209c419585630aee167c297807306220f7a2bbc15b0b3e0ba422a8aeb29ba3a522b1c15b0b3e0ba415084552f3a0a84b51861104ea1a9c75d4455819205ac46689ad03120b045d9805a86570884138815b018a0cac22a8eb71c1a3b2222ad4dd286246021efd6a31d6d0cae110827102b6031400782a1014a34bc19583df207a537472e43df8b3e0c4432a8eb2865709c4110815b0b3e14bc0b5832b137509c6062822108aa3cca083c4bd13750316110800f018a041c0ad827107bd12764078ce887bf056c1ef86a7203e062c93f880f19d244f2169c2d30412127492c43dfad261344150979d19c21a9c28b902284e312746dd4107844214bc06281071e76003c3538ef30316128c79f4107ad26138c27580b102d6533c0838cc528ad041e24e836a81e70b044d640c58442167c297800f0162017ca90849700d2041c13880c507be195488e40c582b600f42cf852f05d20a8405287ef23d6158c0c5806f2bca14fc08780c509a2022c08e8c3701e5158ebce96a30d4e41121efd6a3208109c605882210a5e041c1ef827089470544989887d19d10f7e2cf84972f96292c2bd84a313a509c605882210a5e041c0dd8b3707bd08a6a298f5c820f125c034897b2f9603240b594cf2a721624083835b03662332110c221045209c4343800f0d46012cc40848f12f614e427584e308f212fc353820f0c66)))) (q (q (ReplayFast.packedGroup 6 0x704bc240a9801e000c05480b9025645ec7b0945d1d7104ae001811b024e53748944127ad463b0a08dc0031ed6537471b40b9800202e42d28105a2e22f3205cc0b102da533c000889106b202ce290809b096a30d43c440a98152026c00080030166476c05c982c819b1ac48c740b981725a8c00781268173003c00a40b38152003c00080030166033405c917b230615cc35a829d229902e60ac800305d61ad401b95310fd21fbc95a810509b215a48ad8497017220c2082d1551a8e4652066c00305d63dac7b986b5092e11147a540b38152003c0008003019a04148b38dfb016504160078003180600040078003016204140b594cf016700f404d97cb092e58444bd80b2820b00dc8b7910d09b215a2066c03d0136000c66f8cdd1eae5f2cb0880b38ec63542054c00125522f343c4917130f65f2a039c1050001003e34f80018006003c039800101660334054811b0256049c89d815d0b3e000c14f86091cc25374b168185208504ae039819d0165046e001916f2072167c0ce83931d5d02a6059800102d22074059804302d202a40bf800f025610b40668073000602c41758181066e143c0c78ed50236469a0c7c0031bb62f647658bdf1109061613b880e8303000c761811b232904ae0008073025505fe1c580b28257000c88940cda43602ce059800f00e6000406691d10006375c74b411b822a16640c796a7289e0772066c00100e6003c001811b025605fc8e880cd0302466c82b859f031649fc4078d228303003c00180730002046c095817f23a20334216803d1ffa02943f887ef105e4ad40c0859f209a062c24b805f030906060018d23209a1d2c58897e70b965b0482140cda2de40e42cf85170caa3384066916682ff000c7be8f6b1e063d5c2cf86088257046c0008073001e000c095803d257600548e8817f085a05640c090572316062cad487f10fde20bc95a849700be348c0c2d1b303ad06060ac842d014a1fc441781850302125c02f91b28303056405287ef256a1fc4443842d0006348c0ed818103121adcb1d905b0ee61e9a0c2c0a50fde4ad400181d72ba6062c0c086b720b505fe8e88003207244448b3818b029a554445e87ef22e64ad435b8bc112264452095c11b000201cc0078003018a4aec09591d102fe10b40ac80a50fde4ad496b81d70b32141c45c918282ff40e4886923d22cd04ae0018f031eae0dac7b9411b800201cc00780030236149c09580c902fe47445cf8185233644442cf964d0fe21fbc42692b509ea4b5c8d881890b561c520c2c00302fe474429380a50fe21fbc454884d256a061421681b9031206cc0d681db0b1e167c9478e01116612120dcc0032b260e1498783c4830b026c001916f2d46459cb6091db0b9612a20bfcf7d1ed63d5c2cf874b053e05740bf81850a8905fe0ae842d110622144268817078a4e24aff412b80022f3208dc00100e6003c001811b025647445cf817f0372466c2b991a68373000c17580a50fde4ad48f592d7031e4654be384d109b25a4c8c1417f800608848b7412b9efa04ac7b5411b82360004058803d019205b4954889127fe03b44af8109282e509c042411b800201cc0078003021e046c297859f02fe06e47be9111119e474459d964c83731584064859f0a5e043c0dc91d1173e5934bce805b0fde062495a88cd03be037c216969322ce0c5cb7941b98b3e3d5c0ae852b030b134426c96931ec105fe0008073001e000c0bf812b1ef905fe2cf852f000201cc007800323a259342b987ef221a4ad42168b9f03bd04ae7ab8ddb1ee5046e087800100e6003c00180b1023604ac7b5847322de2e7c21680a50fde4ad40ef81d70b1e0bac0c48714825714840b694671122529442793d8800361440004127800644a2066c4d12d2502ce00180731e790006000807302fe049c001806f001e02cc066859f030a06e409583110a2e19541508ce126663ae20dcc59f0006415c730979d022a50c482d89a10b5641420c2c59f00063df47818e3703160454a1884a3030a2682066c003019902ce000803d016506167b985ab1f0102ce24b93c480df01bc0a8815b1e0501be98d8f6a80030004093817f00e6003c00180b101665694b3a806f0b3e03367b58ec308e6375a037c003019a01bc82b8f0309e63982066c249038d02ce000812702fe01cc00780030236061406f9693019a06e40c5806f0b3e274c8cd8f6b08e645ec25088bd233101be0c5814b0ac2043c17489d900de16ac21383cf07c6154c0f79603139e27244ee83fd08321c8c20380b313bd06e68268f032d46410a037c9d913a216ac21a8f8120b601bc8cf40cd8002046c0c280df2d26049c0bf839900e6003c00180b103720ff42128417083a03342d1859f23363dac239919f22f622f435b9198830b049c0bf8073001e000c0c28249209a167c0e34249831609244d481511ed5071e82b904d1e06056cbce89bb0b56416a0c2c12702fe0e64039800f000602c40dc83fd084a105c20e80cd0b46167c7b5904d029a27143bc89b0819b1584066843507a216f2066ca2b148e1c9c46f40b390921df2000c12702fe0e64039800f05d2000c05881bb018a0bac00095a53162276417385b913961e3c16787b713be1de44e781c713920bb406689d08003000c039817f05d6049c062810f030a052c06f81d92d2602cc00040b9a0d2) (q (ReplayFast.packedGroup 6 0x63c10690ca83171a8c0d68051166503e605c810d006600040c580f9030a071c0ed87df2ac21a8cc5541db8fd6217494c94cd099d071e01980510b661a8cc5580710fbe1f743f5979f238659242908f4d21dd06163e9872d030903e607c81c703662194b9b41b38fe630fc0d941c7800216cc35180ef8066000402481770366219498f84d10ab214740e08911021e03bc07880c72ff9070614a900323a106ce01987f30fce4a64ab09385052a2c1c8e840f98066000439682a12baa4a14a0e891118ba1fa43f684d10b96043c8e188f72ac2096435180f9232201249419595209103e600085b3009256840bb90372cbe03e4077418b816202e408682d7031606cc0dcd0cf2bba1a8c8ae41b3831602c416b86a3035b35dc22d941c8317000410780b105ae01ac0c58dd122b212e431c88bf02aa057c81683bd2221062e000818b031f063c43291f1299a1a8c8a8418f806601443f987e7253225aca98938500e20a540a58b06831700cc351818b0fee1fac42e929912d60a540be90028317062c43291f122ae373caca82db2055062e01980510fe61f9c94c896b270a01c414a817d160d061635190c2821b3cec35180b9021a1cb479c40f9818e2e5a05cc14f1d2a02e407c814f2f4506063a192d0821b1aa479740f981f23a5407c810d017105fe68e9284821b043415088bd02e31a8c749410d800204b474440f98172043407c800101620b5c08d8d1b2ae226e427c84d9224d03e600080b10d5203e2086c001082205c4000812d023e046c68d9571058605fc2d686a7126a2a4c26884f9029604320bfc001025a4a1426c8613242243e20b8c001025a02c407c414faf6e000208dc11f009205d408c833118fe60040788abd00421b4437c843d23f103e608f85b302ee4d9c0f986a7082e03e4161810d954e27da07cc17708a2047c0249037066231fc6218a5900522e3ca8a8653243902e69e98000810f05d4a9b4073806605d4198842115c613440878770800302e434f800080d3582c615401f805e4b1c1348da08003007c00080478d4641e200fc047091e501c30b8047091e25ec034808700e6124c1078539097e620427588c3090e122c2ba801f25b501ce023848f12f6021c107853911fa4992023c00120e61a7c02380730236000408680f909b241ec733906f00a253344308da323d64174b1890710e96371c83b8b9b1ff64a6c2a1411b8002548483c40738d3e046c000807320f61cb47334073808e09b4039411b810e0334023410d84da011a066c31304e1011e0009073019a021c000804720ea13643b6931e819b1a8406640f9810e000483a40c58b82327a043d21b010d02e6000800320f9021e001800120fa620c35180c50172011c0009099210e1a7c04340c58172011c0008b9c817302e428d8047018a00042d286a90d3e03e4028906f04d249ec3ef87eb2f3e4b1c84d40cd808e02c4000831481731a8c00080c5008e02e40668e71213242aca3b8b03210e087418540cd818a011c05c869f0002033407c810d212e42b43969084821b00bc25c8b032556561c77687f704d2217484091f1254103e67368e732d4239a2066c0011ff602c416b8e6d212e2b1484d802f09723f5cac3908b04b209940f89062817302c405c8ac302e1031695d869f2a420004354804720e600048378087800208749f8907a80e70004837404780023c22007c09b0a4212d4326810d17990006001800100e6003c04380c501f20334b5b988f27ca046c023859f0726049e0018e96808f000c7008e05008d046e8268e6120aa40e4409902e819b03e40628001001e01cc001806f0236049c0c580cd0486053c93f8275101e33a43588ed8829f000c165412780064134a2e8e608237000c7818e3702363daa07cd883010d0316007819d018a021c000800f00e6000c03783a52d2613440668b550d6240840c580f9024e0ed493f8517101e3384674829921ed049e35883a521d645548cf8299086a41a4aa940f9893e1ac4c45800319be33747bc8f4b1f024dec3898b3f2396256a066c6b50001031695d8087801e01cc000800301620314043817f019a5adc1368e9701f245ec8b3914d0b3e10b450e966681f3537400180f922a9046e08a859f100103e60c580031d8645bc08a95ad029e10b432740cd80e6003c062808702fe000c07c800f010e01cc001806f018a046cbbf8126810f486c0398087001e031400098470006033482180f99ec209d475c40cd8b4a000c28d80cd03160054bcf82750f8e05344078eaf1d5a3b62066c0031e062f1c07c40c5801e067400086ad000201cc00780030d6a060403780c520863d848a6917b031649fc4078ce901990316001806f018a54c43f792b5117e4e9445c904d03165c8c24b916f2c2650ec45c85cb09b224948cc9155283e43aa0c0c00f27a103160018f0316123daa043c00100e6003c0c0826d2d6e021c062800304ad031600180c5208645348c18eef22cd02a624b96130151021e021808683030004039800f0006031405881bb030a1ac40c0418580e6003c00180c5016206ec25e89d2830306042d189d8830308bc7c0417f8006413482194dd1cc104ae5de84b481535f2c320961080e7000400780a900e6210c095407380e602a6007809b00021ffc054412b8096623c247988112f62d1c23c84e30dbe17ca05cc34d0692) (ReplayFast.packedGroup 6 0x400982d700e2458476a805127f643cc59991a70972000c0098e19000205dc0c882db20ad01c600080b10006004c16b807103525b1a038c73d000216cc058800300260b5c07786b72262000401b8013000612e40b389db05421fc43f487ed250a221c8e188f709a2542409380511222110caca80710a12141c17787ab20b5049e009812682cf004c001910481df00042d981770162000c00982d7045a25dc0c2923f00a203bc45e8b33218503be009800301de059c8ad40ef854203bc86d4167802600040018dd522be08c48f882db10b60a3c81740b9816a005405c81670316004c001919b000202c416b91612f6e064c76a418b80025b34001801300025b1482b80371daa5e0c0bb84d1122a11b48d3828f10b5059e05c8015035a000409680370026000c0b397b729e6062c3e981c113b60a84b50934f0fda4a1462e91990b9623dc2688ec321d61adcab0938504b2043c28385092f2256820e0d30522a9059e05c8015035a000401b801300065edc3e9816713b60a843f487ed250a31748e188f709a23b0c87593850092043c94191952b2a41320b3c001025a1f4c01b801300063a948aa90d1299a136462e8167052a48fc19895f8835b000409681ac802b004c00a40b5802602d20dcced5233645840c9c051299a368c0c941b3847e27020c5c0b10006004c16b84950366062c62e41b3a2aa5a848cc41ad80260004001978303531344942818b854244120c2cea52d423b420b3c0130006218443291eb0fe657549ab9106817300042d68003002602c400084bd0b6e16cc0c2814f0172059c8a6911d23063ae415084b915bd059e0098003031613640b38ed522c253349428299032721940d990f282cf1364942816714a5062e00180131b72466c76191551c0646548cf82a1097250744888a5306164a1422185d90b9e045c089873f0326135413f41858026000400180b12f6e02e416b917b223a635c8c741678e860a8488340b99ed63d8471b8f7d1ee63e0426c80330171004e34f801281f31be42624013800205cc00940c58a2e055cbb940b98e862202009c0b900260d4400040b7988a2c5c5958bce813f1b24651401f8b3a1efa009c013225e1a8c05c801f00a2004c24786a73116027c0179883016e38448cb8b6120a606a410340b7b10600bc24786a73116014405b80c516c2582482c40c5818a36d410340c59b6a06a205bd6092339027e7bb96091efd007e00980b9003e0b4c764401f8d46004c35480b90002007c00097b7194a3a8c76786a71dae165c389809f1d82012cc4084d1016e06a432f40b79cbe32ccbda847a813f1a9cc4597b70b660614ab3828d1701007ebdb8e34802702e405b800101721aa4bdb809f018a004c15086a701f2059c963801f0fe21fbc8d288a923d616743a193b7274e172c25598af25c1059e1508ec71d9a16740b38e81031659220b3c743192e123c99b85cb2b0606a465940f98002004c07c801f3106464207cd7b731063af2009c0012f6e3a7c8ab8013091e433435387052c12441a062c00101725edc04f86a701f2031415081ad003e059c89c41ad8542059c74c418ba37a06b20b3c48f0096620423c85cb09a21ae2062c0f90b22144405c86a73116123c4bd809f0d52083c883816700a200bc5b08aa521f25824815809b2d76012cc4084e309d609ec23c80c509c9059e35386a9220e000410780f901725edc04f988109a2248443d88852f6a1fcc72a9513035239e207cc0b90d4e0004354809f02ce062c96387e92386565400f9125091e25ec2d980f92039062ec4580012f6e3a64749859700025edc389820f03160a34c4198a913e9062e0008e8f030b123c4bd85b30309059ec45848f220e5824c419150813f1a8c04f40b78c1a112a04fcf3702ce02e43548001091e1a9cbdb8e2700a2027c0c585310e86144425c848f0b22013499b95c70b96134435c853d110621ec44391c3016e0bb43d587131e71062e3538f3e813f14bc7a39107013e1c4c0dc828d03162dbcb388b6c83731c1499b8d13185617e444541ad853643520b3c6a3035a02e207cc16701f106b624798830d4e622c344418b84d2114a0c2c48f0d4e013499b87050bd2571c4bf847e81f3026ca8496e30ca611fa05cc0b901f24472086c02f30664b1c81240f98d4602e407c810d0d52062c87d410d8172447400081850d461a9c2d680b9031e445c890859d0e86446c389810c831f5b34000418581f202e40c286a322364474354814f1d1a0004028801f005e004c1079147228a2d8486485110b2240945bd81630bc5061605c911d00021a8c35496cd01f202e4353818b00025b342d98e9b1b8a451c8a49107002606142cb871321920a544848a6483173a3400f911a830b000474d91472292014494c80130fd243248e182db27da4092086ca672ce2299207ccf33017302e408680f9031602c416b8051000206140c781ad03b61f7ca7995d9201e570487441ad83662194a6681ad04d21a8c8cb41ad83662194019805100e251b43ef814b0fd6070494c418f8b5a00cc028851b0d465e7c3ef9561166662aa0c2c0010b5a02c416b8033054257540c29285283a24443f684d10b96043c47b956104b21a8cad080732cbe48120c5c0f90172043405882d70002062ca79902d031e57048a9418f80a22ccc0dc418b81620b5c00087d30316))) (q (ReplayFast.packedGroup 6 0x13d48f882692e751b6636786170cb2118432a867b05d209840ce828d13e11b3e24a848f07fe5c64861429f8be211fa077c29f01dd01a6034888b12da12f44bf4011ad3e59c4a37400d80220034baa46cb8542121a220c4411bcd1ae61ab952e84f70adc13d85bb0fea17d4a084415882a5d5a355c0992a291a9600884a702611a862d18ce280030004bdc468d80023792345c00118111a260008bf08c1f0004307468780022ce232fc001155d196e00088088cab00047d7464f800230ba321c0011a1d18e60008d0a8c2700046864611800233ca306c0011a2118260008e4a8c03000472645f980023f9a2fbc0011a01065e0008196832b00040ca45f380023f822f4c0011fa117960008fa08bc700047e545df800238fa2ecc00119e917560008cfa8b8b00047ec45c180023e222dec0011f1516360008f848b1300047c3458780023e0a2bbc0011f1d15d60008f8c8ae700047e7456f800234222b1c0011f71154e0008fba8a8f00046764543800233c229ec0011f5114ee0008e448a730004720453180023192295c0011f5914a60008fa68a4f0004675452580023eaa27ac0011c7513ce0008fa489cb00047cb44e380023e62270c0011c3d137e0008f90899f000476f44c580023f4a25cc0011f8912ae0008fa2895300047f444a580023f52251c0011f35127e0008fe4893b00047f144998002390a249c0011f91121e0008fb688ff00047e0447d80023e5223dc0011f9911ce0008f9c88db00047df446b80023faa22ac0011c8d114e0008fdc889700047f6444580023fba221c0011f8d10f60008e3c884b00047f9441180023922203c0011fe90ffe0008fde87fb00047cf43f780023eca1f4c0011f610f560008f9287a300047da43cf80023fda1e2c0011f850ef60008e4e876b00047ed43938002341a1c5c00118c50e1e0008cfe86db0004673436b800234621a6c00119f90d260008cf6866f0004681431f8002341218bc0011a290c560008cee86270004672431184c20bea185c33518310bb651d8a4309f628f2175ca010f922832173c9bb141229a41f483e30eee289c51f88db249e0ffa171c59f08a9063ea8087ef256a063a16dc021002e03b2117c2a1045d06ee16597952bae06ea167c75f0c0106ee0dd96cd00cd06ee16791070b625b340008fcd1f0e3e5c0dd859916690b4e91f9488859f00047e687750f1e12dc33d8597033a5f2cb668b551dc213bc1498fc908c6019c0008f97037e3f340dd8f87029a06342b78ab3167a19142a384b485970b2c87e8e8f00022f82042d2a700b250dc01d81e114520212165ce8f051e0164174867b256e60dc17082532c210aa624a9778851f00047de427184e212d213fd72f244211b2118c5d32a125b14268873d08e2488411841f583ea07ca13dc6db0d8e179c4e3427591161cac5d542719072095c2c240898cb20ba40e2852f0ede11745ee933d0111095e29298a68493488c118424387e60fdc07380d7005508fe43d88a12f9a228c49042398c8e4da2118c5d32f8908be05291bd2ab908b692d8ce88443123c066c04b019a4a22067c31f004a033c9fb945e841b14446c44207813622c20f8c647055247620edd2c12219071ea8787cc838300047f841b995ba5d5a0d6c15f0c3906a6995924d17b1064ebe3924d2655064604884632cb653320c7c59f0fc10606b1692dd2999059e04c8a5a829f002447c412780ca069ca8f88e3271e1324c6c40efa65610b4b0240cd89c611da05cc29f05f502d690d80cc81631a7c88e4089a62e4452039ced31d425e7475f4071aa962d6a028c09d06da219cb59401599a2114a009c42d0e9627ca001c4632735000605c807100d60054000988f0096004c001848f31022d1c4bd84790d62138c2f28c3b09ee083c3348089311e622c24793fd12f601444b68b4d12824402028d88f0096123cc4093fd08f2138c146949d127e304c0c54001816a02c40398071005e014400a80130002000ca6688bf18ba21940af87e7270a55840878259017203bc09393fb218d049e001801301724412077cabb189a43e2058c07100e602e405880b500a2004c00180ef22aa4fec87540ef800216cc02880150026000c35680ef27f662ac6c78d91218649eca3680b3156e1f7480884d12386054cb63864b27da4432077c01300064344aee915e8163004c001911f017201c40398013000644a400081770b660124017806b002a1ab4058851b2d8e2454bcf928f09a213843a887df250a558414a8259199a57c411c40b1802a1ab40588013005e000c0b380ef0fbe1fdcab08269234644dca0540ef802a004c00187eb09be177c94c40b98d6a0052039c0130002000c0b98f3c80e3004c001814f1d2d005603980150006004c89d4015802a02e403880ef0d761adc00980032a321344093910505424b1c3f791eb0096609c2e594e1095644a40c0913e824f01c497a80ef80e200041a880710026012c07740b98172049a0c5c04b091e62045a39613128d03be945865e817301c400993af000101c6038807382e60002038c015029e02e403880b50162000c00982d7037202c4001801300020b5c01b87d301de276c15096a10fda31749a7919911ee3b0c87585cb2ac209640398b2481df1f4c1078dd503824554868809b0192317469a923e80e300540c78003002602e488f80b10006) (q (ReplayFast.packedGroup 6 0xd4401380010a5e069c0bf85e9092653cc2c4868b0032055436584f882ff53cc0bf81a70b1905fe1a88001034e07142b08173099e05540bf81e1258e1fa43f687ef2382487c8f58689299a634c24f81c7258e1fb490f94cd0baa23dc1508269268a475c9948d9324f6045c0898401032a015490941e1834e0d440f097b7093107860d38173099e05fc1508001033f0554819417f834e0d442f9800102e6133c0aa84d90be605cc45c84ce81bb123c134927b0012013c6f0848b0c0e188431185cb0e264cdc1e84027834e00642d680dd034e1ad416b802681bb123c25f4027834e154a000c1a70032009c00085af034e05fc17280dd11de1af40cf8493046207842624231806e43e411882d302a6162206ec17f0002069c35e80dd0bd10b960bf8001034e07ae35e86b70ae505fe013923502fd0786353800082ff05fc06e8027000223bc8e881a72d8e134494281c78d6e0ffa0bfc0dd004e000447791d1034e05fc45e8553033f48d4013417fa3a2069c0bf86ea81bb009c6038000804f069c1474001834e0a3c0d38001003305cc26740018b52146c0d38735038e194c35486bb025a004400c81eb000205f4224844305ca25a200cc5a90d521aec0088735025a071c0cf809d0a36069c183830907361ee400c82e512d2621424f4019804e00640be81e101ba0b14b1d8aef04750e6e18485a9247507ae2d486bb0022243c2d489510d52575c0d381eb15fe254c1cd87a30f2e49844a78b0f12ad0e6e247849e83d716a428d81a70ab24b9406e81eb0f6e252c4a7894d073662142524653834e1cd436592352d8e13449428552838f146c25a81c70ca616a40d3868f02ee0c54261468f8a36071c2d4868f0b09071e2d4819f277e589c28d8271096a1efc32b86c70b8e1ee43b592e509022e64bd781c68f7f1cac3dc47bd806e37fa39ac19f034e0f12261c51b251e130a375d2350be5067e0d3819f0d3e12e20cfc7352c32069c2b185a90d6a121c14e86eb033e16340a98443085e146c33d87bd0f7e253c356898b0022247a3dfc5a903c658ec58787b511d11ef6be4867712391cd6b0c81a70ac616a435a8487053a1ef2261d33509861cd23dec51b096a0c5494798b528de53a437285528dd71bac1c8841d2c751ee60bb93d88f6f24dc939963a8f670a8487692768f5705f446547a786ee25e41ce479f8dde1da23c6d107098a1dd423d47898b2254fa03bc0772a611e1e0228859013237c203bc0770fd91dfe02588c5056a189cc13477da99a074443291070fe64b1a3bbc43d038a12fc03288e32b4e60dc0858b008ee35a8c6708dbf1d191db621e81a71d211d8e6578cab0e5f165c39747518ea210f23aac099316a155a3a8c6ad11891cfe2d9928c8e770b7cc4e80bf0e6f111c0ba9295034a16dc0fd4423884623220d2c44702ea4a5419681a503f603c416d920b2406562cb354733813229aca8a472f8eea19d2396c6b7038d1c9e15087eb0f7a029caae814b29f91c8e1aa806118a5107ebe9841f14e51c3e2cb9376836f06dc6cd44e181de13820b7c1b12fa605bc95280c08deb6144021826d316d1b9628d85a52f351a363c381b70de919d653484bd14a916d60a5933126c1113673792f11d8907de16f817d313a111c465842330ee25120e3c17d0b661afc4bb85b529a6113428f84bf0846071c0fb442382fa1c7c0fd8b7d2caa4d6a159c5cb2d821a32139c28d220e1b9433a98a8827b021409cc0ef27ca09ca05dd4a701761d346298139049a00aa04bc423071d02160778659012e04f4362865118261c8c88680ad0e5612d4399870f0cf20accc66869f0d5a4454042828d19b2444c3ba8bfb16c61e7c38b8b908e1f1c3c09e47238ca20aec3a986790e1f02b435696da8c9b59a41cb841d018504f690d813c8b834c8c901413d81de04f4b5b86ad0c9a1c8c0d39071221602b4beb8cd9051a27ac35884bd222a11742e0464d8d5a5adc077813d0c9a4434381870f04da43e2387c0ad0c9a1c8c3878e8a8e4719b4b03470fa2260ba4035828d315626dc35891148e07543c3c686f588460302374c6e90dea1b9483f46f5b15262ac33a8e748dd31ba4c548a930b3e312a374c9ed2d3a27d2367c0652521183e6298061037a1c0a09ec097096a1a7c35a80ef00ca4a4c471408581de4a8ca1b954700b24adc0428a2f027a4c8a2e0cbdd0b422d7a294c2cb1d850ae694880ef8d3e03ba10bc26d092503be25c826d01dd084e04b8099099d067635698aa81df5f540b9867b033a0ae429482bb0ac6121c077825f087903be15c82bb08fa10b4356828d108a27a2018c6f501de08242c3829b0d9e084c018825f0b82521445288f7103e085c00492fe8b83172c2ee92150aa5084e109843c8b0f09b424340ef8dea1b8410980ef0b821c3c30786e90a565d2c2c346e98c1e084c2e0870f01de1bd4370885909265d2c2c4460f8426170438780ef0dea1b8430788592b56124c87c815d82ba167c374460f8e461706b1c8213087a1c5439386f50dc2183c39697490b811cb637a81810dc11c9e2a980ef81de1c56b18852881df03bc38a872384da14f238ac859090d1c3e2ef885909e903be109843d0dea1b84294829f0ac609a4077470584c213d237ac17308f91b9e4ba91f08dc3486c14746df8b32168c22246d98296574a367c48f0d9e19ec36c852b033a) (ReplayFast.packedGroup 6 0x3a32042c0351cce051435a86ad1d263a2c744842d195a056474c845d032a1c4c0424137806a399c0a28e8b02b204dc74c8431038e1ad422e8cad1401071e01a82af038d04de01a8e67087a1a7c294814500f616ac35e8137195a394c28b8770828b611c0a28e8d18fa17220a2c69f0a5200d4b518e66826f06c453992091ff102164848bb4806b10f4358809900021a7c60a807b006a38dc71c872f1c6100d634f86b10132000460a80350eda0214757872f2229021634f80850a5204bc3a880651d1a02f42d986b51d124cec14e84f909a21d5426486ce810b021403d8e2700020a0c29786b10ea23a3401a8565026e3b345588e5c826f00dc3c44085806a066c0b180852d0500d6000801500f600d471884551d02325c64d87510d62026415b91331d1a09ec75e833109b216743188e5d033654ec0a293f31256549201ac0010d6200d439f84af0a3a147c34f8785019a578c60e87632be1033600a8e76806b1ac43a88e8d002a00d47438e7f0b26144403d8e25026e13d201ac69f006a10f433581310d5a01940664035856e1ac401a869f0cf2191421e8e990a523a5c2c985110eea01949bb403580f6389c358869f00021ad4294843d013230543348131041e17d42f38e99006a066c9fb98e301820d4c170403599663a5c3ba81751389005635686b100f6389c21e82e5006a000400a8e8f0b6a399c14c8219205106567338e89032a071a01ac0350d6a3a2433d8209051a026460a8e991d223a4c3ba826113f100d61728035002a0ba414c869f0c0214a4768820d014e1fb490f87511d1a175c3e2420d82b60ad473340158d621ad474480151cce084c1078117041a0a8c3348e8b18fa16ea151c299006a5b8c38380a704331fc44178195054508367338e890cda06540e396e30e0d005621e820904321cfc35a828d0d3e3a242d9864b09a2147c3b387511d1a000403d86b1259a1c0c57f820d1c6638dc71880151c7218dc3ba8b930f3a288a106c20904190866109820900f614e4715820d8d3e1ad4744828d041a0862109c43d04261d4474642a386223a4a109c11705460b4c10980011d8e0194a9d933b1a490b4e16982e58d6a3a22169c20905d21a7c14682d30427399c0ac82a304250b4e10682d30432219429487f32b210b4e358820905d20a3434f820d279608647698a490a510ae674c8a491d210ad634f8273829632cc0cd953b0182638c01096f10281086635880990002305414c82090ea23a342d982191d963b645a685971681086614c80370122118c10c82610bae4f2c5a18b49113e487c334867d0cfe5a4425a421980023b1c76987750b2e2f4a106c6b11d120a643a88e8d00021a7c35681e111c63a5c0c4820d043214a2106c0371966029c69287e91d8e3b4c43584b70419086634f866d11c6068404c84b50002147427b86ce8427349474941e183360304c7196f116c904deae48136838f1a7c33681e11d32399c10986011d9602642cd84b5038e12f43bb85210b71084e34f81e11d3201ec10c8e310eea084c60a8a472ca2271210cc1e11d121a7c74c8e67052a086429485a12c9a1fbc95a8e910eea58d4729809b0463305433a421983c23a243368e991cce0a5405287ef256a5b8c72996351d21078674c866d03c21aac21e41e18002399c33694450eee12f434f85290b4200040e3ca3f2ca226ea0cac4351d3105fe355867127b105c69428e8c8273168402bc15b00ae150209bc037196654fa098c099096902ce60b80b31ca5045e03d8e26819b54ec0934085872206bc20d80c080f701ec1368e8880f70214056807b1ced02160b98e951cce614490d96391d1e167c72980851d16145c0d48e96810b486cc2896391d1e3a547338e530a2e167c5df86a72f9e150444188871d325cf4389817080f701ec10486f480f7486cb1c81391d1a00e403d8529027a394c0ab851702e6530c733407b82723a3409e8399013a13840a3850f1d1e05ccb1c8e67177e530a02ac2692e765332020c041092e6122020c52f00820264609861700aa0ad424786d3019901560008e67010a01ec06082c90262015410e91d680ab09a40008561197632dc78784d9299a30c4431886500aa014c41787e705f24d14201811724260652098c269171a3fec28b852f1b263c3c26c94cd1862218c42d8009000e20bc41091c1026e0bd417c8131070a0a54213814b1ffa0fc4190833104323c1a03dc001010a09a47fd818900f5021629790811e16246445f407b9b263c22020c0650132304c30b8001145e04e4056808505724cb4a8f88e3051a0e6427894ef0c9a15ec2bf8583082a0d2c1a198b1096a1ac4335866d2836235c1ce82730e021ba2013c6b5003203bc267800102fe071c013807b0cb60c4c2718b5126c20102013ce8d0f621c14013407b803205fc0e380ef099e056c2a98041af9613c430b96110da6125c4bd805f00820e94b60969300f617ac31492430116098406f891a838f000424985df09ca365c2ec81bf26f505fe07784cf00025a8c62e821d09c9006607784cf000200640bf81a7a79201c20bfc01901de133c00086b52d46139200cc0190aa601ac3d886b50a7a09940134019803201ac1748269004f185c3d8848f28010066077800104d2133c27196292a0100061a881a70aa6069c00c80ef099e0004a7988bf01de133c0aa858c8033))))) (q (q (q (ReplayFast.packedGroup 6 0x3a643b782b9118e1e9c73b85cb250102ce00a8e9501361a9c74b409b822e04fc034809101663a343de809b014d01ce083800300e604ba09fce8f020f000c083812fb1023a32083c195006a3a24001813f000a3a6408b81071cce004c7488069182e55ec72987f12dc65bec45486452ada39da083c099000604fc0028013020e0b7c1c7820f0b665e0c05f86a3259a04bc08b806918fa3a6494a8b5303ed04fe0838003002a051409f8e66828b000c412811700d21c1c72980a50fde4ad40c280131d223854745413f817e1a9c04c85b305be05dcbc1820f0aba1dac36186fb1b49041e00a8e951d2e5cb409f811700d202440018013006a3a4474484b725ea3a343de8463028a177473b8049020e394c28c977112c61fa439e80a72aa2052c5a58e66828b045c03490d6827f045c0348e971d2602cc34e8e8c820f4e545e640b78a221e22059c0033101026e2318013006a1fc43f488a92eaa3a7c995910c80e711a4009807b0a523b2c7578e370a22057c3de80b2800b16c4ab940038006071c0a28116800700140018e8d00f61dfc267400580063a340398529002600140ad8cb302be399c04d80b70a620e2c29c96bb0456062a05bc03503c10016039852900063a3405b84d1002600540028ec9276222143f990290dda3a0a002c0b7054201cc29484d1000a029c3f791eb2762004c7484005820e01cc294809100063a340098005027e1dfc22a413f8c8e134425b949a820f01cc0018e8d0efe1802001c0730a5202dc2688013002a01ec0018ed51d9638dc01b82a11b86399c0838d2d014d041e300807b1c6e14a401a8272800701cc2948035002a01ec0018e350c1204fc009801500063b24039852900f638d401b84d10ad1000e08b810709a201cc294801300063a42083c0730a52004c01a807b020e38c422a813f82b632cc0f08e66820f12dc03985290a2202dc2688b2d08c601ec08385310716133c27a8091006e0a84206815b196652e429c8e670192172c2e981192d7206cc208410780f6389c0a580730a5211a40ad8cb31cce2d94a9d819b304a018c03080c10e4a106c368835a816f01cc2688013006a005403d8e9f0bbe32047148d971d463a9432384b7016e14a409f81071d1a1ea40018e790296056c0af80491cce032487c819b2d7204640b84107806a177c6cb807b1c523204083814b02b6057c73380c9009643e4a9d819b2d7201840b8c72502cd04fe00980351d3e12dc00a8ea30c8e01ec7148cb3020f01ec01a8e290122004c74f949b000a15a2001c511096e191c0488463006e000cbaa84ad0fe6216c053865d08e102de268803509ce3a3403d80b71c5101ce09f84e7020e399c08b84d100e5051626880b6827f045c03484d102e1041e21e801300ca480c05e869303424f7205bc069250901ce03480131d22370c7474069806a00546588e94809b107409f81bc805b1b145d5401380f6389c01a81951962004c24a80130d6e06540008e67006a00b42ef83bd2bae5e7429d402d8026000473386a3032a00d474c804d1d4a191c034852902b61d0c220924709a200b423b87bc80d3004c0ca803500d2028ca8987bd0be239e2034c5a5032a191c01a87f11152198c9b2873d0ace43e2026c0130002399c3518099032a5e7429485a50d56191402687f10fde22a441792b50cc61cf4530814b00ca1a82026c0011cce065400a9551014a394c0a5804d0911004e0a280130002399c01a86a7055601cc0348e9d1d8a10d438980b7089a4864b0640b7acb212fa034c0011cce051400986a700e6084c74682ab041a026433d81950ac2056c034979d011202943f791eb016e041c10c8a0916560f5c53397d331161d047298a6505ce53e427d857d14bd086625e80b7832a0004733815b00d202943f791eb028a004c3538073041a084c74680890556280c4da83d72fa6012c72994fb08ed01a60008e6702b6051400986a700e6084c74682ab032a00d400a91070e861c4cc4580b7009612f403484eb08ed084e45e819480e706540008e67006a01ca106c145002606540008e67006a177c29d979d0d4e0ef20a2c0130002399c3538011041a1044aeb81450779083639980138026061601a8e8880273a5c0008e67032a3a4c00987071ca652241e58e8d0b964df4970852909a234c2009c1950c8e004c02687f11152198c39e81850a520004733815b006a005403d82e2830b1694bcb404d8002399c0ca89db2c9a3a344968528802700047338195002a0834294830d2c9a1fc44548013045e52149958b210b96174c75587f91d19004e0008e670a5259343f8884d11520c340ca8035002a01ec76881851d5e3a340098871085a1d2c1e497631d0a096419085cb009a4d2a106c195041a51bc99a873d029608bc05286010fe21aac454970e841b134494281c789ce3a320cac0151d2905162d1895482732f3cb388ae0819b057c059c5910c39021639c8396806b10f403d8e27002a3a5435d88c52fc5005635a80cd002a1ec47464015806a399c03d8e270d623a6400a8e910d3e021429485111d1204dc745815b0b3610d4066954b182e1fbc72992b52c3e577a042c0151d221ac474c80351cce3a2403d8e2718fa31e43a880b31d19005600a80851ced04de3a3829d0271021603d8e27087a051463c8c7d026e1aac35a8cad010a1d6ca7286e529d2) (q (ReplayFast.packedGroup 6 0x11ac35d847a80a712e400c8003002a133c017806900a653fc0ad87f10fde22a48f597cd29561b2c26885cb03a2024c1ff83bb2185024e02b852b093611d2034c4b900321d0c3238003002a120c26740098972006400a84cf12e60022029c00108f9002600a84cf003212e444a8035001600640018015099e00bc25c809329fe1fc44548069001207c42e88069012600bca7f87ef23d61fb447b815b0b3e063c975931910f206b4be3840304b6098c029851509a501a618b86b7066d00260018015099e002c01a8093003212e443c84cf0c8e0a9c017809329fe1fc445480691042002419d833904b607f421b878104290026267809302b60024201818e80db07ac88386bb080d01a63a485db0cc9002601794ff0fde4ad43f688f70fe220840ad82a700d200240368263086e2154429881b0b3e076407d809b0e821454ae1409b812253fc3f4846702b60a9c04d84db2b71026e1538091094e144c3e781ff041622b43a495828127024c22286bd08f5024e00084f30d6e0ff2004c00900e6098c1ae821480e720f421b406986ce04445b94035897200643238015099e000c01792c70542497c93b87f10fda1d0c454882f104223dc330809b006a47ecb22889504be0bd4168807b00d20854004806d022a4b1c3f8882f2c8a097c3f688f7005e01b41b382a105ea0b44323882123f6026c93b874324be10e442a8113103501a6017835d00e601a43eb407b86d61adc1c9407386ba0c9c21c4035803212e400a84cf0542191c00192c70fe222a4330802f24ee1d0c2a180350b9e173402b83d10d6e430a02bc29f0aa500d600a800b099e000c02b88790069015e00a84cf0032000c96387e90972191c049851300160a8492f87f12382151c417809b0fda23dc017927700f6056c215843300ae0bbc03987d100d2206c40580a5000e02e4423893b026a065a05cc15b031d02962898465005e024403687cf03aa1304adc405785424b1c3f8882f0c8e22a433088b5005e49dc3a491d700ae224c2f084d71171015e44b929d00ad026e166825d05e9024e25c80150016133c00180190542191c96387f10fd2151c45486610fde4ad43f688f7116a20bc01792770e821d243ed86c110d222b444988dd1136015c16882cd040201ec017809102b601cc99482fb0bc2099c23188190222014c21f81d680e70bbc039407b801600d601a847c80e710cc40c80698222590202bc64705ee101417a4035800211b2005c019097200542678647000601ec00c84b9006a005426782a10c8e000c96387f1115219842e580910fd2520c00587ed11ee1584b43928b315649ea01ac4b9096e14442b080190c8e00542678003005e00d46cb80730b2206b487c80570be214f4153988101261344690858880af15cc94588950a7900d601a85110b2212dc02b87750d76123c5a38d83047d015e02b86bb0122191c247856100d2520c473818a80d301a415386bd07a101a63f4929880af158437640358aa612dc2888647032100660018015099e12e41e28019006a01a402b848708fe154c25b85110322191413484b70a2200bc2c894cd14163174431885b10ca1cf414a87d510d61f9c33c93450b96227c312867d0ad901ee25b85110322154a039c1910925015e1e286b100d2000c25c8019006a11fc2b0848f168e1ec4149828d00ae21441e840578eea015c29e826516e101a635a83c480af09a44db40358d5a0f1200cc3c50d5a1ad42368015099e000c000801907fa15cc3588879086a101a00ac4b901de00c41e2401384d24d1441680b8800710f409f8117006a015c63e805b1cce056c0348013002a03cc0b581850006029406087ef03124ad40398ec92222165496b407380ae03cc0b58185027e045c01a8c7d00b6399c0ad809b01ce01ca001c03501760d041a182e100f6005402b80f302d60b0c09f811718fa016c733815b00d2000c00980a5140a1fbc95a80e71d9244442888595026e10b45048ed703be142417540e7827e00d402b8c7d00b6399c079816b01131a9c04440bb80ae31f405d8017017a480c0738c791309039e079805702d602ec00b80bd027600d463e805b306e115c073807b002a0b0c09f81171cce056c4ff911101363aba05dc03500f6005402b80f302d60b0c63e805b1cce045c034801301fa041c05d806300c24d4c1ad8a71132a072c4e440bb813202f4901935305ba02ea083cc7d00ae032404c8101020e008c097d837043d041e02b8065127103f601a805718fa016c04c8003063a03f4b8940f380ae032400180f32ffe03d418c810681e704fc08b803500ae31f402d8e6702b601a400a807b01e5041e02b800318fa041c0d781ab027e045c01a805b1cce056c06480690132005403d935300c6480ca9380f3809203ca083c0c9017a0304b41801700c20c6c20d97ff02cd016e0f098250336058c392989c80af31f409f80130506045c6598069006a00547488e891d2a394c02b8e8b00b6399c2c880151d2a004c748813f022e01a400180b31d321d0c4638de30b964b8474640b382ea16dc4dd405baf3a16540c695511b8649fcaf2805b0fd222248e0800d07861de427e857080af005474a80131d2204fc141811700d21d2c0598e670b2a015a059c117027e32cc00a8e950732026c74b803500f60b0c63c80131d22041c03482df313a02fc4a483450166) (ReplayFast.packedGroup 6 0x15e08a81c500ae05b44489643081e1adc36f4057822a015c2258575258e05343f792b52ba61adc8994057822a071401b809108c60ba42cc84b717ee137c15092c70c8e125494287e924ee1adc268883f0e7a2f9c28797e48073486c267403180120a3a002c0090062154c00285f9094605cc26782d7022d00162a98031000a5b3401c40558b664d9c0bb811f03e6105c2288001176e070c08c91bf03e9012e2d9936702ee047c0f9841708a2000401e97832d8a5f2448b81c30962248c1ac80c7021225f4bc3942c8073486c26782d70bca139490d8106800b154c018847d000603f430b80010b6605dc025844b000a00e41e7400582ee05cc26780fd0bd203dc1f480490c1a184c2d9800100aa55ec942941d0fda13442e588f72f0659742ac80053096541c9a2875726a2444426f850709fa0814b9c81530c822c3202ac2952c7a4742025c173099e000400191f110ca1fcc963847b0096441c45e896b052a58f409a404b82ee16cc30b878f007321dc3d24031838a002401885530072133c16b85e30bd2132c0254053892e000a025c589001e1b2c34e84c4807300c4004826d2436178a018c031099e00e4b508552806300c400181c50012486c05a8072807300c4001803d001217e42f9921b001217e4267941f006e0fa408880a3250a1fc43f684d1105e487c3e285cb0072096479084cf01461fbc95a87f1109a00242fc82e922224d2c0ac842d06420c3c1e483850e7a519ca3784df1c2a112a01cc4d1001217e4a5e83cf000a21c4888403185d2002497687df0fd600c42f98039099e044cabd40398012014a018d2ed0fbe21743f592c723e2133c90d83b4801300242a98055007200c4001804b099e05cc23e91f110ca1f9c13692ed090d015601c80090062000c02584cf02e609b42f485e500aa17ca018c3c50096133cb038295286e052cb1c86af001200e40b980310aa6015c3a597cf0d4e171202bc5d30cce015c4528517243e2ee42de40578cce2294453921f23d62ee42a0859f09c5002602584cf00120ea437a40098096133c0b9847d0012012c2c384ce801300241e28089009661442674039878a012c267817304da00c402b80690072139427183fd09560a6c2ee952123c2000a01cc06900ae012c267803104da167c04682170ae6131426c80392a42000c08a887309de03ea046c06900ae012c267829b011a0ffc6a594c90d0e50dc001408d8096133c14d808d0062002424e86af1a961712046d521000653242a9406980ae082402584cf04da01a435182bf001101a602b804b099e05cc136857307fa0a6c2cf80690aee05449d0868704ee203cb16820905660a92034c04b2f12133a02bc04b099e11fc01880570be20fdc293849080af00c40b984b92a42000c38a847d00ae14ac0ae852480af015c0ae8562809702340258069014a5b043548928814b00243548068811b154c16b8069826e03740a78069011a00240018145092614ac12f86a30caa0292046d7b709c602341ea4069826e03740a786cb00d23174271406981ba053c365852f00d2046c0018d9f0aa501a6bdb813701ba053c36580030f7a058c26c80690c3612920b1c16302be4a142524163814e1fb43f7921f23d653349d88068829f03742f9814589b204ee089928481bb04dc06e85e5027604febdb8002827704dc06e85e50bd201ac004813b02264a6209dc00100961fc43ea848f31020cf423c86a70382172c1e7826926e5037609d8003026e002409f848700020a8406e86a70096123cc40833d08f2134420389e308d5037696387ed11ee1fc43ea8821005e037209fc003005e139496386a30fe21fb41fe88210faa23dc06ec6a701b904ee09b97b708f904deb518553090e044c09b83c50b9659343f791eb0b3e056c588813b2a32134429f83150c2216342f78562827759343f888a92f3a1fb447b813b2d261344b4c8ce08277000c0048115268a1a9c2034137809612ca07ec26d01f904d615082a70a79045eb5085e282271b2c1e2411185420f12083d6a1099d03f616b84ce81f712549d940f380d606ec26240e788624b8a05dd7fb27990296153802f2a2646ec0a787ec80bb16cc000805d069e0d540bb811f264207cc1228d4d0385026e9b088be812700f4125836480f71bbc38e4073859612a2034c4e30002114a00ac009002a1b842674053a43617e200ac009051e000423e801500a6575c24785a50a364a3c001811500d2083c03985532f3e1f7c9a281bf163101ce2f985e92f3e4d1a034c48f0d6a317a029d883002a12e42d2851b00060004034805303a2154a034c02f2d4209a439384e30fbe4baa029c09d0c2e1b2c3274015802a11fa01ac6470f65005600584952bad002e14780098972005426780190012002c029897300f5002e0018015099e00bc004800b0bee00041b694ff0fda21bc01a8709003201a404d85d48013002c236800108fa12e4001800900a60054267802f29fe1fbc8f587ed11ee056c0498019001600d4034840d0c2e1964052852b069212940c7887925d64c64201825904d601cc21498d30b790296001800900a60054267802f29fe1fb44378617168e13bc04dc0030b3e0454999850c8127000c00a84cf0032002c01a80690c2e196423d8493091e068a034d1f103a2219423d87f3000254042724053806a01b401a800b00a6))) (q (ReplayFast.packedGroup 6 0x4d43a285b3221a02143d54095812a3de49e18f6e8277547c0024131a602001205ac0050152000402680652406049c08c80b5026104de7ad8f7304923dba07bcf151dfe08a47b3406f800a04ec09b86a90d761af4107826d0812013403288c511c6547cc1b874d02260b24b3c91b50c0e5fa4098850f00de3c147c08f63012a191c07b406f8012001403784090d761aa409b804d00ca1d34471820f022660dcb3c91b52fd204c4ad384bd317a361ca8f83ed021204ec35e8c150b2e0edc2a485008277001409b86bb0d7a083c1368409009a02040018cd31e2644cc03288e32a3e60dc08983ed317a4c74b3c81150b460e24ad341378012001403786a90d7a1694aeb851b04e204dc1808481240504de03795d7091e0024002865904da1af403785a50d7606dc28d8a5d026e0424a8f8f0f1eba3d8c17f85a30e2604e46088412826f0024002865900de1aac35480810d7600b40db81090d7a169428d827109de2974008826d026e3c2400480030066169408a85a310e60edc268872b11fe1daa09bc6bd04da3cfa037c0050d761af4136804d0102000c4628f3500de3c1478d974b1ec501be002826d0d76231479a804d0102000c3a1806f026e3bfc1568a751eb901be002826d0d521aec4628f35009a02040018f031e3201bc53a8f60826f00143a1826d0102000c1248f32826b001435486bb0d7a020400191331ee63d943a18249118a3d6a08dc009000a1cac2a6876b005a04c208cc0052126170c9c78130822f09944f84113868a5192088c0050c8e01943ba870e8073052401c814282130014181951e820f263c4d081d3133503f68b181d11ea103ee00280bd0182005c17f91f281ef12dc231884081e7092479e40ef8d762312026c6bd0099037651283b9077e0eb45fa40938b22144404940ab815642b2026c04d0153587400240998e8e1d0c888404d800a03cc06e86bb041e026401a878b00c21ad420495c91b0e2314471951f06b60c0c17f80ef09ee01342d180a881e7001406e86bb041e026401a878b00c21ad420491332b92361c46288e32a3e0d6c18182ff01de13dc02685990b2242a2077c0051b0e083c36486d70db6195c103404d800a00242dc8065091a569c84997010bfe18ac36d86c714de04c44458b97009a0dcc12183b281bb001435d803500c21ad420496e32fd202d600280652fde1232055cf1303a2425a054c5970b3a4282030c00500c206ac05e40a59b0e0012051c8e30009026600282d9035e0302049c02f15b1022e51a8d77196a43a2044c005092a6122039c00501562344057406d808a02aa033ca8b0a0a2a1a02fc16f0009017608a853280af55c44ae8f3a80ab57ec002404ba0f62eec784403987b64fba01ad7f9000900c64258004804f00042b0852f004e53c40054027800a1aac2d2851b0cd65e6a005c5a50a360004005921b20fa41bc784907b006e00d2007cacf246651ba005c00b001e00663998004801f003c83b86a90d461a9c34f9133003255c4886912f225a1d1412040198012001400a80bd03421a9c89982df071e4b342d980bf0d4636ac1079061084500560328004801f486c79b400ba246000483a40098132001600480050d5a11fa004c0090d3e0012004c4b90c2e001432c867b0012002c0078019004e2d52007c67b000a0e1c1a682cb04422d1c247806b0dae1b5400a8efc8017002400782cb00d6002a012d2f32ae9003e00780090cf6185c00286590032009c01e80a90d6a5f2c02f9611092e12140128093007a001407786150db629bc8db84f701160474b8a400b8cf6002a007c0090cf65edc0054009801205dc2d98001000a11b4358861710ee1e942214009800a1ad400486b100d619ec00a800f09ca06fc3c686df0461003e33d806b002a185c134847d00d6045436f840f316248c419589ea801319ec30b93d1000500160029883006100160188039001e0014004804b0cbe0a14250952101e5012e2a9800f00620014001865f05ae012c02a847b0d46005202ac4e5022a15842cc8bf7092a019c2c4404b85ae00042d9847b092a1a8c35b806d0f1a4f1a007c55305d200c40028057001e16cc0bb91af023e01749b3856f00960154a1691c705b64c82007c005006201cc044800f00721a9c35183fd08d6101c60b8576811301cc02b8005011200c2046c0d117321562044c039022200dc0488463011216c435b81c107fa11ac21289db0c8e12dc3f492772ff620fc39e85770a1e4c2a044c03d05d21afcb08860b0c5e5e82039c057006201cc2d2868280e7001401880730b4a146c01c8037038200d421240738d4611fa02bc005006200e408882e90006507494292990b9613443f687ef11ee4ad402b807329920224007808d0d4e0454ac4804f000e028c35193350db2101a051c0372cc211acadd8576811b1a8c1fe4089813a00c400280010b6605dcb2e85592a0e1a8c18f856f218601240e78089071a4d2c19a896726a10226482923117dd01ce35181c080af00e4001811125321fc445487e9250a135426e84d1283a118c00a84b900ae01cc2d9817701ee0224bc1873d2aba18e4321844b2f16137a044c5b305d25424268813a80e700dc23184730bca2d6c10e84b70c8e1fa494292771a4e134439e8069ac5e3fea02bc4b9002a00e400181c5022a1a1402b846b218616645fb8c0b0aed) (q (ReplayFast.packedGroup 6 0x8a6538800484430024128421f80220a1a108c011042108661588004842f004421d4215aa760012109c0092d55051e0a38004841b638c002420b80226372103c0113151081600890f88403004496141ff8022441a080c101000907f6b1f800483ef60dc00241f580225bc20f9cdd9000907c6ad3800483d751f400241e5b06a00120f0c01129de00120edd3df00090766008965083ab0044acd41d180221ed20e7d3770009072e0049248838f002439541c38012549a05fc0bf000907060089306837f4cc400241bd80221afa061c0c30009018e0318004837700447a441b7802245720dac011211106ce00890868363004484241af8022331a0d6c0111b9106ae0088f428347004484141a1801212d2068c00901a1066e00882e0832f0044803419580223bd20c8c01108ad063e008845c831b004422f418b802211620c2c01122a105f600882c282f7004415e417780220b1a0b8c01121f505be008910082cf0044145416380220a420acc0110511016602c800482a70044146414f80223c7a0a4c011219d051600890cc8287004486541398022434209bc01120bd00ae004802a8183030400240bd817a001209ad203000904c60d88004825f066c002412d836a0012090c0111e15046e0088f46821300243e0854f111503f6c15800481f7004483740f382ea55f2077c77f0009019e568806681d7004422e8bc1049d02ae00280110155039e14c89e0817700448a140b7800a002409740b5800a004411d94590406314a055c6b325fa314a054c00500221c8a050c00500c6091c901409b8022366204bc01106860d3c22f408f801200144c380970181021e4d189a109fe267a040c01115aa441a02ec05d0fdd01ce00882c080df0044840821d1e1d004635a801080cb168cc2e404d8c320012012c121010d00460088025000a083c2048131014a04849ef4025800a00441078d95016a00140088001026201cc35e820f1b2a113c012806f025a019404e97271b0e10240408003005e013439b8ad70ede0b144a480a70fde47ac4d695ef011e0e744c080eb1525023e037809d03b603f2039c0110d761af4047832f00e5023e002820f1b2901ce024844f04f20e0c3788877164e2ba2008c0650d7a0014026806f00220094039805111c60624839800500de0204001802f01421fbc95a8115031e07642d1917c80e707440374011804a01bc0e8800500120134040800300e641147fd8115002240f4b0e88e3208630549358ee880e70014bb5807280230014004851b036e1aec2d2801114ba04244644073801200140128073011e146c0db86bb0b4a004452e810911924482047c00500de0204001802f013a44cc87880aa80e701cc04d8599011d026e0028081000601bc017808f029a0454806408f800a587484e40738a32191c0398111213d01ce0028081000601bc0178072804b009488e806581de0012012c005011e013435e9059041e009405490571a6e1024040800300ca3654a8f88e3013652fc7fd966d07da1dd408a89a6811f1af4002820f004a365404d80b7216a166404740b7800a0194012820f1b2a361ca5f882720f6023e002806f0102023c001409b800a00941078d950d76547c0548065306e10244719679091a54ac363871d1b0e0fb4a5f8081000642b48d4823d2341023e08a8bf6804b026c35e86bb004a02dc04780b5232d02de8ce80b58b6602d2047c0250002026c047858f0b2e464c05ac1772a81023e38980250d521af41a080010f1602d404d9127000a002435486bd068200043c5844f0d7601bc02685b300ca480c17f808502721eac04791111212054c1db811b0ec102d600086bd0d52026c026904b20ae416482785b32595009600286bb0d7a0204001804d004a3fec82c9053022a168c389840f07025832012c6bb0d7a0014040800300de41ec89a814d004a50ec05a90c50b964d7488840b5800a01bc040800320f644f4ad481150b46039a04dc04d00de026c002820f016e02d42278d94816f0014000852f041e11a4040800300de00bc0268d37209e04c405b840913721cdc6ca40b5800a01bc0aa8517000214bc10784690102000c0178131081202d470594cd09b254fcbb993df252a216c27c858f0e6e47040fc911103120eac9c940b5800a0204001806f005e02da04ad1c10d4a349a039c14d017501be136806f0d6a3cea037c00501de001403786590d7602540bd807301f607940d080b5097d0256002806f0d761af40548001009a0204001826f012a3d8c7c08f051eea3dec231977523e1025609d806f015209bc16486bb000201340798f5d1dfe118c04a40f3800a04ec164806f015202040018135026e03cc3a18745028608e4457885d23e23d3c0be8f5882873d5c0be8f6a81e7001409b813500de04ec054826f05920204001814502ea03ca09bc005026a01bc1078d95027602a413782c90102000c09b8143028a0524ae88f60829300140408003049208e4b9388af10464d720a2d2250cc63d84450886d0471050e002813700de083c6ca813102760bfc18180010cb202a435e878b009a0204001894902860e7c1ba837303f616cc079876f128903ce32c80f30781050e7a782491ead04de002806f041e365409d82ff0e7a1d14798832d1b5104d6002800900de083c6ca813102760bfc35d80a9000201340408003026e) (ReplayFast.packedGroup 6 0x3760c0800101ba016479a80ef017a05740c48f4f1e1a514c77b415d8002061c7fe81951e6a03bc0ae419580023c0c0ca8ffb085a1a7c1ef415d80b202f40c480011e66514c78440dd8002061c7fe80dd02ba06ac7a88f11085a0454540415d8002057478440dd8002061c1c280ef1e6a07cc1af837302ba3c347fd8f0f01ba03120aec02d01de00040c38ffd02ba167c08d8af7085a3d3a0c0c1811e69064e1bc835e818f00044c780c71365060600080e51e11046e0c094c50a2e3bda072c59f00023ff40c380e5023626ec0aec5ab01d5046e000812103761ac435681ff04d6063c43b811b0e262be2072c0011ffa03941078171024206bc102815d03510396077800103263c347fd8f0f0a2e1364072419381de064c7a78ccb19923bdc28b94c50353014c15241938b3e06a40c9851709b23be2166c3430682066a133c03f04ce099414042cb80b204d215cc24b015505fe0bf828a854b016401e80bd026a0a6614089e500050a5e029804c82c700042d9869f05960b1a035c06b02c50566035815882a701ac0a94003a78a000a140d621000509f6a868002824b049400141238246000a134c27d0005099e140800284cb1284001411f823e000a01dc03b000500f601e8002807f00fc001405980b2000a075c1c501d5004e009802c84af169426140e781ce00b2007c0ef001d042637c810880ef01dc01642499aee3b8a112cc31005908468eb802c840f1b9c01640578192015a0eac25704f506de07e92ea81bb1cf406e41978d620a620c2caab005905be6278170829f0a5c0b84149945a05c20a2c3c70421050e9a2802c827303f491341318d460a9207cc54901f1045e00081311ff503f6134802c81b3005424640d7892a0054245860b2cc215542a58abf0c5e189c11b80d901d25234015407f813a22e4209407986ee0632018c0491ffd00b6016817105a2191416680fd092a00c403c873d0cd6099c03f82b92b9e06da03fc079059a03f424a82d10cd600c40b8826708d200b406b806b03aa045a03cc2cd01fa12f424a82d1095e04ec00a807900fe072435886510686025c0ff987311ae0eba03fc17108d200b416882cd01fa125406b807f0a5e01e4018806b03aa12f4161803304ce11bc4308875027209945bf8b890a6a1b745bb4139802a123427780fd092a05c40d981150b3e1dea06bc66908c101fe01882cd01fa12f424a82d1095e02940b8820f00fe155c06b8c3504cd035e16680fd092a05bc16680fd00d600b40ea8117006101fe01882cd005a01ac07e81d5092a05c40c282072d6101e601880a3002a0b34246810b005a01ac07e81d5097a125416884af02e2000427b95cd0d92155c30f8079030a081c2eb8b7716fe141c2828a890c0a2e1a03cc00101460b0c00a82cd091a042c27b86d72a1e00b416880fd092a1b2430f84bd2b9a00c403581d529d61ac4336871701ae078c03f8078806300b403582cd01fa075425e849505a212bc09d80a3002a430c01881c90d6219ac3288669068661cc46b80d7012e09140f182152f9205e41128197028605540a74031858600b409c82cd01fa125486184bd002a123416884af0c8a028c0c48171037a05248f897ab0492216c39e82d3028a00040188137032e514c0a182cf243602ea169c86b09de06240b884630ac212dcbb895cd032e155c10a81430c7e04da168c0a305820b3616182788583005416042c382761a44161402d805a028c34f82b5005a1a7c00a81f7027607240d0824b040619b4334936285970ad405142c78d3e0a3c15780a927b50b1625e804c83c30d0c0f0402d802a00b4b3082a4805b00b409d8691005a0b0e09d80a3002a1a4c160c48d0992068213bc2c104ee0682160c6910275035e3e683af03fd00b606b81e10406028c15784c9002a07dc09d824b02e211a40d0802d057e08ee02480ab04760cc40be40d783c20d0c05182af099200540fb813b049602a4052817108d201b402281a1038600b406b8c19057f16fc2fd425784ae0a9a15ec12f1bf9073e3ba81ce857305c486191e9036d05c60778170856b132415742218312028a0f2c1e5000507260a382a2818f08a410040b5810a0fd2046c1c5016a072451f808d134102d64e88991011b08a41bc818c80b702a409a82a303ee092c1ab8343016a035c11040578042031c13640118022015a025c0110095002e008800a801300240464005800a004402d41a5834a0012159c0110c1e0012158c0110b820012157c0110d9e0012155c0090e71021600480848553107c00242a78d1a00120bfc17f00090a9600882a900090a8e0088c5300090106008804100090a7e39d8004853b00449a5429b8c9a001214cc0110e590a4e3c3800485230024609428f8eaa001212bc00904ad09d60048274824f049c00241b9802206e2146c00907290436008810c82570024095428b80121222144c0092a290a1e0088c60850b1924002428380225d5a13dc009182909e60089777000909de6d8800484e70044493427180222cba137cb65000909b63a6800484d700445ee426780222c7a131c01115d509860088b3083df00440f7425d80222b9212dc0111645088e004822284a30044554424b80224b7a122c01115b9090e0088aca84830024337423f8022116a11ec01112ed08e60048a5c8463004452b422f8022298a115c009120d)))) (q (q (ReplayFast.packedGroup 6 0x449c070811f0006016410a8011033e0064124411f89b20714008814481c3136400880e0814b04b4016813e803300fc00c805903ee083c08f827d014202940ed412d825a13640e28151027e013415081448007099400141518cb201120a2d285009904b632c81c5027e04b409cc045009904b6098813f005a4b1c3f6921f23e24492001c03d023e000a092c1c5005a55ec3f688f70fe220bc08c80fd013a016c036411ba52a5c9208cc2f524f60b24027813482171324051405b809a009c356805b002a028c10a810b023616cc34f811882371a7c8cc410b917e055480e405b8d5a1ac4047912d0e5e44e2026c0271e12013400a810b0cf6016a026c0a3021619ec02685b302330ad4163404d826201343588015042a07dc09d80a3021619ec2318119024e03640d095cd059a092c32288d70236533426c885b1e7203f44a18b792906560208dcf651df63db428c8597039d042e1618f3c820700cc2ce8a0a804f00040138f0881d3015400440e5a7922d6a013c001005a0874942802729a1037e33881a0818b0284035406d8586000400a805b826a0a8c12980bd01520abcbf782c0803300fc0928018808b04c4022404b84960a02022d21b0dea05cc0258277245e01b402280ef002a02f409a816900ae09b40158223021603fc06c95b10d2e482c9aa81a080970a4c0778045028a01b400a80bd00b609e4025409ba222429484d8ffb216a02640624081806654fa025c0ef01b215fca5181a08063048c00cc26904f9004614a97d501be004415080190136083c0d44019854200b2008c0df01de098c008823f052a0064018912701025334b51886500961fcca998db7000a407a018c019002208fc14a80310103016416582a3048e5b2a018c0df002200b489d8031043a00040cb912f04f61cbc89e403181be36dc0778263006e004411f82950306400c43287f30fce56a4ac4901f009e00c200cc0df01ca1a9c0408295047e006489785970d46242466a913481cb03bc13180df224e039489780012d46012a072c0df01de098c28880e526da012a072c0ef014a36d414f801081bf037c79d40b780b2048c05b40e38a2e514c0a88189298a016405e40df998a330c0778263002208fc14a80e31e6a037c0d440e3998a330c0718289097616fc2e3966e81c7060c1988049198a330c6ee80e50351037e008823f01de098c019829501be400c43091eb066201240718ddd01cb07c406c84950c0e04e479c40e381de098c008800100aa012caac8ef281bf03bc13180110296060c0ba816b1e6a012c6b28ef281bb0aac14d40d787020d7a06ac6a3216d031e0d081c90d2206f203dc0a10545003e03080bf06b5002e0778f32801300d40008009030e3ff4007800b00f6014c573407b80b2240405e400b81de00040048ffd00f60454063800b01ca00b408d8f611e9e3be45e2880f25660594058400b822a061c7fe81ab1df63d442168bc5102223dc0db8f67092a2a0c0058af4818f002403d81150002061c7fe859f03563d4421680c680f703bc0008f111e1a3fec78780c50e8e2c4c78d86b11e2d002e13081928013003c28d80090b4a0a24947800b035e045403d80df2e86083c61a801102fa2a3a03dc1af0b4a003ca3780d5041e01ea06ac00f001206bc08a85a5000200440be828d151e2e9c5d2810306be14141c08ba880f7146c9478289000230e4338828d031e09ac5d18c010b4609ca005c51b00121694947828901de14bc0008561266a01ec08a8cb91e1e30d4005407ba66a0a2403d80d701aa038c00a802b03fa171c12b40d785125d0c0078181266a1694077851b0a5e00042b08a9f14fe2a740bf81d32dae002c787407ba66a1694530851b0b0a01ec3d6822a80f70a2428d85a50b0a1cc40a3875b1071003e09680dd0a36169414480ef0012003c29783850ac20574799807b02ee51bc9ec8abf002a03a427481cb017600440be800b01ae0e7408a82bf22224d6454b417781ba00240778f33025a1694007852f070a15840bb855502fe1d6c008817d0016045454a8a9103a629f20bfc51b0b4a4a3c144828b02fe30d418c839f199105de2d28177041e02ea0bbc01102fa2a4a03dc07b02ee51bc35b88d882ef1adcc17407b80f61bcca37415d825a037407780090a5e1584799815d002205f4adf800a82bb0cfc05d80dc825b03740338008820704b4081950a8177146c2d2928f051230d41474067800207cc1af8343002a006415140098a36016416585a503e607dc947803d00ce048c00480290385019e16582890d2201640fb803d049609f2007c00102ba000406e8181041e02ec033800f06ee064412884192c75019e000818f0b4e146c55f836f043e019a05dc001031e0dec0e8806784a24aba007c00101ba09840c98181051203bc0c785a704b630e400780fd00ce02ec5428b750a162de205dc61701d213a415f8f33002205f414e985f1685003e00080dd04c2064c0c0828901de063c05d8049053a16fc35b800e817700040c785a70f1e14bc2b080bb02ee2a4c2aa8f330016045454c8a8d074e2a6a0c0c001031e169c3e18a6081bb060406e41af80023c220c0c00104c206040c9818f045206441bb836f0002061c7fe80ef0d6206560d78049032906be07880ed157a1bf4185819582fa02ec4d641818002057602c803d03ee08040c8837704f9) (q (ReplayFast.packedGroup 6 0x247bb808502861f8c962407781761adc0f2801300ca00a40a580772269041e00981e50052052c45c84d100660a24a3786450e7a491a05ac80f1022200c47b989f28c501960b28046802700a40c1804703ca02d4014814b01de02ec083921b1ebe09ac08a817101de00247a78f631eb6004c03287451eba205444388c10d463d82083c04703ca045405a817101de02ec07a921b1e9e10b400986b71eb903d6077911c816b011c0f281710052052c07780bb013a02d407383c130861fb43f788f7256a06dc19491850d6e4632073c183005102d60148183005205c40f292c70fde4ad43f688f70fe220bc1508047029603bc08a81b7016a45942168284816b00a40a58171008e079408a86b704d60a12023c06d008e02360779072808f01b405d907b00da02ec0238069808a3c22023c1e5005a5a84034806d008e41f2043c1e5022a168c2cc91330d6e02160f280bb1ee2081c7b7406781ba0fe2014c06d03ca02ec014810124360d7c1a1834106fa021c042806700222f344d689e1056603f43518680810b021c01481e500da04041af837d06e60d041a1819307e2079401680bb0022021450089e12dc60bbc4fd869103e9021e01481e500da04041af837306820d1c0c9921b0176021c03987f50092023405a933500ae03d205ac20f09d24b640d096e30a9202d2046c1e500da04040f0835e810f486c05d817c8053021c0f2811501ce01b405d921b00e605f4046867b2bbe0cc416d8c3d026a07dc15880290496575c9ec823b0c6a08f2046c0bb2436039c0be807300da3c2414a90bb0176486c073817d00e6083c077806d213a356419896d90fea30f427492d90512015a034c0690249021e073829501de01b40f280bb011a021c39e81c7020e265c1f582270df6264c3b580fd0b621adc35387bb213242bc4d090b1134600cc282827e820f021c4c780e700da041c1d88af11335041e043808d01ce02ec083810b051644548868597081d042e0858617020e0f944cd899d022618ec4d1411383ca00b4077806d0176103c16187a30a0a42dc84f90b5165a0c92085c10700da59c44d1810b058608f2085d1150e26423a083c0ef00da079405d86b70ebe44448458207211d021e4c780e700da26949ec811b132e0efc08385b1097e156c2af80150a42042c05e80d902262a8c043410780da079404789a70252266c083818e82531c84297835d0f2a095208dd3d9134a02344c780e700da14bc094811b07320ee40c7899a82534f6403685b10d6e1a9c2ad80152cbe147c0fb80bd2a1e08bc3e6411b811e500c4d389a30f221c8437191150e9e0f7446a899b0fb20da4613408d81ce0794016806d0a5e046c0948399011a26842d2808f134e041c4cd843502ba2694390815907a6500c4cc89a30dc6102a0acc11b011a26842d2808f134e05640aec06d01ce046c094808d13420fac2a780f082b3269439081e5005a01b40738129020e266c2198435073214bc12a8996820f0e64016807901c20dec1ee83e51326268c4cb89a501fa097c6de408d80da046c094898f01ce163c0e98107011a2bc40708a612f2e044a08dc0e700da16c43538107002a2bc42ad8a610a420ac2073c1e5005a03bc03680bb015e039c08d8995078247440268009025216c44d0859904164432094c18f04d6266a08dc0e703ca01b401680af01de02ec6b791d1135a059409489fd02361adc0c78a010762422cb77811e82370794036802d015e02ec6b791d1025227f44d6816501de046c0c78a010762444484588bd211d046e03685b11412005405e850b141a046c2ad855f14c2148408986f282530794036802d015e02ec6b791d1025216c435b8a092cbe0582094c1e500da00b405780bb1ade47440b280ef031e0a2ca018a01011e28345088799213e142408f40e783ca0574073832d02522784050833102b104a6501833103ca00b424a98aa81cf079403680af02c635bc016815d073227f40b481290412097c07380a100f205640a98a0107f60d041bf8617141a0d8c2858799141228442d287ae82d316c43af84bf14120fec38f81618a162832094c16302ba26b40b289fd0a5e0e641b083231076201c0b0812902d20fec3b281770e3628342858a090aa229da0bbc06d02ee27841bf8a0d0a1628242d28113014505de12c8383140618ec38b416980da03841bd8a0d0a16140c2848a09140e28142d295cd0145059608a81e482c726540aec0bb002101b605d806c828b093449c4105843a3c2207fc0ff06bd02ee35682c5020a00540b1869f041e02ec158413b859204ea093c6ad024e0b2a096c37b01c1049e16688d680d7018c02c952525fa0dc40354125813a049c092802700a612fa093c5a5024b006483b406980322d6c3f888a9043a5cbc39e8647250a13443f484632ee201a208fc019009a08740a2411b8f7659c2070c229031901e611480788033000c966801900a5029601e827c8033000c0b181c5008a013400881248007000c00c805b8d5a0a5a00cc0030d620714016817300b6013430b80fd283e029426c88bf044a052c0aa804f10ee085400c87132045029605280150429029607e861700021ac4047820f014a1c4c00c870b0d3e5a7c46b920f0de20d0c1a0811b21d61cbc87340a58d6244aa00cc9f5002a02840e4869f024d000e02281c50006013409f4003814a) (ReplayFast.packedGroup 6 0x2400280ef000605cc00f8025829242f200fc005002219cc00282950022007c09a81f70d3e008e02482b8803f1e3c0028173003e004414a80590046005c01095fd2cde00942f680c4803f0024001829501de1dbc56d81c710ae49b434f82372a4a01ea009caed207d0016004803100261e3c1148231003e000c0778173006a010c32c95e7009600141e6826f00a21c2c3868ded199e34ac0aa82fc80a3002422381730452083c07781db014208340f3807301e2270402486fd1579001600481730462062c138830506f200140368194809705cc1f1817c808700243c7800301de010c1f181e3048a0304058828280871e3c1148231006a083c02181e706f2040405e820d038200841ad83e5079a050406d40438012000c00080ef01e20af49059355223a19b40d04035845207b40f481ef05b602f2018c031003e00043c7808f0436007c01880350d8a1b243c78001011e010c5298a550f2a28e2021c009000218ec00a88d7026a08541a1852d018d00d63c780130e2e00d4356804502f900d6004878f0e360d041a187170e16007c10780ef0d5a0692018c0090f1e007c0008013165649bc1ec806500620b2c0048677013e04ac34882748063002400f878f00262cac93783d900ca03bc06c86770006447404f80010e7a05c409586450cc622ac3f992c71eb23be47ad8517058604447b0401f8012004c3c78057003e036493780350f1e0214018804300be07cc06c804b0436035c10d802d097a4d04028404b8f1e016416580bb017a041c0254051897a00243c786330c7a00b40778a5300a21ab404d80990e8a4232028c78f28065a7c52a95a10f2a62ac5ae403181b21e3c0184035801203643c785b9011e00c602a807c803f002402b80130f1e007c01885b900a2015403b802d006a28fa03bc0090f1e16e405a80bb075d0156004926e80a3167400485a30b2e428201ac00901de1e3c12e826b085e423426c811e806300d401882cb007a0154065805100b207dc165820f02fa05ec0cd824b05220d5c13e95f101a5015607380518d3e05f2018c00901de1e3c016824f01d6009c12e401f80ae004c0618055006201dc00f802d086a15aa00fc00901de009c7848b8d1ff642546148051003d01de009805701be030c3c7807700fa086c07c86ad11ad03e615b8343070203e408480bd0af20722084c021002e24ca07cc6ad2d3d037e00480ef0f1e0fbc1f580df039a236407882db0686482c07c81c90f3d037e004878f0186037c1f583ef006207cc46486770212071c078926906be0df4210807281bf00241f583ef03e6083c38680770e520a9c3b480bf0f061be437b835b00e603c41be842080631e3c042878f0176016405e82cb03e6083c06f81070d3e00f40858073006207aa083c3af0af21a440d040df8f1e02ec01e80df00960eba05dc03d041e1c2c05d82650549012e02c81f7059612f402540df80b202f43c781070af2037c00482750341042e00486c30d9a1da2083c78f0cee06f413284be8187030c004878f0b7203bc464807d0dde0734a0188d907de0f641a280f105b609b426384ec81cf016401e802b049a0a8a061c78f011d02d605a82ca80fb01f45238a450f2628fa03ec07d14f61e84534407d8f2a1e6c533405780261e3c0ec8229031e090c070807904620f941bd8379018601f402b80f1014a4f6c0168537043262aa02bc0571879036615d804480fb00243c7801303b201e40c783e501c20dec1bc80c313ae06fc1148231012e03bcc2882db01e21344052802d0a6e03f412f82ad020e2af407686fd0616036403e86030d5a039c9428050820f00243c7801303b206fc03c818f07ca03841bd83790186275cc2880a5005a14dc07e82ad04be08a411882db026a0b2407780f114de134404b84270092036403e86ad05ee4ed4415860310ba039c98f805081cf002478385a10b15036605e8579039201ca061c0e106f208a411881d90186002407782db01e204d405e920b23fe0a9c34d80d881870024070837906f6090c07785b9156a066205dc8d707020dfc13e40b58f1e1a5413d406d80122b5c7ac8ef902ae3d3a009c0b51422004c500879b00da2822009c0b51422004c3c780e106f6280c5068797097a282205ac78f010f023c042c1d50f0608e434a8581018101de34f81d480271e3c0008013011e2842009c00900060004077877300da2824009859d22ea1a8c3ba917a80db12f45014065825e335c10a4047868e0d4c0c6402987ce063a009ca0914221e5c3cd8793141a28042fe8a0e801300a40c1804703ca01dc03280130052052c1358115001222e4a9884d10fda1fbc47b92b52b120ca496281d7009e44cc0c4828928de030cb1d81c70d3261c2004c0470026486c0048087008e079403b8065022a486c004801300da063c13580290296077c4078811100623dcac48007010a01940238029029644cc0b694631e09021613592f1147d01de01681e480cb079401680290306011c0f280290296004c03b8065040e1adc04295310542041c3f792b5016a10b4886816d25d240d205ac013008e0794014814b010a54c43f792b500ee0a8408386b700ca081c962912c810b011c0f280290296004c03b8065040e1adc90d80091ea63dbc216816d258a02d477f40778d6e011c0f280652436004c014814b0176039c888842d00ee))) (q (ReplayFast.packedGroup 6 0x1ca007c01f0d6e002400381c530a2005c0078d6f003e03bc00a813503ee02f40c480232bbe03dc07e801d1325008e00a80bd001e04d4003801f038a03fc35382cc801f003c00f400d80b207dc0064017803e005c007c05300450036007800c804701640fb82cb00920a0400ec6a70495005e213801f003a61440778023004e04c400b401d802a0072013c0072a021fb447b802f01720624b5280bc8047001cb51800700460044abd87ed11ee04c4975800901fa4492012c00922490076198875d138605ac00e40238d62007e002800704d661440778f3f0012001489580052d46448200ec0dd303d006e0048f59040e3da200bc009005a3d648bb917900270a8409d8210801b01640a282a2800f005c0038009000a03bc0019120800f005c09f8009002e16dc00d800301de109c00f8007001a007407e86b700250086004917f0b2245da00ec5b703f6043c01786b100ea00449fa400d802e16dc213800703f6043c00d937f003a565a003c009084e005c077800300361ac42db80210312007c0b88001029605d49bf91d10fd2470488c8007208244448bc93930742024a003c009002e000407780030d62109c2db801f003600840c4814b02ea05c49bf87f111521fa48e09119000e40ec8b1851902660e84aae86a722f5001e0048017000203bc00184270b6e007c00d8175223200bc2888007019a40c2003c009002e000407780030d62109c2db801b004206240a5817502e247449bf87e922321fbc8f587ed11ee00bcaf28007001a1a9c64691668043007c0178171013a03cc0fc80bd23a201b4087804f121a029a00fc12f05a90076004801b002e000c0b888ed005e1ac404880ef000203f417880a70d4e1adc88e87e9230e45fcbaa91768037005c0b98009002e000c005401780360e6400e80171e110076046801f003a00240729074803f0234004801f20ea20a400e401f8036007c784401d803600b400e8121003f00ec58d401d801200740da81a3005a05c426c9511026e099c0d980111179007600286b103fd006e07d801b20e20074046858f003e00240109074803f007c2d590768043144401980810772282a00fc009000a00cc2c790a90b72009c02f84d9253618b47fd401d8586006c00e865b20e2002400290b701de427c85484d9299a218c43088a923d64cac37f90b522661ab415480412165007600d800901de41c435886a70d6e00748529095214e0614851401da0e22ca400e8b2901de426c84e932b11561fcc94c8068803b57b409c401b884e41c400e801f013a01640fb80bd059605f400d82a30496093402c803d014a084c49c80d112020e7a00dc0ef20e641c400e801f0036057c59480050d4e1a8c8598b1d2169007e022820f197a06a200ec053000a083c3588d670549006e0049074802f04f402240058f1e0014008869f003e049c0028017003a007c00d82ca803f1e3c0028011010e007c00b801d005a00840168005003e005c00e82952faa00c421a878f010e4bbc03e402180f204b40ce8536803b00240778003002200940bc814f2179005e0028295002e004434f86ad00d604d40fb80228037007c002878f00221a7c04382cd01c2086a00bc005052a007c3c780110d3e17d42f68087003a006c00b8233026a02f415182cd0042025c12281e3042a019a010c78f0e3200a200ec78f000a0044043801f0d3e028494b82a300b203141bb821a8037001414a80110d3e02a42f6878f00360a8c0109303117600ac114836f003a062c63f80e080571e3c0438029803e086a00dc009000a0a54008878f0bce17b42fa806306ae0d0c101813500561c6411a80cf0052000c3c780050022021c00f82950d3e48bc0778331003601b40dc816f050e293a014c20d06ae083c95685230cd2068200fc005052a00a4008803900c60d5c05f80a1003e080c02180aa803f00dc3c780390686492c00f8097000a021c01a8295005248bc01f802d119212f49a08f088087071c10780492be2133412040398012001400881c70f1e0a54014803724d21a7c03582a2806f00143568010806b001414a8029245e007c39e8035005a087421a80370096010c2d0815b00e23704c6481890fde143c08780bd018247ac010854509a2002401c811c809700dc0028035005a007c10e804b00ba54c2025c0090f1e00140088035005a31243a9801f043a10d4014814b029a40640df91230b36011c51f926914f20382023c0090b7100de00480ef222e001401a802d003e087439e80ef0b42056ca808dc10fde143c28b92b519d2062405e80c1004200e480b4035800a0a54014922f003e1cf40778059017a062401a817100de00dc2d0815b19d2203c95985410a1e01640fb803f05960a540088241028e0ae201bc009222d00d60048059017a00a401f82cb041e00d401b81ad009500de002801f006a00dc21a802904ce03bc3c7967100a2002438880470da20bb2028c029041e00fc1658059017a012e0298298806f002410e81a2806b00dc02c80bd000a007c39e8035043a13642ce86311102045c0d840358e7a00d2021c15b045a54c2014c0050052016c00840358b4200dc0ad84d92a924e5a018c10501f500a60048029000a085c077802500221cf433581a10a1e040a014c009000a00440e3801f052a1e3c8f980af027a005c01483e1073204d49f783a2803f) (q (ReplayFast.packedGroup 5 0x2c00480031e12279c017400b800e003400780150012000c0008019042a00ec010801d006614445bd81550166009a003c00d001e002400180fd0026002c0268f09000216dc00f859113de001c1bb80c4801f000c32c800f002601140268016801f00a400c802a800b1a8c0068015000600240208005003208540518035002e00f401881890c8e12dc3f481550129001600480031e1200e40028091258e118c6e9400d8006003440787eb258e204447b885d0cb2003c0228009299a06dc00e400f838a125404486b7008e12fa006c0090b3e045411080368013002c09880030cb200340048011022a006a006c02d0262000c009802480170544001c00d0006003c011800b015a04f4016962d102223dc0db92eb04be2382005c023001e04542cf800b299a218443292b50fce00dcac48189009e02f2011c023009a1ac400b402380461ac40b98038804700643588022803703bc00d402181de0082002c00501a901060029132807f00143be403d81de0432003c007147d00ee077917e807303bc002909e806f001c0ee403581de00148c7403381de40fa018c00501de4112017c0ef213100ae0778005231100a600290b2804f03bc8b24023800a41fa00fc0ef1eb500760778f5c802f03bc0028f62801300247b3401181de00240268f58801f1ab409d8009001e006483a8011001200b407e98ab015a3d9a008c007005a4bac3f2882f05e60a54bea80091e69003e00280ef00121ac48be4003801a000c3588005001244aa001c00d005a000c0d3800d000e03bc001887920e5000e00480ef000a1ac400180a30d5a06240979189208a03f46c9400d8022003407a928509b20024893400d808a00340778009000e3da47af804d1ee2165408a94cd014621840c492b503b9003600480ef008a3d7c0268f6901d2038c7804007800e007c35b8296800f001c0e2801f001a00b4216802d01de1adc35898cd008a005c96387ed243e00748e880fd001d00760049165299a45aa00bc0ef1e9e35bc1038f52801f00b496387f10fda20bc47b8118801b002400f80ef000e6144007800d005a005c0a998ab0d6211844f88083011654040ad87f10fda20bc47b81190012022c041841309b201fa00bc6b7003d003600f86b700b200f4165800f003e008c006801d04fa005c068401d80b207dc00e82ca80470cb401180a50142059a011c0590596084c00bc24d0d4e0a8a006c009002e01640fb803d0596003cc28801f041e03bc2138abd02460034358807330f1003601e805912721ae40064017807a1b0c1998017019205ac03080b701d9005e199801f0eb21b1402c800f30a2109c14d83f30d62) (ReplayFast.packedGroup 1 0xf2802d0012000c32c800d000e01140008f090d6e00fc01c400180061964003804500021adc0024007800619640228007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39164 : (runProg 6 (evenMask 217) (s39164,get4 s39164 0) p39164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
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
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s39164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,Z7303,(R u1 Z3 1)⟩,⟨(R Z852 u21 21),(R (R Z4802 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1558 27),Z5656,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2591,Z6666,Z2591,Z2591⟩⟩,⟨⟨Z183,Z3746,Z7424,Z183⟩,⟨Z1031,Z4910,Z1031,Z1031⟩,⟨(R u99 Z1800 99),Z5984,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2824,Z6801,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4018 u8 8) u72 72),(R (R Z7574 u21 21) u85 85),(R u91 Z546 91)⟩,⟨(R u120 Z1234 120),(R Z5154 u36 36),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 Z2230 44),Z6151,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2982 121),Z6929,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4666,Z7760,(R u74 Z715 74)⟩,⟨(R u91 Z1430 91),Z5400,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,Z6377,Z2424,Z2424⟩,⟨Z3247,Z7036,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7330 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z913,(R (R Z4825 u8 8) u72 72),Z913,Z913⟩,⟨(R u91 Z1596 91),(R Z5772 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6715,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3810,Z7474,(R (R Z269 u8 8) u38 38)⟩,⟨Z1111,Z5021,Z1111,Z1111⟩,⟨(R u104 Z1863 104),Z6015,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2889 120),Z6825,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4150 u36 36),(R (R Z7596 u21 21) u85 85),(R u74 Z603 74)⟩,⟨Z1307,Z5181,Z1307,Z1307⟩,⟨(R u101 Z2311 101),(R (R Z6242 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z6948,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z755,(R (R Z4744 u8 8) u72 72),Z7843,Z755⟩,⟨Z1504,Z5442,Z1504,Z1504⟩,⟨Z2451,(R (R Z6410 u21 21) u85 85),Z2451,Z2451⟩,⟨Z3280,Z7079,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7359,(R u65 Z65 65)⟩,⟨(R u27 Z941 27),(R (R Z4853 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z5841,Z1640,Z1640⟩,⟨Z2693,Z6737,Z2693,Z2693⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3839,(R (R Z7496 u21 21) u85 85),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1144 u85 85),Z5083,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u57 Z2074 57),Z6048,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2929 57),Z6871,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z665,(R Z4275 u36 36),Z7633,Z665⟩,⟨(R u91 Z1379 91),Z5320,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),Z6295,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3166,Z6972,Z3166,Z3166⟩⟩,⟨⟨Z775,(R (R Z4765 u8 8) u72 72),Z775,Z775⟩,⟨Z1520,Z5476,Z1520,Z1520⟩,⟨(R u121 Z2523 121),(R (R Z6446 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3304 120),(R (R Z7103 u21 21) u85 85),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z7400,(R u65 Z125 65)⟩,⟨Z1002,(R (R Z4882 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1658,Z5956,Z1658,Z1658⟩,⟨(R (R Z2776 u38 38) u56 56),Z6777,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z499 74),Z3888,Z7528,(R u74 Z499 74)⟩,⟨(R Z1196 u85 85),Z5116,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u74 Z2150 74),Z6098,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2945 121),Z6889,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4522,Z7685,(R Z694 u10 10)⟩,⟨(R u27 Z1397 27),Z5370,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,Z6333,Z2382,Z2382⟩,⟨Z3201,Z6999,Z3201,Z3201⟩⟩,⟨⟨Z804,(R (R Z4784 u8 8) u72 72),Z804,Z804⟩,⟨Z1539,Z5506,Z1539,Z1539⟩,⟨Z2565,Z6520,Z2565,Z2565⟩,⟨Z3353,Z7134,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3458,Z7309,(R u1 Z10 1)⟩,⟨Z883,(R (R Z4806 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1565 27),Z5675,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2618 u35 35),Z6677,(R Z2618 u35 35),(R Z2618 u35 35)⟩⟩,⟨⟨(R Z190 u72 72),Z3752,Z7431,(R Z190 u72 72)⟩,⟨Z1036,Z4946,Z1036,Z1036⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z5989,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R Z2830 u56 56),(R (R Z6806 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4042 u8 8) u72 72),(R (R Z7578 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R u120 Z1242 120),Z5162,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u44 Z2239 44),Z6156,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6933 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z724,Z4723,Z7765,Z724⟩,⟨Z1470,Z5406,Z1470,Z1470⟩,⟨(R Z2432 u103 103),Z6389,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3260,Z7057,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,Z7338,(R u65 Z31 65)⟩,⟨Z922,(R (R Z4836 u8 8) u72 72),Z922,Z922⟩,⟨Z1609,(R Z5780 u36 36),Z1609,Z1609⟩,⟨Z2677,Z6719,Z2677,Z2677⟩⟩,⟨⟨(R Z294 u72 72),Z3816,Z7478,(R Z294 u72 72)⟩,⟨Z1115,Z5033,Z1115,Z1115⟩,⟨(R u37 Z1883 37),Z6022,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6833,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z618,Z4170,(R (R Z7621 u21 21) u85 85),Z618⟩,⟨(R Z1331 u10 10),Z5191,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),Z6252,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),Z6955,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z760,(R (R Z4751 u8 8) u72 72),Z7847,Z760⟩,⟨Z1508,Z5451,Z1508,Z1508⟩,⟨Z2465,(R (R Z6429 u21 21) u85 85),Z2465,Z2465⟩,⟨(R Z3289 u56 56),Z7083,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3596,Z7384,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z970 91),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1646,Z5852,Z1646,Z1646⟩,⟨(R u37 Z2712 37),Z6744,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3866,Z7502,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1148,Z5089,Z1148,Z1148⟩,⟨(R u121 Z2102 121),Z6058,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),Z6875,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4302,Z7648,Z670⟩,⟨(R u91 Z1383 91),Z5326,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,(R (R Z6299 u21 21) u85 85),Z2361,Z2361⟩,⟨Z3175,Z6979,Z3175,Z3175⟩⟩,⟨⟨Z781,(R (R Z4769 u8 8) u72 72),Z781,Z781⟩,⟨Z1526,Z5487,Z1526,Z1526⟩,⟨(R Z2537 u97 97),Z6472,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3309,Z7108,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3663,Z7407,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1008,(R (R Z4888 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1712,Z5967,Z1712,Z1712⟩,⟨(R u120 Z2780 120),Z6781,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u74 Z503 74),(R (R Z3974 u8 8) u72 72),Z7554,(R u74 Z503 74)⟩,⟨Z1201,Z5129,Z1201,Z1201⟩,⟨(R u74 Z2162 74),Z6112,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2952 57),Z6897,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4550,Z7696,(R u74 Z702 74)⟩,⟨(R u27 Z1401 27),(R Z5376 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2398,(R (R Z6349 u21 21) u85 85),Z2398,Z2398⟩,⟨Z3205,Z7024,Z3205,Z3205⟩⟩,⟨⟨Z813,(R (R Z4788 u8 8) u72 72),Z813,Z813⟩,⟨Z1543,(R Z5545 u36 36),Z1543,Z1543⟩,⟨Z2577,Z6545,Z2577,Z2577⟩,⟨Z3372,Z7161,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,Z7318,(R u1 Z16 1)⟩,⟨Z898,(R (R Z4812 u8 8) u72 72),Z898,Z898⟩,⟨(R u27 Z1572 27),Z5696,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u99 Z2632 99),Z6690,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3763,Z7441,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1040,Z4955,Z1040,Z1040⟩,⟨(R u99 Z1847 99),Z6005,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u120 Z2836 120),(R (R Z6813 u21 21) u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z570,Z4078,(R (R Z7585 u21 21) u85 85),Z570⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5171,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),Z6160,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6940,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z739,(R (R Z4734 u8 8) u72 72),Z7833,Z739⟩,⟨(R Z1495 u85 85),Z5416,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2436 44),Z6396,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3265,Z7065,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,Z7343,(R u1 Z38 1)⟩,⟨Z927,(R (R Z4842 u8 8) u72 72),Z927,Z927⟩,⟨Z1622,Z5793,Z1622,Z1622⟩,⟨Z2681,Z6726,Z2681,Z2681⟩⟩,⟨⟨Z300,Z3822,Z7484,Z300⟩,⟨Z1135,Z5067,Z1135,Z1135⟩,⟨(R u101 Z1902 101),Z6030,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6842,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z640,Z4210,(R (R Z7625 u21 21) u85 85),Z640⟩,⟨(R u74 Z1350 74),Z5215,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2332,Z6273,Z2332,Z2332⟩,⟨(R u121 Z3142 121),(R (R Z6960 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z765,(R (R Z4756 u8 8) u72 72),Z7852,Z765⟩,⟨Z1512,Z5457,Z1512,Z1512⟩,⟨(R u104 Z2475 104),(R (R Z6435 u21 21) u85 85),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3294,Z7092,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z7390,(R u1 Z89 1)⟩,⟨(R u91 Z979 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1650,Z5860,Z1650,Z1650⟩,⟨(R u101 Z2734 101),Z6765,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 Z486 74),Z3875,Z7510,(R u74 Z486 74)⟩,⟨Z1157,Z5093,Z1157,Z1157⟩,⟨Z2117,Z6080,Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z6879,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z675,Z4342,Z7674,Z675⟩,⟨(R u91 Z1388 91),Z5334,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,Z6305,Z2368,Z2368⟩,⟨Z3192,Z6986,Z3192,Z3192⟩⟩,⟨⟨Z790,(R (R Z4773 u8 8) u72 72),Z790,Z790⟩,⟨Z1530,Z5492,Z1530,Z1530⟩,⟨Z2548,Z6484,Z2548,Z2548⟩,⟨Z3321,Z7115,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3670,(R (R Z7412 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨Z1018,(R (R Z4893 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1737 u38 38),Z5974,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2788,Z6789,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z3990 u8 8) u72 72),Z7562,(R u74 Z508 74)⟩,⟨Z1212,Z5135,Z1212,Z1212⟩,⟨(R u99 Z2207 99),(R (R Z6119 u21 21) u85 85),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2974 121),Z6918,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z707,(R Z4583 u36 36),Z7724,Z707⟩,⟨(R u91 Z1422 91),(R Z5381 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2405,Z6355,Z2405,Z2405⟩,⟨Z3210,Z7028,Z3210,Z3210⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4793 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1547,Z5574,Z1547,Z1547⟩,⟨Z2583,Z6554,Z2583,Z2583⟩,⟨Z3378,Z7167,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3479,(R (R Z7326 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z907,(R (R Z4819 u8 8) u72 72),Z907,Z907⟩,⟨(R u91 Z1586 91),Z5737,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,Z6704,Z2649,Z2649⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3786,Z7449,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1107,Z4963,Z1107,Z1107⟩,⟨(R u99 Z1854 99),Z6011,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2847,(R (R Z6817 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z592 74),Z4114,(R (R Z7592 u21 21) u85 85),(R u74 Z592 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5176,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z6167,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,Z6944,Z3100,Z3100⟩⟩,⟨⟨Z751,(R (R Z4739 u8 8) u72 72),Z7838,Z751⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨(R u44 Z2442 44),(R (R Z6404 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3271,Z7072,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,Z7351,(R u1 Z45 1)⟩,⟨Z932,(R (R (R Z4849 u8 8) u36 36) u72 72),Z932,Z932⟩,⟨Z1629,Z5805,Z1629,Z1629⟩,⟨Z2687,Z6730,Z2687,Z2687⟩⟩,⟨⟨(R Z324 u8 8),Z3830,(R (R Z7489 u21 21) u85 85),(R Z324 u8 8)⟩,⟨Z1140,(R Z5078 u36 36),Z1140,Z1140⟩,⟨(R u37 Z1973 37),Z6042,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2903 120),Z6846,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z645,Z4246,(R (R Z7629 u21 21) u85 85),Z645⟩,⟨(R u27 Z1364 27),Z5279,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2345,Z6285,Z2345,Z2345⟩,⟨(R u121 Z3150 121),(R (R Z6967 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z771,(R (R Z4760 u8 8) u72 72),Z771,Z771⟩,⟨Z1516,Z5463,Z1516,Z1516⟩,⟨(R Z2484 u108 108),(R (R Z6441 u21 21) u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u120 Z3299 120),(R (R Z7096 u21 21) u85 85),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7396,(R u65 Z115 65)⟩,⟨Z989,(R (R Z4870 u8 8) u72 72),Z989,Z989⟩,⟨Z1654,Z5874,Z1654,Z1654⟩,⟨Z2753,Z6769,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z492 74),Z3881,Z7519,(R u74 Z492 74)⟩,⟨Z1182,Z5099,Z1182,Z1182⟩,⟨(R u44 Z2128 44),Z6090,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2941 121),Z6883,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z685,(R Z4382 u36 36),Z7679,Z685⟩,⟨(R u91 Z1392 91),Z5354,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2377 u102 102),Z6312,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3197,Z6995,Z3197,Z3197⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4777 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z5497,Z1535,Z1535⟩,⟨Z2558,Z6509,Z2558,Z2558⟩,⟨Z3339,Z7126,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3732,(R (R Z7419 u21 21) u85 85),Z175⟩,⟨Z1026,(R (R Z4902 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z5978 u21 21) u85 85),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R Z2804 u102 102),Z6794,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4002 u8 8) u72 72),(R (R Z7567 u21 21) u85 85),(R u27 Z518 27)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5145,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2224 44),Z6130,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2978 121),Z6922,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z711,Z4622,Z7756,Z711⟩,⟨(R u91 Z1426 91),Z5387,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2412,Z6361,Z2412,Z2412⟩,⟨Z3233,Z7032,Z3233,Z3233⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4798 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1551,Z5601,Z1551,Z1551⟩,⟨Z2587,Z6560,Z2587,Z2587⟩,⟨Z3385,Z7293,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,Z7304,(R u1 Z5 1)⟩,⟨(R u65 Z859 65),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),Z5661,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2592,Z6667,Z2592,Z2592⟩⟩,⟨⟨Z187,Z3747,Z7428,Z187⟩,⟨Z1032,(R Z4911 u36 36),Z1032,Z1032⟩,⟨(R u99 Z1801 99),Z5985,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R Z2827 u56 56),Z6803,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4022 u8 8) u72 72),(R (R Z7575 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R u120 Z1236 120),(R Z5155 u36 36),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 Z2233 44),Z6153,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6930,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4667,Z7761,(R u74 Z716 74)⟩,⟨Z1446,Z5401,Z1446,Z1446⟩,⟨Z2427,Z6378,Z2427,Z2427⟩,⟨Z3257,Z7054,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,(R (R Z7331 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z914,(R (R Z4826 u8 8) u72 72),Z914,Z914⟩,⟨(R u91 Z1597 91),(R Z5773 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6716,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3811,Z7475,(R (R Z270 u8 8) u38 38)⟩,⟨Z1112,Z5022,Z1112,Z1112⟩,⟨(R u37 Z1879 37),Z6016,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6826,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4151 u36 36),(R (R Z7618 u21 21) u85 85),(R u74 Z605 74)⟩,⟨(R Z1328 u10 10),Z5184,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u101 Z2313 101),(R (R Z6244 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3112 57),Z6949,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z757,(R (R Z4748 u8 8) u72 72),Z7844,Z757⟩,⟨Z1505,Z5443,Z1505,Z1505⟩,⟨(R u44 Z2454 44),(R (R Z6425 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3283,Z7080,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3577,Z7360,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u27 Z945 27),(R (R Z4856 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z5845,Z1641,Z1641⟩,⟨Z2697,Z6738,Z2697,Z2697⟩⟩,⟨⟨(R Z352 u103 103),Z3854,(R (R Z7497 u21 21) u85 85),(R Z352 u103 103)⟩,⟨(R Z1145 u85 85),Z5085,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z6050 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),Z6872,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z666,Z4277,Z7640,Z666⟩,⟨(R u91 Z1380 91),Z5321,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),Z6296,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3172,Z6976,Z3172,Z3172⟩⟩,⟨⟨Z776,(R (R Z4766 u8 8) u72 72),Z776,Z776⟩,⟨Z1521,Z5478,Z1521,Z1521⟩,⟨(R u121 Z2525 121),Z6450,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3305 120),(R (R Z7104 u21 21) u85 85),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7401,(R u65 Z126 65)⟩,⟨Z1003,(R (R Z4883 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5958,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6778,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z500 74),Z3890,Z7529,(R u74 Z500 74)⟩,⟨(R Z1197 u85 85),Z5125,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u74 Z2152 74),Z6105,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4526,Z7691,(R u74 Z698 74)⟩,⟨(R u27 Z1398 27),Z5372,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z6335,Z2388,Z2388⟩,⟨Z3202,Z7000,Z3202,Z3202⟩⟩,⟨⟨Z806,(R (R Z4785 u8 8) u72 72),Z806,Z806⟩,⟨Z1540,Z5507,Z1540,Z1540⟩,⟨Z2570,Z6525,Z2570,Z2570⟩,⟨Z3355,Z7135,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3463,Z7310,(R u1 Z11 1)⟩,⟨Z887,(R (R Z4807 u8 8) u72 72),Z887,Z887⟩,⟨(R u27 Z1566 27),Z5677,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u99 Z2623 99),Z6680,(R u99 Z2623 99),(R u99 Z2623 99)⟩⟩,⟨⟨Z191,Z3754,Z7434,Z191⟩,⟨Z1037,Z4949,Z1037,Z1037⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z5990,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R Z2831 u56 56),(R (R Z6807 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4046 u8 8) u72 72),(R (R Z7582 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R u120 Z1245 120),Z5163,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u44 Z2242 44),Z6157,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6934,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z726,Z4726,Z7766,Z726⟩,⟨Z1476,Z5410,Z1476,Z1476⟩,⟨(R Z2433 u103 103),Z6390,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3262,Z7058,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3546,Z7339,(R (R u65 Z34 65) u97 97)⟩,⟨Z924,(R (R Z4838 u8 8) u72 72),Z924,Z924⟩,⟨Z1614,(R Z5786 u36 36),Z1614,Z1614⟩,⟨(R u120 Z2678 120),Z6720,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3817,Z7479,(R (R Z295 u72 72) u102 102)⟩,⟨Z1132,Z5039,Z1132,Z1132⟩,⟨(R u37 Z1885 37),Z6024,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2896 120),Z6835,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z621,Z4178,(R (R Z7622 u21 21) u85 85),Z621⟩,⟨Z1344,Z5192,Z1344,Z1344⟩,⟨(R u101 Z2322 101),Z6256,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),Z6956,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z761,(R (R Z4752 u8 8) u72 72),Z7848,Z761⟩,⟨Z1509,Z5452,Z1509,Z1509⟩,⟨(R u104 Z2469 104),(R (R Z6432 u21 21) u85 85),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3290 u56 56),Z7084,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3602,Z7385,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z971 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,Z5854,Z1647,Z1647⟩,⟨(R u37 Z2714 37),Z6745,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3868,Z7506,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1154,Z5090,Z1154,Z1154⟩,⟨(R u121 Z2106 121),Z6060,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z6876,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,Z4318,Z7649,Z671⟩,⟨(R u91 Z1384 91),Z5327,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2362,(R (R Z6300 u21 21) u85 85),Z2362,Z2362⟩,⟨Z3178,Z6980,Z3178,Z3178⟩⟩,⟨⟨Z783,(R (R Z4770 u8 8) u72 72),Z783,Z783⟩,⟨Z1527,Z5488,Z1527,Z1527⟩,⟨Z2541,Z6477,Z2541,Z2541⟩,⟨(R u120 Z3310 120),Z7112,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7408,Z141⟩,⟨Z1009,(R (R Z4889 u8 8) u72 72),Z1009,Z1009⟩,⟨(R (R Z1733 u36 36) u38 38),Z5969,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u120 Z2781 120),Z6782,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z3978 u8 8) u72 72),Z7555,(R u74 Z504 74)⟩,⟨Z1202,Z5131,Z1202,Z1202⟩,⟨(R u74 Z2163 74),Z6114,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2953 57),Z6898,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4562 u36 36),Z7719,(R u74 Z703 74)⟩,⟨(R u27 Z1402 27),(R Z5377 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,(R (R Z6350 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3206,Z7025,Z3206,Z3206⟩⟩,⟨⟨Z815,(R (R (R Z4789 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨Z1544,(R Z5546 u36 36),Z1544,Z1544⟩,⟨Z2579,Z6547,Z2579,Z2579⟩,⟨Z3373,Z7163,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R (R Z7320 u21 21) u85 85),(R u1 Z17 1)⟩,⟨Z901,(R (R Z4815 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1580 91),Z5700,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u99 Z2639 99),Z6695,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3775,Z7442,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1041,Z4957,Z1041,Z1041⟩,⟨(R u99 Z1848 99),Z6007,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u120 Z2839 120),(R (R Z6814 u21 21) u85 85),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u44 Z574 44),Z4090,(R (R Z7586 u21 21) u85 85),(R u44 Z574 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5172,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2281 37),Z6162,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u44 Z3069 44),Z6941,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z744,(R (R Z4735 u8 8) u72 72),Z7834,Z744⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨Z2438,Z6398,Z2438,Z2438⟩,⟨Z3267,Z7068,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,Z7347,(R u1 Z39 1)⟩,⟨Z929,(R (R Z4843 u8 8) u72 72),Z929,Z929⟩,⟨Z1623,Z5796,Z1623,Z1623⟩,⟨(R u120 Z2684 120),Z6727,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3823,Z7485,(R Z321 u8 8)⟩,⟨Z1137,Z5072,Z1137,Z1137⟩,⟨(R u101 Z1903 101),Z6038,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2900 120),Z6843,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z642,Z4222,(R (R Z7626 u21 21) u85 85),Z642⟩,⟨(R u74 Z1352 74),Z5221,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2339,Z6276,Z2339,Z2339⟩,⟨(R u121 Z3143 121),(R (R Z6961 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z766,(R (R Z4757 u8 8) u72 72),Z766,Z766⟩,⟨Z1513,Z5458,Z1513,Z1513⟩,⟨(R u104 Z2476 104),(R (R Z6436 u21 21) u85 85),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R u120 Z3295 120),Z7093,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,Z7392,(R u1 Z90 1)⟩,⟨(R u91 Z980 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1651,Z5861,Z1651,Z1651⟩,⟨(R u101 Z2738 101),(R (R Z6766 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 Z488 74),Z3876,Z7512,(R u74 Z488 74)⟩,⟨Z1158,Z5095,Z1158,Z1158⟩,⟨(R u44 Z2118 44),Z6084,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2938 121),Z6880,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z679,Z4358,Z7675,Z679⟩,⟨(R u91 Z1389 91),Z5337,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z6308,Z2371,Z2371⟩,⟨Z3193,Z6988,Z3193,Z3193⟩⟩,⟨⟨Z793,(R (R (R Z4774 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨Z1531,Z5493,Z1531,Z1531⟩,⟨Z2553,Z6486,Z2553,Z2553⟩,⟨Z3322,Z7116,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3726,(R (R Z7413 u21 21) u85 85),(R Z165 u36 36)⟩,⟨Z1019,(R (R Z4895 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1752,Z5975,Z1752,Z1752⟩,⟨(R u120 Z2790 120),Z6790,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z3994 u8 8) u72 72),Z7564,(R u74 Z509 74)⟩,⟨(R Z1222 u8 8),Z5136,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u99 Z2211 99),(R (R Z6120 u21 21) u85 85),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2975 121),(R (R Z6919 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4594,Z7728,(R u74 Z708 74)⟩,⟨(R u91 Z1423 91),Z5382,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2406,Z6356,Z2406,Z2406⟩,⟨Z3211,Z7029,Z3211,Z3211⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4794 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1548,Z5576,Z1548,Z1548⟩,⟨Z2584,Z6555,Z2584,Z2584⟩,⟨Z3380,Z7168,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3483,(R (R Z7327 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z908,(R (R Z4821 u8 8) u72 72),Z908,Z908⟩,⟨(R u91 Z1590 91),(R Z5755 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,Z6706,Z2651,Z2651⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3789,Z7450,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1108,Z4964,Z1108,Z1108⟩,⟨(R u104 Z1856 104),Z6012,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2850,Z6819,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z593 74),Z4126,(R (R Z7593 u21 21) u85 85),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5177,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6233,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3101 u108 108),Z6945,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z752,(R (R Z4740 u8 8) u72 72),Z7840,Z752⟩,⟨Z1501,Z5436,Z1501,Z1501⟩,⟨Z2445,(R (R Z6405 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3274,Z7076,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,Z7356,(R u65 Z62 65)⟩,⟨Z933,(R (R Z4850 u8 8) u72 72),Z933,Z933⟩,⟨Z1634,Z5809,Z1634,Z1634⟩,⟨(R u120 Z2690 120),Z6734,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z343,Z3833,(R (R Z7490 u21 21) u85 85),Z343⟩,⟨Z1141,Z5079,Z1141,Z1141⟩,⟨(R u37 Z1974 37),Z6043,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6847,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z647,Z4250,(R (R Z7630 u21 21) u85 85),Z647⟩,⟨(R u27 Z1371 27),Z5282,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2348,Z6289,Z2348,Z2348⟩,⟨Z3155,(R (R Z6968 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z772,(R (R Z4761 u8 8) u72 72),Z772,Z772⟩,⟨Z1517,(R Z5468 u36 36),Z1517,Z1517⟩,⟨(R u57 Z2490 57),(R (R Z6442 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3301 120),(R (R Z7097 u21 21) u85 85),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7397,(R u65 Z116 65)⟩,⟨Z992,(R (R Z4874 u8 8) u72 72),Z992,Z992⟩,⟨Z1655,Z5890,Z1655,Z1655⟩,⟨Z2758,Z6773,Z2758,Z2758⟩⟩,⟨⟨(R u74 Z496 74),Z3882,Z7520,(R u74 Z496 74)⟩,⟨Z1184,Z5100,Z1184,Z1184⟩,⟨(R u44 Z2129 44),Z6092,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2942 121),Z6885,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z686,Z4410,Z7680,Z686⟩,⟨(R u91 Z1393 91),Z5361,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2379 u102 102),Z6325,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3198,Z6996,Z3198,Z3198⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4781 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1536,Z5498,Z1536,Z1536⟩,⟨Z2559,Z6512,Z2559,Z2559⟩,⟨Z3341,Z7131,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z176,Z3742,(R (R Z7420 u21 21) u85 85),Z176⟩,⟨Z1027,(R (R Z4903 u8 8) u72 72),Z1027,Z1027⟩,⟨(R Z1762 u97 97),(R (R Z5979 u21 21) u85 85),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2806,Z6795,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4006 u8 8) u72 72),(R (R Z7568 u21 21) u85 85),(R u27 Z524 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5146,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2226 44),Z6131,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2979 121),Z6926,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z712,Z4638,Z7757,Z712⟩,⟨(R u91 Z1427 91),Z5388,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,Z6362,Z2415,Z2415⟩,⟨Z3234,Z7033,Z3234,Z3234⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4799 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1552,Z5606,Z1552,Z1552⟩,⟨Z2588,Z6562,Z2588,Z2588⟩,⟨Z3386,(R (R Z7294 u21 21) u85 85),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R (R Z7307 u21 21) u85 85),(R u1 Z7 1)⟩,⟨(R u65 Z866 65),(R (R Z4804 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),(R Z5667 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2593,Z6668,Z2593,Z2593⟩⟩,⟨⟨(R Z188 u72 72),Z3749,Z7429,(R Z188 u72 72)⟩,⟨Z1034,Z4943,Z1034,Z1034⟩,⟨(R u99 Z1811 99),Z5986,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R Z2828 u56 56),Z6804,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4026 u8 8) u72 72),(R (R Z7576 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z1238,Z5159,Z1238,Z1238⟩,⟨(R u44 Z2235 44),Z6154,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6931,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z717,Z4670,Z7763,Z717⟩,⟨Z1447,Z5402,Z1447,Z1447⟩,⟨(R Z2429 u103 103),Z6379,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3258,(R (R Z7055 u21 21) u85 85),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3508,Z7333,(R u65 Z28 65)⟩,⟨Z918,(R (R Z4827 u8 8) u72 72),Z918,Z918⟩,⟨(R u91 Z1598 91),(R Z5774 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6717,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3813,Z7476,(R (R Z271 u8 8) u38 38)⟩,⟨Z1113,Z5026,Z1113,Z1113⟩,⟨(R u37 Z1880 37),Z6018,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2892 120),Z6827,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z608,Z4154,(R (R Z7619 u21 21) u85 85),Z608⟩,⟨Z1329,Z5185,Z1329,Z1329⟩,⟨(R u101 Z2316 101),Z6245,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3117 57),Z6953,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z758,(R (R Z4749 u8 8) u72 72),Z7845,Z758⟩,⟨Z1506,Z5445,Z1506,Z1506⟩,⟨(R u104 Z2463 104),(R (R Z6426 u21 21) u85 85),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R Z3285 u56 56),Z7081,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7361,(R u65 Z67 65)⟩,⟨(R u91 Z964 91),(R (R Z4857 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,Z5850,Z1642,Z1642⟩,⟨Z2700,Z6742,Z2700,Z2700⟩⟩,⟨⟨Z406,Z3859,(R (R Z7498 u21 21) u85 85),Z406⟩,⟨(R Z1146 u85 85),Z5086,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z6052 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2931 121),Z6873,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,Z4278,Z7646,Z668⟩,⟨(R u91 Z1381 91),Z5322,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2355 u38 38),(R (R Z6297 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3173,Z6977,Z3173,Z3173⟩⟩,⟨⟨Z777,(R (R Z4767 u8 8) u72 72),Z777,Z777⟩,⟨Z1524,Z5479,Z1524,Z1524⟩,⟨(R u121 Z2529 121),Z6456,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3306,(R (R Z7105 u21 21) u85 85),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3641,Z7405,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1005,(R (R Z4886 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5960,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2778 u38 38),Z6779,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z501 74),Z3891,Z7530,(R u74 Z501 74)⟩,⟨(R Z1198 u85 85),Z5127,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2160,Z6110,Z2160,Z2160⟩,⟨(R u57 Z2949 57),Z6891,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z700,Z4542,Z7693,Z700⟩,⟨(R u27 Z1399 27),(R Z5373 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,Z6345,Z2389,Z2389⟩,⟨Z3203,Z7022,Z3203,Z3203⟩⟩,⟨⟨Z807,(R (R Z4786 u8 8) u72 72),Z807,Z807⟩,⟨Z1541,Z5508,Z1541,Z1541⟩,⟨Z2573,Z6526,Z2573,Z2573⟩,⟨Z3357,Z7136,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,Z7316,(R u1 Z12 1)⟩,⟨Z894,(R (R Z4810 u8 8) u72 72),Z894,Z894⟩,⟨(R u27 Z1570 27),Z5688,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u99 Z2626 99),Z6682,(R u99 Z2626 99),(R u99 Z2626 99)⟩⟩,⟨⟨(R Z192 u72 72),Z3756,Z7438,(R Z192 u72 72)⟩,⟨Z1038,Z4953,Z1038,Z1038⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z5991,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u120 Z2833 120),(R (R Z6808 u21 21) u85 85),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4054,(R (R Z7583 u21 21) u85 85),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),Z5165,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6158,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6935,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z728,Z4727,Z7767,Z728⟩,⟨Z1483,Z5411,Z1483,Z1483⟩,⟨(R Z2434 u103 103),Z6392,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3263,Z7063,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7340,Z35⟩,⟨Z925,(R (R (R Z4839 u8 8) u36 36) u72 72),Z925,Z925⟩,⟨Z1620,(R Z5787 u36 36),Z1620,Z1620⟩,⟨(R u120 Z2679 120),Z6721,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3818,Z7480,(R (R Z296 u72 72) u102 102)⟩,⟨Z1133,Z5065,Z1133,Z1133⟩,⟨(R (R u37 Z1888 37) u38 38),Z6026,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6836,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z622,Z4182,(R (R Z7623 u21 21) u85 85),Z622⟩,⟨(R u74 Z1345 74),Z5199,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2325,Z6269,Z2325,Z2325⟩,⟨(R u121 Z3137 121),Z6958,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z763,(R (R Z4753 u8 8) u72 72),Z7849,Z763⟩,⟨Z1510,(R Z5454 u36 36),Z1510,Z1510⟩,⟨(R u104 Z2470 104),(R (R Z6433 u21 21) u85 85),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨(R u120 Z3292 120),Z7085,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3603,Z7386,(R u65 Z71 65)⟩,⟨(R u91 Z973 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1648,Z5855,Z1648,Z1648⟩,⟨(R u101 Z2729 101),Z6746,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3873,Z7507,(R u65 Z443 65)⟩,⟨Z1155,Z5091,Z1155,Z1155⟩,⟨(R u121 Z2109 121),Z6062,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2935 121),Z6877,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z673,Z4322,Z7650,Z673⟩,⟨(R u91 Z1385 91),(R Z5330 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,Z6301,Z2365,Z2365⟩,⟨Z3180,Z6981,Z3180,Z3180⟩⟩,⟨⟨Z784,(R (R Z4771 u8 8) u72 72),Z784,Z784⟩,⟨Z1528,Z5489,Z1528,Z1528⟩,⟨Z2542,Z6479,Z2542,Z2542⟩,⟨Z3313,Z7113,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3666,Z7410,(R Z162 u8 8)⟩,⟨Z1011,(R (R Z4891 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R Z1734 u36 36) u38 38),Z5971,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u120 Z2783 120),Z6783,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z3979 u8 8) u72 72),Z7557,(R u74 Z506 74)⟩,⟨Z1203,Z5132,Z1203,Z1203⟩,⟨(R Z2164 u108 108),(R (R Z6117 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2955 57),Z6900,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4578 u36 36),Z7720,(R u74 Z704 74)⟩,⟨(R u27 Z1403 27),(R Z5379 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,Z6353,Z2403,Z2403⟩,⟨Z3207,Z7026,Z3207,Z3207⟩⟩,⟨⟨Z819,(R (R Z4790 u8 8) u72 72),Z819,Z819⟩,⟨Z1545,(R Z5548 u36 36),Z1545,Z1545⟩,⟨Z2580,Z6548,Z2580,Z2580⟩,⟨Z3375,Z7164,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,(R (R Z7321 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z904,(R (R (R Z4816 u8 8) u36 36) u72 72),Z904,Z904⟩,⟨(R u91 Z1584 91),Z5735,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,Z6698,Z2642,Z2642⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3780,Z7447,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,Z4959,Z1095,Z1095⟩,⟨(R u104 (R u99 Z1850 99) 104),Z6009,(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,⟨(R u120 Z2841 120),(R (R Z6815 u21 21) u85 85),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u44 Z583 44),Z4094,(R (R Z7587 u21 21) u85 85),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5173,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2284 37),Z6165,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3074,Z6942,Z3074,Z3074⟩⟩,⟨⟨Z749,(R (R Z4736 u8 8) u72 72),Z7835,Z749⟩,⟨(R Z1498 u85 85),(R Z5421 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2439,(R (R Z6401 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3268,(R (R Z7069 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7349,(R u1 Z41 1)⟩,⟨Z930,(R (R Z4846 u8 8) u72 72),Z930,Z930⟩,⟨Z1626,Z5797,Z1626,Z1626⟩,⟨(R u120 Z2685 120),Z6728,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3824,Z7487,(R Z322 u8 8)⟩,⟨Z1138,Z5073,Z1138,Z1138⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z6040,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6844,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z643,Z4226,(R (R Z7627 u21 21) u85 85),Z643⟩,⟨(R u74 Z1353 74),(R Z5270 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2341,Z6277,Z2341,Z2341⟩,⟨(R u121 Z3144 121),(R (R Z6965 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z768,(R (R (R Z4758 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1514,Z5461,Z1514,Z1514⟩,⟨Z2477,(R (R Z6438 u21 21) u85 85),Z2477,Z2477⟩,⟨Z3297,Z7094,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7393,(R u1 Z91 1)⟩,⟨(R u91 Z982 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1652,Z5862,Z1652,Z1652⟩,⟨(R u101 Z2740 101),Z6767,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z489 74),Z3879,Z7516,(R u74 Z489 74)⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R u44 Z2119 44),Z6086,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2939 121),Z6881,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,Z4362,Z7676,Z680⟩,⟨(R u91 Z1390 91),Z5339,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z6309,Z2374,Z2374⟩,⟨Z3194,Z6989,Z3194,Z3194⟩⟩,⟨⟨Z796,(R (R Z4775 u8 8) u72 72),Z796,Z796⟩,⟨Z1533,Z5494,Z1533,Z1533⟩,⟨Z2554,Z6488,Z2554,Z2554⟩,⟨Z3326,Z7118,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3727,(R (R Z7417 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨Z1021,(R (R Z4896 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R Z1759 u97 97) u102 102),Z5976,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u120 Z2792 120),Z6792,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z3995 u8 8) u72 72),Z7565,(R u74 Z510 74)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5138 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u99 Z2214 99),Z6124,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2976 121),Z6920,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4610,Z7754,(R u74 Z709 74)⟩,⟨(R u91 Z1424 91),Z5383,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2409,Z6358,Z2409,Z2409⟩,⟨Z3219,Z7030,Z3219,Z3219⟩⟩,⟨⟨Z826,(R (R Z4796 u8 8) u72 72),Z826,Z826⟩,⟨Z1549,Z5587,Z1549,Z1549⟩,⟨Z2585,Z6556,Z2585,Z2585⟩,⟨Z3382,Z7169,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R (R Z7328 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z909,(R (R Z4823 u8 8) u72 72),Z909,Z909⟩,⟨(R u91 Z1591 91),(R Z5758 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2656,Z6710,Z2656,Z2656⟩⟩,⟨⟨Z247,Z3794,Z7451,Z247⟩,⟨Z1109,Z4991,Z1109,Z1109⟩,⟨(R u104 Z1857 104),Z6013,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2887 120),Z6823,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z596,Z4130,(R (R Z7594 u21 21) u85 85),Z596⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5178,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6237,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3102 u108 108),(R (R Z6946 u21 21) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z753,(R (R (R Z4741 u8 8) u36 36) u72 72),Z7841,Z753⟩,⟨Z1502,Z5440,Z1502,Z1502⟩,⟨(R u44 Z2447 44),(R (R Z6406 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3276,Z7077,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3572,Z7357,(R u74 (R u65 Z63 65) 74)⟩,⟨Z934,(R (R Z4851 u8 8) u72 72),Z934,Z934⟩,⟨Z1635,Z5820,Z1635,Z1635⟩,⟨(R u120 Z2691 120),(R (R Z6735 u21 21) u85 85),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3835,(R (R Z7491 u21 21) u85 85),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1142 u85 85),Z5081,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6044,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6869,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z648,Z4258,(R (R Z7631 u21 21) u85 85),Z648⟩,⟨(R u27 Z1377 27),Z5297,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z6293,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3158,(R (R Z6969 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z773,(R (R Z4762 u8 8) u72 72),Z773,Z773⟩,⟨Z1518,(R Z5470 u36 36),Z1518,Z1518⟩,⟨(R u121 Z2516 121),(R (R Z6444 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3302,(R (R Z7101 u21 21) u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R (R Z7398 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z995,(R (R Z4875 u8 8) u72 72),Z995,Z995⟩,⟨Z1656,Z5938,Z1656,Z1656⟩,⟨Z2771,Z6774,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z497 74),Z3883,Z7525,(R u74 Z497 74)⟩,⟨Z1193,Z5101,Z1193,Z1193⟩,⟨(R u44 Z2131 44),Z6094,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2943 121),Z6887,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z687,Z4478,Z7682,Z687⟩,⟨(R u27 Z1395 27),(R Z5363 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2380 u102 102),Z6327,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3199,Z6997,Z3199,Z3199⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4782 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1537,Z5500,Z1537,Z1537⟩,⟨Z2560,Z6513,Z2560,Z2560⟩,⟨Z3351,Z7132,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z181,Z3743,(R (R Z7421 u21 21) u85 85),Z181⟩,⟨Z1029,Z4906,Z1029,Z1029⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z5980 u21 21) u85 85),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2817,Z6796,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z7572 u21 21) u85 85),(R u91 Z541 91)⟩,⟨Z1229,Z5147,Z1229,Z1229⟩,⟨(R u44 Z2227 44),Z6146,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2980 121),Z6927,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z713,Z4646,Z7758,Z713⟩,⟨(R u91 Z1428 91),Z5390,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,Z6363,Z2420,Z2420⟩,⟨Z3237,Z7034,Z3237,Z3237⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4800 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1553,(R Z5611 u36 36),Z1553,Z1553⟩,⟨Z2589,Z6566,Z2589,Z2589⟩,⟨Z3388,Z7296,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3456,Z7308,(R u1 Z9 1)⟩,⟨(R Z878 u85 85),(R (R Z4805 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1564 27),Z5674,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z6674,Z2594,Z2594⟩⟩,⟨⟨(R Z189 u72 72),Z3750,Z7430,(R Z189 u72 72)⟩,⟨Z1035,Z4945,Z1035,Z1035⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5987,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R Z2829 u56 56),Z6805,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4038 u8 8) u72 72),(R (R Z7577 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R u120 Z1240 120),Z5160,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u44 Z2236 44),Z6155,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6932,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z721,Z4722,Z7764,Z721⟩,⟨(R Z1469 u21 21),Z5405,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2430 u103 103),Z6385,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3259,Z7056,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3512,Z7337,(R u65 Z29 65)⟩,⟨Z920,(R (R Z4831 u8 8) u72 72),Z920,Z920⟩,⟨Z1606,(R Z5776 u36 36),Z1606,Z1606⟩,⟨(R u120 Z2674 120),(R (R Z6718 u21 21) u85 85),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3814,Z7477,(R Z272 u38 38)⟩,⟨Z1114,Z5029,Z1114,Z1114⟩,⟨(R u37 Z1882 37),Z6020,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6829,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R Z616 u108 108),Z4162,(R (R Z7620 u21 21) u85 85),(R Z616 u108 108)⟩,⟨(R Z1330 u10 10),Z5190,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),Z6249,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),Z6954,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z759,(R (R Z4750 u8 8) u72 72),Z7846,Z759⟩,⟨Z1507,Z5447,Z1507,Z1507⟩,⟨Z2464,(R (R Z6428 u21 21) u85 85),Z2464,Z2464⟩,⟨(R Z3288 u56 56),(R (R Z7082 u21 21) u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z7383,(R u65 Z68 65)⟩,⟨(R u91 Z967 91),(R (R Z4858 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1644,Z5851,Z1644,Z1644⟩,⟨(R u37 Z2703 37),Z6743,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3861,(R (R Z7499 u21 21) u85 85),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1147,Z5088,Z1147,Z1147⟩,⟨(R u121 Z2100 121),Z6056,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2932 121),Z6874,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,Z4286,Z7647,Z669⟩,⟨(R u91 Z1382 91),Z5324,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2359,(R (R Z6298 u21 21) u85 85),Z2359,Z2359⟩,⟨Z3174,Z6978,Z3174,Z3174⟩⟩,⟨⟨Z780,(R (R Z4768 u8 8) u72 72),Z780,Z780⟩,⟨Z1525,Z5481,Z1525,Z1525⟩,⟨(R u121 Z2532 121),Z6469,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u120 Z3308 120),(R (R Z7106 u21 21) u85 85),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3661,Z7406,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1006,(R (R Z4887 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5965,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6780 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z502 74),(R Z3935 u36 36),Z7552,(R u74 Z502 74)⟩,⟨Z1199,(R Z5128 u36 36),Z1199,Z1199⟩,⟨(R u74 Z2161 74),Z6111,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2950 57),Z6896,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z701,Z4546,Z7695,Z701⟩,⟨(R u27 Z1400 27),(R Z5375 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,Z6348,Z2392,Z2392⟩,⟨Z3204,Z7023,Z3204,Z3204⟩⟩,⟨⟨Z809,(R (R Z4787 u8 8) u72 72),Z809,Z809⟩,⟨Z1542,Z5536,Z1542,Z1542⟩,⟨Z2574,Z6528,Z2574,Z2574⟩,⟨Z3359,Z7160,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,Z7317,(R u1 Z15 1)⟩,⟨Z896,(R (R Z4811 u8 8) u72 72),Z896,Z896⟩,⟨(R u27 Z1571 27),Z5693,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u99 Z2630 99),Z6688,(R u99 Z2630 99),(R u99 Z2630 99)⟩⟩,⟨⟨(R Z193 u72 72),Z3757,Z7440,(R Z193 u72 72)⟩,⟨Z1039,Z4954,Z1039,Z1039⟩,⟨(R u104 (R u99 Z1845 99) 104),Z5992,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u120 Z2834 120),(R (R Z6812 u21 21) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z565,Z4062,(R (R Z7584 u21 21) u85 85),Z565⟩,⟨Z1254,Z5169,Z1254,Z1254⟩,⟨Z2276,Z6159,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6936,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z733,(R (R Z4733 u8 8) u72 72),Z7768,Z733⟩,⟨(R Z1494 u85 85),Z5415,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2435,Z6394,Z2435,Z2435⟩,⟨Z3264,Z7064,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,Z7341,(R u1 Z36 1)⟩,⟨Z926,(R (R Z4840 u8 8) u72 72),Z926,Z926⟩,⟨Z1621,Z5789,Z1621,Z1621⟩,⟨(R u120 Z2680 120),Z6725,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3820,Z7483,(R (R Z297 u72 72) u102 102)⟩,⟨Z1134,Z5066,Z1134,Z1134⟩,⟨(R u101 Z1901 101),Z6028,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2898 120),Z6837,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z639,Z4198,(R (R Z7624 u21 21) u85 85),Z639⟩,⟨(R u74 Z1347 74),Z5214,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨(R u121 Z3138 121),(R (R Z6959 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z764,(R (R Z4754 u8 8) u72 72),Z7851,Z764⟩,⟨Z1511,Z5456,Z1511,Z1511⟩,⟨Z2471,(R (R Z6434 u21 21) u85 85),Z2471,Z2471⟩,⟨Z3293,Z7091,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7389,Z88⟩,⟨(R u91 Z977 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1649,Z5856,Z1649,Z1649⟩,⟨(R u101 Z2732 101),Z6747,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z7509,(R u65 Z450 65)⟩,⟨Z1156,(R Z5092 u36 36),Z1156,Z1156⟩,⟨(R Z2112 u97 97),Z6064,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2936 121),Z6878,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z674,Z4326,Z7673,Z674⟩,⟨(R u91 Z1387 91),Z5333,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z6304,Z2367,Z2367⟩,⟨Z3181,Z6982,Z3181,Z3181⟩⟩,⟨⟨Z787,(R (R Z4772 u8 8) u72 72),Z787,Z787⟩,⟨Z1529,Z5491,Z1529,Z1529⟩,⟨Z2547,Z6480,Z2547,Z2547⟩,⟨Z3317,Z7114,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3668,(R (R Z7411 u21 21) u85 85),(R (R Z163 u8 8) u36 36)⟩,⟨Z1016,(R (R Z4892 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R Z1735 u36 36) u38 38),Z5973,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2784,Z6787,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z3982 u8 8) u72 72),Z7558,(R u74 Z507 74)⟩,⟨Z1206,Z5133,Z1206,Z1206⟩,⟨Z2170,(R (R Z6118 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2973 121),Z6917,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z705,(R Z4582 u36 36),Z7721,Z705⟩,⟨(R u91 Z1421 91),(R Z5380 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,Z6354,Z2404,Z2404⟩,⟨Z3208,Z7027,Z3208,Z3208⟩⟩,⟨⟨Z822,(R (R Z4792 u8 8) u72 72),Z822,Z822⟩,⟨Z1546,Z5572,Z1546,Z1546⟩,⟨Z2581,Z6553,Z2581,Z2581⟩,⟨Z3376,Z7166,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R (R Z7322 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z906,(R (R Z4817 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1585 91),Z5736,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2647,Z6702,Z2647,Z2647⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3784,Z7448,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1106,Z4960,Z1106,Z1106⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6010,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨Z2845,(R (R Z6816 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨(R u44 Z585 44),Z4110,(R (R Z7591 u21 21) u85 85),(R u44 Z585 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5175,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),Z6166,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3099 u108 108),Z6943,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z750,(R (R Z4738 u8 8) u72 72),Z7837,Z750⟩,⟨(R Z1499 u85 85),Z5431,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2441 44),(R (R Z6402 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3270,Z7070,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7350,(R u1 Z42 1)⟩,⟨Z931,(R (R Z4847 u8 8) u72 72),Z931,Z931⟩,⟨Z1628,Z5799,Z1628,Z1628⟩,⟨(R u120 Z2686 120),Z6729,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3825,Z7488,(R Z323 u8 8)⟩,⟨Z1139,Z5076,Z1139,Z1139⟩,⟨(R u37 Z1972 37),Z6041,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6845,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z644,Z4242,(R (R Z7628 u21 21) u85 85),Z644⟩,⟨Z1355,(R Z5271 u36 36),Z1355,Z1355⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨(R u121 Z3149 121),(R (R Z6966 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z770,(R (R Z4759 u8 8) u72 72),Z770,Z770⟩,⟨Z1515,Z5462,Z1515,Z1515⟩,⟨(R u104 Z2481 104),(R (R Z6440 u21 21) u85 85),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨(R u120 Z3298 120),(R (R Z7095 u21 21) u85 85),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,Z7395,(R u1 Z99 1)⟩,⟨Z985,(R (R Z4869 u8 8) u72 72),Z985,Z985⟩,⟨Z1653,Z5866,Z1653,Z1653⟩,⟨(R Z2748 u85 85),Z6768,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u74 Z491 74),Z3880,Z7518,(R u74 Z491 74)⟩,⟨Z1180,Z5097,Z1180,Z1180⟩,⟨Z2122,Z6088,Z2122,Z2122⟩,⟨(R u121 Z2940 121),Z6882,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z681,Z4366,Z7678,Z681⟩,⟨(R u91 Z1391 91),(R Z5353 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2376 u102 102),Z6311,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3196,Z6990,Z3196,Z3196⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4776 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,Z5496,Z1534,Z1534⟩,⟨Z2557,Z6496,Z2557,Z2557⟩,⟨Z3331,Z7124,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3729,(R (R Z7418 u21 21) u85 85),(R (R Z167 u8 8) u36 36)⟩,⟨Z1025,(R (R Z4901 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z5977 u21 21) u85 85),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u120 Z2794 120),(R (R Z6793 u21 21) u85 85),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z3998 u8 8) u72 72),Z7566,(R u74 Z511 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5141,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),Z6129,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2977 121),Z6921,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4614,Z7755,(R u74 Z710 74)⟩,⟨(R u91 Z1425 91),Z5384,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2411,Z6360,Z2411,Z2411⟩,⟨Z3232,Z7031,Z3232,Z3232⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4797 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1550,Z5596,Z1550,Z1550⟩,⟨Z2586,Z6558,Z2586,Z2586⟩,⟨Z3384,Z7171,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R (R Z7329 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z911,(R (R Z4824 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1592 91),(R Z5771 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,Z6713,Z2662,Z2662⟩⟩,⟨⟨Z264,Z3799,Z7452,Z264⟩,⟨Z1110,Z4995,Z1110,Z1110⟩,⟨Z1860,Z6014,Z1860,Z1860⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6824,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u74 Z602 74),Z4142,(R (R Z7595 u21 21) u85 85),(R u74 Z602 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5180,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6241 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3103 u108 108),Z6947,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z754,(R (R Z4743 u8 8) u72 72),Z7842,Z754⟩,⟨Z1503,Z5441,Z1503,Z1503⟩,⟨(R u44 Z2448 44),(R (R Z6408 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3277,Z7078,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z7358,(R u65 Z64 65)⟩,⟨Z935,(R (R Z4852 u8 8) u72 72),Z935,Z935⟩,⟨Z1636,Z5840,Z1636,Z1636⟩,⟨(R u120 Z2692 120),Z6736,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3837,(R (R Z7495 u21 21) u85 85),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1143 u85 85),Z5082,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z6046,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u120 Z2907 120),Z6870,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z660,(R Z4274 u36 36),(R (R Z7632 u21 21) u85 85),Z660⟩,⟨(R u91 Z1378 91),(R Z5317 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z6294,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3160,(R (R Z6970 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨Z774,(R (R Z4763 u8 8) u72 72),Z774,Z774⟩,⟨Z1519,Z5474,Z1519,Z1519⟩,⟨(R u121 Z2519 121),(R (R Z6445 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3303,(R (R Z7102 u21 21) u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3635,Z7399,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1001,(R (R Z4876 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1657,Z5954,Z1657,Z1657⟩,⟨(R (R Z2774 u38 38) u56 56),Z6776,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z498 74),Z3886,Z7526,(R u74 Z498 74)⟩,⟨Z1194,Z5115,Z1194,Z1194⟩,⟨Z2148,Z6096,Z2148,Z2148⟩,⟨(R u121 Z2944 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z691,Z4506,Z7683,Z691⟩,⟨(R u27 Z1396 27),Z5366,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2381 u102 102),Z6328,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3200,Z6998,Z3200,Z3200⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4783 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1538,Z5502,Z1538,Z1538⟩,⟨Z2563,Z6517,Z2563,Z2563⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z182,Z3745,(R (R Z7422 u21 21) u85 85),Z182⟩,⟨Z1030,Z4909,Z1030,Z1030⟩,⟨(R u99 Z1799 99),Z5982,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2823,Z6800,Z2823,Z2823⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4014 u8 8) u72 72),(R (R Z7573 u21 21) u85 85),(R u91 Z544 91)⟩,⟨(R u120 Z1231 120),(R Z5152 u36 36),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u44 Z2229 44),Z6148,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2981 121),Z6928,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4662,Z7759,(R u74 Z714 74)⟩,⟨(R u91 Z1429 91),Z5397,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,Z6364,Z2421,Z2421⟩,⟨Z3245,Z7035,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4801 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1554 27),Z5636,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2590,Z6656,Z2590,Z2590⟩,⟨Z3390,Z7301,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39164 ok39164)
