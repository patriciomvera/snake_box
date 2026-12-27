import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358969537) (lf 1071941381092065306) (lf 57349)) (node (lf 99517413499013) (lf 1035935129564659776) (lf 1153043558988234832) (lf 99517413499013)) (node (lf 141300197728417) (lf 8265105207707556298792) (lf 141300197728417) (lf 141300197728417)) (node (lf 134706081079493) (lf 135804450734150) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 900803497552822404) (lf 3326257) (lf 8707854082677108604960) (lf 900803497552822404)) (node (lf 26941189316623) (lf 139648580960286) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 8412724220483030745172) (lf 5436465223) (lf 5436465223)) (node (lf 200119438647402) (lf 8781370829800298774536) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 31338296188937) (lf 3408231) (lf 129754184122416) (lf 31338296188937)) (node (lf 1515671) (lf 139653010145376) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 12013748250) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 8117288046444081840142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282383) (lf 14362894422) (lf 8707854091473201627184) (lf 105014166282383)) (node (lf 103916399599773) (lf 1035937875927810076) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265145767599913156766) (lf 13154803780) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492541) (lf 9445723835731228196878) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1204359) (lf 3195139) (lf 6936714450018637217824) (lf 1204359)) (node (lf 15503532199) (lf 1135024766928781398) (lf 15503532199) (lf 15503532199)) (node (lf 55531042021381) (lf 1116998272247857216) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214755541699262988326) (lf 135804450734160) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 113811198828687) (lf 3277117) (lf 129753378816036) (lf 113811198828687)) (node (lf 1071953480082833550) (lf 15302230116) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 22549241934) (lf 738665109102297096) (lf 22549241934) (lf 22549241934)) (node (lf 69826438291503) (lf 120955406614536) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 127556503011396) (lf 10404224882845128286226)) (node (lf 8120639541) (lf 7896161310237346398232) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057749) (lf 1112511164086730778) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549861) (lf 103363622961166) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749213) (lf 756690508633669660) (lf 8707854098070271393852) (lf 35736342749213)) (node (lf 9298010295745849426076) (lf 9371954881531346681884) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510321745) (lf 15570722920) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653533) (lf 8781370839695903424538) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 129753110380576) (lf 4630814725)) (node (lf 89464347826477860678582308) (lf 1144052853146370172) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595131529) (lf 1144031964640034902) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598295080) (lf 140749501890640) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 14295441555) (lf 3227975) (lf 9445615761434799013924) (lf 14295441555)) (node (lf 12953460905) (lf 105565599039546) (lf 12953460905) (lf 12953460905)) (node (lf 14832804051) (lf 990890333439754248) (lf 14832804051) (lf 14832804051)) (node (lf 17248936173) (lf 999873890375745544) (lf 17248936173) (lf 17248936173))) (node (node (lf 4093911069) (lf 3539325) (lf 17180917840) (lf 4093911069)) (node (lf 16711622809) (lf 8264898035527627112476) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 135800424103968) (lf 139103322218701) (lf 139103322218701)) (node (lf 2039929) (lf 8707655914397899292686) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910169) (lf 954855489308098600) (lf 8191345268403510935620) (lf 106113677910169)) (node (lf 12819325103) (lf 810742502201393192) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564941984) (lf 990888681219186736) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634747966) (lf 120956614574106) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11208302727) (lf 3244321) (lf 8191237162221244547104) (lf 11208302727)) (node (lf 128105521160329) (lf 117658213859356) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679499) (lf 1035937878343729216) (lf 1679499) (lf 1679499)) (node (lf 136904835670185) (lf 78074452492296) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237015) (lf 3178845) (lf 9445723847825856102436) (lf 1237015)) (node (lf 103916265447589) (lf 15436677222) (lf 103916265447589) (lf 103916265447589)) (node (lf 135254830145686) (lf 846754799298174990) (lf 135254830145686) (lf 135254830145686)) (node (lf 111830139851395718072385586) (lf 6051225688587089690638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302559) (lf 13087604776) (lf 8191237171017337569328) (lf 1302559)) (node (lf 33539064504349) (lf 9150368772665060474908) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451359) (lf 98417297195044) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523833435) (lf 990869989521670158) (lf 8523833435) (lf 8523833435))) (node (node (lf 1017911383462019235) (lf 109964250431534) (lf 1044957166320730182) (lf 1017911383462019235)) (node (lf 70922862534705) (lf 7822257249148155150376) (lf 70922862534705) (lf 70922862534705)) (node (lf 57731139018789) (lf 135802839941188) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841377) (lf 8117414153830718210074) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 155655) (lf 17249050873) (lf 1062934181703188506) (lf 155655)) (node (lf 8412526040113757855906) (lf 116561655914580) (lf 1071986461069115472) (lf 8412526040113757855906)) (node (lf 7121298999747529801888) (lf 9372062974519473537064) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003074085041039229124) (lf 127555362160710) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 900812294652502148) (lf 3473717) (lf 8707863089876363362336) (lf 900812294652502148)) (node (lf 61026049777679) (lf 116559507521576) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989319) (lf 9150593984532266614870) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639781) (lf 7231862342004387381256) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893321) (lf 3309929) (lf 12617039932) (lf 10268893321)) (node (lf 1466519) (lf 139654620758136) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 846775146571595802) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 90169483231246) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218076311) (lf 15302418532) (lf 882808885755805756) (lf 122606218076311)) (node (lf 106115557138589) (lf 9150539909450900865052) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 2023494) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68726792364093) (lf 8781695092272004923406) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335435) (lf 3547567) (lf 8117306070738196004896) (lf 1335435)) (node (lf 15503581351) (lf 1117015865977405536) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 117661167353942) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365787996386) (lf 135804584968272) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 927837191354310794) (lf 3408193) (lf 792723699068698660) (lf 927837191354310794)) (node (lf 1450033) (lf 105564793733166) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 16577003528) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538181550126) (lf 130851011411976) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6862900449933387776138) (lf 3391859) (lf 655430) (lf 6862900449933387776138)) (node (lf 3825541145) (lf 9150548914451132366872) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861204) (lf 806234503990509600) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547829) (lf 120955809267726) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293663) (lf 1035913685531148316) (lf 990899676335620164) (lf 53330676293663)) (node (lf 4362592303) (lf 9150620974244193681436) (lf 4362592303) (lf 4362592303)) (node (lf 53332555735073) (lf 15972810803) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664527037) (lf 7231862351899992031258) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1351813) (lf 3293455) (lf 792721500716531744) (lf 1351813)) (node (lf 92919941079177) (lf 105563317338136) (lf 92919941079177) (lf 92919941079177)) (node (lf 127556839309448) (lf 1117018063457157220) (lf 127556839309448) (lf 127556839309448)) (node (lf 16712016103) (lf 1112511168515915868) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147990681) (lf 3162443) (lf 1062939679261245476) (lf 12147990681)) (node (lf 483379) (lf 136351925076026) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 1062947927477813256) (lf 16443482325) (lf 16443482325)) (node (lf 17248936113) (lf 1152996279988043784) (lf 17248936113) (lf 17248936113))) (node (node (lf 10478164998020239958042) (lf 3441023) (lf 130856648556636) (lf 10478164998020239958042)) (node (lf 105016045559963) (lf 9297915703657241051164) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053717661) (lf 1112511164489383968) (lf 139103053717661) (lf 139103053717661)) (node (lf 113643749955258445950943288) (lf 8117414147233648443406) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123708011454621) (lf 1116985074618228776) (lf 9445732872617296904260) (lf 123708011454621)) (node (lf 17114325167) (lf 954857690277511208) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 1071953475719815216) (lf 6913040483) (lf 6913040483)) (node (lf 141304358985951) (lf 130852219371546) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1122313) (lf 3227941) (lf 999887084515278880) (lf 1122313)) (node (lf 8560118009301034123400) (lf 136349911810076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695883) (lf 9371954901322555981888) (lf 1695883) (lf 1695883)) (node (lf 7315742819) (lf 6051225685288554807304) (lf 7315742819) (lf 7315742819))) (node (node (lf 10268893331) (lf 3342685) (lf 9445732855025110859812) (lf 10268893331)) (node (lf 12685058213) (lf 123159530176596) (lf 12685058213) (lf 12685058213)) (node (lf 8120967255) (lf 135799216062478) (lf 8120967255) (lf 8120967255)) (node (lf 2007251) (lf 7231817309306648477710) (lf 2007251) (lf 2007251))) (node (node (lf 52228882915351) (lf 13087653934) (lf 96762392526896) (lf 52228882915351)) (node (lf 68723839311925) (lf 9297969746852769595420) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 990890335318802468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599019) (lf 1071934784022298638) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348927599102173218) (lf 1008913530995081268) (lf 1153049056546455622) (lf 10773348927599102173218)) (node (lf 96718788228421268288176160) (lf 9371783751342576058408) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 107598678058756990325784612) (lf 135802840023108) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023611969) (lf 8781496940485470027802) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 548883) (lf 17249050817) (lf 8560280126788628873242) (lf 548883)) (node (lf 8412526040113757855876) (lf 126457260564582) (lf 8707863122861712195676) (lf 8412526040113757855876)) (node (lf 9445602264933327044768) (lf 1135006073687605300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003074085041038983332) (lf 130853897093190) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2195460) (lf 3424567) (lf 8781713116566119088160) (lf 2195460)) (node (lf 97318524477583) (lf 11678351406) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989263) (lf 9372063005305799114848) (lf 6375989263) (lf 6375989263)) (node (lf 16980484301) (lf 8191093033839028895752) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393353) (lf 3195245) (lf 127555966140476) (lf 12416393353)) (node (lf 1368215) (lf 7895909108658213191704) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 84667764465690) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 738668409583337486) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592719) (lf 16644595832) (lf 990895278289109052) (lf 122608365592719)) (node (lf 139101174472861) (lf 8486466129995403804700) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329693) (lf 2023504) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852565098911132447113276) (lf 87971265249306) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597603) (lf 3227913) (lf 96767761055776) (lf 1597603)) (node (lf 26940786663461) (lf 1144037463741677664) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 136352865026168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 129749620490291) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1237139) (lf 3178821) (lf 8781442902787499622436) (lf 1237139)) (node (lf 167130062790696) (lf 125356003328046) (lf 167130062790696) (lf 167130062790696)) (node (lf 14430134419) (lf 74771488727048) (lf 14430134419) (lf 14430134419)) (node (lf 16040911055) (lf 8117360100739585015816) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618172539877081226) (lf 3408249) (lf 15838576710) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441811996) (lf 792721498770374688) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 991351) (lf 140747018862606) (lf 991351) (lf 991351))) (node (node (lf 10625612834976808796184) (lf 1134993976845107230) (lf 1071964470836248644) (lf 10625612834976808796184)) (node (lf 4228341791) (lf 7822176178857304195102) (lf 4228341791) (lf 4228341791)) (node (lf 8657838113) (lf 846773490995847216) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131196) (lf 8707601877799440515098) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1006706695) (lf 3277083) (lf 8781442900588476366880) (lf 1006706695)) (node (lf 101716705222821) (lf 136349643374616) (lf 101716705222821) (lf 101716705222821)) (node (lf 745551) (lf 1035937877538422836) (lf 745551) (lf 745551)) (node (lf 16712016101) (lf 1153057309057876060) (lf 16712016101) (lf 16712016101))) (node (node (lf 14295670937) (lf 3178833) (lf 999889283538616356) (lf 14295670937)) (node (lf 1532083) (lf 117660629778496) (lf 1532083) (lf 1532083)) (node (lf 5839151175) (lf 693632411363393550) (lf 5839151175) (lf 5839151175)) (node (lf 17248886961) (lf 1062924286098538504) (lf 17248886961) (lf 17248886961))) (node (node (lf 12684861595) (lf 3309953) (lf 129757942218856) (lf 12684861595)) (node (lf 1126004373065261234) (lf 109962706780188) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344028) (lf 11006271524) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284664) (lf 882783597659455502) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8265006124671624773784) (lf 102266125246522) (lf 129749620490310) (lf 8265006124671624773784)) (node (lf 35738356260913) (lf 1144008874627416104) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369789603) (lf 135802303070268) (lf 15369789603) (lf 15369789603)) (node (lf 140203773386943) (lf 792718201510559770) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1188972293469052934) (lf 3457321) (lf 990879885126402080) (lf 1188972293469052934)) (node (lf 130304812916909) (lf 11544018974) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794187) (lf 1117015866312949856) (lf 1794187) (lf 1794187)) (node (lf 15906726115) (lf 8117261021547782684680) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671546515) (lf 3277151) (lf 9445804912619148918820) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510256153) (lf 999877188910473230) (lf 6510256153) (lf 6510256153)) (node (lf 2023635) (lf 8707556835206096961550) (lf 2023635) (lf 2023635))) (node (node (lf 86441664369572614550765582) (lf 13087752250) (lf 1062946276331012144) (lf 86441664369572614550765582)) (node (lf 11658900736126696767540) (lf 9150422815860589019164) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 123710025162911) (lf 1071955128611618852) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816731) (lf 1044913185855504398) (lf 17114816731) (lf 17114816731))) (node (node (lf 95119098552483) (lf 954865384912748602) (lf 999920069864292432) (lf 95119098552483)) (node (lf 106115691421857) (lf 9150449844055423057960) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497681093) (lf 1153057307447263300) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926620958785) (lf 8191237158922709663770) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1204357) (lf 141303956119745) (lf 8560289133987883630618) (lf 1204357)) (node (lf 6912598055) (lf 138551888470140) (lf 8707908159957497610334) (lf 6912598055)) (node (lf 1614019) (lf 1135009372222488634) (lf 1614019) (lf 1614019)) (node (lf 57731273252903) (lf 140754065293382) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1215997190170861574) (lf 3391803) (lf 11006509092) (lf 1215997190170861574)) (node (lf 131403384938639) (lf 1638572) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 16576544819) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 103363220307976) (lf 1957999) (lf 1957999))) (node (node (lf 17044376608787) (lf 3342701) (lf 13153910852) (lf 17044376608787)) (node (lf 1515577) (lf 1135001674298916888) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 990876586591281178) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 8707601871202370748430) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104910) (lf 17047249022) (lf 1071960072789737532) (lf 8191210140627843104910)) (node (lf 7084401006900703232156) (lf 8412724189696705167388) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510338081) (lf 14898937907) (lf 6510338081) (lf 6510338081)) (node (lf 139105067180221) (lf 720660608143589402) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 10738073632) (lf 2483101701)) (node (lf 57727649128485) (lf 1135043454868357240) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027664488512300269574) (lf 1117009267364134996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500754985) (lf 130849266335795) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161207443) (lf 3293509) (lf 882795692287361060) (lf 14161207443)) (node (lf 12953460911) (lf 105565196386356) (lf 12953460911) (lf 12953460911)) (node (lf 5704933445) (lf 98415418146824) (lf 5704933445) (lf 5704933445)) (node (lf 140203773485231) (lf 882780299124572168) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129505521691) (lf 3219847) (lf 14898937936) (lf 51129505521691)) (node (lf 12953526425) (lf 6862945485923151052828) (lf 12953526425) (lf 12953526425)) (node (lf 121510733455517) (lf 98417028677664) (lf 121510733455517) (lf 121510733455517)) (node (lf 2040055) (lf 792711605111881742) (lf 2040055) (lf 2040055))) (node (node (lf 10625756967207516209176) (lf 864783491928686632) (lf 1044942872669454404) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 963864888861179934) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490593) (lf 135801497763888) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872510601273245884) (lf 103364428267546) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764852231) (lf 3440927) (lf 8707709967489032486944) (lf 4764852231)) (node (lf 128105521160357) (lf 98966515908636) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695949) (lf 9150539925943575281722) (lf 1695949) (lf 1695949)) (node (lf 136904835899561) (lf 1112519965414375528) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954862087519273106) (lf 3293521) (lf 1153011673150914596) (lf 954862087519273106)) (node (lf 11363464596172608782372) (lf 139650862661696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609976631447) (lf 806234502782550030) (lf 122609976631447) (lf 122609976631447)) (node (lf 140753462165680) (lf 8560280116893024223240) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14832378013) (lf 13087506460) (lf 140753461313646) (lf 14832378013)) (node (lf 1548349) (lf 1116987276057837596) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 882803944261713956) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 8707745986390446866446) (lf 8523849851) (lf 8523849851))) (node (node (lf 1335331) (lf 138550008963196) (lf 1044956066809086022) (lf 1335331)) (node (lf 35738221944865) (lf 9150395800859894513704) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876069) (lf 999902477677985843) (lf 1876069) (lf 1876069)) (node (lf 9445881518900173848766) (lf 8707655920994969059354) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110512261111943) (lf 3506479) (lf 1071944679627030560) (lf 110512261111943)) (node (lf 129754989985965) (lf 117658348077086) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906480325) (lf 1117018065336205412) (lf 15906480325) (lf 15906480325)) (node (lf 1126030764565946594) (lf 720650712538939400) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429642887) (lf 3375461) (lf 11811815472) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 125359358771296) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 720660606197432346) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 6493974567954688507918) (lf 2056371) (lf 2056371))) (node (node (lf 105014166282395) (lf 1638595) (lf 1062946276331094064) (lf 105014166282395)) (node (lf 106115557187765) (lf 9150449837458353291292) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612375) (lf 12013928496) (lf 140202699612375) (lf 140202699612375)) (node (lf 9372081034554964132026) (lf 8191345238716696985614) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229436579) (lf 109964048818240) (lf 1153042459476590672) (lf 125906229436579)) (node (lf 141300197744801) (lf 1035937876733116456) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307766132901) (lf 16576544838) (lf 130307766132901) (lf 130307766132901)) (node (lf 14167680481138641207360) (lf 84667764621338) (lf 14167680481138641207360) (lf 14167680481138641207360)))))) (node (node (node (node (node (lf 155653) (lf 17249067233) (lf 990876586591518746) (lf 155653)) (node (lf 125906229502117) (lf 1116998270033264704) (lf 1062977062656868432) (lf 125906229502117)) (node (lf 106115288670369) (lf 9150593959243499175976) (lf 106115288670369) (lf 106115288670369)) (node (lf 134706081079461) (lf 122052099489843) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812293645844612) (lf 3375413) (lf 8781641058972081029152) (lf 900812293645844612)) (node (lf 34637904994319) (lf 11544100904) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376005711) (lf 9150593983432754987092) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441399517284) (lf 90169080578056) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2214797321) (lf 3424615) (lf 130853695766576) (lf 2214797321)) (node (lf 2023609) (lf 136354743648356) (lf 2023609) (lf 2023609)) (node (lf 8255135771) (lf 16577151002) (lf 8255135771) (lf 8255135771)) (node (lf 2007157) (lf 8560009904213916385294) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326799) (lf 15033524320) (lf 8781641067768174051376) (lf 122606352326799)) (node (lf 139100906021037) (lf 1117002669220626460) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 16577495108) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889361469) (lf 8560289127390813863950) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1335431) (lf 3227907) (lf 7231862355198526914592) (lf 1335431)) (node (lf 11745419427) (lf 1144031966183538774) (lf 11745419427) (lf 11745419427)) (node (lf 1459212463387459588) (lf 1135012670757371968) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407277777123) (lf 122052099571763) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 783713206178758790) (lf 3309885) (lf 130852890460196) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 16644407416) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 184724396580942) (lf 806234502379896840) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182222) (lf 122054918258696) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 129755526299716) (lf 10404368998033204142098)) (node (lf 4362543145) (lf 8265096191712208519192) (lf 4362543145) (lf 4362543145)) (node (lf 53332555767837) (lf 1112518860668239898) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549845) (lf 107761669537806) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793629) (lf 94568470110236) (lf 8781641074365243818044) (lf 53328528793629)) (node (lf 9298023808193998979228) (lf 8486529180390187106332) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8657838173) (lf 16577790056) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653501) (lf 90170288537626) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1122437) (lf 3211535) (lf 130852622024736) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 1144052856904466556) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15570903236) (lf 1117015864433901664) (lf 15570903236) (lf 15570903236)) (node (lf 15638257893) (lf 140746079264848) (lf 15638257893) (lf 15638257893))) (node (node (lf 14295474323) (lf 3260743) (lf 90165322760228) (lf 14295474323)) (node (lf 864788446912544936) (lf 13423296570) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916741) (lf 999897532694511624) (lf 14295916741) (lf 14295916741)) (node (lf 16040960177) (lf 1044909887320539144) (lf 16040960177) (lf 16040960177))) (node (node (lf 6241394717) (lf 3359103) (lf 122060555403356) (lf 6241394717)) (node (lf 11585104751533025091634) (lf 8412471988117571960860) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890863261) (lf 990879885126164512) (lf 123709890863261) (lf 123709890863261)) (node (lf 8121131113) (lf 8781442890692871716878) (lf 8121131113) (lf 8121131113))) (node (node (lf 123705863954585) (lf 1008898684836642856) (lf 8560280149878373056580) (lf 123705863954585)) (node (lf 12819325087) (lf 837764099965665320) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 990890336124108848) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634616894) (lf 122056126218266) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134610055) (lf 3277089) (lf 9445615759235775758368) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 123155772080156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695939) (lf 1117002671636545600) (lf 1695939) (lf 1695939)) (node (lf 9150634525732254580904) (lf 8117206978352254140424) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080579607) (lf 3195229) (lf 8560289139485441769508) (lf 2080579607)) (node (lf 12685090997) (lf 16644636792) (lf 12685090997) (lf 12685090997)) (node (lf 6510272597) (lf 882803942785318926) (lf 6510272597) (lf 6510272597)) (node (lf 2023669) (lf 84671925010446) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454287) (lf 1409163) (lf 8560172052492199690288) (lf 18144022454287)) (node (lf 68723570860085) (lf 6862999529118679597084) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 90167940087844) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833403) (lf 999877188910628878) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 1116999921649516590) (lf 1062971565098647622) (lf 1351717)) (node (lf 70922862469153) (lf 8264979106917989695528) (lf 70922862469153) (lf 70922862469153)) (node (lf 64328745918533) (lf 107757508788275) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841345) (lf 8191201130125690634266) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 286727) (lf 141304224751841) (lf 1071941381092147226) (lf 286727)) (node (lf 8412490009117514285188) (lf 117661167542358) (lf 1153051255569743952) (lf 8412490009117514285188)) (node (lf 9445602264933595545776) (lf 9372080988917983051816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229092) (lf 135805256138822) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171595) (lf 3522869) (lf 8781650066171335786528) (lf 1171595)) (node (lf 61027123585039) (lf 123156577386536) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731143) (lf 9298185957018279116896) (lf 7449731143) (lf 7449731143)) (node (lf 16980484325) (lf 738665110377365512) (lf 16980484325) (lf 16980484325))) (node (node (lf 88520954929289) (lf 3441003) (lf 12617121852) (lf 88520954929289)) (node (lf 1564839) (lf 139654889193596) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 1112492472388780058) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 6936714440123032567822) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014032031887) (lf 15436177510) (lf 8117450201319434911804) (lf 105014032031887)) (node (lf 139101174472885) (lf 9298113862040845713436) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 655411) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 8781713106670514438158) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597579) (lf 3383707) (lf 8191093047033168429088) (lf 1597579)) (node (lf 15503515783) (lf 1135030260728823904) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 123158725492832) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 127550328799283) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574514024582) (lf 3440961) (lf 792723699739787300) (lf 7600842271574514024582)) (node (lf 35737416622121) (lf 13423198254) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 806241099449761800) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 140746616209416) (lf 17114718443) (lf 17114718443))) (node (node (lf 8043492070650799079562) (lf 3539315) (lf 14764703814) (lf 8043492070650799079562)) (node (lf 8120639529) (lf 9150593950447406153752) (lf 8120639529) (lf 8120639529)) (node (lf 12839366271999406669852) (lf 10737836064) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443416757) (lf 127552879132686) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342732825) (lf 1116978478823964700) (lf 999906875724578884) (lf 35736342732825)) (node (lf 4362592287) (lf 9298275991627431346204) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313249) (lf 15973376110) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664395965) (lf 738675005982015514) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1613957) (lf 3326223) (lf 8117360113933724549152) (lf 1613957)) (node (lf 128104447402149) (lf 13423018008) (lf 128104447402149) (lf 128104447402149)) (node (lf 15570903176) (lf 1135043457082949752) (lf 15570903176) (lf 15570903176)) (node (lf 15638257865) (lf 1112516666074136668) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295474329) (lf 3195211) (lf 1071946878650204196) (lf 14295474329)) (node (lf 417827) (lf 138550948364346) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 1071955126732570632) (lf 16443416773) (lf 16443416773)) (node (lf 17248919785) (lf 990866690986868744) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805813403) (lf 3506559) (lf 127558247841886) (lf 10805813403)) (node (lf 138001528627387) (lf 810742501396086812) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053652125) (lf 1112518861070893088) (lf 139103053652125) (lf 139103053652125)) (node (lf 141303956283577) (lf 8560136005003482988558) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 123708011454617) (lf 1116999921246863400) (lf 120952453726278) (lf 123708011454617)) (node (lf 17114325151) (lf 1008900885806055464) (lf 17114325151) (lf 17114325151)) (node (lf 7181492323) (lf 1153018270220443696) (lf 7181492323) (lf 7181492323)) (node (lf 141304358887647) (lf 140747824168986) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9740061028098481635332) (lf 3309861) (lf 1062937480237989920) (lf 9740061028098481635332)) (node (lf 8560118009301034107016) (lf 138548935098396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1794243) (lf 1008923977697722454) (lf 1794243) (lf 1794243)) (node (lf 8255283307) (lf 84671522357256) (lf 8255283307) (lf 8255283307))) (node (node (lf 10671562903) (lf 3162463) (lf 8781695104366632828964) (lf 10671562903)) (node (lf 134702859460773) (lf 125358553464916) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510272537) (lf 78070694699022) (lf 6510272537) (lf 6510272537)) (node (lf 2007219) (lf 693632412638461966) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 12080734260) (lf 990888681219342384) (lf 52228882915343)) (node (lf 68723839311901) (lf 7084387479601361141788) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424395685918) (lf 999897534573559844) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980599003) (lf 1152999578522927118) (lf 16980599003) (lf 16980599003))) (node (node (lf 10773348921001831055364) (lf 1135014320561684532) (lf 1071986461069115462) (lf 10773348921001831055364)) (node (lf 96718788228421268019740704) (lf 7822284270745919422504) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 107598678076771388835266596) (lf 1112510067393658948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 70926889590881) (lf 882790194058133530) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224555201) (lf 8707854079378573721626) (lf 9518817198302440767492)) (node (lf 1368103) (lf 136352864755832) (lf 9445732885811436437596) (lf 1368103)) (node (lf 9445602263833815416992) (lf 864793394579767354) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 130849870561350) (lf 1892455) (lf 1892455))) (node (node (lf 2195484) (lf 3473719) (lf 96768029491236) (lf 2195484)) (node (lf 105015240155279) (lf 12081004596) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731087) (lf 9372081019704308629600) (lf 7449731087) (lf 7449731087)) (node (lf 16980484269) (lf 8560027915313891016712) (lf 16980484269) (lf 16980484269))) (node (node (lf 101715631349897) (lf 3244397) (lf 129754989428796) (lf 101715631349897)) (node (lf 2023591) (lf 954857689203769368) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 98416626106394) (lf 14698569883) (lf 14698569883)) (node (lf 7852564565) (lf 8117306060842591354894) (lf 7852564565) (lf 7852564565))) (node (node (lf 7010483411371519295630) (lf 16912572540) (lf 999902477678067772) (lf 7010483411371519295630)) (node (lf 103915996946589) (lf 9150548916650155622428) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051105) (lf 14764703795) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768237) (lf 6936696432321592819738) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 103364830920736) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1135032463510175844) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 139651399909502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 129754385449040) (lf 1908841) (lf 1908841))) (node (node (lf 1269907) (lf 3195205) (lf 846766894597242916) (lf 1269907)) (node (lf 11879702701) (lf 126455514972206) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 98415418064904) (lf 14698569875) (lf 14698569875)) (node (lf 16040911023) (lf 846751501434454024) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286173) (lf 3424633) (lf 15972810822) (lf 1286173)) (node (lf 12416622745) (lf 8264852999531353325596) (lf 12416622745) (lf 12416622745)) (node (lf 123709890978005) (lf 846764694902824992) (lf 123709890978005) (lf 123709890978005)) (node (lf 1040503) (lf 6936768483318561112078) (lf 1040503) (lf 1040503))) (node (node (lf 10625756950164884652056) (lf 1144001176099864606) (lf 1153029265336877124) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 9297915704756752678942) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 882803945067020336) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513900345000124) (lf 8781388854094412939290) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 846764695573987360) (lf 4764803079)) (node (lf 97318121808009) (lf 92369446043676) (lf 97318121808009) (lf 97318121808009)) (node (lf 876623) (lf 1144024268595511348) (lf 876623) (lf 876623)) (node (lf 15638241481) (lf 1112518865231642718) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295670941) (lf 3211601) (lf 1044925280483409956) (lf 14295670941)) (node (lf 1466531) (lf 123158187999296) (lf 1466531) (lf 1466531)) (node (lf 6376054855) (lf 720654009127665678) (lf 6376054855) (lf 6376054855)) (node (lf 140753462198504) (lf 1071931485487497224) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14832345243) (lf 10201686040) (lf 130857453863016) (lf 14832345243)) (node (lf 9224227824150620029082) (lf 954857689472204828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811278492) (lf 12013830180) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1121531563521933496) (lf 8117450176030667472910) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1008911880453079196) (lf 105564660129856) (lf 130849266335814) (lf 1008911880453079196)) (node (lf 35738356162593) (lf 6862999535715749363752) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 990895278289027123) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106334) (lf 792718202181648410) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188972293469052932) (lf 3522857) (lf 999887084515360800) (lf 1188972293469052932)) (node (lf 130304812884133) (lf 105563719991326) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925259) (lf 1135030264822464608) (lf 1925259) (lf 1925259)) (node (lf 16846266603) (lf 6051252706886319079432) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642899) (lf 3318163) (lf 103365904662576) (lf 14429642899)) (node (lf 516153) (lf 126458199326806) (lf 516153) (lf 516153)) (node (lf 8120868889) (lf 1044913185855266830) (lf 8120868889) (lf 8120868889)) (node (lf 2023603) (lf 8781343811501069385742) (lf 2023603) (lf 2023603))) (node (node (lf 86441664369572064459407374) (lf 12886040640) (lf 990888681219424304) (lf 86441664369572064459407374)) (node (lf 95509714830349899919687708) (lf 9297996768450533867548) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202833862863) (lf 1112519960850972708) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114816699) (lf 1062927584633421838) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517145063587) (lf 954870335869190202) (lf 1044956066809086032) (lf 99517145063587)) (node (lf 141300197744829) (lf 9298023796645367906344) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497681061) (lf 5369282611) (lf 130307497681061) (lf 130307497681061)) (node (lf 14167680482238421467232) (lf 8560172040397571784730) (lf 14167680482238421467232) (lf 14167680482238421467232))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 8707863086577828479002) (lf 1335429)) (node (lf 11342766243) (lf 1117009265149542484) (lf 9445777922907221852254) (lf 11342766243)) (node (lf 1728707) (lf 109964049088576) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 120952453726259) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1216014782356905990) (lf 3440955) (lf 120957285662756) (lf 1216014782356905990)) (node (lf 131404458745999) (lf 14228488276) (lf 131404458745999) (lf 131404458745999)) (node (lf 130856783569038) (lf 135805658841139) (lf 130856783569038) (lf 130856783569038)) (node (lf 69826438324327) (lf 107761266884616) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 32437673631771) (lf 3162479) (lf 13153992772) (lf 32437673631771)) (node (lf 4362543157) (lf 963880281621315608) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057755) (lf 990890334647713818) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114405) (lf 8781388847497343172622) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 109964250251288) (lf 1153024867290366012) (lf 8191210140627843072142)) (node (lf 9298023808194401697964) (lf 8486511165991677591580) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 14899634270) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067049149) (lf 8117288053041151606810) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630585349) (lf 3260685) (lf 120957017227296) (lf 4630585349)) (node (lf 31338833158153) (lf 1135043458626453624) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736546106338197510) (lf 1144030865128407124) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 130849870561360) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161240211) (lf 3342661) (lf 8117450188125295378468) (lf 14161240211)) (node (lf 106114751766697) (lf 13423247412) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241820741) (lf 74774777298952) (lf 6241820741) (lf 6241820741)) (node (lf 140203773255855) (lf 8560172030501967134728) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4093878299) (lf 3375485) (lf 15570108496) (lf 4093878299)) (node (lf 16711688377) (lf 7084306414808068325404) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928845) (lf 135800424022048) (lf 123709890928845) (lf 123709890928845)) (node (lf 2089207) (lf 8117360104038119899150) (lf 2089207) (lf 2089207))) (node (node (lf 88521357631641) (lf 878307491728326696) (lf 1062957271447371844) (lf 88521357631641)) (node (lf 12953575599) (lf 1008900885134966814) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474209) (lf 96762392371248) (lf 141302345474209) (lf 141302345474209)) (node (lf 2089087) (lf 107762474844186) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 8781496943784004911136) (lf 4765048839)) (node (lf 128104447385737) (lf 105563585773596) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679555) (lf 8486511182484352008250) (lf 1679555) (lf 1679555)) (node (lf 16712016073) (lf 1153049059969204328) (lf 16712016073) (lf 16712016073))) (node (node (lf 954862087250788484) (lf 3342673) (lf 8191345250811324891172) (lf 954862087250788484)) (node (lf 93091568025198314593337380) (lf 14362935382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135254830145746) (lf 9529876494) (lf 135254830145746) (lf 135254830145746)) (node (lf 140753327947952) (lf 8781641045777941495816) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 121508719763613) (lf 10604339230) (lf 882802288686039088) (lf 121508719763613)) (node (lf 35738222026805) (lf 1135001674567352348) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 98417297113124) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615723) (lf 8781532962685419290638) (lf 8389615723) (lf 8389615723))) (node (node (lf 11208532131) (lf 139649520590974) (lf 1062970465587003462) (lf 11208532131)) (node (lf 70922862567473) (lf 9297969753449839362088) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930162520133) (lf 1071960072789655603) (lf 59930162520133) (lf 59930162520133)) (node (lf 9408965512754617893054) (lf 8781442897289941483546) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92919001325701) (lf 3178801) (lf 1153009474127659040) (lf 92919001325701)) (node (lf 129754989961380) (lf 123155906297886) (lf 129754989961380) (lf 129754989961380)) (node (lf 15906611405) (lf 1117019164847833190) (lf 15906611405) (lf 15906611405)) (node (lf 1941613) (lf 8117288043145546956808) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 3391845) (lf 120958090969136) (lf 7895918115861830975622)) (node (lf 1515699) (lf 126458870415456) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 738675004706947098) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 6936696425724523053070) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326811) (lf 14228217940) (lf 1071953475720052784) (lf 122606352326811)) (node (lf 103916399665325) (lf 9298023790048298139676) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612319) (lf 12616958003) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 8560280120191559106574) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 109964250579008) (lf 1044957166320730192) (lf 99517413531813)) (node (lf 141300197728441) (lf 1117002670025932840) (lf 141300197728441) (lf 141300197728441)) (node (lf 134705812644037) (lf 120952453644339) (lf 134705812644037) (lf 134705812644037)) (node (lf 17249067261) (lf 990876586591436826) (lf 17249067261) (lf 17249067261)))))) (node (node (node (node (node (lf 286725) (lf 17249067201) (lf 999883785980477466) (lf 286725)) (node (lf 125906229436549) (lf 1135012668542779456) (lf 1071984262045827152) (lf 125906229436549)) (node (lf 141300197695649) (lf 9298167911833444024360) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307497435301) (lf 122057803939910) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 9445723845626832846880) (lf 7379454317793297612932)) (node (lf 61027123601455) (lf 102265856147496) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449747535) (lf 9298185950421209350228) (lf 7449747535) (lf 7449747535)) (node (lf 200119438647396) (lf 6493992579054663139336) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 3825410057) (lf 3457383) (lf 140749300564016) (lf 3825410057)) (node (lf 1564851) (lf 136354877866086) (lf 1564851) (lf 1564851)) (node (lf 14967087323) (lf 792718200235491354) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 8707583856803861233678) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365609119) (lf 15033983072) (lf 8560289146082511536176) (lf 122608365609119)) (node (lf 139100906021021) (lf 8412670146501176623132) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 573491) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727329366109) (lf 8781650056275731136526) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597575) (lf 3252619) (lf 738678304516898848) (lf 1597575)) (node (lf 15503515811) (lf 1026943873429831776) (lf 15503515811) (lf 15503515811)) (node (lf 1459221259480481796) (lf 1144019870012129344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407277777063) (lf 122057803939920) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927828394254614662) (lf 3350935) (lf 140748495257636) (lf 927828394254614662)) (node (lf 8781505959783715618958) (lf 16912842876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184724396580942) (lf 9127223304) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 127552476479496) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10404369013426501156891) (lf 3482023) (lf 130855037943876) (lf 10404369013426501156891)) (node (lf 4362543129) (lf 9150539907251877609496) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057693) (lf 1071941381091909658) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549813) (lf 9530032142) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342749209) (lf 109961632899100) (lf 8560289152679581302844) (lf 35736342749209)) (node (lf 1564735) (lf 9150611967044938924060) (lf 1564735) (lf 1564735)) (node (lf 6510321697) (lf 15839158380) (lf 6510321697) (lf 6510321697)) (node (lf 141304224522429) (lf 6493992588950267789338) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 140748226822176) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 11543969816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13490487432) (lf 1144037462198173792) (lf 13490487432) (lf 13490487432)) (node (lf 128108608659657) (lf 140754065293392) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14295670931) (lf 3293511) (lf 990882084149575716) (lf 14295670931)) (node (lf 1466419) (lf 116560715481146) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1044933528968298504) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248936169) (lf 1062924286098456584) (lf 17248936169) (lf 17248936169))) (node (node (lf 51131384602653) (lf 3383707) (lf 127558113624156) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 8486258964412544385052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 1112510064977739808) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034793) (lf 7231970431693979353102) (lf 8658034793) (lf 8658034793))) (node (node (lf 123708011454623) (lf 1008913530189774888) (lf 8707854102468317904964) (lf 123708011454623)) (node (lf 17114325179) (lf 864785697729937448) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668512) (lf 1112510066051481648) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138711701987074490430) (lf 127553684439066) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11208351879) (lf 3326241) (lf 87966299504672) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 125354795368476) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794255) (lf 9150593972437638709312) (lf 1794255) (lf 1794255)) (node (lf 1925227) (lf 8190993954647226564616) (lf 1925227) (lf 1925227))) (node (node (lf 2080563219) (lf 3244381) (lf 8707863092075386617892) (lf 2080563219)) (node (lf 12416622757) (lf 16913072252) (lf 12416622757) (lf 12416622757)) (node (lf 8120885333) (lf 1112496869630050318) (lf 8120885333) (lf 8120885333)) (node (lf 2056437) (lf 6493947546356924235790) (lf 2056437) (lf 2056437))) (node (node (lf 52229017165851) (lf 1597612) (lf 8707746005082144538672) (lf 52229017165851)) (node (lf 68723570860061) (lf 7084360458003596869660) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 135800692539428) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8255266875) (lf 1044913185855422478) (lf 8255266875) (lf 8255266875))) (node (node (lf 55528894308389) (lf 1135014320159031342) (lf 1071978764487606342) (lf 55528894308389)) (node (lf 96718788228421268288241712) (lf 9150422822457658785832) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930162274341) (lf 107764152664132) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023808609) (lf 8560136011600552755226) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 548871) (lf 141304224751809) (lf 1153006175592775706) (lf 548871)) (node (lf 8412526037914533249156) (lf 123158725681248) (lf 1153052355081388112) (lf 8412526037914533249156)) (node (lf 9445602264933595545760) (lf 837768498280611892) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8707908163813707907236) (lf 129754385449030) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1269899) (lf 3359031) (lf 9445732852826087604256) (lf 1269899)) (node (lf 11142328850567662002214) (lf 136350717116456) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5302181903) (lf 9298194964217533874272) (lf 5302181903) (lf 5302181903)) (node (lf 15906676941) (lf 738665111048454152) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805780617) (lf 3539307) (lf 120958896275516) (lf 10805780617)) (node (lf 1564823) (lf 774704908015468568) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 882803943590625306) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 7231862345302922264590) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218076303) (lf 15436636262) (lf 8560172059089269456956) (lf 122606218076303)) (node (lf 106115557073053) (lf 9371900838335818137628) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338141) (lf 1466448) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672658419772) (lf 9445804900524521013262) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335443) (lf 3178761) (lf 8707601881097975398432) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 125357748748388) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108013067185963174) (lf 127555362160720) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1204243) (lf 3522881) (lf 8117360116132747804708) (lf 1204243)) (node (lf 167129056133160) (lf 117659421818926) (lf 167129056133160) (lf 167129056133160)) (node (lf 14698586323) (lf 846775145363636232) (lf 14698586323) (lf 14698586323)) (node (lf 16040943791) (lf 7231916385199915925512) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043618172539944263818) (lf 3252619) (lf 14898937926) (lf 8043618172539944263818)) (node (lf 8120639513) (lf 774706007795548188) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861148) (lf 12013797408) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9298276040562678857908) (lf 129751902421006) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53330676293661) (lf 109964250300446) (lf 1044942872669372484) (lf 53330676293661)) (node (lf 8523358271) (lf 9372062967922403770396) (lf 8523358271) (lf 8523358271)) (node (lf 8657838161) (lf 16577839214) (lf 8657838161) (lf 8657838161)) (node (lf 139104127525053) (lf 738675006653104154) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221798021) (lf 3162395) (lf 8560081971703559094304) (lf 13221798021)) (node (lf 97318121824393) (lf 123155503644696) (lf 97318121824393) (lf 97318121824393)) (node (lf 127556839309448) (lf 1035937877135769646) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638257833) (lf 1112518865097424988) (lf 15638257833) (lf 15638257833))) (node (node (lf 12147957893) (lf 3244363) (lf 1153011673150832676) (lf 12147957893)) (node (lf 417811) (lf 13423345728) (lf 417811) (lf 417811)) (node (lf 1098999269653364932) (lf 1153019920025387016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 15906709681) (lf 999873890375827464) (lf 15906709681) (lf 15906709681))) (node (node (lf 103914654638235) (lf 3539327) (lf 130856782774366) (lf 103914654638235)) (node (lf 138001394393243) (lf 837764099160358940) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344076) (lf 1071944679626792992) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315284712) (lf 8781496933888400261134) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 864779649745649816) (lf 1134999473396146216) (lf 122052099571782) (lf 864779649745649816)) (node (lf 9371810785588751483038) (lf 1026915284315570216) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023779) (lf 1112496872717058108) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 6936768489915630878746) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1188963496369373188) (lf 3375401) (lf 1071944679626948640) (lf 1188963496369373188)) (node (lf 103915728511141) (lf 139648446742556) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925315) (lf 1035945575461994582) (lf 1925315) (lf 1925315)) (node (lf 13355992209000642732130) (lf 693629114103578632) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10268893319) (lf 3211615) (lf 8781713118765142343716) (lf 10268893319)) (node (lf 16443220149) (lf 138552693194836) (lf 16443220149) (lf 16443220149)) (node (lf 8120885273) (lf 98415820800014) (lf 8120885273) (lf 8120885273)) (node (lf 2056439) (lf 693632413309550606) (lf 2056439) (lf 2056439))) (node (node (lf 52228882882575) (lf 13087703092) (lf 999895880608301104) (lf 52228882882575)) (node (lf 68723570810909) (lf 7822257242551085383708) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862875) (lf 1062947929356861476) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980598971) (lf 990869989521752078) (lf 16980598971) (lf 16980598971))) (node (node (lf 10773348927598900822020) (lf 1144021519816441908) (lf 1153051255569743942) (lf 10773348927598900822020)) (node (lf 96718788228420168508112928) (lf 7896071247040891846696) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108474425541) (lf 1112516664463523908) (lf 128108474425541) (lf 128108474425541)) (node (lf 70926889590849) (lf 882790194729222170) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1106053) (lf 17249018081) (lf 8781641055673546145818) (lf 1106053)) (node (lf 3154452519) (lf 136352865214584) (lf 8707908158857985982556) (lf 3154452519)) (node (lf 565315) (lf 954865387127341114) (lf 565315) (lf 565315)) (node (lf 57731273482311) (lf 135805658841158) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 17985404932) (lf 3522871) (lf 107763145932836) (lf 17985404932)) (node (lf 131404458762415) (lf 12483657786) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 135799215906830) (lf 16040845519) (lf 16040845519)) (node (lf 15906480301) (lf 8781388844198808289288) (lf 15906480301) (lf 15906480301))) (node (node (lf 828750302635278472) (lf 3260781) (lf 130854501072956) (lf 828750302635278472)) (node (lf 2023575) (lf 963864888458526744) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 84670381948954) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 8191093037137563779086) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191075032088930599054) (lf 16913031292) (lf 1044938474622861372) (lf 8191075032088930599054)) (node (lf 139100905971885) (lf 9298122869240100470812) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338129) (lf 14765416540) (lf 6510338129) (lf 6510338129)) (node (lf 141304224768189) (lf 7231844337501482516506) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1089541) (lf 3178765) (lf 107762877497376) (lf 1089541)) (node (lf 31339370061861) (lf 1117019164512288870) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172895966150788) (lf 963886880033259604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 129750358917200) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1728659) (lf 3227973) (lf 8117414159328276348964) (lf 1728659)) (node (lf 106114751783081) (lf 136351119769646) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 135798813409288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718415) (lf 8117414143935113560072) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214830107) (lf 3449251) (lf 17180917830) (lf 2214830107)) (node (lf 16711622837) (lf 9371657643955939688476) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 1112492472791433248) (lf 139103322218715) (lf 139103322218715)) (node (lf 974951) (lf 7231916388498450808846) (lf 974951) (lf 974951))) (node (node (lf 10625756967207516225564) (lf 1144021518340046878) (lf 990899676335702084) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 864785697058848798) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 1112496871911751728) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513899808129212) (lf 9445471640749164757018) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 8117414157129253093408) (lf 1543626759)) (node (lf 128104984289445) (lf 11544002588) (lf 128104984289445) (lf 128104984289445)) (node (lf 876635) (lf 1035937877941076026) (lf 876635) (lf 876635)) (node (lf 15638241449) (lf 1153057309192093790) (lf 15638241449) (lf 15638241449))) (node (node (lf 810733705035399300) (lf 3244369) (lf 1062939679261327396) (lf 810733705035399300)) (node (lf 1466515) (lf 136352327729216) (lf 1466515) (lf 1466515)) (node (lf 5839052823) (lf 1112477078420455438) (lf 5839052823) (lf 5839052823)) (node (lf 130857723297968) (lf 1152996279988125704) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 121508719730843) (lf 13087473688) (lf 140753058660456) (lf 121508719730843)) (node (lf 1126003273486450842) (lf 1008900885000749084) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298154428528259072156) (lf 806241101328810020) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315186360) (lf 8191237152325639897102) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1008911880453079192) (lf 13423181963) (lf 140746078945350) (lf 1008911880453079192)) (node (lf 70922862583857) (lf 7084360464600666636328) (lf 70922862583857) (lf 70922862583857)) (node (lf 15772442787) (lf 990895284127760444) (lf 15772442787) (lf 15772442787)) (node (lf 9445881521099734106302) (lf 8117360110635189665818) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 92919001325703) (lf 3408175) (lf 1044923081460154400) (lf 92919001325703)) (node (lf 103365905588388) (lf 13423067166) (lf 103365905588388) (lf 103365905588388)) (node (lf 8634058124478226382986) (lf 1144037464077221984) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040943843) (lf 87970057289736) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546503) (lf 3342687) (lf 107763951239216) (lf 10671546503)) (node (lf 516147) (lf 136353804124246) (lf 516147) (lf 516147)) (node (lf 8120967193) (lf 1044933529370951694) (lf 8120967193) (lf 8120967193)) (node (lf 2056419) (lf 9445426598155821203470) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615255) (lf 13087801408) (lf 999895880608383024) (lf 88521357615255)) (node (lf 11658900734477227950108) (lf 7896071240443822080028) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 123710025097375) (lf 1153019921904435236) (lf 123710025097375) (lf 123710025097375)) (node (lf 16846250171) (lf 1071934784022380558) (lf 16846250171) (lf 16846250171))) (node (node (lf 99517413499043) (lf 1135014320964337722) (lf 1062970465587003472) (lf 99517413499043)) (node (lf 106115691323553) (lf 9371810772940340330536) (lf 106115691323553) (lf 106115691323553)) (node (lf 125909316706469) (lf 12013142086) (lf 125909316706469) (lf 125909316706469)) (node (lf 14167680482238421467200) (lf 8707745992987516633114) (lf 14167680482238421467200) (lf 14167680482238421467200))))) (node (node (node (node (lf 1597573) (lf 9482770506747171569856) (lf 90170691190816) (lf 1597573)) (node (lf 11745435815) (lf 1135023667417153620) (lf 11745435815) (lf 11745435815)) (node (lf 1859779) (lf 1008911881190768704) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 120958292295760) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1216014783430647814) (lf 3506491) (lf 122056797306916) (lf 1216014783430647814)) (node (lf 855780697969049742) (lf 14362706006) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184724396580942) (lf 693629112828510216) (lf 184724396580942) (lf 184724396580942)) (node (lf 61030076833839) (lf 9127378952) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 50029859676187) (lf 3211631) (lf 120959433146436) (lf 50029859676187)) (node (lf 3825639465) (lf 1008916277895102488) (lf 3825639465) (lf 3825639465)) (node (lf 53332555816989) (lf 1112510064575086618) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114389) (lf 9445471634152094990350) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 1134990678310223896) (lf 8191345264005464424508) (lf 8191210140077751713934)) (node (lf 9298023808194401697948) (lf 9150593952646429409308) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 16577708126) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719069) (lf 8560009910810986151962) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 303109) (lf 3293453) (lf 122056528871456) (lf 303109)) (node (lf 57727112224777) (lf 1144050654123114616) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504384708614) (lf 1008923975818674262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621353597059760168) (lf 135805658841168) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10537345171) (lf 3162439) (lf 8191237164420267802660) (lf 10537345171)) (node (lf 11879686313) (lf 123157382692916) (lf 11879686313) (lf 11879686313)) (node (lf 7852433477) (lf 135798813491208) (lf 7852433477) (lf 7852433477)) (node (lf 9372022478413690945710) (lf 74772159971336) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6241361947) (lf 3391869) (lf 15838576720) (lf 6241361947)) (node (lf 12416524441) (lf 900812294920142876) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 87966299349024) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 8191147080333092323342) (lf 2023655) (lf 2023655))) (node (node (lf 106113677910173) (lf 109962438205480) (lf 1071964470836330564) (lf 106113677910173)) (node (lf 12953575583) (lf 1144008873956327454) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 98418102501424) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023726687) (lf 10335338522) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9597689991) (lf 3178785) (lf 882793493264105504) (lf 9597689991)) (node (lf 101716705222793) (lf 13423050780) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794253) (lf 963880284305670208) (lf 1794253) (lf 1794253)) (node (lf 16712016041) (lf 5903597689503081414664) (lf 16712016041) (lf 16712016041))) (node (node (lf 954862087519223940) (lf 3211609) (lf 8707854084876131860516) (lf 954862087519223940)) (node (lf 11363716799950966136882) (lf 15034024032) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951382) (lf 12013649934) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958515) (lf 9445723832432693313544) (lf 958515) (lf 958515))) (node (node (lf 14832607389) (lf 13087522846) (lf 882802289357127728) (lf 14832607389)) (node (lf 35738222026781) (lf 7822203199355556839452) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 135800692457508) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615707) (lf 9445615749340171108366) (lf 8389615707) (lf 8389615707))) (node (node (lf 15235063971) (lf 139651064365182) (lf 1071977664975962182) (lf 15235063971)) (node (lf 70922862567457) (lf 9371756729744811786280) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930430971973) (lf 1071960077420576828) (lf 59930430971973) (lf 59930430971973)) (node (lf 2105473) (lf 7231970438291049119770) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261243017) (lf 3211569) (lf 8191345248612301635616) (lf 110512261243017)) (node (lf 1062952877965025444) (lf 136350046027806) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 129757137707204) (lf 8265105231896812109908) (lf 129757137707204) (lf 129757137707204)) (node (lf 1639378441399517284) (lf 8191075019440519381000) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1253401) (lf 3539301) (lf 122057602613296) (lf 1253401)) (node (lf 1564857) (lf 136354475212896) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 806234503587856410) (lf 8255152219) (lf 8255152219)) (node (lf 1859763) (lf 720654010402734094) (lf 1859763) (lf 1859763))) (node (node (lf 88521357582479) (lf 14228676692) (lf 8191345257408394657840) (lf 88521357582479)) (node (lf 103916399665309) (lf 1008916278163537948) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 12617932860) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019261) (lf 8707854072781503954958) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 95119098552453) (lf 1008911878976176192) (lf 1062971565098647632) (lf 95119098552453)) (node (lf 106115557105825) (lf 7896161319033439420456) (lf 106115557105825) (lf 106115557105825)) (node (lf 134705812644005) (lf 120958292295750) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304359002305) (lf 999883785980395546) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 548869) (lf 141304358772929) (lf 1044919782925271066) (lf 548869)) (node (lf 6641602578041397330052) (lf 1144019867797536832) (lf 1153049056546455632) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 9298275998224501112872) (lf 141300197630113) (lf 141300197630113)) (node (lf 134705543946405) (lf 135804584968262) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 900812294652502150) (lf 3424565) (lf 8560289137286418513952) (lf 900812294652502150)) (node (lf 61026184060943) (lf 13423149096) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 8486511197877514797142) (lf 5436465167) (lf 5436465167)) (node (lf 16980484331) (lf 6936714436824497684488) (lf 16980484331) (lf 16980484331))) (node (node (lf 10805780631) (lf 3539303) (lf 107764756545596) (lf 10805780631)) (node (lf 1466535) (lf 138555109113976) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 846761396367941658) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 8781370833098833657870) (lf 8121131109) (lf 8121131109))) (node (node (lf 87421577519247) (lf 15301959780) (lf 8781650074967428808752) (lf 87421577519247)) (node (lf 106115557138605) (lf 8486457122796149047324) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918370892693662) (lf 1466438) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727329235005) (lf 8707908115977032499214) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1204363) (lf 3318163) (lf 738678305187987488) (lf 1204363)) (node (lf 11745419399) (lf 1117015862219309152) (lf 11745419399) (lf 11745419399)) (node (lf 117111747322053) (lf 116561655726164) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 122053777408080) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 927837190347636870) (lf 3375425) (lf 7231916400593078714404) (lf 927837190347636870)) (node (lf 1071961176664227982) (lf 17047060606) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 22549364817) (lf 12013600776) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538449985582) (lf 129751499767816) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10404369013426366930962) (lf 3359091) (lf 140750642741316) (lf 10404369013426366930962)) (node (lf 8120705081) (lf 8265105198911463276568) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 1153006175592538138) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547861) (lf 9530114062) (lf 16443547861) (lf 16443547861))) (node (node (lf 53328528793625) (lf 109964250284060) (lf 107757508804676) (lf 53328528793625)) (node (lf 4362592315) (lf 9298185919634883772444) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313297) (lf 16577822828) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 6936714446720102334490) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221568645) (lf 3260687) (lf 792721500045443104) (lf 13221568645)) (node (lf 97318121824421) (lf 95667712540696) (lf 97318121824421) (lf 97318121824421)) (node (lf 127556839309448) (lf 1035953270164340836) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108608659625) (lf 999920075568562268) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10537345157) (lf 3342663) (lf 999889283538534436) (lf 10537345157)) (node (lf 434227) (lf 123157785346106) (lf 434227) (lf 434227)) (node (lf 14832804037) (lf 1112516660436992008) (lf 14832804037) (lf 14832804037)) (node (lf 16040927409) (lf 1071931485487415304) (lf 16040927409) (lf 16040927409))) (node (node (lf 6241624093) (lf 3408255) (lf 129757136912476) (lf 6241624093)) (node (lf 11585104751532957909018) (lf 9150341751067296202780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510330736797) (lf 999887084515123232) (lf 121510330736797) (lf 121510330736797)) (node (lf 8121032761) (lf 846754799969337358) (lf 8121032761) (lf 8121032761))) (node (node (lf 106113677893785) (lf 1116985075893731368) (lf 8560289157077627813956) (lf 106113677893785)) (node (lf 12819226783) (lf 109962706878504) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652128) (lf 999895880608145456) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358985967) (lf 129752707727386) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 747680011046158471) (lf 3195173) (lf 990879885126320160) (lf 747680011046158471)) (node (lf 8560081976655523119240) (lf 126454307012636) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925327) (lf 9298167925027583557696) (lf 1925327) (lf 1925327)) (node (lf 7449976939) (lf 5903651732698609958920) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838725143) (lf 3277149) (lf 8781650068370359042084) (lf 5838725143)) (node (lf 134702591025317) (lf 17047289982) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167513) (lf 98415820718094) (lf 5839167513) (lf 5839167513)) (node (lf 2007267) (lf 6936669404126758780942) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165839) (lf 11678081070) (lf 8781532981377116962864) (lf 52229017165839)) (node (lf 35738221977629) (lf 7896017197248293535772) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 990882084149420068) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833147) (lf 1062927584633339918) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773132748219717271556) (lf 109964250480692) (lf 1153043558988234822) (lf 10773132748219717271556)) (node (lf 96718788228421268288241696) (lf 9297996775047603634216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 107598678076773038304280612) (lf 107760126132292) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808577) (lf 8707709964190497603610) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 286739) (lf 17249050849) (lf 8191345245313766752282) (lf 286739)) (node (lf 8412526040113556504708) (lf 125357748936804) (lf 8560289170271767347292) (lf 8412526040113556504708)) (node (lf 9445602264933595480224) (lf 864790096044884020) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003056068993060733092) (lf 130849266253875) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 17985404932) (lf 3408183) (lf 8707908125872637149216) (lf 17985404932)) (node (lf 11142328850567594819598) (lf 138549740404776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449862223) (lf 9298276029010826690656) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 8117306057544056471560) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416458905) (lf 3178861) (lf 122058407919676) (lf 12416458905)) (node (lf 2023615) (lf 7084252369413516525592) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 98416626024474) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 738668408912248846) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218043535) (lf 16644137080) (lf 8781532987974186729532) (lf 122606218043535)) (node (lf 139101174472877) (lf 8265105201110486532124) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051153) (lf 974928) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658288700) (lf 6051252716781923729434) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597587) (lf 3211529) (lf 8781388857392947822624) (lf 1597587)) (node (lf 1384489) (lf 1144037459983581280) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 126457260376166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365787996326) (lf 135805256138832) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1812127763) (lf 3547567) (lf 8191147092427720228900) (lf 1812127763)) (node (lf 167130062790702) (lf 123156980039726) (lf 167130062790702) (lf 167130062790702)) (node (lf 14698602707) (lf 882803942382665736) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 792708306576998408) (lf 17114718439) (lf 17114718439))) (node (node (lf 8043618171440365453450) (lf 3375481) (lf 15570108486) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 7822131141761518780444) (lf 12953526453) (lf 12953526453)) (node (lf 12839492372788973043740) (lf 16577200160) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023543) (lf 130851414065166) (lf 2023543) (lf 2023543))) (node (node (lf 53330676293657) (lf 1116979578335592478) (lf 1062957271447289924) (lf 53330676293657)) (node (lf 4228341807) (lf 9372080982320913285148) (lf 4228341807) (lf 4228341807)) (node (lf 6510223393) (lf 17180917811) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513900345131228) (lf 8117306067439661121562) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3195163) (lf 8707655924293503942688) (lf 1105927)) (node (lf 128104447402121) (lf 126454038577176) (lf 128104447402121) (lf 128104447402121)) (node (lf 647235) (lf 7084387492795500675124) (lf 647235) (lf 647235)) (node (lf 136904835915977) (lf 1153042462899437660) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14295441541) (lf 3342667) (lf 990882084149657636) (lf 14295441541)) (node (lf 1482931) (lf 116561118134336) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1153057303420731400) (lf 1761367) (lf 1761367)) (node (lf 17248919729) (lf 1044909887320621064) (lf 17248919729) (lf 17248919729))) (node (node (lf 121506840682651) (lf 3277185) (lf 140752387571806) (lf 121506840682651)) (node (lf 855787295844221082) (lf 864785696924631068) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265136760400524181660) (lf 1153009474127421472) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445854497302812360888) (lf 882783596988366862) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1008894837821505688) (lf 1135014319756378152) (lf 127550328799302) (lf 1008894837821505688)) (node (lf 1581121) (lf 1035922483570327592) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 103358791122995) (lf 15772459235) (lf 15772459235)) (node (lf 140204578824415) (lf 7231916395095520575514) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1188972292462395396) (lf 3408169) (lf 1153009474127577120) (lf 1188972292462395396)) (node (lf 130304007577765) (lf 92369580261406) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 1117010368754810966) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 693629114774667272) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429659287) (lf 3244383) (lf 9445795905419894161444) (lf 14429659287)) (node (lf 16443154597) (lf 139652204838996) (lf 16443154597) (lf 16443154597)) (node (lf 8120967253) (lf 135799216144398) (lf 8120967253) (lf 8120967253)) (node (lf 2023651) (lf 8117261024846317568014) (lf 2023651) (lf 2023651))) (node (node (lf 86441664369572614550798358) (lf 12483387450) (lf 1044931877553094704) (lf 86441664369572614550798358)) (node (lf 11658630518499585720348) (lf 8264979100320919928860) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202833862871) (lf 1112518861339328548) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816747) (lf 999877188910710798) (lf 17114816747) (lf 17114816747))) (node (node (lf 10773348927599102173188) (lf 109964250529850) (lf 1153052355081388102) (lf 10773348927599102173188)) (node (lf 106115691421873) (lf 8265006128515753967656) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425509) (lf 1071964475467087940) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889394241) (lf 8117450182627737239578) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1138821) (lf 17249018049) (lf 9445723842328297963546) (lf 1138821)) (node (lf 6912548903) (lf 138551888011388) (lf 8781695135152958406748) (lf 6912548903)) (node (lf 581699) (lf 1116994973712973882) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 140749501890630) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1171471) (lf 3359035) (lf 11006427172) (lf 1171471)) (node (lf 131403519221903) (lf 12886310976) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 2023475) (lf 14966972559) (lf 14966972559)) (node (lf 9298226494919463764140) (lf 96766150443016) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269787) (lf 3309933) (lf 140750105870396) (lf 1269787)) (node (lf 9076653869361316282518) (lf 1116987275789402136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9224371956933029675162) (lf 135800021450778) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 8560027918612425900046) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843104918) (lf 17046790270) (lf 1062952873400778812) (lf 8191210140627843104918)) (node (lf 139100905971869) (lf 9371909845535072895004) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838175) (lf 16577691740) (lf 8657838175) (lf 8657838175)) (node (lf 139105067180253) (lf 720660607472500762) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 73733) (lf 3195149) (lf 10737991712) (lf 73733)) (node (lf 26940786647049) (lf 1135033563021803622) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736550504854511682) (lf 1035944474071318612) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273498665) (lf 135805524607056) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 3260741) (lf 882795691616272420) (lf 10403111059)) (node (lf 11879702697) (lf 102266661453876) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 74772159815688) (lf 1744981) (lf 1744981)) (node (lf 17114718383) (lf 882780298453483528) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537319477275) (lf 3187075) (lf 14764703824) (lf 33537319477275)) (node (lf 12953526441) (lf 6641584557038233780252) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 882803943993278496) (lf 139103053766869) (lf 139103053766869)) (node (lf 974935) (lf 792711604440793102) (lf 974935) (lf 974935))) (node (node (lf 10625756967207516225560) (lf 837761894164414504) (lf 999906875724660804) (lf 10625756967207516225560)) (node (lf 8523341855) (lf 954857689606422558) (lf 8523341855) (lf 8523341855)) (node (lf 123710025212065) (lf 98418102419504) (lf 123710025212065) (lf 123710025212065)) (node (lf 9335178535360133824700) (lf 96767358402586) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 8560136014899087638560) (lf 2617368583)) (node (lf 101716168319113) (lf 95667980976156) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246157188972610) (lf 8486457139288823463994) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136904835899593) (lf 1071984266676387944) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 954848893111255172) (lf 3260753) (lf 1071946878650286116) (lf 954848893111255172)) (node (lf 1482805) (lf 138551351017536) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 738668407637180430) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753462198448) (lf 8191345235418162102280) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 12684894365) (lf 10470121500) (lf 130857722298476) (lf 12684894365)) (node (lf 1126004372998078618) (lf 1035922482765021212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976408625308) (lf 846775147242684452) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056315) (lf 8560172033800502018062) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453062808) (lf 117659288035414) (lf 999920069864292422) (lf 1008911880453062808)) (node (lf 35738222010417) (lf 8264952085320225423400) (lf 35738222010417) (lf 35738222010417)) (node (lf 8634112179769926238370) (lf 1112510066856788028) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099733975230) (lf 8191147086930162090010) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110511187370119) (lf 3440943) (lf 1062937480238071840) (lf 110511187370119)) (node (lf 129754184655012) (lf 116558836432926) (lf 129754184655012) (lf 129754184655012)) (node (lf 14832738501) (lf 1035953272043389028) (lf 14832738501) (lf 14832738501)) (node (lf 16846282987) (lf 6493974564656153624584) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3514795) (lf 11811733552) (lf 14429708439)) (node (lf 417815) (lf 139652339056726) (lf 417815) (lf 417815)) (node (lf 1549291054145634328) (lf 1071955127135223822) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056403) (lf 87970459942926) (lf 2056403) (lf 2056403))) (node (node (lf 88521357615247) (lf 1638539) (lf 1044931877553176624) (lf 88521357615247)) (node (lf 11658900736126696718364) (lf 8265006121918684200988) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140202833862815) (lf 11811577904) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 1152999578523009038) (lf 16846119099) (lf 16846119099))) (node (node (lf 125905692565667) (lf 1144021520219095098) (lf 1071977664975962192) (lf 125905692565667)) (node (lf 141300197744817) (lf 1026930677478359080) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132933) (lf 7986610246) (lf 130307766132933) (lf 130307766132933)) (node (lf 14167680482238152835136) (lf 8781532969282489057306) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 6493992592248802672672) (lf 1138823)) (node (lf 11342766215) (lf 1117010364661170262) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 1035933478955040832) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 120954265763920) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1216014783430770703) (lf 3522875) (lf 127554355527716) (lf 1216014783430770703)) (node (lf 1071961176731410598) (lf 15033794656) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 806229004821676040) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324271) (lf 9127460872) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 50031738724379) (lf 3285391) (lf 122058944790596) (lf 50031738724379)) (node (lf 3825639449) (lf 1117002668952191000) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605853) (lf 999883785980239898) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114357) (lf 96766553096206) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 1135014318682636312) (lf 8560280145480326545468) (lf 1318945)) (node (lf 9298023808194401632412) (lf 9298167905236374257692) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 15570108467) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719037) (lf 8707583863400931000346) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 565253) (lf 3326221) (lf 127554087092256) (lf 565253)) (node (lf 57727649128457) (lf 1144050657881211000) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217821735768159698950) (lf 1117010366875762774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598311464) (lf 140746078945331) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 12147957907) (lf 3211591) (lf 8781532974780047196196) (lf 12147957907)) (node (lf 12953460909) (lf 138550545711156) (lf 12953460909) (lf 12953460909)) (node (lf 121510330785989) (lf 990866690986631176) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040960233) (lf 990866690986786824) (lf 16040960233) (lf 16040960233))) (node (node (lf 51131384569883) (lf 3416479) (lf 15972810832) (lf 51131384569883)) (node (lf 16711622825) (lf 7822176177757792567324) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 98417028759584) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 8560081961807954444302) (lf 2023639) (lf 2023639))) (node (node (lf 123705863954589) (lf 109964250382376) (lf 1153029265336959044) (lf 123705863954589)) (node (lf 17114341567) (lf 9150539910550412492830) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095008) (lf 135801497845808) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711704186634747998) (lf 10335420442) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 10134560903) (lf 3211553) (lf 8117450185926272122912) (lf 10134560903)) (node (lf 128104984289417) (lf 116558702215196) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925325) (lf 1008916280579457088) (lf 1925325) (lf 1925325)) (node (lf 15638012073) (lf 6051171642093026263048) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087519273092) (lf 3277145) (lf 8781641061171104284708) (lf 954862087519273092)) (node (lf 11363716797751741530148) (lf 15302459492) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135254360342678) (lf 1112485874513608718) (lf 135254360342678) (lf 135254360342678)) (node (lf 1007667) (lf 8707908112678497615880) (lf 1007667) (lf 1007667))) (node (node (lf 990895282853224602) (lf 11275427880) (lf 8117450194722365145136) (lf 990895282853224602)) (node (lf 68723839311931) (lf 8264925057125391384604) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 90165322604580) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615675) (lf 78070694854670) (lf 8389615675) (lf 8389615675))) (node (node (lf 15235080355) (lf 878307492130979886) (lf 1153042459476590662) (lf 15235080355)) (node (lf 35737953509409) (lf 7084387486198430908456) (lf 35737953509409) (lf 35737953509409)) (node (lf 59930430971941) (lf 107764152582212) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841401) (lf 846761397039104026) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 756688309476966532) (lf 3309873) (lf 8560280130087163756576) (lf 756688309476966532)) (node (lf 1433647) (lf 138549069316126) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9150548947436481200212) (lf 1695823) (lf 1695823)) (node (lf 200118431989860) (lf 8560009900915381501960) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 1677910025) (lf 3359079) (lf 127555160834096) (lf 1677910025)) (node (lf 1515687) (lf 138553498501216) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 10335182874) (lf 6241869851) (lf 6241869851)) (node (lf 1728691) (lf 720654011073822734) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326807) (lf 14362435670) (lf 8560280138883256778800) (lf 122606352326807)) (node (lf 139100906021045) (lf 1026930676673052700) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 16577429564) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492573) (lf 8781641049076476379150) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229469349) (lf 1008913531800387648) (lf 1071978764487606352) (lf 125906229469349)) (node (lf 141300197728433) (lf 8265096200508301541416) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108474179749) (lf 120954265763910) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249067257) (lf 1062934181703106586) (lf 17249067257) (lf 17249067257)))))))
set_option maxRecDepth 524288 in
private def p36906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c04681a712b60ef40c980f709d625fa987c1ab0ef64c26238846112ae154c98652ff8356260c3bd847108c215344bd85210b5e45ca96ec1ab033e260c4b987ef0afa4b740d781ad12a64c244ab41aba5fe06ac4b952ff88e24c3c0cf92ff08220efc18791050ef611849898133261a15542648751131e1f7c4cb5313a61e067c20785c702ba255a97fd30f220a0cec19c92ff1e7a263c4a987df132e15bc988c4ed12fd4bfe97f895aa61f06ac40d8972a61b0234985c13502863f521a2c2c902360d12981c2c906894bfe0d5819f011a022c0ca857125fe25fc4b983bd1032064c4c780eb09da254a97fc19f03560c944b952ed811a022c1f2c30105fa064a192c08d01164bb20d5c19f035644143f18325258a265a192d30312b506ae3ee930325fe067c046808b12b64b140ca8559132e1ccc3ac930b075a1f0c4a9894303560c944a28957114e057c1ac83e4a617265c3ac8733011a067c04581950ab203ac0c983a5078625bc98487c305920d7c4ab8947127e226409a8344a613023404580eb03260e940ca8559132e4bc439987590f864c1e4539305928a250a981d2ff079e067c046816107564c0c3ee81a52596057c1ac80c9019625ac4bd831b0e2e0b7495083e4a6074bfc0cf85c6a5ff4bfc98185b5220a06943f187ed132e263c39d8bff0cb625da981d2ff2603256c79ec08d01164c047eb81631e794c06046808b02ca059c77252ff833e023404592c5032a16d488287e3132d4bf639c833f0e9d4bee280816b02454be61868410a5ef072420752f5a5be0242979c08f0006048a978c08d011603ac064819312d60f0c1de896f243e25ca459c93911654bbe45e890ea5db0ef4208830103254bae9158834a5d31054970c03f25c2023a938c66124e14b9e07b92e58956137a971c41501224b8621192df907e229445d4b25918224b442248ad915a22bc4a0457d833e02340158029002e007c234808b25ba06542be83cb03262c944c181af12a54b764ad81a9130506964ad81a512a5221e49a8886912f251444b499d945606bc4ce52db878e0a7296cc5452597255c965895aa5a719349694e67827a399a91dc76724764b3296bc33104d14b564b9898f0fce265a969c2210c594b3e1dd92cea5a34acc16e529b8e720cfc94d52cf843a0ad414e52bb8e7219643a752b58e424ad2600c337077e0b042054a2f945e300291dc6c30f5d21b612082f9247621b293ac2f924ea2162517d2bb145d4b0e1e292c291171a3c13d48299052222a16ec2c705b94b3639d87670fa54b2e0d08972a53315140e4808d2531190e39e864325454b2634587b4a58f2514497492593261fb44b94871924a21c2962c08d011615dc0ca52c3811a4b06168877306ad4afe15f82790052005c15f868f041a09d2517ca070fe228ba95ec8ab126724d449952bb8fca1f9c4fe52b98ece1ec295bc68f04194ad634587b0a5672214498419981d60f2c0c94195832a0c340cc52b183664abe41b893910bd4ab6390868b0c121bd43d752ab8e4a1eca954c82911594a9e808813520fd4a962e68608920b249448249278e721c7c19a874e905720ac49386e0a547173431652a19152221649f8884a53f1dcc3eb488d9056223417c529d84521acc317529b8e321d3a94cc39102bd4a5e37c8316947b03ec18b4a39859e0bc2501ca39147a1f8c50152958ebe0d0e164834291ff23fc4a2886c85471d9c3ea42a185420c2c1515293962e13bc589529183b608b2947c50b02551ee616883510dda0c5a3dac7b90dca1ed259dcb3b17aa0d845ef4bfd864e0c845ea4bed8e721c6c59449c78dea182a4e1c2d1069d270639c928e87d7270c4e384ef13810ea61d483eb05f248ec4534beb8e722ff2308c73d044a174c315460d97e22fb42728bea882718343738610881f104c17e840ea51f0cfc38e8752a51b0564263854ea5171c9c3045289983a1f9c6225287900e0efc3eb5285867a09a2941c33903820452484c8b90c7a209e4138908a5034984931927f922622d649688b4a4fb0cdc134927b8616102a93cc33b0ea92376459893911b949de43b9275926a2242939c73924e30cfc3aa4c01947a289c3f48a0296571b9437b84cc84d70884317426784ce0bfc1354b29867e1d4a592c0eb01d21604238803296472c8c5928b2909c62caa5ffc3410ea92ff61a08752964f2c9c60084e517fd2c9e27484ef17f92c8e5908b2709ca2c8a590c4e909de2c82937c08b014d49b638d874ca4d700f4934c09124cf0ab4932c837127221f2931c4150bba00ec2124825812220e441288b5084949862ee867ea4bf20ec92ec91f11cd496e20a85e50849496620a85e50082109292bc039047a01ba92ac66f08e9494e08680d4a4a322e4435c8f310d5493e2868700a49b0164925c287013949262888474a44f00f49138090a48f010411b924580a601ba921c7190ea1490602082390bc207aa91fc25f010548f60418081067a099245ec9371179220e17c888324772514446523984a6020a91bc059013948d612d8082a467185c6175231906a48be49b8840a45b042c18b522b926e2132914c91711e620f2913c1eb107221a64968868818f1484387878e817b02f40638032a44b1cf4110831686a70f143b98352a4471264055522181de137290fc31b06b60f9290ec5c90c3d07f60f881fd0065) (ReplayFast.packedGroup 6 0x4cf41ec8911127221f4157827f269e3b049abc05d24dd4d3e991848326c54cee08181b090c7247c4315323a67637440b0818d206e0f649a7813726454d3e045847f08a63ffc736868100ba2444053893904fe4cfe43e82aea647114c99f83d92645238e49c88e2a67f1a04898533b80d2022c154847f267624e443e935120d60f640a082af0562024c13f822f046e20f405390c911e6005401188a326994c8e488893910be466e2d781b49ba3121c242848308fe114c228934f1ba23da47b38f631ed63d1c9ad87cb0d023d8448a891f11ce466c77e85b90b0a1444775813f0b4214b28cdc45126ad3746242934f090611fc229808b2646464c8cd91972332374499f868126b624548c8891f11ce4d9482985b926d14d96241919308a216a4296813302724d0c7ef5323811612149a7848308fe4c8c9a393651d823b1c65a8ec90b721f2c9b4c5850b061434052806309bd4d9e39f84dea6cb4d448985363a6a2478a991d34f26454d86469935f8b5e129a9abc5a926ad4d262828584a647022c23f932307b24d2449c887d055e09fc054535d9d823b1c764935b8a0a1f2c9ad53238906121423f845320de41a483693230f96419c282935b8b6a16129acc5b3094d4d5e0a2852ca6ab02349a9c0b3251d4d1e0459346a69f114c9a78681122224e4469934aa6a300dc999534f890e3d9c8cb83db0116465c154847f269224e443e82af056209fc11780ab00420054011805d1d8a00dc11b8091219220f447988a3269a04cc0a3813b23b64a3c7ff534d86ee0b5c13c8206a69716b42535349811611fc99d934780ba02929a2c14101254d0e059851102554d0641f88a511b6129a2a2c54515ad4cfe8cd87cb23314cf6229868123c54cee41b891108a61a047629339806e024299bc4a705624cd696588d8a667114c96e53318e7e1cec2c4532f889e162c2a9855123ae12dc970532d88ba1164995c73f0e7615fa994c3070dfa18aa993c257010924264848424a643056c0eb51d78b42475c24093210b5a46ca990d1d7090211dc2d691dea4eb00dc03751d7a3ae4c8493a5325815a035a991d31520d54c862d0847709021214243858b08ba11648ee8f610f9616140c185af20cd214648f8850a4eb121c79191d7090a162c22e8459264216143e5912481cb049409380e524ea05c2990d1d7030616bc81a531f8f96161298ec04701091e7e3ca879f0e014c6e14e86bca63308e493552f3921e245c49b88f3109a20f497952dda61a02428ebd1d725b94c5e13682c2a62b1e240a393138d024c469148092880b0fe42028316a61f0b541698032a61b48a43405309846e079a980c5a10b5e41f28ebc47723ad4bfe2d08f78a3af120424185a123ad4bc601b823f24d14bb63bd8680a5bb120c88f52d98d6e2072965c8f310fd4b1e0c18580a58b236c474849f08a214aa954d2a1255216542d09212a5534a848fc858d24014a862cb85ad0b4647c294fc2610222021294cc04b08ee131c217527182fa060418b5243842e4872825c5a9094d3cf647989168b0f013421945838b0e11942c14a418ee21cec401856d0fa51aae35a86ab08e9281e07984dc8faf1cec1e2929e87071cec3eb434f87061db43d842f185a20dec178834f009207d40598032940b0cfc134495b85a2256a501ca03148228143ef8a0694831f9c3f68a409083210449b882c945f04f48254a2b86020bf40ce4925924a263a4fec5b70aa5274602889b3812220dc49c882f00d9233e4678456936322cc46949af807e268e048899d893e265e41f88a511b525ae19a80d492b70f0c1a74953877e102a3a8c7390ea1253639c92709287024441c806f0ffb24b44184755931e1fac4c143918e720cec32d8754864b1ce43aa41ab93460d944e841998356264c1928199033e0e443fe840e864b250c0cc819f12a60c943fec94d0332067c3fe880b2601254e984894d8356264c4a18199033e204c192c32512b5250e0cc81ab033e005c0138f3d1286255c0d1930d1326260c2da853d081e0e2c06e49439e7a06640d58943033e202c4c983910ffa103a4a1c19903564a644c9480b88e211a42c292dd0afd06660d5819913250e169638942835f210c0d2c939122106660cc819f034a4bb41c2880b033e02340458471032a11a42bf80f703260f0c1d28559130625cc4cb896f035a06bc399876312ae254c3e1894d25524bc2405c7dd075628ba1c2c1ab13260e140d2808d033e022c0ca857125da06644b591051016263c988895292d71f7496a83ab8e72490a1c2c199132e06940cf808d011603ac0c983c312de1d8c39981ab13260e9418781950ab20e1488287c30b6a250c986894512ae229c97843858fba4c3c96a41a583320e144b99105035611c423483ab1e7a16244cb87e70e7e06944c7930f13250eae4d989b10fce26bc39c930f03490e160cc847108d24bfc4b981a50fba06ac0cf808d2602256c96589930b6a0eac0af83851016032c064835912de263c4bd896b064e1c2490f857da5420b720ccc1ab033e0234045857d0ff6200c5028a2b035226740cc89b08afb067c2be92c50356264c0cf92d90b8d15f688285b10afa27f2987c34124854bfe2c29300a5bb023404583bd01ee064a4bfc3bf100a10420d5c1ab13064b7497f897f12a54bfe98780cb25fd4c060cf808d01160654980497f8116)) (q (ReplayFast.packedGroup 6 0x245c479883d1e9e120423f935b02c206349a28f9902764da27a7c48b09024d1483c4efd8bb219fa21ec77b0842122c2468489090211fc21e8f4f19de3dbc7ba85051df93d3e210843d0ef6122c244848108a63d3c8ff907302824d1441e88f3122e19fc2ec86c523f64c8c2ef91b721a2106499d4f4f88fe14142a9854d1e9e12dc099847f08a2113c83c83d9268a20f441f883511e6229449b887f11762134157827f015205840c6900b0246131c0018423237910f6245848d090211dc21e8f751dfe3d440a093230d8a3dc221ec4770912120423f844f087a46dc839803f07b20504048883d106e23cc49c887f10be0abc13f80a902c206c40da84f125c110f623b845d0916120423f913f0f964d6c2bf8161031a1b14267848108a61144227926120ba3fb48dc83d902824d1499e883d107e20d433f88f3114a24dc43f88c7109a0ac40918637001210f2930c453007e024441e88f3122e498489d5397807e177441253958b4a14aa9c9c7cf0e014e3e0b28599020606ca9c6c4510976129c295938391c6234a9b8c9111272234a825c83f114a236c82552e7896e15527a7d35b031e3d3a210c421221120c601f9341012101ce23b92e680e324b44188073000201c29aec4bb25d14d3e1868408a67701242638434a5cf1064973854ca65f131425f8dd0a5e71064979528381d64a0a991c453007e49849148094a5e7012c21a52e7898a12fc80052e58e7e4b9a8d8c21d053d414e168835093fb14144fe4865914a2192800cdd108e93d3e28285b50f9615342bf8ec78e7e4b926e8c6770cea1c02210c453084244ac98a91308a8f060c9be40a9811602a22a1c3d9036910866e884210a863b1c894877b089e120c8f1878123ce16ec2a3850b269e05642ab84b7098e4b848d545478ef6151a763c77b0a0a16dc2a3c1590aa5150e210845d08ee150c8948dd10ef6120c8f191ab0f0200fc04891e7107e229445d85bb089e108c25b81590aa1150e21091290b6e1174230847f090e12142a18f6723d6060c05486b70b09150e242848708ee11746e8847f08a611443c085471ed23dac7a7937d02c205ec775813b25e6150a2a3c5b7265a1174230847f03064d1c05280a90b0a160403280630792151c0999323039d383e00a80231c25151e23f84850ab237443c0818326ba11841548453012620f4479891710fe19fc2ec8547055e0ac413f822f046e02ac00a80231c263b1c9ad90cc8a8f114c049883d11e6245c33f85d9106e24e44178835126e213441f88a511b611fc2db845d030637443c0932d0ab211dc230877b05520f5c1af83d11c1e02ac00a8023009e0194031854726b64dec70b91b3062e49842f291e9219a0964709c2790415151e01b8547046601ba707c093106a24dc426883f114a236c41e88f310fe060c2ac847f04fe0ab4119854726b644d22a3c485090e11740cf84511c1e384c0729001094e053c997442188fe10842a39065239a4d140a083d9092220f441b8f5f11e624e443f885f055e09fc937805d26e23af22a3c47f090e120c8348f6307b2022c9a28141107a20dc479893910fe217c157827f24de02a402e816126763b02210d129090e10842a38f669f2f05840da4421890e121428284211ba21dec23f87810a8e33a47b48f6b0b6a3bf69ad87cb0a9a4b9c2bf4547890e151c23f808b206e0f649a2883d106e23cc49c887f10be0abc13f9053015110866e8845308ee1084243849323a241948d38f9723a5108623b84611ba2114c21093871dfa474483291a71f2f1e049a291d5107a23cc48b92610d8a473a77ecdd108a6120c7b191e323564e0c3c08ec123ce4a0436291e0884311dc23082a908fe114c2a384211bf2474483291a71ebe024c1ec883d11e6245c43f867f055e0ac42ec85e504fe08bc86180a9014e06440c78015004601949c7820c8843151c21091308a8f3e5c0a08efc8843108481b82a907b2296c207881b0b5e298a210cdd10f02121423b845308423d3c7b48f6b012620f447989170a8749843628f648843150c9968547090a11dc23082a908fe40dc1ec91b1271a05840c8818f262210840538021002a01949c780db01fa06c442f9391927220dc049538f859e0c5c19782e504fa2a5a210c4530cfe0aa413f82af04f221f454f8a9b1272475c210883701294e369ad840f271709e454b51b188fe114c70891b1012620f4479891710fe19fc15782b10bb2179413f822f219602a40538191031e00540118065271308341728316a707120c834814100ba11fc241938320d14e1e9c291d3091e47329c2c485090647929c1c3d9012620f441b88f3127221fc42f82af04fe414c05552b98a0a4d6c95c8584a70305642a7537f81fa035a9bec5b9263d4dee3e88584a6f31b9c37a87b6a6ef16dc946c47725194dd63b68350a6e710743804ec79d8e08dc86553718b32040c0dc536f867210229b6c5910a594dae26380d6a6d31144979536582220c5a6e8cdd122514d8e0868080a69f04ec7fe5323821e0c5c37f84dea33712dc2975197831a4d4a7cbc08b232e06340a0813b1f2d465e0998141028e04ec83393531f2d228648f88a0a327229441f4dd19ba2121c792505382c2466a6e8cdd10906414c0c1912ca0a737440b0848308a64c8c8c9919720a606343408fdf267b114409a92f2a647120c23f932320d2) (q (ReplayFast.packedGroup 6 0x20ce4528832a67b1d14638533b811e20fe41f88a511b61282044c25f010f021c00a8088a6471e24296531f80a649d2989c1030b4a06e293bc0530ead096612c8316842309e4104c21100360822053c08b00ca0a640535261830e0c5a923c5070e01465e01f8824a0ab4e1c244848b23fd3e6e0af8a549f33098418b4f93828204ec7cc489585f222bc44a484f9272213a7a7c4c10e012cb60458511031a2cb271dce3b026a050c7f04e3ba0aa04f47c94e35905e20de49c88369bab37546eb83169c270f8c88b4e0f883611d25dac419009a10c21d7c037075d239e046934286a70b441a948b791ce247c45b4b7589e214ba596c12b00420292586c13b028e403a494c17726a5245e3b8838292231e243404903a4ca0aba47bc05d1103010c03f487fa6ea154a426c3d927151efe41b8939105e1d5e081806c89bf05040a3813b1f35113e37a86770c5a1af2210cad915a61f9456a428f8b5614b20d3c3d9055d02be2108481221610842468481015e3c9a072c935120502be05784210912120407281832271039621080af09be022c244848108fe4d1c0728133034e0a3c09d93531cdd069e0d3814723e1069e099813b028e069a147c13301160a3c09d935320090a3e045875708fe4d6c227828e8eaf04cc09d93532011113e3c0935087af229444043d185ca081a147c13302763d3a072c47f015e4d1c210848109be122422980e51d9a3b4414793151d950a3e23f934708a64d6c76a87812625039621080af01ca0f5c24084df01160aa423f828f23ea024c41e88f310fe228c15782b104fe08bc11b80ab21aa0054011934d0f060f42147c421015e03941eb935109020a3a1ebc48109be12241eb91fd26a2024c3c0883d240223cc43f82b1047e1b148fd43d78902137c04582a908fe113c2db850526b64cc41eb8e33006e024c41e883f11e6229443f88a311760abc158827f045e08dc05590d5002a008c9a6877b00e646ec21285d91c250f5e9a880530902022c154847f089e1dec3c08e41006e024c039883d106e46fc479893910fe20bc412806f055e491c2ec822f04fe436470780aa81cb11fc05793470842120426f808b08a603941eb8ecb262a3b421ebc421015e022c26f848108fe4d1c07283db07a24d4489e43d189020f5c3c4920b006e024c41b86c512720f4490143d7890247e401b8093106e1b1449c91f307a320bc1d740e587b61224240847f01ca3b349ad8ed481cb0f441eb83db079e122424080e523fa48049a880370b76024c1af8835106e24dc49c884d105e1d5c802814f26a51d5e24084891c4e388c029819f091a11443ab40e580a60f441eb83db033e1234244848108fe114422785b70a0a4d6c998920b1c8638fc7209351006e024c3bd835f107e20d441b8073114a24dc49c91bf11762134417842300de12dc119855101ca053c80644df8116122c244848108a648248ff8183262a47dc26f8133027638d226fc4530902122c904847f091247fc0c193471da600dc048883d11e6245c33f85d9106e24e44178835126e213443f9351262a47dc04582a909be0abc158827f045e08dc0558e0f21ad137e244848b090247fc2db80531c7238ec0cf848d08a20f3c1eb835f07a2137c3abc0e5046601ac07e815903a1137e805814f1c690ebe11f9244815f108424080af22150d4649486e0851f1e2489b41a7a686400a0b9c023041502be1d784210912120422980af23e24c548fe40af875e1084246848108a602bc7b693151ee502be2108481091a0ebc5ba83d9091611fc147842109020ebc2468b750916114c0b98161031a02bc3c49276815f387c70d80af200505ce210848109160ebc2468b75232e022c0a083d909120aa423f80a9053609e40d38173081e1ed461187810f1247e20b9c7dd0f9605cc40d8b4e82e7057c08b851101664cc42c4813105a20d4437b875709be03841808409176a30941db87330f7e05cc4a5885b91ee216a0d3c2a90902122c5ba919708fe02a413c829b02820f640d3815f0a224c7c48841a7969e2cb45aa8409034e0ce4586519788a64c548fb4b7588a641dc98a90708a8b13b45ba43af884215141d74f4fa6a6403271ad353201515162c5848d09020aa48cb85b5081e38d47b98eff1eee05041ec8a5b0f02151271ac58b232e16d4240847f1e9e0f640a08e352689465e2468489090211fc7b7907302820f649308e35907a20dc479893910fe217c15781b504fe38c60b080a8875f10841d7848d0902114c71a8e311ee63bfc9918f769c6b12242408453240247f43c0930d24c138c6245848d090211fc2828f4f07b22444147ce311c6a4d1441e88f310fe0abc13f828f01512446245848d0902114c4888161031a465c991c78124ef1a0448b88f3107a4d128cbce431c7e02bc806491187b2122c240847f08a602a42c2827f232e1e04340891112724cfa8cbc6b724193d3e045845320ee41ec3c08681122e23cc41e8093026604ec8cb8f98887b10642209298875f1084245848d0912120423f843d1c6247f471a8f73241241dc9ad828f82c2063480480af826e0f642289345107a20d441b88f3126e24e443f884d10be0abc1588123024a06c410a83af015e0ca417c9277051d10f6229843d0d02245c479883d0842123424092611e9e4d1477f5261891212049a290729e9f1084229843d0d02) (ReplayFast.packedGroup 6 0x51d633986710e0151ce06a80d70e5628e2a38c10d27a1507e023860504de094c1058023283d239646088e4a8df134c21c546da326233aa35c515279951a62fb93c8a8cf224c4765465883211e423a54238916508aa31c491272d2ed623c8bb4a8971244a255461866a1d42a2fc0b5096951761338a86a89b00b41054bb58c0a2ed206fc237289a4c7a06cc0df00320362a2dc23728b34ce471a9274a76b00dc11e9425276a49d2344c4790be2180421592470aaa1a2423a54578a261c02a2ace350121514e48088fb0bcd383e3d38797248e383c380545182ee4fc2a27c3c1123d0ebe1d7944d9c6a4ce2a25c16b0135512630293c8a88f13ac295544589a62b6a0ddc05d037606040be9443a48601faa20d391108550fe0268605086950f69188094a8770f143b987daa87317343155437920a0be2a1ac0a500c60c5a9fcc49327f150ce11f806f276a108aa18c6cd088550be27f8126a45b044c916540189f65002a16d193011d50ae21c9429a84e108aa11c5e12845509e45e88b0a84b17842125423884a185c4589421917a10eaa0fc10d00fd50762b3941b91e2230aa0cc4790c021a5c3918434a82f22fc41b808e9297216c4a587c2a82b1c8c3d95413917a20b2a08c25b00fd503e3e5857ea81b03c407a8032a81748bc04d540990a2211c04d5407896e108aa02c77f0d09500e0108080a80316342955249892a49229ffc77f0d014ff641688bd08714fee9c5807ea7f3014492553f7827a024a9ddc1dd27754fd6010802327160b94106842b01b54fce1a88900a7e3052c9e653ef8dee4d9a21fc6bd0b06184c267843ea7db0a4c82953eb807e4fa625d8422a7cf076c01953e589861c029f1c68127c3115429653df82964e129eec5f50c0e1c029edc51112794f6622084328217042c9214011a45613fc091801111214f5e30b843aa7ab248446253d1808a4f429e9c05100d94f46129807ea79f227c1a153cd816604aa9cec3f527394f2e01b808e9103043444053c988ee012c2638434a78f0a5c93753c5807e108a9e1c4d324754f06028809aa77f0a5c05453bd820e043c18b53bb8bde188c2eb53b9852e4ece24c80a8a72f014404e538d915a1e3a9c2c0b301ad4df6312822ca6f70244000809ca6eb1dcc1e29052a6b70a1c91b52fb82d64bec004809aa57300b406a529f8cce0a1c3535243849a097418b523b80b210e290fc051106a48bc04e521d88ee4ca282ac90112161e3a436c03710d921fe168887e921310544844b2d892a4ae2227c6ed089d2c862d0938c92a31204250494f882a4e5a4a2c7fb2475209620a8824927f010c94f493d892a4df22a3c4990a8d24e624a937a926f1cd4921493589ea2c82496c7352439188639a86208c3f1cd430f4423882a108a212c41508490d1e16483468e931cc43a447c38e661f0a3e2c7330f891f0639987c0887f105c21f4437882e10da21dc41708750b6616382d885b70b1c16d42df858e0b7a21cc417087124ae1d3921e9253052c494491f85a24dd248dc8af20a9243624b8b2c915f12049c248a5892a4d6a44fc8af113d21ce457887290a722bc429488f926a223a425c8a51095224e49c8892802724e400948679272219a1a8c93f06a1242e49f893c91f724fc47d4899927e226242ac94510a923ce4798950914723cc45148eb923e253a46fc91f11bd208e4968822918324b44604891926e224240fc937103d233649b891a919724dc47546e192561b82336c90d0cd92326485866c88af233422b48939196115a448c8c908ad0be644982f8911f224417c4821911e0be2009c8210025208e4118012903f207c0095237891a48da994c04708610e4640b8390a5a71cf49694a078962281a151c73b05454aee19f92ba8b0f10642c3529d8e7a4a72951c73d254530064028c00a50f1cec943528f811a4a3a5fec32b17f92ffe39c8bfea4db1ce493652798e7249e2594c739165109ae39e826a825b02340964129811a04a2097c08d025d04c604681308147022c05152238116488a055c08b01551f4e39d87d286af0b441ab435585a20d523edc73b0fb51f5639d87d48257023409544b5883612d23a9c7390ea51d3e39c874e8e9b1ce43a6442f883210ba3ecc73b0fb118b639e862c8c631cf431846298e7a18a2315c73d0c5518be39e862e8baf10742eb4435883210d2219c419086510c620c843083c30b4c0f040a581160292910c73f2441136e39f84da89bb1cfc26e44e18e7e13825f6c4192765029e24c80a68de71bcc99446598cb22fb29dbc4b70a9d23c648f88f0a76b22cc41753b3809a11dc26286070869491e2849246a76305d418b53a1821a23dc12e824d24e24e840e64929811624a29d7c4d308ae10e44658939117d4eb622c84650a9d4eae0458177251e074c01080b707ea100c05193a985220c5a490c8f312414e9e2f685fb0e014e9623b93a38832112c218529988324a62963c4970a0a16dc96353a1a4e2022c1fa82b5062e018c051539f82b204340eb5353821a4d4a9cec40327154e6e024820a904b00fc2f28824a73320bc421806d013603f40b081cea717017c9c5529988964a629c5c061062d4d4e9a980d6a70f199c353486da4ea01b4194886ca6d3125428285b70b014d4e010807e91ff23fc1205351884a4d3693f867ea687139c036533b807e4cea99fc4192531)))) (q (q (ReplayFast.packedGroup 6 0x578624184a4abbf121c25055dd93621282a80c70b2a01576e4148940abb3225c49d52e3807e4b8aa9bc4871e6d50ce028806e991304ec0494c838092035263fc0b101a931f601d943296470abc05792cb2a6d193e3278752926b2c8c49a8c7d09d6139c6414c7d98fe13c4644493589e624d42768c7c8c8b191495155d7a7160212aeac8350121574e33384851121553eaa784a2aba305842c055cf827a13fc09155cda4be14aaae5c4fb0906224aae4c839106e22d44698423093e12dc2c585508aaf016421d45518aa211742ab55c78b42127aae2c135012556b641b922f2b5a023aae1c0f501d60202ae0c03f2ad515a63de8568a61b4c3404a55bf829e4a3aadec499268d56ee24484d329d122de21188b70a5556e63de8ba0ab6f043402183f507fa100ca39938b0162510aadac18729e156ce08895b185c60352ad7c83d10920244ad6c001013556ae0298438ab53168425d849f2b4f26c421155a5827a568e01f808eab434e0c251535789324d5aacfc2070416194449347d38fb21f4c17e86e50ea156763308b288c571acc114862aab37144409652878ade4a1c37b92208ed700cc9878223062d1da63b4876b08e95666346865308521822acbc0150046083aacac29b030202a2ac9c41908ee11d24e0c659138210caa9ac03d0bbe54d28cbc415232d56463b19302ab1f1c3c293878e8f831d643e0558d8fc6562e1d683e698f71abc3ec4c798d561f525fdcc7917f62fe431a8bf698f331e431d863918ed31e663d863718f1562622988d50941561e24384a12aa202729b6c7670705496e27d936c865320e441b88b524b60ca421255858a0a125423a53a5809a4e92ac1c03d01215606229867eaaff121425052278bbe489aaa4c4172a9155f630b863ca9ff53fc9eb463d8c7a209c46254ffaa822542437c89910dd1f6e1e587da91ff169c24e48899122243c340432980a620bc45f806d00de10ec19488fe90e321c444448fba9fe4f322f3c24111f6179aabdc18303a94eae0a793aaaa771414a9d48fb91f621baabcc46f0a9d55de2da940eaaeb554424f53e589964f92ab9c9972a9555c68c992c4aadf552c46988372adb00dcab5c143011d55a624095678b5e49dcab2d547093d503e24a940ea817502c4165563827a558627f852aaabf052c0bd93ccaabb208c41c555b892e060c05255598306074aaabc85b02dd554e41b955311a6127aaaac4bf0e01554e0298835107222f43fe806d09d610e2aa8c84b11b5553e44888d0aa9b058c04d554b8b52127aaa4d3d70cce115aaa3c83311b555163e58582aa871e842a654bd8c0a52f29d2c6052749550646088d4aa7f265c047553da70614c2a9dc4970b0154e6a2f8dd0aa6f236425055358cfe54ce9148090aa6300dca97c9512a5b265c048552b89fe224aa94c1832771549e9dc829724e2100c12882c2aa4b06841575523855a027c43dd22f10f54c9e0889326aa4316d42a95351882a17749a8551fa45e5422a8ec0210109546e288819aa7d300ec9f442038e52080aa8cc00b00dd545e0048756a99309fca6455158ef61a5aa89c4d30acd49463a28c6483d749440f55511a752543e0c780a4aa1b143c28694fcaa17088c0f0550980b2123404d44579182115a9bfc03b084601b425b937e9e9f13247a755079096529a101c2031471524e2209492aa0b0a1c04f5503825e527c095524b8926492aa80c3210e911dce2a9854f0e461da438043c58ee60f143ea54ff878604baa7ec5f10c021c02a7dc4e3087153e62ff820ca72b12ec9ca54f78bca528aa78c05d2752490ca7854f58086131c9e480d701ba1ca40888a38a9e70c5ca78c11111ed53be07b84e091bb108c46e84f69f33093c7cc47218e42182aa76c48f1121535e02e94d729bd53ae059803303b60c5c0c58293014553a609a850102ca159c47688ef109e2304091800908714ea605293a924dd539e25a8700a9cb26fc31d8a14a9c70a6414d8316a9c31304a3a54df80ba4f42a6ec4e70365536e0c794d983220c5aa6bc0a524de044408493a9878e4ea2a6ac04500ba48e2258c4b126cd534e13f926ea9a3054c059812ea99f00dca66d4cb24ed4ff693b80530912134c9fe477588ea04bc3ba9052a99720bc41b93caa993058405554c783f200caa62c1650a02048aa61c499014953060318065062d52fe026845d0a2a144c9ee8434a7af122c9eb52618316498248fc0b3123e4f32a5ec26f041152eea3a8474923f04bc0c5891e91ff085c47f8936a97319fca5bc66508e952d69ba8588a96701443df54b18b8e2bfaa57c4c327b9502627f81632812048aa45c417291552b6088938aa957008c10654a982c2026a423c1b310c6211a9c2c1532709529e24881670135529602c848d02c604d4a1ed43d0135528e333867e8f4f11ec3d384c90aa952863379249811a492248fc91f0aa9527e1e1891ea93b517c380549b847a4912a4cc33302294f4e08193d2a92f00fc2ee9495a8f2023aa30c71f28c1524e23c85f7265151dea3b9236a8230114a08549189a651f2a47c4d30c2e31b2a46c33704c9522e25d92e0a913023405980d503e600caa43c0d50e56035aa42c183092e4d1aa41c4d328022394a3e54818932029c9389346a8ff16ec2a953c789324f1aa3ec48b0c2e10daa3dc03f0bc20244a3cd2df084951de42188370121) (ReplayFast.packedGroup 6 0x5c7e1ec836eabf7014cafd571d8a1605542aa4179829a0d240bc812882175c74040810b01055c76030805f245a490c043571b82f614440a6812aa6c7166426984890acd49360219362964b01642468b25249948e60229238ae330a1c935434186821d42b8bd54b2e2b265cb4957138c2e2422b88c047088248fab87c8d32e155c360219352ae17121cae35709807e56a2a8ad4752a295c1e242960cae0b4d0c21c539980a24e62b81c0bf006514d629a8474ae0312dc97156078906581ab7fc04f0ead5bf60a1935cadf709e454c537388364dcab7cc03b2b51293652684ed15e11d3638e874ca003106425f853320015bde20b84fb091222429f6c51501524fb4b7053a380964e8aaafc5112abd5bd623c92f2ade7014ca3756f180a620d445e946eab4314ac24195a0a87f11e4a1f56ef847a00e4b3641eb83d61092b76c0b302615bae243954aadd312dc9e2554980b25522b73c4ab09b553b627d94ecadcb01749e356e38bb24f22b67c1c108194aceb6792b32a015b860598128a8df1224a3756df8fb21f5c1df839e8d771ae435d8474915b1d64456958cadbb1d7c3c756db811a5b6626f8e3a901711c4234880b03821612b6bc32b0e915ab61d996acadab0ba4107559d8e3a567216ec71105b95b4e193870506be1d7c1f388ad915a1e32b68c65d24e55b3e38582daad9b0cbcb65c72514710eae406833b07555b260ad96b2ad8f00a400b96c584a6082ab61c7e32d831d643e156bf87820d5ab5ec029002e5184939820cad7705fc0c29442ad731e3c4858930ace7124cb3949a98c7226a2b5bc79f10395ad62db81d0acb313fcb2c92eb01255ace3d28552a6d7005c013936aad631d8c3e154cb806e0144a65806ead5f0e4c13c56ad8ec6157c3e143358e3e0cd2b53d6a70245015e02a8057111d0cd619a8752ad570cd438f8a38ad5302541ba88a1914220ea43bc88f10ee0a32b53c45101355a9637b87d4ad47106cb0e4953930a260c0194801867620044a956a182664f32b4fc74515f95a76158926501255a6e38e8bea8f9b1f340c28584ad330164592cb2527ad23d642588f4ad2f0cf418b5695929a2ffc03f551389f6544ab49c14301255a461568323055d5a3e0a38092ad1b020432f807ead17121c028823f28255a260488c19906e234cabf47ab8f561c0243dc4911831026643d82ac80d701ac1558098ad0f11b435e531387b20514989554780a6551c4a856859022075a993c045264d59ceb39809cad0701649eb5383a70614b2b40c653082559fe2ce967d89a62bc2b3dc3c3062d502ea05806cacf3043404356778fd2318ab3ac7450b4631c20b9c01502e559ce42489210d4d526e01c949aace3122cb20566f8b9a18a2b36c48700a21284aa3d54700dd504e250954724e9049627f816302494916029924528264f5ab35c05d04ba093493880a2a4cf499c04956698802599e0ab81d6a6430ff49904175816e05d40955665828a150ab31c2e9040d59860a8890cacbf055c20083a2acbb09240ed8206acb702c408480daacb304f4091525fa4be024ab2bc6030be61c02af0c58f2bc1475e25091d7094d595620083fd0db1594e0238432aca31e24333930cac9f085c2e48620ac9b1214251523b891a48eaab2c5af02065592b25c9490f855776aee95ecaa0f4f0c02c9507118d592602984d3283a10e2b23c4ff0272048ab22c03b08454ca62209328aba317242ee866b27e624b291dc8bd245e016491d809b099e5742b21c05127691a1e23d846f0d0e1552b20c053087558961f19624ac7f17c430092470a994ede09993b6ac7b00dcb1dc143299958e605281d500c6019420256378a5a50b6a1688e8817702ec25a5635847e49d2b19d2eb011d550e28285b52a8558c60a195cdab9a024ab17c99712a158b60c68130894b16b4252562b80a601b2b14c48b0871589e016801b01b558962d881b8ac4721c416f5621a0a604ba4cec99d011d587e09a95a2881b0ce4206561d81de4d9a530ca6914be1394530556580a2121cab2806cac370054a5549b380a200dc4d9561994d213bc531561788ee10d2b0ac43b2a821282b09c1b12c230584911560f890258362d7849eac17012406d9609805a0832b03c59d093d581632f8266ac0711dc0238434a783123491d4f59890e127a78bc071107130660b593c0982718d45704c0f82ba0362196c32d1e1a3c5c2ee8f18865b0cb42f085e51f0d0cb67ac85df1ead033e398832d01c6223a060c0cf018200ca5a7c07d0cbe112a5a6c04d08692d2e5a68c0f16960d6c5a74c0f969a0d741b08c0e98230144a05806e981b0b3c60c960318220d945a54b4d969a30341b38c12ac0730641b1836116b5306616882cf183230341b68b4cabdf0b4416795eeac0358046118c1106b63062b00d60118260d8c607560186be0da460655ff81da03a401955fd82b2131c02580dcabf700ec03655f9807e0242afbc487013957d6028805319cd57ce0ad95f18f4a1542af7c15b08021e941ce52fba45648bc24892faabdb17742125495807e5252af5c0592b0d57a6079803298d711bc232873d0e761af258fca9f153a13a45514b1d8f3a1c9c2a847c18eb21f043c7890b128d2c6e58d8c6b163a13a458f4c6b89da13ac6384b1b98d62c6c27a8c6e87530aac10a83a8abcf121c04f55e5a36e05ac7a855e38b2a)) (q (ReplayFast.packedGroup 6 0x67c1b982f7059a1b7c17a86dd05920b1c33d803f1ba6024441e8835114648ac64b8d1902760484093837506de14041ed81710f16242c42b4c9782ee00fc20a82cb059a024441a881f009e51440a5846508ba11bcb7080ab289e1a5a4a2c03f1b6237046a881472abe5aa404748a19642004c6a189451b76442c69e95c111425c7a4a2c0131642350cb9a8945192e57e441e88a3197e341cb8f8cf8997f2c84afc883d2596004c64b877b1bb65ccc0c680a904fe0abc6bd83d91a55325e6d88d310f0657046e588370d82234c6e484852a952c8601f8b21192e11ec3d6815b0d2e11bc3438553096e162c6c58c9d884626c64d884a6992f2c846c58013007e055c64b8d51193a0124174820f005a037425b8423116248ac6c9942f19fd327665f973519f6560c41e883710d6234c98495e1193a521468f4cbf859a0b2c163803f082a359cac1883d106a21ac40f930903ce013c65f822f1101354668297351b81325e0ab808b02ee5144aaf80b32dc211ac22e846f0a2a144c34b87a906fe364cb6f82c52b06325c6a8870100920774acb8032ab53120cad44b21964211ec3d686970ce219cc237815d0d0e0b143d384c1192e1c02590cb211b155cde22e8ce188de1a5a590cd932e6a5cdc67c8ce116425702b9dd5c102862c8641b88d31642552ab9bc151121a5cce69595c12dbf20dc46995e11b315aa641b8dc72b6b234caf054d3811e20d441b922b11a650d609384512c194b9e16482c7007e4b9a4a2c2c9058e00fc6a189451a664b9e0a396a89a8700fc6e98dc11a863616b8f88a101213296228852c928b57040a185a91076497425d8530802725143618da91b160b34165803f082a55fc4698013194a014c6c24e39892e060c0544e2b859a0b2401f81352c660482701c49701550b8617082089bb7116423386969b5f1ca451c4d4da4e250d2679c04f29a533c639f80f7062d33ae2f0973a99c3050c09a8d1899a711ec3d6815b13f9326e08488f6928b5b7c64d8945007e334c6c5957f11a620dc0478d7b0276050467f89291a55334eb728da899a300fc411895099371b0c4a287ad193611ec01f8cd12e6e1a5a668c47b08de4b9a64dc6c31b5125161b9803f128a364c36686c30d9e326c6708da919d6051ca9f957e99375cd4045805d19a611fc2318465092e326c6688d111c5638fc6f98e2328a202cc02185910c2e170c019861115f53346b9a803f2afe234c41b88b3011e57042118147096e341cb988d32993738e46ed81472675325622194d4928b0dcc6c986cd128a33cc64a85e10bb256d24a2d7331b261b3c3619735007e334c23f8467092e326c4a286970bb2380c66883fd029a05dc2de81d299a3334469e81432929334601f973a928b125c23286cf0f52251467f8d8b1b5e3664a2885a70f7a170c5804c9bae6a0b1464d8e391a4a05449d0933b0286353264ad73519a200fc64a8ceb0a2233c4ba3c42513625782b9bc5d92e6d5cce22c8d9319a65b7e1b98cdaab6b5ccc66b4cd3ae6a334aa21d57f1a21334e02e80a524de0f1c1628cff192e56d264ad735058a32546688151016604bcad994950692050c9c5944319a507ae02081eaaa93122caa448ad8fc622b21d4c3230751502609c9408a9130124a4454e9891253a2966d2cd2dbd4dee243937aacb304f4b2c56d38fda5b4ab24c4892c91541e2469506ad9f1204aa556cd890a23faa11c04128454c2601c9308a5670c84959412582720492b5ed26d2d791f362dc87cca78712349e155b3808656cab61c04128495ac61de96ceacb7010cb2d565d808a5972b27c3ad2d85155e2468556abe70eccb5855958c6e593a327c71d0c9d56462dd95f2a7b70eccac853bb893256529aac17b27b524de31b8936a69b4d3421252eb892e06441e480aaa5770e2cb66524181de3b1a6cfc6752775281e39f8a0696171c6c95d437386e600fc9aa974b161609cc048883d10d60b2c6bb8d9f24823542585d2eb0bb200fc5858d8aa5d70dccba387ad08f61a5cba58415007e19bc975574bae8e5d2c3378da908de0dcc3d6847b25cf362cabf88d3106e22ccad193c502664b9aba5c3730f5a11ec138803f0d2e176436197379b525cec6c5573384a655761748208a6ab1b3401f84150d7e4bae6d492eb2e6e35da975c0591b092c2e24392ea95b32c2456c87ed16154bae41184a0a46b011491a4373ae8e0dcc6c24e03ae763442411c9b108490dce1b9803f082a0b341658059091a208caae88450266026c0b0935519fd32c6075819a86e70dcc09d8d7a86e70b3416495a3106a48ac09384f90242058497d883d11461054aae805100b24bacb9982c71b9e37ec6588e0308f616dc086815903a2154c1e7877b06e54bae16682c92e9234ac0b195a325d60482ba4c135027634caba3d7331b255d16285814f0aa55d0e1f182aeae83234cb9fc5af1eb15cf63d6971cae7710944d8957eae73096c0435737859a0b2c4118845249550be09e942eae6b04f4ad292eb285d5cce01f97271b155cc6021810d27bd50be16682c9285d557616682cb007e5574ad156c5808a5b12b97d38b01015cb6282972b8b6e153aa21c0b3025e4f341e18043021a05d4a215729807e5c9e24395a8acc70124b3157258bfe161a9dbd3c5276e568ab91c15326a94c2616582c726115c7e16482c702825c7ab90c50929f9) (q (ReplayFast.packedGroup 6 0x32962d4814319495ef60ad8550af77013cbd657b992a2265cac157b7865e0c5abdac03f2a5d5ece33397b1891e1b7abd7c0b5099924e62db8505127138a60c18e291c4a49c2bd6c497030602aabd5c6670d495ea601d9774af4f029401080d5065e0732bd2c4cf0b115e8eaf1954128dd5e869b8849caf3f107cbcec05d08864932bcdd17f22d6185c8c157998e7e1cec2c157978f121a12bcac261290104fe3c4813f0a5932fe46a95e2822701140898cbeaf27087413257918776102abc7c41f2ea3011402e810d2ea124069389481014607541dd829e8a071144281890108755e3645e96f2af170f6c83d5789a0125e1e0b09722af0b213ca625519aa324262ae8c415117a2244ae8843aaf0700b464157818cce122c448577f8cce122c4495519807649642f28237117607ac4199518aefb206c207575780925d5c91f577b877e1f62bbcc06d00de03f4117960aaeaf5d5c08a54d9a9b20b94bab8210aeef120487b57758976168464e55fb91a622ccb2288d50ffa234445e84812b56139cafd57738166065abb8c8b327d15dbe01d927697ef11345fb576d83ba175abb5c6c50b8d584e13f9612aed300c40ee84750ed219e2bb3c4b72c1558460279610aecb168425355218a0a5482bb1c7892ec3199c340575f89023a72baec5b50a994f8e3c4814527c53a8e751890d1cd55d6e01680dcaeb30374016820ea8a718dc49bc5c928a6187a480c351120224daab4c03b2ad15d5e0ae82e90846109425b85d9247e037419e96088a87199c89f41b187b204dc2a184f1036154460889510a9b3538c911862529b1591e001922b2c8d5d5627f95d2aea722e479e8684aea30204a088442ae9f185c81b574d86d24acaba5c5e526115d269ab86d4ae6b0b3c169820cae671204241916cae3f0b5416780daaddb000cb2356df890a12048f542ad89424cd415656a9859e0b4c37586fd0c120832ae4c043021202c406b53f382220b8c607405b886e10e4000805b084a108c496871309724fcaad4c25704920c5aac4c151025d54b62698e3aaa230b94641550f841a082ca69c2e904f153463c588d0a84323440009420a98f22f49eb544f821202c407d544d85d2596aa21c1650a8550d69309722a85f496402085e5116a56249a653098cce4d32980c59d26014b9e1e0829e87a3011412b83d0a47f0ba46074543826e150a8cec4ff2339484e79e94049113199c444519d827214aa846c29b0322488a82dd5d311a109661258258a02b02dc0984f8f8a161552312c625252138ee0b285010acd38ae44c88209bb302cc0a88c829ba71444b7647738ee611d26e5c3bd081137261f182b09b8f05040da4dc18a1653426ddc3dd036936c683891cb24ee3b2a6d4c08b00ba01149874d99840a531a6c9c0192899361616782d3041d35ee17282089aef05040a390709aa3018ca874d4f89fe04f42964d478e761cfc0c185889a870ba40ab83fd074534f603293a89a6734cc09d8147202934ce7f4813d23451a1e23d86870d2d34c609981411c7624348ce4d27a0b6051c8414d25890a129268fc09525be108a0c0c2930302028a67fc10d11ed33e624084831d81336e01f8c97aa5a1282627c58f0b4e42324fec05d00862516221808290ab122cad548239046581a3c5c4830dbf140444846dd90721ff441a88bd09124c7c31b964086eb014c9eb437389fe13ec8024371892e0174a8842f780ba010c91f42f585aa0b4409740f181e203ac64141a9a05204f47c741718b3a16cc9094121814a061c9d4401386e6336c0098c4f1b1600fc048883d114634940908d7b0f421dec16482c72e3e25141b883db1252353a090c03f01220b3441a922b107a228c692851906e60bdc36f82f50dba0b24163867b19f2067c0d48d7b06ea0dbc1ed878b127621544948cff024e04842808170835333e401f80911a4a11ec09989fd1af604ec49481a91a3d313e6bb803f082a0b2c1668091106a207c02793c71b1600fc048883711a6325a009cd2500261eb423d803f0122056c4fe8d8b1b3206a624195c8802734943d6801308f600fc048883524560b3416482c71b1634ac6938cff026a38ac0938451106e234cae4849f07260e041c681a9189d349eb80971c9a4b364c68cc4bb25c533e66958cf91af5341e0bb80a508ca5142682c497031a029267cc03f1b09004e1b9801319b532fe12b807e964302cc0a8804905d2037243fc05d2499004e00988578bb2465a009cd8b00262c8442b8d7708f600fc43f8d7b012220f441b88a311a6251434b866f192f55fc6d4494585920b1c3bd87a106ea0dc409d83db1a4d21fe42b892910ae2c84009803f10fe36ec8858d851a7921fe00982cd059200fc4a2887f192e024441e8835106e228c91588d32e3e33e4ba4812708a2128264bc2cd059200fc6998d072e92534a43fc50b0026251423d803f0166054cb91812f121a062c64b8091107a20dc45188d32e3e351c24184a30b1621fa64bc03f1a663764a969606928b0b34164803f1b6234c40a0808f106a20dc91588d3128a50d468249459a6200fc047883711a6581c6e388a1831a5c8a42bcb211142215c8858e1b25ce5cd43bd8d112e6e514242bc8a11642004c01f894510ae5cd464b8d0725ce02443c188371a4e234c36094431a49325e01f94512abe117423786970ef64b9cad48dd890af) (ReplayFast.packedGroup 6 0x84044803f0d8e194cb828173057e20c40ac939f01ae162c2db85330a7612dc24d891b084611d445a866511aa12742ed48319062442c7a495191e8d20c601f88310846150e45888bb117a464c2a18094906312ec79445438276051c7778f612abe51bc7bc41b18a8620c4ae881b12672209480f92e29063150c1968f271f12209478e45439c8620c47c781e30c660cb4154803f0d8e38fc74f85431532584e3c0826d2215390e7938831807e56ac19688308a874ce441e8f3d0a861a0271fced51c7e390c906886d2671176e1968f770bb622e479e86810ef61e04b0945db809200fc21185db096e0ba49ef910b1dda5e3e3c08f8182764c32418d2e31f02162c4184f81896e12ec7c08f898b5a20c27c0c03f1f02336cbe5877b26650cb636886c91f120cb401f95d12ca35f0cb99432d807e19ec7c4841f0da20cb4364965126993e267c486d1083e5dde086976784a65d5e2218086ae67150c9a6570584da55727c4cf890da244ec74f803f0bba109445d96dfa3264ce2436c49300a220d441c922f0ffa026c04e886d00d954ce01f9532aca3199c79752818cce4a02b09d10b1a8709b46a14f899f12574601f95ab812220dcad3c8d32bbd3e2636886c9129e00fcb448f88aa331204b845407a80e5642a87c4b728f3569c2504845908a23049e14d1f807e12ec0a38d1ea76f051cb2852edaabe3b82880c4bb1e2541b625d9136a0d353b47b7501f807e20e43fe805100da20dc4698835117a407c27393c1218521b607183b5051221b280fc4f11eb10ca601f83289f1f107c2224f4f906e22cc9db428f82861dfc1474553807e15342a984b70266347a78bc7330e6a1a8a6ecc50b02aa154a36fc2e91bb119ae0299704831f054c7c7405b80b6063c8804233932e4f2a0c7c233031e016cbbb84a12bf643da0c7c05b0466063c335882529b23a14a4290ae8cd7209480f97d12151176e01f8425278a1764bb3418f80b6107c0c797511d2d140eb9989ae831f063c11944bd8166370459097c5069a3d3a25cc0950bb251e2119d0f900b741a489e8f1720d2016ca8c81b1904a3a3202dc05b267220d445e92e309764bb483481b123965bcc8f841b1a0d244a40d8892900b64ce441c87fd106a22f4834950f232e176c2ec92e3097212f425b804925da1a64b79931f00a6388c7139005045e08cc281906d015e574202dd2ed2a1e3c5c0d890691d9a32dc65d8699007e02448cb92e3129e20d441c85db097622d476589291cde3af445e84150912134c36f866b00b54bb697184bb097241a478b950f03623a7c01f809110721ff441a88bd232e4b8c34c92ed08a656ac8e58e1f1c364c7c11997c8ab574b1c26795ab22514bb6aaf803f012220e43fe8835117a20f479e92e3096e465c2ed85e30bb21a6420a92ed2396387c70d9003263e014c281977911220ba405752eda5da5372a87d069227e06c4834803f082a199ca87809125c620d425d97b1125244daa87c667036241a401f809125c620f425b84bb1e7a1a043bd913729bb16dcbe54f179e2e5d5aa1ad44f2687136c37484ab2b92596c0ab8a389e2f06c483491970bca00fc0488835290a105497184bb2f1e5f0c6b08d6521a2433c4948cff2f2a5eca0d8d069036244f26d8c2371e2e560a0d8d19720d2179484c906903624b8c25d84b7007e024441c88b50ffa107c2228db115325b7c13c4e3190aa014c9a141b18362465a6c7c15d2b9106c683481b12279362e2cc952c8efb11642328497275a5f542aa436f89c653720d8d06903620a162f290988363465c834903925c600fcbab80911076218c41e88a325963cf441a85db0bc617742ec9613008a41a420a84b7097612e489d825b2a1e0b4c0ed913f1b22362c6c791370cce41b4340910b04f205041ec81a70efa082413f82850dc20b5c172889f06de50d41a397b10362125c7185613ac26465abadc1350365584e83490392eae4b8c25d84b7007e024441d8863107a4b2c2ee85d900ba41a489d975b22160f640d3961304fe13c491181611b8d5d6e022825b20da44dababd0692279584e0a083d92c26069ab6fc04905d25d5c0ae80b101b941b6174815d2eb6543a834c18f20da41a401f8091106e234cabf92e3097612dc64b88310b165b7c999877b2f964522834c03f20d2024464b92e32a5e20dc99984b711a61dec253858b0a4216b405797bd0d8a477a836c18f20d2253c01f9775192e54bc97184b7106216b405791d92b2247a2834d7b52261419e02e81132901063e01f8091106e234ca97957f094e16bc836803f2f9e024441b88d3094e16bca97942f204a5f3c971803f012220dc46984a70b5a16bc64b93330a42120ca978839116a5f5c69c906920de34ec0c79066afb705742a854d9890616544d7418f809200fc21285d9114a063c0c882592a1e008ca6c57d9807e02449b0c83726c15f5ebe7803f012220e445a95ed106e234c9af903eafab1e942e257d3827604d482c55f182ba57c2be7c03f012220dc46997ceafa316bc24089aeaf9f4d7c4a8906aaf6344e4bd88fbeaf9b10040a681d0aee702c4bb957cb82b21542be4c5e300a622f422984552b5612a4ae857c7af86465a36fc4890dbd5ece86b97b31f5958ce09a96332f815f1620e81dd00655f0e2f285dd21a55f0609a94c4af7f121466d55dd807e5772194c4810651))))) (q (q (q (ReplayFast.packedGroup 6 0x125c18082fd29e14d3619491012a660ca488096e5036200fc412902f2d12409a25cc26d007e107c9a69705026612e2b09c161025157ee01f80912bdb20dcba05101a2020ca41298856ab8305449e65101a202209484c803f012220dc46988252e7e5f447875575859e0b4c103553384a653543299704aa4f04249fd5519ae460584a8454b7890e5c8c0b095090b5e55d2a4fd6eb132f265cae05497884a108c2ec84b7009209b4174815d2eb14f460a081431d694e260b097a49d470124b9a802300c64e2245cd7231b82527c0c74823859e5eda3dfc7bf011d0ca64a78329117244ea194c8b9065206c401f8ea50bba57b445a88d52bbe39d44119497026604d47518e60865322e401f809105525efc4a78329225d4d464a781b1207d4d3602482e92e0a598c01681dd25160372986c3ff07454566099812e9173456474f88b922b200fc04888390ffa49dc89452af917a20d293fd2af011d22e645c9159a2b249fcbaf87f490af215cb8253098bb2334293fd159036239d28acc6c7007e024415486332d120ca4899462580ca18928a9c2972085440641281b120393c76b918fa29d5713c44d748b9836240e2418c78107ba0dda3fac5af135d176e3dd84210fce1fa457e41b18362107c3fa805d1062176c12980451289176e0d887f50bb620c4b7288b91b5636b4b358cfe8bb706c43fa85db1062107c64a45db8bb606c43fa96e510623aac203829100ba060401f88b927a210949a688bb116a114c8c988d51b5644fc6d68095093a48b40998f1c9d5700fc8ac8cf922a920c60d895fb0feb1fd436485db1d5644d4a9891408feb20c43fa4c53828e04ec801483190625efc6294cf98cce4d42629ce9f250244ea48ac51708e922e68cb803f2d125f0a418c6d10bb65efc8a047f58bb63aa48ac86d1227e454c93188b511aa254489945db8fea176c0d8841f10625b9464a803f2ca120c62ed87f5106206c4be3913b1d3e1774053926311723cf46c88d8d0d0a584ca9348eb8bba44ea418c5db11d51fd62ed87dd036219ec3fa81b10bb620c401f88eb052e38e467c8c9691d71f7433d86d2906300fc20f806919b61134999809115320afc41b8acd11a61fbc25347f5adca1b4a3ecc7812ec11f4e34c86d28e832364abf45db836257ec3a085db0d8e44cca8c913e8bb7107c3a085db088a06c43bf85190fba1f642ec97530b7a1f4a3ecc03f084a49fc88045db8e8206c43ec86c70efe176ca9947d98efe00fc20a866726125d842f2930d121e3cf4099813d29da2364b6396cd121a3eb23e9c5a315b91d0636387dd036200fc3a0842526124d3445c88b508a63cf446a94b710625a9489f4741ad8a06c420f975103625b142ec975312361d0466d913e8e8306c4b6282550bb2107c3ee9753088a1f6498b891b007e199c66d910b0f024c34340890f122a233447597690f7a1a8c30986630e8251843e987f506ce314abb4d76923e14c5e1fe9316aed324a4b8290052f1e442a3ecc7dd05660a4c15c82090fb2306ca308c330fce30c2ba9c2552ab638e41598172ad8b1b1cb624831a3fe16b441856c5aea600fc98485e52d8952dea5b9148aea7209485156c7af7e4342b62d68921315a962cd849ca96f16dca5b55fb84be33faa99d0d71d2a432cafd934aa96f556c96381830a0a125c71c806326ce161414996a4a8db199ca36540baa661a129e8c5e50bba43aa9cec77f2ec14d4e011801b0101390e37b87ae998f331c6628316836306c4721894f264300fcad5913aa4b34e749e851018cce19f2878c7810d09416e028940aa03f465c7c7c5e50bba427a78ec58b03ad20c633f84530939150e82d957e865b0ba47c742eb805a006c06e42a780863c72142c4550a5106c6153832d007e06c4363828521b25d2c9064285807e5a2441290f083631b1c01f85432b560a9c196841f0362097c175910b07fa04340218157039a075c03f93530042018402f84b72b660354a438423059e22e479e82850b7a13340c286f1062d0a16086825f008601fc012801f02ae0ff49a981d70b6e14ec299849b08ea1994142867e85d700fc1ac8781021a010c03f8021003e009402f883105d6176c9db90ce9f1f5e0cb3142a7807e150cad5832d228206c401f85432b560a9c7c7910b04aa5c14086865301113e3e01f95ab0d8e0bac9db913685d7347c8fb42a784aa06c4363867b1f1e0a9c3299678854f09b41fe82c302b60114b6296c7041236140ee81db05d60a9c18783c70782491c0e9839f0b6e150424d97689f1f09540d88045007e150cad586c722161e040ac810d26a6022403f84b70ca6007c012817308460afc45c939f1e7a16dc299853b0d02126ca5b4f1d82b24d4a785c091090e016441a89af25c622f4a7d4e3f821a02222edc5e52ea649622a1c1b10086097c086807f00be013c012801f004200fc2ed854302b2035c25b8423116222d445e88d50d8e20c4990858b0b6e246c24e8f5f28de3dba418c15901aa035ca3982fd065e075c0e685b70a6614ec0ce849b0ee9150e2ed81b104be010c086807f083e19ec23e804f004a007c0108043021a0cb401f88310a8622ec8c980950266035c06a9487099a0b3c37884ad2b6e075c0e685bd0aea061423a938b0cca56cc9a685e51e15150e01f85431063108c92c91008bb706c4021825f021a01fc0278025003e) (ReplayFast.packedGroup 6 0x23be04582930ed504de26981651c76140409b88ed11de213c46097870245354624b8d5099d70104675548f80825d2aa18c6ef0c1d12762d9849ca7031784b8953518dde0782624c33b1269311e6238bcd0c723122992c5992b754a5e0a196c69bb3050cb5249fd9d8e153a0f5c9fd19fe107c6ec81eaa04b101c2dd81d693fb40944fe8293052207ac1b8841f0886369c6d2825f2513326ca7951a1826a050c7e050ef807e20dc459808f084a108c099978ea1a74c0424f47ab8a0a11ec2da87aaa05711940508130932f265cb674d31828634c2812c1eb083e50c24fec41f03d6376402e926f08fe0dc481289fd0fea44f2812c371208227f620f86cd13f9376612f844283d7017492681eb056e3762484c10901010bde6d1914b1b4216bc269926129d23f120f5c05d24de11fc0f587f500ba028c937849705ee535401f96e51bb208bc13590430086570c270903f12124094a47902a83d70174937849701460bdca6a96e51bb208bc13580432b8613840f590d321ae430ca4790d083d744ec2f096c303d622c400588bd22524f5c89f4dd985ee107c4fe49098bc25d3c484486f8f5a37623d5c7a10aa51e6e3cd87aa82e316a40b845ab8b5647c2122c86f048942065bb8b9f0fc62e82809c6ed252d3c069448c429df7055c17483989d8b3bec78081411e9139c626080b501ad29461748a509ae739d40a18ea09adf35cc0a181351ce134a669481431ad1325623d938094a301246b7441387563254762803f012220dc46992e306e2104c52894c7090e58349a84a5188260dc401f8091107222d4b618633021a107cbb38a5121b9104e1b8803f01224b8c25b8839116a5b0c209803f012220dc4698835117a48bc97190132bf65d4c8e85013a0ee5d4483544138a320a9c0ac825308253f9e7f3813b028e404a7f3cfe7027a46827cfd7d31fce05047cf5059aa3604ba1c9c39301b512e625c8424970f2cfc5c3863917110946249905a848f0944123831694cf294c31b8a669eb33d640a0814721013d6682c8143234135be21284230bb212dcbac4d6d86e2451a581c52b2b9e12dc9924a51ae4e4352209c10d008618cc20f8d6f1ada4374a5695b703ae162c319841f082616dc2dd927314a222d446a8f5921aa482c2f087451605294621196c3096e43bc06b8745140e29442738af4af2b1094211978f8bb212dc34357898902127abc3c00928dd089e3b58227062d5da654c82bf15994c8695793c2a34b51bc8d252fb827a4bea67cc13b01290eae1d5932119f15d7e1388856a93b11ec3d385550f2e5272babc59b135d5cae28281592e553bee0a181471df5496e01f8147285a496aaa9c15707fa075a92dc78324b549666738ce90e010eae36683aa9f0f1204aa94f8588de1552733c4851f090eae7628e6706e23e1c1d59202a42b043492c95b687573e1c1b8803f090e5c9ca6c95fb135e4b8c90a9219211e162c27884ef096e53740868a5107564e7a785c03f1e155d463be8f589f0f5d447c383712bf644f2ba8d2e306e200fc25d91f50122121c41a89af117a138cba84f879f0e4b8aba9d4a52f1254227c3c25f096e0a9c1b8803f20ee02442438835135e22f427197529ccf0dc47c383711ee600fc048883711a6399a755d2e3007e27442438eaaaea74f048355751a782476a762cc9506e25d44768803f0122121c97189af06e220d445e84e327823b12ba8c03f26722744971883711a620d41b888bd09e2139c7ac93c123a15d06469960cae67124482d47bf826a1efab63c13520255b16059814b01a95a9609e8f90acd7420409e8f9eaca30dfc06e54c7897647d2a56c10d2ead4d46b939080a69b0dc482051018bf25c1267cccf91e5526c64d88424a1d722ec41987569f1f1eb423d86969cf71bc42664e678d8e55fc7c54d739cce39ea67cc6cd192b0dc479648eb82c2547a2b4c4930a0205ac2b448578f5a1a1a3ecc1672a1112e6a6388b086e30dc425c8329036200fc20f87d92dca23ac88588570282025441c88b5084a3254be148eb86521f64b728371007e107c4a788252d12325487547d986e212e401f87d919f2442c0a08095107222d4475842499f31f6401f8091106e234c1b8894f2e7e3caa46ec043010652b404347d9a6a20dc625c803f11ba33e48858141012a20e445a842320da0ca425c96c511ba35cc022803f19f2442c0a08095107222d412f84250bb25cd4894883d1e7a20d4b7286d1227e12e4885832929be04440d884150cce1f64bc086811c8a13e43bd94d706e211642e285529ae700fc67c84b911ba442c0a08095107222d42118835245e44a46b994a52a123efcbc3906c9ae723747934cf9836240e446ec3292d8a011412f803f11ba02448cb9689106e176446997352c0e33e4a6f81112c1e5b948f28e1506e133e601f8091106e234cb07803f012220dc46985af1eb23c9246ec6c7036200fcb4490428efb138c9e044b98cf60ca446e877d04a612e246ed1970efa3e3a42bd07519f241e23bec3290efa097c42b477d807e0ca48808d730efa5b94b99477d8bca35cc9a6832904be440402e81b1007e326c47b90c301fa04446b08d6527520dc4868859909a653a446e8fad096e12ec0a8877d219d54ce0ae877c9ae74d34194825f220200fc4128091232e5a2441b85d911a6581cb8296e51ae635c487394f186e2)) (q (ReplayFast.packedGroup 6 0xec212842314a2176425b81332ef238d4ad15245865247d28d2c03b292e22ec419976ea2b3237c8675153883e237a8a6d5cb2b69438e0c680aaa1a7112c815506b86ea4abcab6502b809a11dc2185023806e559a80cc44b176921be23d886ea01f5b349b8939c9fc7141cb9048c191825bca7d0c5052eb932fe01e848b192d237e46f8c9b227a1b34445913a9937028474f4c87831a374a445c039111523de0508e8291df02ccac448df86e2446a445c23d248918f620b84fb08af115cb7944f78072048217bd42706e90b0e30b823d0bbe18f4b3841eba7ae4bbc33f41bb8f1214c20c0c5cf0cf10486a2a92768143028409088f6814302840908180814302840f5808b00ba09740dd81212dca410c2d788df29e23f24add914c83d7048417b41bb82420174b72808b0376097483c94f102425b948ff859909a653a446f900a837704840f596e5237904860dd8d8900ba06ec09097111b225b1c6d14121824206ee0dd80a181420174a3841bb8142094ca6f8c8703760b0c64d88ef20d50b0e05081bb0116017412e84f704a6537c64d970711a620dca78810911be222c0518197077a0b0c137826d1f3e024a64dc4f7011601740dd825d193602820ddc1bb190f32fc045805d190e0974b8884f70142094ca6f94f10212237c44580a3032e0ef4161826f2d8e454265fc0a1190e022c02e825d09ee326e12994df2afe234c41b81a529e2042446f888b0146065c1de82c304da024ca5196e32db1321e0508253008a535464397350ca6326a643cc8703d653c488f4c8789ee07ac81a84852c0e234445e8c97000251ba27bd12909ee321c045805d04ba4062445c0a104a6222a643c4f7190d326eaba826f2d51321e0f58de529e246da477d43f04de1814068820889ef13dc81c48df8142537c08881090116017412e8419008a53aa27bc0a10b32134ca6f80fd190e524446188df09ee12dc45f81a529d223bc050943f0116017412e8fbf227a535c8158b210cce1a0489b87892215321e477805d2e2244ea484c633088523be0f5905d03d6166426980a129d23fb46f28253008a017404588ef24de028c231818b251202cc9f348ef83d6379448440a1814223bc47bd6e51b5923be0508d8911ee5b1c02e88ef2e22368c05048f79b220282477c0a1024307ac6c140a183d60174b72808b0142048412e8dee824304840508181adca44ca090d4f101425b948a68121190e5b94a78891b0302028426988ef1f42454c280859500ba028c0b0856711e2235e46b95e291df134c2ca96e529d23f22090cc8700ba23bca788181204623dc08880ef024240ac2df85952cf9321eb7280a1227d23be05082f783d65b9489240a183d6017404582f7014115ae045805d05ef360412ec419008e4c3a050c181014253c48968181014209742b582f7206d214609d824c85ef3ef417b80032f82214446b957e8ad70604050912885ef04d4047883711a6581a12ec18129e2010c02e96e5011602cc0dd84192e2200cc308902311ee326c07e8111275223bc232902b014616fc0b09129206e123c980974f21a62abc46d86a110ca2c040d9943b22b106ee0f59118830353c4021805d030233fc9d0924304ba06eca1a40a181420bdca78903c85ef53c42458c8700ba15acb8880a1197e438cabf88d311a220dc45e93d70002023c09a81430282403c17b8fe2a1c7028480cd4f1227132fe84391fb21c640642d7803d026a267217bc4c727e64692126c03d012902862b582f701425b3c81c40a18ad6321c17b805d2e221064050855900860174b72808b0b7e32fc126826b2a6602c401981e10df6136cba55533997e156402e96e5248613841499533014532fe2ac805d2dca23dc64d80ef197e54ce2ac85bf032e5d2c185862e814315ac64382f70c2e156402e97112dca131c9e4966f014209748d28daf2cb61384ba040a1a792017447b8c9b02224ea48d280a1197f028c445c29105264a22050c197077a028444582c285ef0174b88903f0ab20174b8884190916010c045913b0b3a581c46988d1106e22f465f953304ba09348d2967f016200cc0f086fb09b60bdca27567f8ab21384b3f51a580ba131c0ae91a52b924ea2a99c55900ba23dc64d811101de4ea48d285bf2cf946962639532997f32fc049800102824692ba8c5bf15b9321e2b5805d008602cc20c808b0066408c47b811119364ea4b8896e50c223414643902b2296185c81e85bf22724c0457d4c8780ba5c44b7284190086022c05980330c22341481188f71936044407793a9205616fcb3f86172e965b3c83884d30b1a321aba5c6172e955d3e2ce8afaae971664ba7567fa07e16fcb3f913aa057116426395331171408e126825d0086017404580b324c20484051846308ca40ac1498033279a07840a886f520a515ae02e890924de125c0f5856b206a447c88d8fbb0b3a56ea2b5c05d121249bc24b80a329de0584231848b008607ac04580b30316061c019924325120894ba59023217242f42ce84d32c1a2ab457988d10d42232c2b5574b891600f4ba5574f89a6321a484c04300ba0a44149928904be490c2218908ae9707ac81a8cbf22355d062698af2949f13b4527571380222382b67c8c1292132fea6380909183230465f56c7890a57ee64b800129fd56de01e8c96a9e71bdc3d840ef81de1382a63c8372e81) (q (ReplayFast.packedGroup 6 0x106416982d5011600cc02780a1007a024441c87fd1a6e1b0c69c8d9b9966495c7044d39807a024441c87fd106a22f46d0949b27ae332a69bc8eb007a024441c87fd232609c40f1847908320b4c16a808b0066013c05082f505f60b3c2fb8435096e3434659806d01fa57f4a398dfd026616849624d0d807a02440508f87194d23ae05088eb04de328ca988d5a91d7391c6a947bf8d86332c6b896ef1cad053616882d502ee0534094452d846e4c7a17ac7bf055214b4475805b1a7234b46ef962f11d634e46cd87bf055214b402d8d2d1ab236a42358d370126571409982f51a1934e617d8309059e0b5469c88d3106e024c0488133006a3aea69cc95126be34e26cdc7bf0552366c17d81e3060e098cac1883711a614b44a8942704ee2a0a6cdc7bf055214b4475805b0ad534b604592de99fb25446734ca591a6234441b922f26f52b06ac380012b552526443894890fb36ac1438cdc8a5b2b043df82a9060a0bec16882cf10fa1044652839d02ba21f467e883711a614b46968d9b1c9d329667e883711a620ec92e8ac11a5a1dec3d68e4f194a3652694c273073521f643e8cfd958234b43df82a90126560c6948133026a48a4a67827319f921f62968d2d106e234c43e8d952a96366e24284811c2121f66968ac10f4620dc46996071b3611ec0ae95208a5b1b0429687bf05520c1417d887c8a5b34b4694883711a6393c24084871076218c29687bf1c2e37f467385b307c6050c7cb93b29c9f128caa585b31c9d396e03d8075006534a65608d290f7d35d631686bc90fb104456082d1059e1eb475f452d8f7e34b413f852d2e8621f441b8ac11aea1eb4694c2a90126560c0998d2904e6533a296cac11aea1eb43d1877b1a5a393c2d481432d2620ec41b925d11a614b4228954a9aeb0c1c56087bf05520c1414f827f05f60b4416786bf0d8210441cd8273266a35d498c8e5aa66b1efc13f8d2d0b665d0c99a84a6a98f531cac14ac18f7e34b46be83d90552535c18282fb08121a4c56054d78f7e34b4154830505f610246be83d9152d515602682731c8d23ae66e8d2d1b0e121c16882d500b21284468922f294e026c4759454a9ab0f644ba436786ce2f4aa67c30505f60b44167839907421e8c20854979b4a524c6d04ac185a20b3c55ccab915820d8c56b54558136058c6805435999608dc6b85427996608dc6ad53e788aa14ba9e8c8d32b5a2342475c161026214446cd47bf9a5a1efc4758cdd026a4ea6af6809291d734b43df88eaa7430c1418482d105aa04a4a8d82f491d70b444758dc11a012deea8f883491d733749c88dfd2e7e541c46888eb16f54e46b8a96eaa6e34e444694e4785a60b3c302820e9a3700dcab24b7b85a20b5468d8b7b1c8d4bd616982cf29f14bbe41b93388f7f34b46bc92ef0f7e4bd2687c04b00651efe05082d10f7e330c6598c870902327c09a804b05f60c242d78115093e5c7c46984b7098e238cab08cc08f7f408c20c808b00964c3c02782d11c0a00dc64387bf1a1d408e2409022a5eb35e46c092f52ad2361a980c78915fd4bbe6bc92ef060a0c242ac81972772361c0808daaa5df35e405092ef194d4bd60508ca6a5df4bbc6ca84832add4bbe1688dc0a5bf017412e492b86360d6c2be892a96f714440984b6b96f60d8c5b5522982aa3a9a8acc7112db93afe0ae839c9d77045406a4ea78a160bd2736c0d706660372119cc9b25be3a9c2428667014208cc6b98feb1d7e050c98a954b1d66234c4689661106e39b475d808e9fd71214250937122b13b0691494a28467028497784852ade0dc48d488a104663faa753d2df1936199c0508d731d82581c4698837034a4bd48ac8ebf02863a9cae552f5814235cc977c3711d6d08ce250813504654b8600695d2a5bf326c8945245921e238433f852b2403176425b8432a34b17d433c4edf81660d34ac441bb828a06ea75dc0072ea93a9e003808e8b2747e42c992009d2717fc8154c9b8142040473a9531193535ce01b9688993740e4080cebb0202122c0508c9b1d4e469494c8e932afe234c4688837117a4f5c0008d73011d3a4e76c8edf0286552c23c88d3274620dc302808f007a3a4a8d2d57f11a6234441b81a5117a45647508143011e00049eb8ea4a2b34f242ec94a29d4f122c0508ea72afe234c41b80912d26024c01e93d106523a3a8a9c4f9092e5192753c0a1279217642fb960d11a60694a518ea6a0d705742aa4ebb814241ac64d81010916336cb638ebaa0d70404366906aa2030504a638092a0d741ac0508ea6a0d702841b88e9a983330640494c9b8202326a308c26b2cde184410541018916408c0804a5191aa55fa46fc1351fdd179e024826d04aa0ba42f341018142040446f8a51253244ec835913694a30ca427b909891bf442c0a094ce8203040488d468988f210640ae87ad267e131c9e486890c3b11942aa45e781ba00b4b314423a572598a194c2550bfe5c1217bd33f279217fc2254101aad2040420f82f722b2107c050832911be09c401d815d0f5a4bd4bca42f780a609b42f38a5122760bdc21145e784da014c05091a522024912080d5690076014c245841701420aa4885832902824b84ad19495106a20e438988bd0ffa0dd4b20927500da187430d810122a6179a46fc8df21a94566b7e9158a20355b496f842294a30954880442385d2) (ReplayFast.packedGroup 6 0x577ab4cd69927c14dee6e892528efb1df441a52d18536488a95ec75f0f1a4a56aec9302988b18ec0f2937a84d719341354c41859e0cc418b43ed877a07140cd43e987624a52179c3ed05e60fa22bec31b0afa562a61ec46508ce1de25dec70b25a254025ddd2bd2a012ee65dc8c3d1776158c6224bb998822ee42ad8bbc988315742af8c40ada7529caa89606a9eb08dca3fc23f213d319e3f38c66a89f11dca7a542788f651fa8acc36322b104060cf81008c4b092c3124c4f8b52313a97ac3a72da54a7e249929ea0030ceca1348fb816623ea38bc04d25e90b7e38b82de9d7f0ecc75f4939830a24e26a3c05f289d12c624b8d4681e703cc2584d3f85ea34fa719c25d1c6510fe24a843e8a7714ec8004775811a1dd2ba9c76f08e933266648842ac8f1694ae6539582c6169425d84ff272a22dcb2388e0ae9f02cc47d8726a96752ccab6574d808e17fc12d84330412034498e574b82d614042ca941cae834dd42c14d0780ba341ab90c50b0096131cb91928d03864f7a3bec8bd0ef95c7e01f94a4ae2b14440b0812aae1f15748875543890e550ab83c4172f01004609e849302c6004441a956b0002000ca0456ef830a07327e6cfcd01423b9ab75c8372e1d5b96aaf8fdcadab147cbb056cd850e561ab54c037192d146e469851b2c9959fe37d860a835f528c0d7935aacfb4fe4bb88842aca30a1c98c5621a4da1d34979550589265412a01c0192805309e6138c3109ca30a2b09cd0101b5583608681570399574e0a3824cab971d142d187f2a7ab5a0c9ea86170cce122c35255bb89fe1634ad6c16b283956262c6941caaeb3f3c8b0816b1e6955c63a28c30aadf0c74438401b8046006c0415569a4520a7aab3c6ff26cd319e3ef87e518cd558615a83372f21026604c809c856f0adcbc9549d8a16054c2a74edf8a2a3b7aa0dd24729394d8ea37941b26c553d602380b302a6131ca7a9497a92e5c72aa1c595093e55049e1547f8f4251faa99c5112b81548624a86bd0f961b6a9bbc50526ed547e917924a9a0b0174682486d906a48bc9fc886caa3705ecadf54f9831a1612a78cbeb103943ae9f4803b00a243aa997d32f24a553ae2e3840f15a5537e2e38adca9af04f49e554cf890a571aa55c47b2a85380e02e8e028ba708942e9862ca7c3058ca844683812620f441d8f3d24ba4f84341549782ba02ccb288dc0a7eb131c153410b8086042c086947104a64fd2a43c0a10755507624884d3283a4f029a1d34309c1509e40b86510e9d4dee3f6974c90e30b6c438824285bf0c7c16f4b2b8ca249b2393c0b32a22023473d937b165601149c5942701a2042418b95a903b60834019872726e5509e0598b2b290e1b7c26684ad2c4139ee3718e7aa6f71bfc37584cca66b04f4685531f80925b52076c0eb01da0292972d2a915e22bf42728ae8a5bf1f7c56b52c58bb62c0295bc505281e4b944525253883211dcac25229a4de0f1c0524f97808a52ac0424ebf8ec60d0a75dc5730ada11d272bc605009a082a727c13d011d340638e875099cf19bc892498b99ce33744c595de84ab013412a92f49317234c468922f090e0bd412e81b105a20b544c58d01011a36046a98419009a4c3c027814b2c26026a4c5c83705ea32246a98d7d02ae262a673c03d2b5654bc6734e47807a54d42298c969b37213c0914bf785a20b540bb814b025109765fb825d1b0134de37586ff059e0b5426680dc9957010c9294bf79b4a2fdc6558d7d1b4a2fdc01f82f51a6e023c41b88d32afe1b0c6d54cab85ea055c6554d378276051c6808e0d1b2932ae16882cf07fa09c41cc4bf79b36369412e8cab1a6e2fdc2fc8da09a6f32ac6b5822f194e00ecaa38d86995732ac651803b2a5e356a655c041192e54bc2418cab04fe0bd47238e051a6e32ccbd6804f28b132ae6538e111af12fde18382fb0c6609a45fb8cab1ad600fcad5947b19b135ae16982cf00920832655c30705f618cc13486fd0dd60b4c167860f00921a3c1034bf7860e0bec319826905a60b3c5fb8049256e081a5fbc63305ea1bf4375860f17ee3554651823f25e25364a2c827f2f7635aa5fbc30705f618cc13485e117ee08f411c8caa9c8f32cc69b966d19cd384611b926a9b37010c6cd4e0d829e3a9a6fec66f08f656126cdc25d05ea1bac37f82cf05aa043406a971f02b21332686c0a100b5262e16882cf07fa09b41cc48eb958e2af41b18afe8f7f0bd416782d52bf909766d2825d009623ac3df86cd1a191efe6d0804b11d60974686898b03c6329c02892570ffa2354abf87be9a1b329c0288d9a9317329c028898b0d9a366a4c5cd53060e0bec7238d0d04de09a212ec04b1316525c12e8d529b6f024c69cc13324a5262e4758943807a56aa475c8eb1286337212ed4930dfa0c1c302943f176a343403c959d0c5a09744c7898b0c6a261a4a1c04b1286106416982d5011600cc0278d2d1a72366ea2c822f1a1a54c469b4d399a5a32cc69c97b9194534e617a82d5059e57f46609455287e32b425b814701261684ab84d37a84e36da686c2d3059e18141064cc9906e560a4a1ce0d1a5a54c466448eb99ba012c6d2841905a60b540458033009e0284475803d012220e441b87fd11a6250c4a88d9a928734dc16780a108320b4c16a808b006623ac549803d009e17dc55081e51a1a250c6594d3791d6)))) (q (q (ReplayFast.packedGroup 6 0x4a414880cd164e03441fb84df2c2e0fd61149110852304cc59387b90ca61b44b5896e105224f244c38133057e1ee459386530da25ac4b70829127921b3415c80d1081a0efc1fa8551275a1c943d880a90dee14242c29221144d0fd636881330f722c9c32996b12dc20a449e486cd02520ccc34394871f3e07bc0a0813b1f290a4619987b90da25ac436386cd057e03f4b6c83f5021a1ed47f38d331436445c148900f22152e1e0ed820a97032e0499a8dd69703051c09d8d1c93a3116c235854e930f043422242919baa3ad4148803713a23d22097c1330f720ccc16780bf130e34d40978822964f0f3cbb44aa1902e249a114c13b028e4042097d6e1025e070411481aa94cf117c7c24a1b954a0d9454a49d99f26442a322cb0115e2158c53d43f787ee3f940a08f9c87ef04ec09a9056825318cc19a81288453119469e41ab877a286a094c2c102521ee40688a6715421ca40648645170208a4b5896e103561bd44ec943f07ed137e086844c87ef18cc3a283f7089a445c08684de93b303445508729019219145c082290dea299c0d5812906661ee415c82bf05820b3c5c387b50e8a0fdc88b898713b2208c31c873f164d1bd62a892b50dea1424acc854e970f18cc189830b25224e2c22549d993b213bc61b49d9991a0d9462d43f7970e13bc5cd8639168106ae39480c9057e18cc3dc80d10e7a1734acc83f707ea04344118449166a11c42a78745222e4b240d589d887ef1734206830b0c5908a60948aa103f20b04b3780c90c8a03444088551100a1b3c20383f7170204a419980bf0572299c16082290f720454050807720b24a44b6c819310462e1c39f9799166213bc7294b818c8a04a4550872901920ccc05f82050f720afc53382c10c6603445dc85cd170248e408a8407179e366420c86110d8618225e7c63308c211c4217854f0e8a4ab488b81ab142d2e06115862c967b2cf431c8b8097732f1c31c8c2e8c8b2a8439480c906660ae4068864517722f2e03b86869773206c0e5863317724d9c37b86fb095e4ad42e3933f0aaa1a343044bb9857e309a5acc45908ca15542e34b57896a1de438046459036072c20683bf06160ccc0948633022a48e42218333017e034420c943f2f1e1b4c322846988d211cc35e4aa184522a825a9c73b077e208a5a6c07700ce4ecc3174a67857e2a8a50dd0590325261e1de83f52dc25b62484c68d085211f2343c1cb022908a616085d9025218cc343804d1212174c114490981920afc4c380d10bb204a4343804d2c2e1ee45a6845d1b2604bc50d468792121a1a513c58308262ee4887814120c1287e35e86d294375b6453349878d0e18cc086844a8d0f2b8c31d8a8687d72cf431d8b8284530afc105412981a24aec0948461019211c42aa83331b5e261c51c86e92d560b0406480d104525b6c0e583eb0c76289c50d84e326ce287a114c9ab0c762682094c33314721b8c3dc822910460b0406480bf077a04a41998a390dce4aecb558daf0c66034431683f50c660afc6238bcb16a61a1c88985df204204d47d346878d0e5b625a9cb590c6a2d5a114c0cd01920ccc6d796ab017e03443dc92bb14721b9c1149255166a0afc1858aa116a62f2e5e586350c762f3a5e5cc4b16b20d9460b4b53857e2d4c0e58407222e442c2d68bcb0c76310a5a9c2bf0c66103440d86cf0aa2444c2ef9021216a050c5a94ba9975218dc5a34aa1857e2a8282cd05902512cd61128b3484530b04018802504520ae41164229883200c40128633045218a49be844729ca283a3dcc33307721ee4bdd8a38966b08acb8147b987720ccc16780c9166a414c37687b927164a0aaa5c5270a4a2ba23dcd7cf06660ee482990132a96102416786ed048e10343dc822d2cdf0afc36886c92cde4e6abe7c3330772552c15c8408af9313944c04e539a6a443c7248e532f8f1e243414d359a6a375c0a08d449a6b050c0a38d34aa9707040e38b3587722cd49e689c2966b1194235954a96632cc459a8b8f0ac62e8259ac55f0aba2e5a598cb331662156c59a429180ca0a4405157c3817e0334068970312a625f4b5197bd89c62602bddc6e520a55edebd98a630a42297abd9ca6b15da148c57f537da6fa25125a9cb5516b614845a947b983b61ee2bc7cd991b5d5c0e0669702a4ab087c92a578792a255049e054b3806e52cabc2c67708e95d7601e89a296eb13fc5ba8d4eae67168c3bf8d4ead2f53f49e45579847a5e1aaa5c45d2f1d54f63d085c4aa5b059cb99547f80b25d749eb46dd8dba5252040c49900ba029c0408083245203b4b4b5255843600ca2e8c5d100653cce0ae88569dcb3ccc36f8ee4a2ff022c24c9254a15b16a4a9e954a9db33b0404941ef86e2441a0f4c45f2af100160f7800503d13ac675890ad28fe3a3a758ceb122fe08dc76c4eb1847208f47584137891204da9b1c5990a020594244952d26c623b40049784a043415c2ef90208893106422449c78dca271abd8c5d103c15e962b894ee922b1bec37a85168c7b122431e45d58062078437d86f50baa2452bcaca07006603e4270579383ca427abc7c9c320a602cc28a8774af0f05ac60854bb88325434a5d477da5d220dc3be88d32f115e060bf81852b515de611e94caa82f00dca0b8556ab6b20dcada577182ee4d1a9fec03727f95dbe44b8ebeaecf0ef4205575daa82) (q (ReplayFast.packedGroup 6 0x304c56f414980560b040a482e92c090526015838700f60e2442b8433045e447401f91372256551c750407b80560e24199838b06160b04094807b2f6d04a60e5881b082101ee015838b05820c2c199807b0822206c4e8407b80560e2c0e589d080cf2e9c5c28521173100ae094833300ce0c2c20481cb00f6034410d821f019a02fc0a4802b0066254c4c784ef12f500ae01597c282935aac125833480f70ccc094806700f60c2c408840a818f13bc4c8407b866604a4033830b0816205c063807b0f722b24199812900ce0c2c20481cb0f7213bc563407b818e0ccc0948067061610240e5807b08161f740e081f30a4e1c3c1b2812f1282214c0a4420387620d120a4c19f0292046c2ae8a7a83e70ccc0948067061610240e58aff15de031e0688aed066604a4033830b0812071c0e580d10aa22ba403d83330252019c1858409038e07043dc80d10a4a031c5df8c5902360d94b708fe0818f01ec29283330252019c185840b0fba10240e087b901a21c1406381f30c72080c1b290f3047e043475a420381a227cc4f88b3518ad07ce3ee85250e0a5b5c498890b158a04be1b296dc818f2ec45f083b102360d943af92952db901ee03d812900ce0ccc1858409038e072c0688b2f14c501ee199812900ce0c2c40b840a80cf031c3198335018e032405f855f02520ccc03d806708c2116c097978f15ed04be26f855f017e0324063812900f618cc1de8987025e07e45a683ea825f0ccc068855f017e0324063812f025201ec033820316a22f2c2a8890880f718cc1998265250a01ec03a807d03e626944d3803280cf031c064855f00ce2bda0fcc1f917522e920fcc1f9168618d45a241f98c7218ec5d14067819204bc0688129018e18cc2af84df061e2d4c3dc83331b5e08149518067068e07e403b8447287e1b520fcc3331b5e07e406882ee868f26ac4d489a080cf0ccc6d780bf09be0ef44c38b5300ce0d1c2348d98868f118cb43406780ee4ecc033420586661ca46d78205025229e406386330192157c068842f161a4a94a1c86c1081e04341fc412f825204ba063c333018e1c941a3880d0ea1028e02e80a2868f04a4063812f868e04bc064855f01a2298c2778a5e868f072c148c813081d04be2af80c914d1031e064855f16a61ee40688333172a080c1a3895710161c4c14880c717122dc45d58bad173a1484593976f12765b72063c0d10f722d4c26f83bd0abe03241998b9504060d1c4ab880b0e26261c1d2888d018e2dbc5cf8ba10fbe0fe4599807d16f9031e068855f0192255c3dc8347025e03445a9855f01920d1c4ab8291163e1d7c063976f09de2e32063c7eb1276031c52f480b970a2e942778b988523255c1a380c90abe2d4c068880b163e2c9c1488b9c8e271c1c3898b88965f2cf452f480b92ae03443dc8b53130e137c1d283bd0abe03241998b95068e223409483f91016043451c827d081e1c0c36582650aa204bc58f8b3316622cbc5c68b8902d22cfa599cb33173a2d040b48ba09663148483f85af23e52c7e5c58b9f09de2eaa405c10d1016103a1fcc0c901a2157c26f8333022a0fe45b6480b83ea032406885510666080c1de8b311016160c58f8b5d0d9609e25aed20f1a3e1e248e396f52431202e18780d101de202c5ae82ee966315640778b3092af0ccc5ca80c90abe137c1878b530f720344167871f2d5607d43a88405022a2d744ab82ee96bb01dc52e488d96ba2d7c2778b61102e51821a3c12914f105a63af82c90e62085419596d7125e225c982888d2d8205a41a34b958abe032452a4b8194d629b43ef8a6896ff195c19a4b6d94be5184b0c4b3d89de29a2593c7eb0fc22eb258fcbab172a13945c54b0d967a2e0a57bca6514d218ec5294385870a57ca1f5c3eb16fd157e094855f14f3072cbbe461d88b218722afc13309be0ef43dc855f2dc229e409d81411f2129e67dc81352065148e53c85230a4a321253ccc810a4e322a53bc1dd0e010bbe17780bf019a0b3cb8197c508d611b4b518b5693a304ccaa597b28c8b051c879455f8f7204a45a9898709be0c3c1de83f913a2518408681332dc203442af8e391016160c53b864514f22bdc9f792aa95ef2bb4577c4ef160d29e653c8365158a13bc5644a798a4a445c7f087eb02362b2253bca1b0b065a8c05f80d10666019cbc792f3088a2b7250dc45908ba16122afc1332dc2286c2ad92210dd21bdc3d9855f158e2ba453d8aff0236149c1b28fe08abf19142af8b0909de2bba322ca770abb13bc53e455b8c8a1574540855b14f1286e586910e93a3518409980d106660b3c2a893ad0e4a5b2c9a489d103ea07749238c951435289e88b910f0b36442a4e8c13301a24eb49a4855101521c94a30810d13a2325413c8a1b8f621bdc9108b1e8abb15742af8af693a304cc06889d108e2019cb8144df866604a420488230f7207040e396e103961ce439f840b16a6034426f8b810aa21e8413c8b1e89bf5e6439f84de930f2d4c09487b901a20ccc1dd97910812208c0e581c1038e1cfcbcc96e1130e2e0426f49879022154237ac1c1077a065a343d61d0b01137e5988d9c835707040d54129819204a415f8a54881b1f945d742918fbe2e82097cb6d16e213bc5b74129825204cc3dc96e11b820704097412982520a441fb81cb080e04cc59380d1081a1ca437a83f4881b) (ReplayFast.packedGroup 6 0x9dc094808b00ba25949874129825220dc46995df19f904be2d6910482530bd416782d51b6d01ee30094ba80eb2bf457f87df160100ae06880750056064c03d40bf8ef24dca03ac0750666072c40d80bf03fe0b0432a84110616099205fc02b070e0e2405f8a54822b0eec15c8410817f00ac1c3838b154a064c0158387154600ac1c38379152a02fc015838715061d7c16487310e1e149c40d81cb01a201d4015838707120e2c1ac832b022a0ec4101889b113e250409787910fbe19ec0d58b53250e084c44780e713ae04a461441ab9036072c068807500560e1c1c4838b13b630cc2e285c716b2299c282959305d25a0208ac81b00560e1c1ac81ab022a2a9a125c7df154d06ae40d802b070e0fb453841298b8e0ba42e28a670ae615b42aa95930d1a5a0208ac75f03961f7cac7893b260a57cc2ac85c4817f206c0e580d1032600ac1c3837906b22f2461c8c1506561d7c08a8c3b0fbe02fc28c8129027a4f6a094c899128e57cc2ac85c0822b03440158379070e3054164819318721cc440d835916a64a1c1f68213186a2edc1d8820301ce38aa05fc1cb01a200ac1bc8387182a1d7c0c98c390e0a206c1c48359066604bc49d8897040604545db80bf049604a4b3081aa87db0efc2bb83831dbe1bd20c9c07516fe064a1d2c3bf07050bb63b8924e80eb034403a4149808a0522127c77f16b5091640d86da825b4a5cb354075825a072c03a83f8825b04b4015807b870e01ea096c12d03271c7c39c802b06660b3c19a875108020fcc08a8823049e2372096c391025905a602d9164825b04b403a802b070e01ec0e585c680cf148c033412d80560e1c40d807a819b23bc76f945680f72a7c55184ef153501d6096881b025a072c2ad802b06f223bc015838b025a072c06883890aaa116c23884690c3a0ccc17685b5019a02fc094807b00ea49545a9852109be1bec9b3407b80560e2c1c4812d0396034430e82ed066611a42da81292662518403d8633070e01a41bc8359032605a41f7882304262a9454a8aa314e22954541875f04060cac1224169a8c20e2c319838703960de41998168832751841c58633070e072c1bc8333055205a620883a5077e0eec5488aa5152a2a8c5388aa715061c143ef816882530ef4094819285db04b40e5881b0b8901ee05f807a84970ef41f681298142104203dc12d025201ec12580ef0b6a1b6a125c33300560e2c1c4812d01a211c4094873f2d46033494384690c3a299c03d82cf07fe0fbc411938b166a1dac50f4129805611a41c58389025a034430e837904961cec239845d0252028417681ab0b1104a6199812d061e04a2239c33300560e2c09680d10712092c18785550a0a04a4176c1cb07fe1712125c12d0396092c1df84690666201c20882cf24860344b0182cf08862372125c02b05da00ac1c58389025a072c068847108d21874533837906660b3c12580cd08e60ef41f985210ab714142e245218b121712239c41d059e208c9c581df006511c623084710aa911a609681cb2931092e9238b56829309245c3412d80560e241c580d10aa101ee0158387071201ec068885680f701ec015838b06f20e1cb9b88ee80f700ac1c4838714aa00ac1c5838700f62d4c23482cf0666376cb9b83790712092c09684730291137e17481e12e0511ce1de8cf10afe065a0a4c2cf00560e2c1bc8389070e01ec5a9824b025a0d6423484df154219ec0a484730a42208c1f992a88a431cfc2ad8e49027a3482239c47314f60ec456344df8cf60ccc36686cb08220e941de814928c24aa4239ca7b15fe2bf45638b0102361c143ef92bc88d30b3c015838b06f20e241c3807b16a6092c09683f99036171a177d2a705de050c7ce42ef827a4a9a102c04502e6020a096d737039607041f8922d080204b40a48204849701ec5a9802b07160e1cb9b838906f252640e581c107e2100409681491046081639c873f0ab6348472a846907f101ee01582e9019a01ea0d4c3131a7901ee068821b00560e1c1c488570716081436683fd07fe5cdc1bc807b14aa23bc2e38473254d01ee102802b070e0e24068885706f20e2c3668aa10d860ff41ff807b2e6e0d141258b3511de171c0fc8473043e46840d4908319d641c210fc8df20bd081603d802b07160e1c1258ddb07120de41ac8333040a2a8417780d110ae033405f82e909be06ac032821e89bf0c2c094867b08e63ac45298a8f15122a345458a8514de1c243f583b102364af2239c9d12f6d0bbe068833306160bbc360810d082111a623484730236298c3f58a6a88e72b2c3f58ac688d329ec3f58a7e87f329a4564811b14f90fae3f58a68868f00fcbba42ef80560e2c1c3833306160e2403d8129040a2a84b2a885706260b3c9c583450496376c1bc80cd017e0ba410d821f03562cd417781f914be298c5988a6a85df2744177434588c211cc34b421f86160c4c10f42efadc20bbc09a81a920fe51ec82f42efa0223fbca3d8fae8497116c2368696843f022c3b5926e840b0ccc18586cb0822043406680d1040a086e23c8434840b00ac1c583870712376c199830b0d9610440e0807b019a034442b86bf025202fca3084450cc608941158953255205243ea87710dee1a1a0f9c065014905266ed8a1b19c2161203dc0cd01a200ac1c383890442215c03d8149049e01f4550914515c6))) (q (ReplayFast.packedGroup 6 0x243c48c922f2326492c131c001012106ae7609338823f09dc548409f850e124c04c40719b1a047c1178035060e0bec17a825d0cf61b5c36a86550cba197c04f826300e206ac749804d04fa33046658cb30cce2fdc20b8c9f2eaa13fc09e85a1248906ae33d805b035509f60268d8504ba19ec13c803504ba0c8417a815705ba1dec0dec6812dbe2462038c25d0cf60bd416782d5194e06f413e804d1b0a09e4190815701aa0b7407e877b0d0201c4489427d9b6637bc6718485050e014404c41bd807657d4037966d0ffa294467b409f84ba096c6d586670fba0bd404f887f04ba0b1413e84df107a20d479e92cb12425d8410981bc84fb097417a8d551b660d842f281331db1027e12d86330cf60c1c18282d3059e0b5420c8d2d2652487415284611cb609dc5488a4515262a8c43e831f177a4c546e14057890a199c48788cd1e2e24641eb922f050e4a7c925809f055e5a441d692e10ac2015c3b0964a842712143338f17245e0a1c94f924b013e0abcb488759075a4b842b080572c9506f666c94f719c504a602c951e823f36346bc811f006a0bd412e867b0dae1b54094815905ea00d412e867b0dae047c6bc86d5025257bc16782d52bfa0bd41b0803504ba19ec36b8d79023e0b4416781bd04fa0d0c5a58811181906f617a8361059e0b5402480dd096e06f49718cae837b4b8c6b98dee82530bd4183830505f60c240de81290266055c6ea85a12682024a094c1bd05ea04a41b0821328690d8616782d51955084e12e82f506860b743bd97611232464c10995831ad10d0e6ab823719590b7616882cf08020e72109cf3d11b2533a0decdab04ba19ec1ac82cf037a084c0998ed90bb235ac6b4827d03ca2a4a109c6f90dd60d643db812904fa30320dec25d0cce244479e874082531c5c0248d36823f35e409480351b1a097433d86d50c66047c16e83590426078c13e82d1059e2f0c5e0835b06c62f141b081bc842704cc12e867b042635c438b8def00b621f4933421382660974333825d012620f479e92cb0d02084c15842dd85ea055c6be411f8c66097401a82dd023e0c863338daa85bb0b4416783671676205c0de82dd06c60d9459b42dd85a20b3c5e9836d1671047e31987dd05a20b3c08f82dd17be2f4c59c8805102e204440d8be917ca2f9c5f187590e16540429296b885bb047c319825d06860f9c16e87dd0ef620443fd88090d0226e45fa8bf1121e4f6ca80878b07090b7608f82f506860f9c319825d0cf61f7416882cf05ba0e9c1909501126222141d98bc517e60e7427743b38802201475f8c0b09de2f421d3cbf1074e201449d976f18110b763ee88170ffe20545fa8bef07660b7449d43e78c661f7444d889f12662504a8083b3074f2fc440883a687671f7440b881506c22fbc2d09158874f1f745f88b47180e206c8ac852518050d0e3ee82cf17aa2cdc40288171022206c5ee8bd917b62f5c3b183b30e0a14941a195d90f1d047e17a819f0fba0b4416783cf023e2f4c1d3846917b61d7c1a18899128e22a41f38bfd17b21ffc40a8bdd17ae1654b274469874e1f7440787fb10122f5c5ee8bd9064e0f9c45382dda60a1654af9411f879e18cc17a819f04ba1f7418d8469074e0f9c45588a71152221c4998897260a242ca80811f0ef61fec40486811392302448793db0f1657ca08fc25d0fba00d4183830505f60c2416882cf073a377424282dd1baa456475389cd1692342408f888885bb0b744e68b49180e222440a851d180913be388852105b511a61e7863305ea067c01a8307060a0bec18482d1059e2f0c59c846917ce0e742918ddd1baa12142774523879e0b4417a819f0c6611a45f3831b04ba19ec3ee85bb17c6148c3ff8be90b2a593c983958a8a470b44167839d0fba2f94959852183c609f2277c2d1136e149428f954e88d30c6c3ee87fb10122fa45f28bbb2b150d9e16882cf08d20d741b3446985a20b3c59b835b16710ffe1908bbc86c3205c4048bf2837b0d643ee830505f60b4416788051022206c2048c0b17ce2f6c6038c0506c254045a4892f037a4c14b568bb284270b44167835f06d22f4a094c03507fe1b5a01ac21319ba363409495df05ea0b3c16a88d3106e024404980351a7104a61fc8d8d02523684094821309de0bec18382a904d2329c99c80372d1620f464b84691e7a5602277cd790426262c6c644df8122560c01f8d5888e71764183830505f60c2466385df0bba328c1f78cae88d3176467a85df0bba336467183ef809a5cd2109c21308d20fbc1098d8d1af20bd424c81290dfa1be418383050d920a5ca9493b9070605dc31686bd0cca11cc6598cc3193e105ca68895088e700dca988e050906325a234c67b0d8609746de421384260ffe33d83f984ba3632109c2a90252369402d856b01161bf437583f9042618243058419009a4c3c0278ca7047e5162109c3f905f60c1c154826900b6084cb9a804d0355084e17d8307055209a41098277179a177c6a943f9998a38b499c883711a6254470443ef81420fba1f9cd0d1a5a37921f7cd0d1a5a36ca109d4f5060e0c1417d8309198e08e465141298d8a04a410943ed85a20b5427c84ff2c5a344a109cd8d194e4ce441b88d312a24d2c70b41ab995e3794a988dde825304a412d87171b1a361cbda8d8083272afc1ad8aca82531afc36380431b1a) (q (ReplayFast.packedGroup 6 0x3dac8ea84870de6477c3cd89af0b16154a379c1311ed64754537949f149d04c67988a6f149e57e441a922f007e1984a52950902c23f2c23581308cc329443798661151a3dac2438a88951b294424086f30cc22a2688091168cc3198420c906f20c63c2c77b46f38cc2294420c86f320de5ed483146f38cc2445c546802508c61bca528c419237e00fc88b866120f6050404a8839116a2a24528910508260eac212826f0bc24362544c661222e41ec5448a8d881e53548824a89a3aa19840128c9b278e4832542c0c912d929be330904494a3294488b4a5f8e7a0c3c189873b26352946154866106b2103ca6a477d8efa568a527c419224d2916086968c8cc3198450fc419088a25e2330ca1f143604344bc8419237e0074012807f12aa19844c884f325c5287e50d8979143e196c4c84a1f9436287c522841b2c3a260427292e2948b0074012968c943f286c4bc8419003a00948d98481021a01fc4aa94110cc243044c8803d09ea268a50dc9790832110a4f9c01d004a5a52063c0c712a527c635f8442936f003c005922b245e26da100c4970116143cbc2407b88f201ea0fac1f5040200ca4f2c05f26cd278e18092f893b72dac1ad836916e5275e6158c2909d230c24e8c6e929e50e062db939e826300bc0958381026104de2cc8136939b0364bd780d488470124174827302ae108a4e4c03b2e8d26e69ad95512afd26de0b196a6935713fcb1b49a9901a0f9a4d3c50d2cad2696287965693431d142d88c708ba310742e8409f813e0a1c00092689317069447185a70efe0a1614293fe92ff0cdc160897e930f1f7c3ac958e80af015cbb0497ba52613c427a8c3892af27943f689e287a30f440169510928f144424b94f8928303ac1e58577032e1f5c6e085c2927711043164933877a0eec05442b587760ad4208492f8772102a484c15922e50aee19b82bb0815239638d9000907f20fc049470f89b6351a08dc11b0e1d237ea6080aa91af16942d1907a90e31c540f28870919f0cbc1c3840a919b194c22143e587ca372a45bc479085d22ae2e9862d083a00ca454c1512b6521f63bf85a710f9229e1ec81412d39227e2d397a1280922763d182e904e6597a44bd3c90abe4f72446c5090ed21552444c2e905d61cc2443c7990f5250fc30284c314ee1cc2442c487134521f699989a290af16ecb59439d8e020d2c1ce485395fe2bf43f68ad290831abc40e480ba4da1d34b0b4807a45e199c448800d24951efe11c93808ee712fc92387728f733f8cb9b47919922324c3f68c688f1f491c25f8dd12b251e2e18082fd03350e4e1c980d68ee3012c23b84c7292d1dae28285b5256e15323b1c32f066e08323a0c65501051cc6139931e8e2f1e643d493728cfb115433e4237846e00e4292471386160bf413446a184321a84496470f87624c0c0b7885b11391c2e1de819a8e13085415582408dfb0f6c15746f986ae0e7237ac5052d911bce159926e8dd7144409546a98b1e13ecad0469b8cce54d2343c1530a165c8c47d819a8c73142c05995028bbb557c88745c1a8a205dc0a5846527d915cea84955112a115ae6cd88428abf02d4024815d05d2130406e455d80ba48a22adc55b175a1fa45ce455b8fce1fc45d0454988de1e9ca70454189220a1c3de86a88a7748a40cb4539ade62394a004073893201ca29ac15f2db22972293c48109a616542b3452580a250cc420924a8a4716844d1452188823a4a14ac7d1052a1af2039c53f0a72152403941eb8cce07aa28ec4c50a7512e62ec803f097113be3a28b8289bf04f42d084d7a6e2127a239c03f027a13fc45b446988962b721fcd6591f210fbe36085c687db150429a43e786761d3a1d9c3bf122d06b60d68525271a56321d6c71106d20b6a1d4d39b2d550d0638e8340874f011c92a931c870b143c2bf436d872e4aaa07cc0f92bd100aeaff802a84871c540f296230485036e06b80db05d2057a18fc4d308aa114c2ca88d711e2159434d95e32a8210da17dc6670c790b7629e84cc85ab199c24988ce85a318cc1d542cf82ee4ee2162cb05149e2bca152c3ed09f6389212ac4411c7d00d601a83f880e309746fa403580e20b5401a82a50da209546c680a1058a35cc66642c58142403c3df8d7319810b0e24b85b703064d2212ac25500e20b5415282c31b0206c464d42c39bbe523c6ad425580e200d412a82a505aa0eb405081b10766379201ac31f058619ec01a86d30fba0b54038838505660af415f86f301420a9417a8e3905f60b741b686170dfe0c2426e82f5033e0b1416882cf074e31845fc8c6d189a314462a826d0e6e0ea41ad84d7221d0e9e33d86eb0dfa182c1f3836d0c2e31da17dc307060a0bec18483a687cf35cc239431f8cf600d436982d500e2028418f82a4870b19ec03882d501420a9401a86d3070a0c7e18f8371076735cc657431f80e20b54050831f1bc90eb61198d3e870b01c416a80a1054a0c1c18282fb06120b0c1c283a79ae6331a1c2c2c3006a1bcc03882d501420a9416e923306db35cc65942dd80e20b54050844a858738b46fa807105aa028465c82a50cce0dd416188bf1ac2069477e82dc86cf18dcbc94343a43e4ce2190c7e715cd0b5616a8d8c863f0a9403886cf197238b49408e3285bb01341f782bd1b090b564c58070854b00d46d5429f853e38e213ec6670cfe) (ReplayFast.packedGroup 6 0x2a244cc41e58fe22642018c303061e1022017c0bf102202fc01a802f0e460eb44cc81e500622612063c0bf0832106c16e4031817e106420d82dd005f25f4018801d004a00bc063832b12a602fc3b3873b083a106c01a87010e320e4a063c999018e07944c2832b94de264405f84f312ca255415f838f14f1079609880bf0fca26445168240818f02fc018801d004a00bc409880d018d02fe4ca80bf06b600740128a1f00fe020c03496a307220cac40a8817071a196c19a8beb0e061094bde89c5144a27a44ff82170c6e07941d4442586b600740128a1f00fe020c195865b2d3625f21d4c3692add0cae195899087230d6c00e8025143e020c4c684190c96110a195c32b06b6287c018802f003a00944a9807f2d4613a44c0432b86b600740128a1f00fe5a8c05f80830832206c46684430c660e444ba80bf132a0cac1ad801d004a287c03f898113120ea46228a8512b10ea61b587dd0e0a1d24498890b100626644c384ed12fa25541ff80d112d90e461ad8960871b1c6c00e8025010601fc32b8bea86f72fac03f4379a1f20a1c793436786020c441344363a6ce03dc2c2435b942a286a18ec031003a0094017839312a5090e18e824286830d8490a4339833e34c2193c135136d0c160ad885685db16d437a42df8e760bb216dc4891b150b2601f8424858f0a6431242418e3226a2119c03710d908b608797a68407019475141c789024cea0e2c4412e99070609c9394823716d495b4115807a5a22071c19f0465038620b977e819f38349d540bf932a04c406780bf00620074012802f13221fac4a940bf81c602fc08d8339022a25e45a7802500621064221864b045a11142e2841b2c3a00d407089990e760efc2bb8d47062d046e4bc80e3017e106400e8025023625fc4ef411b81c22662067c0e3072225e205fc0e3019e02fc0e48341005e00740e580d6817f033c070846b0836118c08d830d060a0efc1de83b9017e0fc451889f7136a161438f84dd13da288c1b1970e8237046c067833b0816007401781c1071a233c54641c182ae038406781c128c20e820e0c02f13ba1ec4120411b87fa033c19d8031003a00bc29f82bf05820ea4b0980cf0a7e0ff401882bf05820ea40e081c7019e00740178a4f039d038e1938974819f0c9c4ba813113221fac0708031003a0094017895302621fac1638133033e11ac01781c5039604ac4ae899912aa033c1208970819f038c1df82c90ebe0d941d882030236226c2ac80cf2ef631ec35b898d043225a2163c37b0392256215cc3b9065e0de42054241877e4b02070c0e1132a23bc09840bf88da11ac18783b9017d03861ad8391143214fc507835b072204c43f080e1141a0d0450440e182621f841ad833b0e66106c50692790c66192432e8a11137e085ca3089e7058e0c740f2824114164d9cb5197a501c2266c4d682df076e220a120c1e5063a085c09887e1141a1c343ac84a9057220a443984e705b609044cd8359055229e215cc5c90e66241c37086a1058e0b244f089e713de0ae41bc979086b70c9c52889fa864f04c419387bb0fc628a45288a18864f0f3c09889f314860d9c51d844914660c9c31986350c521982193c9f3148604c41b389cb079e28ec1938449146613d42b78a2108320d6c35b84cd0e2e241c43984ed09ca110c4cf8a1d0cbe034437989eb03ca1c221adc9f3148604c41b389cb079e28ec1938449146613d42b78a2108320f144fa84ed09ca1114221899f143a01a4325865f01a21984379835b13d5133634c86b70d5e1c5c33082191259112609883cf06ce13d420c88cc86cf27cc1b38a190cae11221a0c01d005e0d0468084cd12d50d9e4f9871d13e6290c3078a37124e28644a689eb146600c400e89cf041a0d9a307c6490c51182632d874c86b718dc10b835b10e114fe29f8b0b0ca2183a29fc68f0c11133620c841b0a7e13324f9ca6f140204c2224c9f308912a3606e834101a928a651487ed0fce290a544c73b0ece00d49b947b1ae361f5a1bfc7250eda0dfc3d84609883a106438d86510c1129be5288978941f283c528c4190cb6110a2b7c41b0add1c7632d8a18899b1c742664a4f868203721ddc3bb053928fe2bb87d68c5310743144a3587420ee42084a2d8cb625e24e5c9cb14761fc451642dd8e460b72514ca3f0fc628ea50ac65f12f128063f6899093bf01fc22249cb8fda1fbc51446298d5e18a24ddc2ff24f515be2b784da875b1cec3b3937286370c6c1d6495792fe0cdc08a86bc91df1f7c4c8471792ae277a379c6f3139d183e20e841900620074acf871b0c1d19863308a368de726ec3f689ca8cc328d43f68a0089eb27ec50a87ed1431116e0b3943c826304c44b242b5866e0ad21c9c41b132213d427489552c3a26021bdc031003a00940178952826319840988393096e11ac00e802f11de05441bd80dc87274b8c527413182621bcc52795f9106e234c4a8900c8263293cafc8839116a5ba4527803f2bf220e43fe86f3003a00bc330839301fa58ac235845b083a106c5448131199e3b746668a5082631984379813114de293cafc883711a611ac22d8d0d2c1e3914720871720d647e2544ca4f0de629bc09a948a8de7386470b8a4f0cc211ac22d841d08364b8c25b86f323be29463cd906a8de734645274131949e1984235845b083a106c0988e171c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10da1f4c0b311f61aaa1cec0192a390cae1ec8e12856b0ad420883bd27650c8e927847483eb05cc0e2411786925b8208ad037073a045415486e10a3a011c05081f504a640fc3c68ef711de254446c88f311a620dc02c83910c3215ccbc380e70e6e133cac383b502c21a641468d2b0c1e0cac43a88792a86125428288a50e8e226442d85810b124114405816f0b161eec3e787d1022e32243f987f706ae0fa41918be491df016434c82a90ae6561cbc3839101ce186481d83b509020a3443c954309be555a466d7b9213d1e363c68ef691371204291478da07e51fc821439d822a1b1c1ce46578b2a268a27ac44104be011c2ff83efaca60344106439d8dc2147422081150f1a0e74749903b2086199c98a832920650e763c6843d207640741ce904285df169c4ce411585de0454370848109ea07d444d83ef094220fc46688d1245e3bdca8481610cf65c8c7c8811d0cad2336a9780010902128446888bd0876184c77b922f2a12058441f8133158209fc33d903b0c1e137ca908f9108de4f321f7c3ef289241021f7d52f20821204250883f0cde1814000848111a222f421d86132eda10e4267922f287e0bd426184cb119a54240b083ef1a5e183c9c98582919b181423c8cd50e3e3b1244dc7671ce91d7e39e87390cc510fe0b0827f087d14563b4851685df045437081f505de14545f6849901160bd49e485d90bea254446981a50cfe1994ac98d2f248d1456a9780010a2a5e8c81e4515890220fc099890d1f22137c81d42ef83ea126404582ef2a5e00045f6847709020bd49e484c70c0a17d441f8d4b0266491cbd1888d0a9e155484493dd112e16d44e842ef83ea54bc000848105de5e8c41f90890266243409642ef89020bd423c886d0cde50fc30284ad0996254441f88d1117a10ec309976d05de1d7c09e8f910a2a1c04bd18d488ebf5e8c83e42ef905208047c88701027a35120fad52f007a407208ac6e109ea0bbc81881f520865b1c44d811513723c0a08ac4410ebe04520fac1f50902410cb63889b119a524c3238f02919b12043238f049137120472e8647850e329425041f59cee413c77c90512926191a00ec01d03e9080600e8200911b007444643ed803a0fb2449c01d28190e9e00e83a6844f0074113402b803a00aa07cc01d01f1220e00e8e5a90ef0074aff4873803a5c0a438c01d2f1d21b600e917e90af0074bca4829803a528240bc01d1d75204e00e8dfc901b00746cc47e9803a36a235dc01d0d751efe00e930e8ed300743b447b1803a56123bac01d18f11aae00e87748c6300749244585803a5222178c01d05e1146e00e86aa88eb007423a40bd803a02f20fec01d03f900ce00e8032873b199c01e958325ba20d441b851b2e0d0bbe2c286e109020e7431896c72a5e55fc41f800111a604ccbd181a5210e528c48685d927920bba318c01d01161efc4a8952f08ee234c00081a52f46422c9e484970a0a1764a5c439d8b0a13d437087b100ba19ec04582f508820454060c01d0882011c12d80850bfe594c065893f0182132c261810901a2076c0ee82090c6209e433186d70e72205c404839d062d1efe24090832a5e137c41f80011f22349cbd19661211504563df933f02291efebdc902e822b1204abf8115107e234c81481a52daa03823d8c4811d025b1c73f952f022a20fc0008e7302665e8c2ff8e7d279224346b745858dc213d42c28e748ee712dc10d45858ee61e342c290912d8e423a2c2c4810c0a325c250883f0002234409988bd087640fc30b97a321164f2448696a50b091e36a4990408ee71e34a4997b90ee51e36bdc902c8ee7120481795fb213d1d9e220875f8bfe096c39197392ca60344b0d47498b421cce36294de8e47110491a471f84e6221c34b471dacc6110c00d4719989e421238bc25326125c12384c3d1146a0e8a25cc04f097205ca37ac5e129291bceb6c8f9a8dc3120466d90348d43174c35e466d8f964e22330c5012b5919761ed8c1c8caf016420b84870ae62544af5839102d6234c13f8613207a224c33295208ca34f3c336464984fe1922325d22f2895192630995208c8f51fc8264629a9fa4e8a312c77706a9147627a8e74808301043df4073803a2fb423b8499011610c421785f500e614743b9460faa8640f22e4c0692531161683f94ff210511b623690428aef536c46f456f8902571a29fc5052aed13d6a989036899b051c99144a98e620884b31449183ba083a236cc9b206d11ae00e80b31a1d0b360a596e085970b2c166881e8443088432392a288c705ac248813d2879116e25b96528893318c62f84e918b910963f187e7160d10760b081631e39106e02c848d2812000ca52441988f65cf445c43ad807e131c84a43a9aa7e4d62115c33103fe36ba112c01d044a08ac0194393803a245cba9838287231204b0a438f882e13ec9d7438d826a51049f0435ba61628bc7c8432b8ae65e1caf580e7076a21da18ed4f5230a08fc11e90ae817f0da405f431b81160a8216ec951284254ba0f2c14308b506b61b581ac826323444a840c786024d3a05fc7110636576c3c6402f850e009601f9476803b29bc012801d12f10096063802e803b1064221801d004a1114b4696a303c900be0178131017e202418e41e593225f244be402f805e0b744ba81e513090b7605f8719130a00bc4ba80bf0fd2) (ReplayFast.packedGroup 6 0x190447e870d0bd5183e072895111a248bca8481612f0e133caa1947f00b25ee4240847b2146160441493690c1e3e8a293d7b92136120407297b9075a51fcaa1895111a620dc468922f2a1205842939787099e16040b09369083a04522c0d7b92139149e87690e72bba141485f883f02664f349bb87f51f650eb6bdc83ad0b02426c23d97b912a2234446586ab011621b440984f9213a1264bd18527009e058405246abaf723c222c0d7b901ca1204afd90a2875b1604bdc909b2f724284072895111a620dcbdc86330902577464b8093000204ccbd18f09213a42541d6808b2792141423b92530d5615522c0d7b909022544469883710563a5486f85811e36325c00097a3289e439c7d994850fe920aeb6380e48feb571408a47e18d9e16f23b2d10f2abe3b9a3b0c4431d5a21fc79a46519f52557c85e43b1828642b2093c95111a6213c41b8481082e04f427f952b1c9e000400183912b9e049c30a8765076219422f8c6010be2506a3adc147107d183eaa681148ad70f2c96844458ad6542221fd22d1479039621f848101ca1fd408a40e5887e03941d59487083e1114afc8481106a20e441b88bd116a234c9e2978909c613c4a7d8adb1496013caad80ee887f10fc811843f0b5e120424f88d1245e234c41b80e52f72183c9a287332a8654249f081610eb63a1c74895331cd11d6e9a2909f087a5a4c85a90db2a663eba399ce8301423c22307c2a9090216bc811849f0c1e234c4688837245e54249f081611f525c8cb4990ba8cdb56cc9c5443faf7210fc336953101ca427c08a95430e661d6c12a875d89023a3c26f955f1cd11d6e12a8e908e67045484f954326ee10f4748466d887e039408a97b9213e19b4399875b006e3e1c9e581331e12427484d890d29ae3e8a3adc8f704aa397a399c1150cda5e8c460804f2e223a3c363831f1d2919b6336843d0e6600dc7c393cb026611dc784909d0a0a16dc9638d5113f91cce9bb8e908cdb19b44608e828cdb5c4402797a28cd305641a083808caf131cac8461f8a160c122a1c369157505a67858168835f01740218a4481cb5ed40d780e50cae187c8c185432161195e0d78cbf2125187e30f81af0cd2195cbdc90af1d0a408c33646578cd206bc32b88c11d09195e01e86568cd3187c0d7843d21fd187e0d790f48bd3187c49686690cfd06bebdc81ae8a8700f444d41afa12a427c07290a3035e150c2f4875b1d0517a681188c1022a51a49bb90e48a8755fc468922f26b61204a988e832926110478c90dd10fe147eb8b8114835f55fc468922f26b622f446c892111a6069484f8481082e54c43338c970a86528cbb0883f1e2e00043ae870d0a3e58a421d84d10c3617a447c882b19ae359c3998ca0835b199c240805926b60a1c0d78843109259cc6528837034a038496584a301265d843b082af2d221f8438681ac8e931e249f39314863f0c7c24085a1093e234420b94ec8e67011c02e84410e824872072d7b901ca4254bdc909f0e6610f4a988e828e6712043998749022a16bc24f88d3106e325c00097a3268a5714b4990b521b659847d7473384c61204a988e8f1d22137cb8b89751cd1098e24097a30002325a072c0e50902098cadb8f0c84c7039424082630e6656dc3adc43d213d1ccebdc95311cbd098ebdc82628caf120432b42638902427c78985a1093e234c41b82631e2a1d6c72f84410e66137c976475ba046535c976811484c7098cbd14749888221fa072c0e5119919b69bb811481cb0394336843d087d19b6a9897b91d05039607297b92135039624080e5213e00f429140e581ca26d4aa1866d214e458401e970b11a620dc727956b12ea3f3a336c4411352120485784950b425c2c26f88d11f4a48bc45e955f0a2254249e0866d29bd039607289a9213d0396aa189b501ca10febdc909481cb524c220843f0d3226a43a48481082e43942d0970b11a62344aaf88e31f62353ca95875b01c9262e01e85a7110910fe2408441113e1b142d084812e2e04544d1803d21d2557c26f8fb4813b016491788bd013a10fca84489f8b4e128c469889f1316116e2ec845a936f117428693a7265126d6a988ea12a625c2c46988372b063a0a4d6d70b25de234a4d4d6eb2b05267e240883e93234f847dd4073893201cc4c8844a9337546c2db817b2b3603ccba0478d8f1a3df24ccc4fb0b1e4e0caf04995844a24ea4c8cbed1b3e17fc3c78434931b19d42eb49899e3e016c87a416982d23d024c3ce9526d23a424c2c7a30db126066e884749193365c8a28d951e52521483391432d9e45222d4c5a90229039691788bd246e155c14085cb0c3e039446443978cde21d424a869708ea0e5c3d4850d14ee083a4bec173128925e62238a8692eb557c08a4971aa863f5a4b6cf231f765d2c88f496b81423c8a4b4cfc11052450a4b2c68f2745258602d8e6092bb550c8be495988ba11643e881850b110986a40826119fd2556aa1911e90eb125443a49538a1e11d2498d42f1e11245e24b90e2921748ec36485c6838b524c13c81c4920f09ccaae48ef807659b244cd3750d7921d6287867708e91e3602d91c48e8f06342888c872cc252d2390c08b10263432370c47b031e54f4a4e460f8c1e3a22355c6750e410f76195910507ba43ca307cf0d0142429a2c0d0bf1a1a3c6a28ed1231a1a3cb221bc7350e6e)) (q (ReplayFast.packedGroup 6 0x3942408127004e444c41f813b02820454b908672804f03945f6825d008a216c09993c9098e157c3b882e90bea48fcae480dd26ce04340138115026a3bc4691849901e9216e072852117da131c0ae855f247e2facb0e8a60824f097420e813101ca049c4cf843ba2263d640a3843a824f107407281270e4717fc12d82e92c361c8a093c25d083a04c40728127228e09740a1813d022a043436f86739de2348c833443b9efa3934833412784ba107409880e50902254446988d1106e22f404780010876184c09385f503ba2632093c35904ba03940938da706573b7c9f28b20824f45448a381271f8d04c607294490261098e0a3937082630cac0988263133e44540a3914884c703946d6871e82630394a24826301ca11e4a1f86050986132c4cf867302611cc6aa1920e8ce7039491788bd2a12155c0b0861307c219cc886813b2a8625a2339c133028e04f46bf8fb928d61c02131c66f01ca11e430282730ca21b0434b80e50c0a011424087310ef6098a195c0e528920cac33991028e3f50fc26584c328ea11e4302871e8ce7039423c84810ce6216c446811490b7440487946738cde039423c8605090209cc34b885b0de2337c443432b89020cac3398895022a20fc6998d071efe051c7a64895907e223e0a18141234519ce19580e52926181402282730c220f84339473182ae1cc4174810d2571222602e956924dd19ce6d680e504e6221c0728479287e181434b867327c90cae072847911121204195888d8de2120441f8951192e234400088bd28de1d940a3813b1ef220a477747659e9204f43b246f1a0ce1bb4378432b822a0cac762883e86572ed4a49943f0d8220fc30485c7081e0cac19c81430282167488b9251233d1ece3b486c10f65222607286050902216c43cc1570e620ba40869782855716f495482aa8ab7156c5bb46f1a0ce126443694850de25dc428b485b8cde11e430282730d2e1dec3608263a87e2ed430484b7022a171c1d89493110e392c1318e50883b5ed489197b5083921660a38143027a444c08a878d1fe9107620e91248b03051c09e96e5221d107635f97b522465ed42c0825d08391c262408951107e234409d922f2a323f3a20ec95111a248bc45e841d2f0e54242678161224a18c408a936912a918c6a8481612e46264220ec0e5090218c408a87090902325c41f8001088621fc7a2813b28de3ba420e8f548e1303943d6815b04e6043417484430846320c1d1887f01620fc467295a88c6318c488091068c63067c89282730f5a1b04174815d0e110076337847b0c6200723aec1c728f2050409d84b7022a1cdeb988fb68b035ed489197b50eba045439b805901ca254467395eb0722234413f8613245e5424892911d02c216047dd93f1059a043423286df113120ae7ec90f30f1b043436f475d8e6e1d749c8911c8ebb265c3ae91468e6f1cdc08a878d2f6a44923fbc9851bb51e3612e80e50f1a3c8c3facd8320cd1e363c6803f09022544a3c88d3096e20dc79495a52e623b8a3c6c0e520ce1264bb8895111a620dc68195a51b2d1cde24087372e2e1e3239bc75d0e6d1fce486911e8ebb265c01f80e50902071c6689479026605042ec84b71112443239bc95111a620dcb49911c8e6711ecb9e44c989925382355c26d02ba157c174879b261919c6b31815d05d20baa07ac4c7248e54e4ac94073811611dc026807281e3131c446889681d7103c4b9401d8cde11ec046850b02a65c8c059847510da23ec0cd80f501d603c436f801d101a540c6ed465184e63e3a320cdd326ea039a30cd70516423b7ca5746158c664c9c19289a089eb2fb402696172eda555209fc4ff027d0226b888441004613d4044460f85ee039200cc0192c1117ae339895287c319c4bb643b590da14242838628844b089445543ad895e136a155cb4f129a293457e428d8932022ca4082fd15160e4c19f83372589098e2d6969e81cf12542c4846f0d790396a9880e505560f84b8588d1117a155c30c922f246e54241da947f04c60aa4240828d10f2216c26f82ab07c25c2c468922f246e54241da88bd2782039c4698837075a5a4c0b7441d99a6053c4cd43e1af72426c15597b901ca51fc13183e12b4e20dc02c82a90ae6561c1c883b50c320a3443c885b083a03941559787099e0164ac38573076a039c0b083ad28fe098cbdc811502de4da44c38c89221e0ff4b0643e1af720394155947f21450eb6aa182ab84c65ee4399426384c65ee48494263875a0aacbdc80e50902254446c88d111e648bc45e826328fe57acbc395090aae160413f828105061cdc07386132a86428c33785a12e12427436084950d7a1eecb8b811502de194442c8479105233ec7da888f0e8a0f843fb45818902137a1d6c0e504c651fc02c82ab2f7218cc4a895eb2f0e0e4446988d104fe133c30981a5245e54240b09543075a1604a9084950cca11bc2c490a10f964ffc85243ad92a2234c41b97b909020eb426f8fb32d2625d2293c1772b79098e15597b904c642744a888d3106e1464bdc848109be5a4c08a875d2abe521477043adaf72039424095fb21cd0aae1d685272f72424c33d954301ca51fc02c97b909022544af597870722236413f828105061cdc26a86130c2a209c479860f21be359c86d866f0d82125487086bd0b5a1d143dd87f30fee0f841558cdb112a) (q (ReplayFast.packedGroup 6 0x1140968131088217fcb9c801b07dd04c608a97b502625cfc468922f0c610b16b918fdc8263120408a97172f6a4472096c0e5024e120408a9717025a1484a97883f000204cc09a82c4825b0454bda8481133e04cc09a8c9700023c8c7dd97a30fe5049e013812d0cf6254446981a5063e049c9e484c70bb21a143bd97cb0b761b6a093c99f026604b4086831f004e254446888d3106e0b7402c83910c2657ac13f81ad06c2049c33d8131221a3224aa18fc12abe450a098d22f0266039417480d90996320c05a835900b204c46cb91492896374419c431f85ba15cc0b0895111b24b2c4698837012e04b44cf8133024e5ed488e9723063e441c6448fba863f5c8c08697b501ca0ba46418443073a08bc15883cf2d6a25b216ec12d021a267c09981272f6a039424082dd063e10ec9e484c726ee03640ff8c9719fe0004bd18f8288773deca97805d2ab60004bd1920e863f5e747ab42dd933e04cc096810d01ca0114060861705ba0c7c9e484c701b2035c0ff802111010c7e07283612f6a3c8c3fa912485bb039409388c9025b267c09397b5022a050409a812d2222451418f9120825b009c093899f025a045402c96d3035a04d40a0867b12a215ccaf5839111a623640b081a104fe184c0d292cb056218dc33f866505ba443ca90888f2e463fa216ec02712a2234c0d28127133e04b402c839111b24b2c08a857303420ac431b86850ef619fc33286132bd609fcb6981ad026a0bd4099867b01ca0b7419c8bed098e1dc42af84711f86340c9bd8fc88673450ca90914885bb234491797b501ca18c421d412d804e045417a812d05ba0ce228ec80d01b90ce609a8141026603944a8952f11a600040d2833917da11dc9e484c70bb217d4342877b0aaa063c6859246867305047a497a306710b760968115026a0bd409982dc863f1dc47e242dd804e03944a8952f11a600040d282c517da11dc9e484c70ee217642fa86850ef6340c9238554858b3f0479497a3121a450a0b4c05d01665f14195412d81ca5ed408a8141026a0bd4221812d2d8e0bd40228f23224a360c040412d808a37b48e18f57231a3fcc045805d0979049e013867b09025c5c08a810d133e04cc09e8147024e0d8409681ad026304c47dc95430bb904c602c80e505d21b7c64180d91a063f2405a84cb2a8657ac1c88dd10c923f0a096c4812e2e04544cf813306c2051c09e856f11a620dc0488001021a0394096955f0dbe5e8c887412d81ca340c7718fc520ce53fc7e441278a3219ca060c48105b90276237809c804f039412e8027058a03041298127026218640968115021a51c4043804f088253fc0b44131824e030405082c50262110471f872a83eb17fc0fa4169858a4542093c2c5018202841d840c1858a0394060851d0a42049c0b49164824f0394060851d0a420c7a060c2c5004e1a6412e80e5008a049c28e844104b617fc3af93292ca6118422e80c12c360ba417280d101a6575c47d8fe7183114761628027083b1a6436a4131858a009c0989150824f0b1489180e5058a071c18f812723010c7e162802713721472162c2c5063e107407286cd04a65124a56811504de028415480270bf204cc0a081350c72521c8c6463981ca5124abf947f11a63d147e6863921dd17e6162831f01ca1b34a2480270262521c2fc441d81ca512438e431f858a1b3407282c50142094c013831f297a0ba4a0f8115133e3b140a0814328fe467a18fc0e5058a09bc0508027063e10742fc871729fe51fc02794711d891c5e8e18147231917e60138131224112e60588870883b1074072431f81ca09bc0508253290e51fc09884b928e21c5c76242c58e7e039418f825b0bf2241c87982c5289243d4240803f0eb91cfe07282c5004e267c18f825b0bf2241c07294492afe2344917935b2f6a3c8c8838cff0282045218fc481004e039416294492f6a57ec89042c5804e0974072882b133e0c7c87d82c50c890c7e01380e52afe2344917935b29260974162831f028e05044648114863f44347908143063e017408a955b221d0b16a49943f0c0a2ed434c804506b209cc483871f10b2184403e959d0e7e185c16248599b461c7c888482b81ca267cbda843a8ce75ed4072843ba23a050c09e8147022a3eec3c69106826353fcabf80012a7d009e12e80e5004e02840988413133e10ec891861984a64fd426381150ce20504889443b82660284209825304ba20ac0968115021a5c34043842b2e0a19cc21d8f8a825b067c0a18f59025a393430c482b90b24712395c11527523cb2338c26d0ce10ec6209912282630394098944907620394129826f026218140b986c3297a0ba4a38888f02290ec60728131289203941298131297a524c19a80450d8609bc308943f0e5612dc302817308f2120426180d328e207e408a92171cb254541d8413181ca094c09886c30d9a52b408a81412f6a1c748c7477da95a045238bc71701c91c76366826f083b094c38e41318d8604c43be9124826302840e38f5a824f050c09e814710560452013c99f004e097420e8131024e216c889813b02820454b9093772a86406a42dc4c701ca1dc491f810d022a04d47e34127933e009c12e841d0262049c339d1131fce3d640a3955f2a864842093d14701ca050c09e8115021a1b7c7e34027804e097420e813122ad009e12e841d0262) (ReplayFast.packedGroup 6 0x2340598032851f1d14551422988862a620e2d2db053a160c1868ec682d34b2c6e44127a2160f74bc5904881cb3a7ca7a9177047a42aa060c86d0402269a00dd531024e006c07282f70036030414788d3106e08a40b4812701ca3aa4a3f81c4851f08a4060801b2afe5c2c76d4229824e03941478228838b07141948ea482d30afc11480c100b2006c0b48ea88453254406080e5024e006c24088d311a220dc91792372a1205840e28ea10452367c13f883f194e04f41628e6a845309fc41f8ca7027a08a473542c5ab8231ac1954229ab823b7c590845d095a31ac11442bf824e006c307428f80360bda0e3c08d038d07160e2809284534f749d141c7816600d4026826d05d20cacbe285f52b2d0306b1780e5024e006c060809305ee071674c81471d410306093801b01ca267c0488001038e045417b80c11cc604f4735955f2f463992060c0e50036049c08a82f70182184c6548ea1194e071410fc13d1cd5071e093801b028604d473587711cc65984bd18ed6838b5144195846f0bea5db2093c127006e3e1c99c8127af6a049a0b4d6cd1d2d04b61178d92824f006c74d40cd844e237a013c7a91399006e00d802701ca02240934027824e009c1b880cd022a04344cf813302d220ac8129543025a37c433491c8825b0394013812706e2033408a94710042267c415812d027605a424084a511a248bca8481612b7e3eea096c82b02d203940668115021a049ca3880210262009c1b88dcd2a8619a488740cd804e049c1b880a1019a04b40a18141026a3d148c594b71fb904b60668027024e0dc4240812d038a5cfc46993d1106e05840b19345058907160668027024e0dc4050848122023d12096d3a9019a009c0938371014212047a281c51ea503360cf801b024e00d4013837101ca094c136970505d217bc2fe965d025a04cc0a185e7065a0f4408480cd0abe360c3cd8701062e0d2c1d040cd8266087c6f580cd06921c9a096c0e5024e094c1369663005a006cb8285ef05d200d4013837101421204096815d0abe0cb407e81c704525cfc9e8816102c64a3c7dd422999ca1aac7ae41c7893a16cc46d886503720f3c6c1879b074504b6072801b024e094cb8285d9004e0dc4240812d093a234c47181a5223a0a3c3bf867c825b1b44893401b81ca049c129812d133e006c0e382bf05d604549fa9111028e08a4aaf873085d704cc022819f028605041fb919f011a02cc9e484c7267e544406b80dd00ee21c215fc0a104a63d2c1758147022a4fd47bd41c7933e04cc09680e5024e094c18f857302c2071c08a810d28e25c3404381cd08560afc0b941c792a2234445e831f0aae184caf5827f2f0e133c2b9947f00b2006c4cf8141038d0c7e00d899f025a049c05080e504a60bac08a93f528e2013cbd18765028e2322175c2a90142067c0a081351d8a3f3416ec477098e22e200dc99f01ca049c129813304da598c096970505d20bac215801a83df094c98b41c782c25b4c0b1910f222a19047dc41c5aae64d120d6c4c70ce104b609380e504a61df40b48027024e04b4013812706e20394129867b04da5c14b3181dd0ae64a2c0b18b211f7505a6013812706e225aa096c2dd03dd049e093812d038a0392093c169024e3c2c87a416981ca04b412d8127035a071c29085ff265211840b4810d19fe0c7c79d4169822a050c0a0816921e5071e09381c7004d0c7e0a3813d1dc9071e33d8988835b039409681ad038b11042ff965304b61c8c0e2961b01a25ce20d6c0e5025a096c093833919fe071c79a412d824e43fc4cf812d035a049c01384812bba0c7c879814702760d6c1c893772e4225c21c8cfd52abe25721adc70922bd0c7e09680272f0e133ca3f8573090257744cf8133012e06b4086812701ca0ba436f80d9063e05847e7957522ce04f49b4915e825b267c0d6848100d2009c093835b21e6051c09d812d12a2325c4688001117a10e41c883ef26ee5c842698fd687df3cec7ea85272f3504b633d812c86b706b40868127004e039424082e902ae1b7c06c835b063f131c18f435b8cf601a4096c12d2bba1d820d6c127022a06b416e90f308765cfc468922f097a54243ec93e1028605841f7813306b6239c8be44bd824e045416e90f308765cfc24093d102c2058c7db97230b5e02cc0a886eb0b7e298a21dc115035a049c0cc80e50672050c09a816907df1dc47db41699af201141ad8dc502d23cea19cc1150b5e120426b431f890243ec26f8fb6835b049c0d690f305bb58bc9a241ad85ba0164093831f22c615cc4cf81ad2da605840b18133004245843758fce863f049c01384812bba43fa16ec127004e19ec240812d12a257744698f35106e01740d6934521e506b60938027090257746da81991af20394022899f028604d48af84bd1f9d04b68b1805b1e7d049e013867b01ca0114093825b025a043416e81ad088217fc042839d02e604c413c41ad804e12040d680592f6a0c7c19c899f2a862544468922f117a542421c8161099e5c8c1f7813b1fe24da47fb43efa31e4da48874339af6a267c19c918b2a8604ec8e0955f1fdd0ce6aa18580863f039412d810d008a0ba4098802d073a194c10642dd804e19ec072812704b60114096810d05ba110404285ff02e6534c7cb42dd81ca096c67f97b51e4504c61748157190504b6072812704b6)))) (q (q (ReplayFast.packedGroup 6 0x560c01f8839116a50944a18f64893b56ac7b04461a186473ca3d91a687ef0fdc00e912908c235744a18ce888c319ec12e828c87ef0f441f7c01d22510f4600e912b003a425c1add583106e234cbb243398906121c7b1410780920ba40ab810718fd0c96371943085c304349e484c702b24fd411580d8851b4ddc0cc417d84e60b820bac769255505a623d850b10d9049e0219526803b1b0c00e40e78b3e36ea00ec01b01ce135c00e812702d205f4192850b029e05d4a1384e10d7e0a3424e8f6f09a60ce42218c6f24e651845ff926d1f2d0a36285944900360a3423d8443236e46e48df84d30e8a30a463786930e9a1552192c12700360c947934339a87e5b9c360874d093a2bd2192c4d702d205f41929449003646dc1b08fec864b05a4146c01b064905f60b48127003a039c26b801b0d7e05f41468f5119de33b40cc428d89ae007435f835b051a5c8419c435b82d2039c26b801d0d7e0fdc0be801b06b60d8602c84a486b705641b08fed1a2e06620bec01b083e05f2192c4612bf105f619c913a82d3049c00e84d708f6006c33784950f62334c2db816904ea1afc0be9449223505f6282801b083e57e422188350f5615ec91d849c82d319bc23d89630f61049e00e80e709ae11ec00d805d093221b49a39485014e141c0be84dd024e1fa408986c120ce38a472287390d7e134c717874515e9049e07384d7003a11ec4368507290a12649a3817d09ba029c35f979f024e34b4a42819919fe0c0c13241278036110ca2291b6803b006c81c83d109ae0074192816906b6006c33783ef09c650fc30296e70d8219443a685c5024e103c56a8ad109d22b4a271c01b2a0e46da1f7c01b1ea23dbca1f84d30b325b9c36085c515e10f4626b801d02d2006c88d80eb8cde11ec3d8943f0c0a046c328812701d505a600d9039064a006c271816921a20fbc788416989c60c9400e80e709ae006c01e816907a201641fb8cc9294d0f46a278f5082d3006c28b83d1108620dc04a813502d1145e7b793251dd9138e1ad801d09ae11ec00d866f0f62005c4b182750f5a1dac88d880b131e44ec00d8745228112767b887451eed0d6e00e80e70036524c88d432589ae11ec43685090a0e007400d83251a8234fcb4b905c864b135c192847b10da142c00d84d30b3253a47df432588f619bc04587b107ed007626b847b003619bc20f83250d7e110c24e835b12ee1ec400e95f920e64c8477f401d8cde11ec20f844312ee1ec400d84e3003a065453a816502ce3bb2271c03f00363dbca52801d2009127635f841f08860c9407384d708f6006c43687210a0e142c26d85170fd2127436089d9024e103c2e292e918ba138c62f4517a04e43449928fac86b700fc00d90271e225294a83835b1f59127623d886d0a12141c33786511b22595a192c3250ab2560c41c88b52d8620d446584d700364b8c25b86bf20ea0b6c3709006864b560c41c88b52d86135c00d83250d7e47ea192c41f08f619bc3d889f112ed0666023810d02b239c426393c909b617c2073c01b0cde145c757805301ce41240cc849d22ba0c9423d87b122ea1afc8bb93b5215600747e9961f026a1b72192c5170036039c8248eaf006e58ec19240e78036145c75786bf01ce11ec24e857322b915eeb5e8a128ae7006cafc92e3106a12dc45e972b2de645d224ec6bf01ce11ec00d85171d5e19bc9d290ab04ce039424e882d117a112cb7989bd0f6245d22b7c13d16e9145e00d8e9f0d7e006c1d7913a89af1afc07344bdaabe3f4a254cf9911b91296422944a893b006c8bb949b1d5d118641a88bd2782134c89c443b9c9e55ac7c843f7803644e21f7d507204d0f4602c801b294e4f8480243a388f219bca0c87b30d2d039e36180e68723168c6a740e781ce0d2e00d90f8851f174c25440e7803644dc00d80e7227505a6a83900481cf05a41a580e708f2006c02590992b0620d441d88bd24ba4f0c89c86c1105258848a08fbf051e168c09e84ff0d1e1dcc295435b90524342147c01b051e4502073c16900360d6c8858147012620f441a88f3245e22f491b95092782155c13f8161099e184c9e191390d82039c8a087bb0f06572a1adc34b003651541ad434b803644dc14683910672006c1a58d1f22150d2e00d834b20da4ba409e81431f7e1e3481c433986720e4600d911a8673006ca3d9098864b006c89b431f87c60abca6481b482d305a4146c01b227505a600d8f27064a1b0400d8169067244dc02384790d82450414684310d1e2cacab842bf8286591a146c4990cde022ca32805d008e11e43608035063e149ca4292a90b7a24540538a9f057e24ec34786ed15f62be431b828c863f11e42e385a32c425a7a0b4c01b08860ebc18f8169290a4aa42de8adc864b006c79386c1006a0aa4337801b011612641928479176a5194a1f844b0e9a13e437885c7072241c48fc83e30b621d146218c6504e6103a1c8c8d7287e12dcae681470286442c6a0871e86b7364438f4325864a0d2e00d8e9f2236014c8368c7c864b110c360801b00ba21fc2e3832520e218548fc432580360d6c221834b264e0c921adcd19237d0d2e2e39674867311e44b282a9003603941338a82863f3ae4a3d8e8c82d305a484c42eb89321adc9374169a8f6560c11c91bf20ba05a441e42c58d6e15ec70142bf8a2e17542598032853b) (ReplayFast.packedGroup 6 0x300210cc63504310eee38689270776170c0b8885304290eee38689270bde1c221a2c04512f9092e00e866f0d2e11e46ed800b02920d14022871107761a844938703124e092c3844711803a19bc34b84790e22170c0b8821515a62c043f18afe8e23007400587090bb61092386d6011a52462488595d11e8d179e2f38a27239a469c92d91ca8d4319bc10792cf0d410eee3378d9302e608941dd86bc8e1321e41c146498d1e002c3028193008a1924384873b0103110c0404709832619240058605003a1a34378926d0e07170c0b8807504291926381864907661a344b1851a8c93007400585d90c0a180c3eb86490bde17f2381c01d0016181493685fd0886160a125caa304962a92372d16922d6456cb9d90468bfb47548d995d11ed50e4e8b4915b06d3574479b4215a3aa477c8d9973b20dd064e361800b03c619bc33d8699032611ec9d2844706d21a5c2fe86af0d6e1ad456f8ae507261c340fd82148727111c56f897715761c541c98713042917f600e800b03264e94223867d0b06064c493927900164e9422385fc8dc3473c8f094d9235919f68ea91b329b2479a1b4c00b0c0617cc0c993a5088e11ec36181e3003a19ec1b48977017e1cec923851a817f1aac49383e7017d0da630185f308f60c664368d89248d064e225819306320da400e86af15c22b7c571860f8c6a44ba1b4c60f0326002c18c86c3003a1aac33e832f8cde376c1b48337065e08221b4c9330bf210441b4873d17f6382a355c58323aa3b248f491052d163daa1dfc3bf0e76126435b80ab11be0cdc0b9460f832619ec30786aa8dbb029c24c86b724de565c96b81728d57002c0c9801d153219f61398583070519ce2fe800a8c833adc8d6823f22b518b619885f88a87442c88794d923110e0e8ea91df23ce190488b41938896249c00583190d8600745da862d0fae0e0c13988010ce612640538a052c3649bc13f81930a8519ce0c98f47221646448c4853b1d6518b60058bb506321b0c0f1867b0d3219cc19d83e70e061b9c2ed827324fa26ecbc8862d042b2b7c4bc8aab042a514c57046738016249c2fec1e30cf602fe5728abb15ce2b343ac87e3017d0e0e49385fd04121b9438983828c83051c241883e8a87465487992f11d650e6e573854318ce59da18cc01d0bb2002c302839b0632111c34686410ce325dc2c186518766146a320c31900161814223867b0c82183e3eb860f033e1642320c01d0bb2002c302839b063210922a1cc7518e61f7c638439ba3aa477c76491b31392479a18cc68f0016180c3a7831907ce249c30284470bb2007433d854315ca2b3455d859106b20e6c388819f0fae22b4573454395ca2b342a186408c93249c1f3864907361902324c92707ce5802320d10b2322443c8c4803f2e8d18e649c8cd30d86102c18e46318ec6103c49c840a863b204c66985b71272260c4e1896f12e6264c360831c8c53278c3898337244a255a307cac3159a2b9497a8ae28b57241c005459182e2170c56e417182e2183c2c885ab20e5186628689a482fb0cdc0be45db924e49cc104459f866e17e22c9c755132505c60b8859320f5108621085db258a1fc458445918b3e1644838461595ca2b743f78acc8c1f16cc627859b20f917f649392fd04110fae1f58a6a8bdf17bc55145f98e260d9c1349225043a1af22f8cb4b22150d965648365160d17be54b87ed154905d6349869102ea08222eac35f0ba91516587854516f1179e2d3859b1ef257448e0440d881a42021afc9db16c62da41af8b648433086449b442595b2109496f8ad48bbb073cbb381d68ac72c2453e856315e9079e5298a6514d229ac536863b03cd1036593840d1755175688591170b5a16022c1cae515c61f7c573418b83164b422c0c79118ce323c3f18c6486d3029c6a641939572064c1af8369156d15ee629910a87df445c0a3813b202d0f46b13965b26c90ed605980492e9e03720b8c1710e310e460c287d10b050c763f7835f222d079e3ef91548017002c1f741998f060e4201cc8390ffa50ca005c6bf003a002c0cc8e8b1aba0f4423d867b04ba427c01c90b70d8642a4b4583b51e1d00e600e800b03323a2c1e8841f088e1b0c854826729ea26f440994d9218d002e0cc800b003a3a72005c6bf0016120cadb400b87a2066400e800b0d86099c0f38039047a257c4098f632d1645b201cd16f00723d920f3c47b0cf6097400e808b10da204c28485071c0e18a48d5400b87a21b0c005403980a2516a005c199007251ec0054039883e204c226897680170c7401c91852b0636c4a2d883d25c603f400592cb10d612dc0f386c105ae486c60782b107b6443a2b9c8d3106e587a29dc0372e4d145e01b95aa89d3014492b4461827a3efa0ccc01d033244a21fbc84f2f81066600e8199212d030e0f08033018624d2130c53b01490666230867b04ba0fdc02e8499003a5214937827f0332107c13093190d7e53648f04261814236e4130979c8333017424c926f04fe0284a42867b04ba1afc27485172632476470581992359145e8ad916b1b720662274c05d093249bc13f948509d24c64ac1883711a657848f044e9814243da271c00928791376021829c89af0f646e343f7803a44a41fb801d212e118608a85af2682560a1fbc6bf003a0fdc230801d07ee446401f801d094b1294ad58f0e894b)) (q (ReplayFast.packedGroup 6 0x521424a80eb1052204c23a83550c4a03140e292f703ce0fd4043874506c9071620794851376011424a81c50d7a174c112820d0ec601dc06985dc8393110c01540879fbe04f48c8402b803a002c33780c103261b0c05f807501061a5c139840f290a12540758bb50bfa0e4c00580c1017e020c5da8045128a007c011961b0056021a060c00b03261b0c05f808300ea072402e94850182423418184108393064c34789630391064e05f808300ea002c34686c3032605f602e9485211a103c0be8410832711e4221800b00ea125404180bf0d1a1a54361866f0326103c102828f12ad064e34680bf001601d404180450d2a052493c801d08f611e4102825702e6160c39d87d1245a5cba0b9d1d52366477cb948f6a817f020c03a800b003a19bc93c844b03e21b0c05f869704e649f4207856d1c7225dc0b988170d5502fe0f88075032602fa0f8c00b08962ed4041927900ea007423d868d03e21b0c34a81fb042a1b742c141fb8d86060c1df832e83e31a34225808324f2002c0f1801d0cf61a643618ae315be1aac38386b70d5e2aac10c8ae08327022c409800b003a1764302824a82e72ed45728add15c61fac2fe40eb93760f9c400833b0dce5e446ba40bf8016181422380be81071b0403a800b0cde05cc04180eb01160174a428813211a171c0c9927303e220a434b820110da0d5c13981fb058a057cb6c85d483e3002c0b981930492095c03a80eb0116204ca4285c700ba42340418495003a11e499681f10d6e15da0c9c07501d6022c4098173290a171c02e800b0cde020c022801d032620a434b820110da09cc162815f2db207c4a1f874d018a0cf42068e1883e3171c221821505d60e6a0c9c07501d6022c4098173290a171c02e908d0016020c0228495003a11e434a932d08860bac0a48209010a15b4199857681d71b0c005866f010605cc03a8495003a07c40c9807d03fe20a434b827314be110c93980eb001619bc34b82731052007418e978106aa07542128925102d07fe0c98479088503ee07d870083e30074005866f01061b0c03a81ff08f250fc41486970e9a09cc0f880eb85ca204c075897307ba0452172c5c706aa057cb6c83eb10a507c600580830cde07fc0f8943f02e61b0c03a8495008a297c172801f00520834068c0d100fd0d568ea8f6b07de121c41f42e588f250fc0228875018a0cf403b961b05ca034cb77938a867b5f149f240c5818a00620ffc44303e301d4005808302e600745da82eb0bfa07c440996790b8e18520f8ca1713f21fb4509408380161814221807500160074041868d1b120302041c00b0c0a0074346868f0bfa07240418b0b03fe280c961870c81071a340058173008a072400f80828393002c30186050be601d424a801d0cde11d443a850d0392186207dc257049256a4bc0938b245a136405c80fa82e7112c03a81f10116204c005801d176a1b0c0b98215159a1b941f18261822a41920b9c6c302e61c4c005826100ea07c41aa869503f619cc436818301161254337873b0d6e205c2bc88df067e0cf458d435580ea060c3618713092a19bcb9b84b106aa18b419886b711bd0d5600595972ab505ce005826100ea07c4045881302e609cc34a88290a6a01d40f8826102e61a54414800b04e608041aa886d003a060c28d89270ada5eb463582030fa20f3228dc1f100ea098428d800a82e7002c24a801d041205cc493926f0adb4a745fd912e8a37586caad426180162ed403a81f10116204c00e85d90d1a092e0608cb51bc237e47008e190076169c4d841f18896064e0058bb500ea125400e866f159a2b944bb8a990d2a17f423a86150fc615b457340bf801601d40f1801d0cf617cc30186c30d1a02fc16f89770a3501d6360807482d300643968081af8a539a03ac08104961a3c9e480810016092c03a81690326017424c82730d86007433e926f24521adc0f8826120ce044c39c840b084907c602e80a52452022c0228301062a03b444981f127f50c668b4859b22d901d600580812892002c12582730d86007404091350632103c23d81930bde160403a844324f22b943f58ae28b03072c2219279010e0e4e600858280eb01d4493833b125e23aa18cc0810cde002c361824b0d1e064c0228319287e131440584250e761ad4357976d124a1e3a18cc01d001609cc1c985ef07b6110c56642eb924e110c9398bff1f2d092e040847b0016007433786970be6180c18c808108f60074337800b0d2e18142fe824b0cde1a5c472800b0c0a110c33840759306194403a424b8cde0074040847b00161a5c30285fd0c0617cc93684250e76491c492851a839349646f095d11bf102060c986c30016007412582730392017430485c302e2103c040943f05d61d342c0838281030074125867d0016064c0e4860902e2170c02e849924de02042c946098d2a1bc22c9c6b70b01020600580450e7202020e4c00b049609cc361801d039211e4a1f8bb50c1216f495483830b2601d43288852839319f42f385ef0a060f6c1dd878315ae2bfc20781c9028e29aa1ddd1cb077646a2322c64522d5140e8b4850322b5192600c8c828bdf462488583bb8672336a125c6490016064c022801d0cde1a5c23c824b1b120202125c6490cde1a5c23c8ddb03261b0c005801d04961f5c35783bb0bde103c4ab89068bdf1f5c1dd834510f2) (q (ReplayFast.packedGroup 6 0x11c4ca41938a1e26da0bec0a1111105d693685da82e7096c0fa40fb892e1d1a075d4550e3d00ae183802a81b71fa483340d189020ce2062c08d08d503062f983e0817f012406d40838016548203ac1c3128101c603083a680570c440d440299126067200ec147010d002e360800a802f443c354910a801701d433d801d00e200ac005866f002e11e4a1f804d0c0a00a4045849910da1da429b9415018a1a4c1c59019041e1bc42e989568053002c00b860500524f24337800b0d86125423c8a5f0c0a013403a867b003a01c4015869303ce40640a48173071603ec4bf86a08053002c00b86052792007433d807100561a4c2de92a9153d005e33d801d00e200ac03a8241001603043d680170116126436188130d161a4c014805d068a55849374029888e49f43708c31185a18ec5e340178cf60074038802b01821eb403a800b017e204c00b802901061b0c31840bf8cf60074038802b01821e5c03a83a5010619f4221867b003a01c401586930482034435881c5017d034633d801d00e200ac120866f13aa30c461983ed0fca30aa060c0750cf60074038802b0016030436180eb0d1605f4005867b003a01c401580c1011603ac34580750d861264120866f088e44bc3498691018a21b4100819306ce1c4c31481c90a1a0342075c00b0cf60074038802b00ea0304361849901161a2c0758691018a1bc419b82b481d719ec00e807100560304345800b00ea1b0c24c808b0cde1a4443683b30b3e03163498209071605d2060c0750cf60074038802b0016031424a86c30182011434580eb04921a4c0b9838b0d421cec07d897e82e71a4cab08c01089e4aac35040fb808a1ea43cc838b07e2124407d40eb8d160114349869103cd030600e86c3018a125433d8071005601d4120800b0cde111c57189770d162b7c0608a87066e49f41b387130bf21ea43cc92250d221dd4bb682de818b19ec00e8071005601d400586c3018a020c34980eb081e1c242a185e7153e4bdc1dd814714a903ae33d801d00e200ac00580750d86031402280830d260e2c107844326a616440e592a915b90316120867b00e2111c571868b15be03044bc833706ce1c4c912860f15c10306320863b239e3b0c7b2853b23b101d603a867b003a01c4015800b018211e4a1f874d018a022c4368201102650540759485058a1c7c2e384211c31031603a867b003a01c401580c510261a4c4b140c58cde002c06086c300ea125452f801d287e1d34041867b00e200ac34980c502e644d2062c00b01822ed433d801d00e200ac04180750d86013423c849510521a4c0f380c500fa19bc52f81f1110e1bca0f8d781039905ce026817300524b5410787cf06d905ce0268479092a0e5c1d140c580164064060c0750cf60074038802b0182204c221869313a9030603a80830cf60074038802b00160314060808b290a017484681731aa256a46f08df91c025cec69d4173892a241c0ba40c1888619ec00e80710056002c04180750d86031402286930d22079c94d866f159a2b8c060817283cf1254337820904161c9452f802903ba17ac19140c58cf6007403880c50055072634986e725a607166168c310c6a30ba0c9c303062609a2068c7012eda189c94e8c412b2e5eb2062c693018903064bb87f10fce2b7440b8ae680eb19ec00e8071005601d494d8083001619bc060943f01a21e5c29e913508421cec35784f481a3002c06080d100e903ae80c800a81a32ed4a1f96e70555030633d801d00e200ac349801d01060304361867b00e200ac3d68075253619f42a180d10b16064a068c47b0cde002c361867b003a01c401587ad0a86034418c80eb07b61cec35a86af13a65db470740d18cba140a060c67b003a01c4015869301a219ec00e80710056002c0e280c10b861a4437840c181a201d433d801d00e200ac89a80c10cf60074038802b253610820e2c67b003a01c401586c3226a01d494d871326da16f422392a103890346361801d01a219f42a185e70327140c1ed8a9681a3002c17485bd0016007433d8071005601d436180d1008a020c10781dd0052064c0b88a9e832719ec00e807100561e643d486910d8601d494d808300161c240c986b508410716638832118bd064e33d801d00e219bc52f84750e0212b425792e481a34a6c11784470e264db45718acd15ce1f9c8ea91b31d9223bc7b54075810601d49e4800b0cf60074038802b0d2601d472b802901060134104892701a20e8c1c186b50b7a4aa478040eb87b630843f28c2480eb002c03a84990116020c33d801d00e200ac3498209124e19bc2d581750cfa0fb41a28447185630c43f88c1a80eb002c041867b003a01c401586930412249c36180c5008a082c2e980d10cfa150c05f8c4701d60f6c03a40eb983e18dc5e240d18016020c48340c5888e2a62060d36d07960f249d940bfa39e47848d683392ead020e33d801d00e21a2c01540758632140a015c6c101060f3c03a84950016007433780bf032620a436180c10d2e09cc20780eb290a0724a1f802b045e095c15d8c010c720c341aa8ec70722162c97b8b810c8a4cdc2bd402b8cde01d404180bf001601140c986c301821a5c139840f039250fc062802b0fa2102c467961b0225031600f80d1257d00ae3378075010602fc00581930d86030434b8273081e00ac0e4943f003a) (ReplayFast.packedGroup 6 0xddead58f36867b0cf4009917906ee04342814377802645e48b984bb104a42ac29792e8868f004c87a433d8082004c879803f1e3e121caef947911a612dc41b808f02761cda105d5ab192e12147a14041a1f2004e009838b2236004e02081af068e004c020805b08f6002c02e80450a7625142dd87a1049205f4232855283b3120c1f5404183b2150c02041d9aba2010679380410af244fa020cf270016004c0228347227a253c89d825b0d8a4504020815b0f1a0764a05877b073507662ec8119821a138a020c03f227a024441a922f107a228c20a827922160f6c3c0912928160164a8485d902c2082c6c9820903b256fc16b881f1f7e04641bb40259e4e44ec84c9651227d004e1c98041035e01041a380250026006c19e86cb19a6425c068801b2eba44d42cd912c867b0cf41a38041004a0de4009433d868e010401280130036002c36285db0a3647b2009d099067a002c3658cd3227e45040098f26867b209489e402580820d1c012833d0bde0de62f386d6867b00fc048883d1e7a006c00586c5212e442489884a522690096020910b0bca44fc2bb8379067a1b2c01291408bcb002c3629141007e024441e8f3d227a4264252c5e521e1010602083938716446a020d79d007e010400d84a480830e4c020432184720c822f7c6cb003657447c48f6a8bcf00fc0488839116a501c01f80af192d17761d39582867b57e441c88b5059257e441a922f0aee17948e8833d1ee5176eae889308bab00cc2e5c6fb03c116ae43f81af08850d1e1a381af2f3a0d1a2cfccff0492017408989008a83121caf084fb100e23421a3c347071615022c9c091042f20d4917883d12424b2c6fd821723b516461d38090893b48c4a8243478a82006c1a3803f0939163e00d85839ec2006c4a190c4868f0d1c2a04581901e5a122a0c541223515e601791288027004c89c45419a3244da29dc6db00161b621d3c83d074e20d229bc00b0d8a482a1c9c00b203e0e4a020c0411e22435c2a0909e808314dc7ba8f5f00823dc229bc5372ca214ea2bbd0c31e2200bc86b4393872643522b6c9030125150e00d8f2488d7560c2354541964a430a29dc537237a51ec86b4537a372473c01792048a6b006c7b390c91316476a297c13d028e3f4c3c6910a8a5300f400d9583106e56ac4698f372bc652148b6451d8b461dfc01e958325ba20f441d84551e7a4974294845b2809146e00d8f89235d140eafc8825107242ac45a96e9247d138e174864887370e6cb8094dc87370e6c89c44d98016006ca42955f26ee0fc4abf88d3106e3ef49fb912a87e33da48ee84870b420fc2266c2872b0649ac41a822f245e0214027924a842f37fc10b44bd827a596400184e2895f051c256d31508a620fa10bc21723b912462d08b54825304a4458446ba19e04f47d643e787ce47da228c5b908a111669ad912888af04f425e417b8b7205ec08697cc888b521479c955f1fa613fc222413f8f12105c27f952b112222fc470813e888b123402c810d02ae07440b08445000650f2228c40106d5113e41a922f107a248496591d31be637dc10b4421a90a102e88581470816024a1b5c10d2ccd02763e585b9091a0f540498161106a027449e42af850e210c42481a525965d841b582ae8817102c89f440d8126102e41a922f107a3cf4bb18f7326b647421f8c4a311a620dc00d8e1523ba0904b4780eb23310fbe00d912e87db5b9ca1f82de87d7121c73343e7a3962c948f943e19eea402c8fb92fb23fd00762c7801d13390f7679c816b1fa50f565bd80928337054c0cd43cfa2f2006c8b8416d82da45721ccc01b21ed0b8e200960d02ee33fc02e8157014e126413b826524de0b8cb2f83990f2a5afa1e6c01b22d636e479b83cd22de11040388fd125f62344af0407182ae0434046878d01660b7c0bc95b300e24e2c9d8843e879b006caf18e4711a242a497d878d1fa10efe22c846506090eee02393c9289e131c0a980b30a390ece00d916a8753006c879916b0c8a1e244cc43a7a59624849178216874b1664a214127862a049a0cdd3cd11f657240cd43a38912115a1cdd12906c23efa1cbc4bb28524f0a1c9d47b24050e2e00d91188707006c895436dab6e43221b3c01b22610d968d191912d9e467a1aad44f1f550d2e2ca8345aeba425a19ed35b24110cee0a3925f09990ce684f8f71066f00f49908090865f1ba4b3f4323820626ca190d57d29210c761cc85f0860f13ec15f42ebade24ce2172c4d321850b167888f75058a560a16fc4e106024d0a162c48f28d90aee8a582b58036391c86342ab8472489a02bc8d900ae2342147c01b22d909a689c801b23cd084e107913880af015c96589210425092e8259692842f199c143849304fa027c925929f26b65414b4886a5042e565402a83b7286d04fe09f94fb0a5d04c6086813084835d7486542358c0a36ba119c03f075108c62a484748433329425342158b8a21ba107c01b22590816228963683ff0dcc280900282db006c8ad4025ab06499437e4013850e123c3de80132632560cb8c8025107a20d411a82312596248491782af0a821a9ca8283d50e6a172c310816d286d07ee48195f883eb16b401e888483e321ec47a856883cf0d2c87b41cba216006c88441c984664ce20e2d13500364502058c0b10261070e0ab810d0659002e35f800a8353))))) (q (q (q (ReplayFast.packedGroup 6 0x5c29d802500ae021a04ec3cd051d015e200803508ee056c3d283bf2b220c142dd80c508de142402b805d01b6030c9374057897e16ec23b974514be015a043c025002e14ec200810d02ae0ba43c680872776036c2c086ed0df1021e00980170a760094007801b021a0ba409880b501e600b4058878d008e00d47de80870b721f2c24a8391281e0e142378a5f2b524f74106408781a2137c1c140258026005c29d8657001614ec00b82e3001e006c00580170a7600942dc93550b06006c0ab82771f7a04f4248404180363c3c7d584870979009600d80d106da0aec2ca801b0689003e89490f9004a521400980170a76100400786d508f21e8c020815b077e564418285bb268e131428481d70fb653c2020c025001e021ca4280412271021e36a80170026181413981490fee05f2020d1370026005c29d8401008e01047df813d09f604340ab836b2c1a162c0b08087049a4262043c13d106a20ec915925d1605010668380258a76021c020802522ea3f4c0098017018a45cc2dc84010139031623b82ec813b005c09e8444810f01040128fd306c23ce2012c53b002e003c36a889d0049003e00b853b0026195c0074057a7ba40ac27a81d3108228ac3274041802e1e3487c8013002e14ec020800f0049010623b861e801f003c04e800b0a760b8c00b400f802e14ec00784512271003e00b8157021a14ec20087dd06b2067c2448041001e162c4018815010e04c417480f3226e015c26984610a8a2e4c5cb8b670e8615f2043c55902ae043416f84d30ab207fc04383611eda04f45888b9309e65732043ceed066e3eb202bcf7123e6401c0b584bc801f156402081ff002e055c29d810d001610040e88161001e04c405691370b1a5964a0e8eec801f122402b808706c23dcc7b68f110556003cb2c40878ab207fc80195891dd9015e7b891f3097a401a020c013002e14ec2ac810d0016100402380350f1a5b1416f82d706d6162c020805702c2021c27d9136810f134c2448567283a23b47b98f1110ce08e42ef800480af02cc0bc81572b665cc476f95c108ca11bc52f93e5271610fc0ef80c480831e3419c40178026011c020805d002e11dc02b84410e824ca202bc013002e14ec2dd810d02b216041f34017808206bc08980130082521402b891b0daa341c097910f1236006c1b28087002e56dc25b943f216504be683801b107e051c09d8ffa8227010402b8d070af644dc009804119fe09ac36a948507da341c086853b00ba00d489c812f287e044c0608249096e130c265817d037e1c042cf92710f26200c05192e7187906fe71e8e2f290637e2097c041290a0dcc009891b0daa14ec02e804704ea085c051926f12b6119c0979419165104be0b0910b025e12dc10d89350d1608ac40d81bf06bd085e8d882fd056d04be2c6940111c223a446591930ace0934172405780825214005805721e60f3c10b948504c645ca02bc041001602bc02e849924de09fc67f8057045e0ab488540c38e724b6202bc041001602bc24c805d24de09fc9dd85271386043467f827900ae20fc54a835d1645015e0209485002612649a394ef2776149c4e180a7001614ec02e808b008e015c04ecd9101b5015e132948d067e0cc4b008b4b26f2203c06140418026010421e80130082027429d83eb0da9010602b90f90082006c322883e813b004c04e843d025d07a600d8529215104be009809d03d214ea04ec00b00ae02743629105068e04bc02b83cf00360cf48b54347a2e6168c8bc833d87b643ca04ec05700160f3c04e801b21e645ac32284ac842f006c10b4263a2ea16341ed4217875245b202bc01306f210f4009837904c6524c36b834700ae085a157c59525fd085e1f894930679015e21e87dd292602bc00d8219042e46646e7919100ae571a10cc01b23d6476c14385a10431085e00d84af0b26477410b800101260abc925434780260de41a3839b087a3db21cdc01306f2524c1a38f732216098c7ba9763121e3d7c20b8667084241a21a3c26300260de4a49843d068e102c8e5434786f2004c21e82632926442c1a391f52412051c2064347a216102c70f8e1b23ee4d6c1d382af01250cf600d8f67095e3d82131c34706f21b140099493015e006c2209493087a0cf421e949300360e6c8f691db04c623fa1cdc43d07350f6e98a845506750d1e1bc8013087a442c36284412926011c20a857b012620f441d8f3d24ba44dc1a383da882b0434aaf97312d8a5b9c2de946116350f6e29b819920110de6009853b06f21b541f583da87e3006c7a343db87b60de436a80130a86006c243864707e10f6e00983790daa14ec1ed83eb8f4216ec1f3c4c72f950f6e793837907ce442c0a38093106a48bc22c913e86f3002c057853b00260de40f4801b2212006c1cd875b23b50e6e00d84af22550de629d8013013a07a62dd8047006a0434b9093772792131c0ac8e71251a2c74be581e901b24eb4284881114be4f740e98a2b14710da63c4883d10763cf492e93e71221027689b910b0a76051c0498835107622f492e809d0e924c543c484b708aa0cec278800b0a76043413c897b10122c6204ec00b1ee6474404e93c323f90d1e0a3979724021d2219ed191222e227c889420b8a6a47b2009c5ab00260d1a020c4812a6d004e19e80130082002c01f820a867b0cf4009801b06d1) (ReplayFast.packedGroup 6 0x6caf191e682f700dc048883711a6006c10b820f035e05ec2ff804d0116060c10c85b717da4b1c92996172f323b1c25583091ba108661078037012220dc469801b094e1b142d0934b23bd083e01b8091106e234c00d820f042f4d7c130420f803a021c0ec8037012220dc469957f042d05ee6b99339106e234c0d7820f0116076400e80870306085c10c84770a0a0b0c96386bb2f5a05ec031956684334ce441b88d30432384413f97ad009e516a10cc01b2eca431210bd339106e234c00d867b2eca4d2c10291d723ba0bb48f7420fa6be0452105c3a72671076600d81d91d39081605796a883b3006c0ec913083ff1e1c1a840c1892e184c2f580c127c907666b981d8835f00741c5409995622ad431a8ab2803b57440d7809905522584755801d035e0aa402d854283f7008402794a90dd507d61ec81fa83d3587c0b1849c835f006c0d78e9c83b3006c0dfc00b226506be00d800b226600ecb4441198cce519c2b440d18a16054c1f44099823200760438099003a016c00d803b06ed026600e800b035e026400d80d1010e45b40ec81bf02290766005801b013205640ec9105063226ba0ecc03b0b761e84a87855083a311ec28581530462063a0d7c1af003a021c0e8803b2062559478f41d1803a06bc06880870036228408a8fd10f5604d41199104835f034400e808719a643cc282847b00165cac0ac955f096e509cb229105116a23546928fdb02764ba2068c01d07665ea40434099890a120c8c3401d81a2007404381af0132002c48d8cda8133074400588a10b5e006c8998485013215cc24f41d18a0a11ec0058115258e0b0c2db8e391aa23b1c2a6829329560a8a0d7c08706e20d9a068c08701a206ba0dfc59d135d06be209800b03b2336a068c01d010e00ec209800b0f56145c06897bf1e0e3e342d99359193a234c25b88370832587c77940d18f5611ec00585050b6e3d3c469957f26963e3200ec1af010e002c20981bf003a03420dfc00b1ad906be0438383003644cc24296f881e311dc0784087810e0e620adc15b2e59021e0438118834f416c0b18fc082f7141423b808b0932488c9988015265e10bc21a86530895021e1c5808707064a64363817a82ff131c23b850b02a61dc448f417d82b60ff42db955882f7006c6b99132825f50ec96687a3073d048e26397da810f0e64043811980363a7204ec837109e5bb4ab54087810e0272089d3bd2c71021e0439338813b027405840db80965bd445b85f70895030e42f8861109e1ff4a8b8122813b027406180d1822a16a414b80372ada050c41c883b0ffa218c08187572c2206ca061c0b1003b1b1c9dc8177278e013ca94829701860344364801b006e00748f381131ff9007600d80370a32120ca09801d045e4c5a068c01b267220dc46980d12bc64782068d5e10569030e00d93b902ee54a400591e31ffe56d4a6b409d935a0272058c01b22650276058809d1e5e030c01b80d10a45030e01b801b023204f406180da8233006caaf8eea822704f406140db8d923daa062c26d0659030e2d3877f040a0bba058c5431a36045204ec01b1ed2002c7b3409980363ef2043c83711a6533a038c6672629015e17483b480835d8c143891907ae069a012c3b9077a374a007c013001e10f400bc013001e00942ff801704b601c2012c04103d201040129485001e004c2209493002e011c855916922f245cc79c803d082e115c04a883d1076464c79e925d00ae1dfc88286c502f645ec7e984ff05a9015e34286810bb211548cd84328083003c0098017013a015c009800f2926005c01280870dae05ec2dc8401290a04340ab858f03a205841ad8040810f003c02b801b0026524c012948508821b14105801b010e43147b081f523bd021e00d80871e1e3dac01e887c810f006c243889f0b425d748664057804a52140078013002e015c8e5809d0026003ca4991d10882430c04386c50a3a475202bc00f0026005c04e8013001e524c01294852abe015c7b98f111eda3bb409e84ff049a20d441d970724ba3dd4b9986c51eed015e0128057013244da02bc01702ae0434009800f0882524c02380350dae015c20085b903a205fc0c28f992bae0e74ad940998026003ca49913d001e1b140128495002e055c08680130882011c01a80b1032602642fd8655263a0e7400f80d7098610b44c040b19c8a14746b240998026003c22080470866132c261932908be1b140128495091a0164aaf801702ae524c01a80b1045e193404c827f0d7a1f3c3d7827708c2093c8a040b182ae0434023931d073a2794ad989592bad00960098017001e009404ec25b0bfe01c60ab8118804b004c0079493002e011c22081af004a246c03880b1079e00d404e40b1821a030c058858e8187006c157975d1e1d02c600d82190162479426690c68163006c2ca8541048101c6009800f292600940d7807122d245e4855917322f645d4333803d2dee5752038c013001e524c0128071010f47448618f5f089e560a038c013001e524c00b8025088200d420b80711ede3dcc7b684fb058901c602b8071010e20d42358092810f48bc9ad83e080af1cbc71e8e371aca32642ee4025801e1b142de80130882005c023810d02ae0b7c58d96d128c20e7406a400f801e004c01286d509b2009436a80170a762274007801b12360d2c10740258026)) (q (ReplayFast.packedGroup 6 0x41ee431d80020c72255c0010af5039600080e486e700041b944a780022422152c00105490fce00083f2894b000483644a3800235da250c0012bc9127e0008d14893b00046884491800232da243c001197112160009208890700047164481800232f223fc0011a2d11c60008e3688d7000471044678002389a230c0011c4511660008e1e88af000470d4455800237d2228c00120f1113e0008e40888b00046af443f8002358a216c0011c8910860008e3c882b00046a0440d8002480a205c0011da10fde00090d487e300048e843ef800244f21f6c00123f90f9e000920a87c3000483b43cd800245ca1dfc0011b7d0ee600091f4876f000470e43b5800247ca1d9c00123f10ea600091f0873b0004839439b80023b321ccc0011d710e460008de2871700046f34385800246ea1c1c001234d0de600091b486ef00048db436d800246fa1b3c00123710d96000905c86bf00046f4435d800246f21adc00123fd0d560008ed286a300048fb434b800245d21a3c00120910d160009006867b000483843398002364219bc0011fd90cc60008fbe865b000480443198002402a182c0011f590bd60008d1285df000480242ed8002400a172c00120190b8e0008e6e85bf00047fc42d580023f4a162c00122ed0aee0008ece856f00048fd42b5800241d2157c001240d0ab60008e2e8557000489442a3800244ea14ec0011e4d0a3e000913e851b00048e9427580024732139c0011d7909ae00090c284c700048e7425d8002472a127c00122d1092e0008df8849300048ea424180023b2a119c0011da908c60008e7884570004757421b800232ea10cc0012171085e00090d0841f00048554205800243620f7c0011d19076600090268387000484c41bf8002433a0d7c00121ad06760008d64830b165c0f8417f800240e20bdc25327ea52b2078c0011d3d006e249859701e1003689b800180360004bdf800c800306fc000412388862b7208cc15d14cd04561d58012803b010c086866902b22204181802128e500061b380012fb20032000c00d022a000400e81b1002503c6280811880af054402b40b1806a010c00b400d8716000600d8001001a05ea02ac00f2061003600e800d001e0454125801b02460074006800f022a16bc058805d0496006c17a804700aa03c470084a711a620dc9a295c523223fec19581dd053903c602a801b1b12000400e800d001e02c408a84990116006c17a935f11a620dc9a295c502fe03c47ef4055803a003400781150496006c0c2805523b1061600e800d001e04542d7801b033a0aec241960713465d74469800307ee06120cec0b10116003400d801d001e045417a800126be234c41b81a52b0635740ce40b1803a003400781150496006c0588f61087a0074006800f022a02c400d824b1ec216bc67482f51eca129c72388d31e1e20dc9e493452b8a17d47a3832b1dd503c60ae80f0833b11dc3d8932f0cca3bf4b01417b801644c2058c17b0162092c1c140b182f616bc058801b090e128c46988372b8a1dc47de418586aa0072058c0b102f70074006800f0229005e1fe960d02ae04340c280172d750036000800b001a0d9a0b7d5d72f6221da091c43d2255021e0b1975a801b00740508543090e003408a97170246006c00e8253010e06b4895400d810e007400681238036250c84b40878036021c2579108810f021c08a801b003a02840918f4726c24d12091c087022a02c6af6801b268a4422043c01b003a0b8489540558036391c8624017804219b2000c0b100360002004c0a119a60ff4b90828d062a0c3c0ce960c8003121400e80010012005c00781152892021ca638054810f131ca24867b04ba1eb40ae812308e2162c344975d1ab9015600e800f022a44048594017801200740009449002e0b8408a85af090a0d1200bc0012792180400e9449289e131c050867b04ba524c23b87ad04e205749f981230aaa1b3cae487530a0e14143dc8a411c324d9c703830f1c161d140ce8562801344c47f58001803644ac00d91330002121400e80a1001e147a003c139233a38ec0b2836e80030e0c0588001299e006c46988370126051c884400180aa007400b83fd000200741b5858b2c990006003805500023c9446888bd11b2209c469884f003a005c1fe94931e56185c9eb804f00120dacb06888102c208bcae7863f0d9e16f4aaf87451de9000600d8055000e55fc00e801707fa121446988d1106e48bc043800129525832043ce4f003a005c1fe8fbd06d6557c3f04055810e0452003c01b2266006c898801d02f6045400b80070b42006c0388f47003a593446988372b063c3c006c25304da070a003c5a102f6045400e80172c9a234c46c88d1124206bc00381d9001a006c0389108801b00749178667090a07bc13f86d3270e57dcaf387dd001a015497083b7229a05bc27e894a800f593446888d3106e5d540038e4e83b320dc00d9583212d06be12a801c82f702c4043c4852e2d007600d8e9d003a021c00d81af02f65a2c79241af803a021c0bd823f2d524bc4a2c847f19e505ee1f7820f02f600dc048883711a606bc10b850508ee4d7c08a801d010e076401b8091106e234c00d867b2bbe0814182934b1ed5085e0bd8037012220dc46995df00365d947b0417b82f6083e01b8091106e234c25385ad041e1b1445784a0841f) (q (ReplayFast.packedGroup 6 0x71208ac255033e025c000801f022a07aa105c01321f904fe0cf8097003e0a24154800f04560e141c5839104160e62094c13f0555004e0098129050e124c1a180f0845700fc14382a909260d0c0374129812e004c2498255051204a411582d126ba04f4165422b812e0b4411583cd08f6129c15d4129833e025c12a803f003e0004009812909764f1445d91930516393c165d55f05a90a2e0cf8097003e004c12a8001025212ec9e288b1117a0eacb4182aa8513095404b8289012e104c20e42898c660eac0f34255833e025c00f83928027025c0cf801282d35cd40b440078b32001a0ffc4170745049e184812680132ffc0044175811a0eea015c2ff005502ee28980ba81031efc040413b85a60f42094c393007e124c226812904560f3416285b7094e4e6415d88b308f6498c1e741298756104c137955f001a0cc466986cf02b2072c0ba81c5027613ba00bc12927d5004e00f8001006a07fc12a81150a320114249801306be1b341c1838500b2199caaf8017066e072c255813e84ab095408ac63302290956009835f0cd20de20ffc01f000207aebbb8012803f007c0e4c00f01e2124c0f3828706850476115840b2dc609f204dc06103950226a24800c803f007c15540618672071c198401f8002007c366806107de199c02c8493071e084c3338519011218cc02c81e309260ca4aaf81cb095604fc24f82e3093a0722030c0890c66078c17b845908ae0724120401f80020954000801f0546112c02684932d06230c46388f11096018404d811d08160fb4a3184d30c7a13ec2c681a58d3e159208ec0590926199c1c7811c8137112c04d933f0771026eb4188c710962314490861700b2124c33395490d4606941d485610135069602c90d30bb207aa030c44b009a1564030811d081600dc0ff8131aabe0cb208ed683118a248445f81a50c2e0aa424986990cce4f54aa4976305161a8c27e81cb04da0ff43088c610da61f743e1930705e50186b4188c71096185c02c849305ee557c1dc824105da5524a0b811d0135007e02c84930512007c20682b70cce05ec1c783b4803f013434c96830c2e22fc0d2817b28e2008400f802300c204c442b862f039600340a3976307da134cadd8b9102960cb2144c05909260b2c20682ad0cce05ecaaf80b1076a0d1414481ca85975a0c45f81a502f651c4010813103960034160d76307dd0a261fa813e84ab2ed4a0f844a84a30a8455742378c02132cb7a400182fe070c000800f03ce560c41a922f27f203c20f8c45708b20f342c883b880df08ac10d84910b22102a00ec633089607c2000c1c3000200d411b806f003a06aa11dc4130725007600e823b04a2590c1c942518c6609441af83251cf612ec2f08aea84a303c41fe8043002e1f841b5423b8396051c37a8392803b18cc00e40e1906a137c1c1406f846e070c000803504a201bc15580e104761b34151423b807a03c40ff833107de557c333863d042507fe20b849309fe04f47279417106a48bc448869d272d03860ab83fd0096124c08682552c1a075c15681610b16005c15b85bd09f6544c36788ed01c21032037c03504a20aac0e582c101e200f4ae9883500b2105c165883b24ba20e43fe88bd245e051c249939710aa59040378e3100da0a24145843709a21354275861b04765734298882109fa07fa160c25505450946128888b055509461559683117e20dcae981cb01e20ff4b4188c311e2012c249810d2c1a554c0b0858b2a260ce400b8212846f0004006402990e600a40e6401b8f1215bc036400182fe006c000823104a208dc0f342bb806e14142db8f4f273109461188633087e11140e44231801e03c2000c01b000218cc0d5c3ab0725006e000801b00d211340f881ab03b20ad4b21836483e30394a2e41ab8926070c00e81ab02d600dc11e9643182205842509723066d06ae23d81592e5a12dc0c2d2e307250076266841309c5006e0bf80010036003c1cc82bb28f607ba00dc03501e2056434c810d204a1f4c00d801c82d70eac1b3401d88f6056408690250012010c73884430936136c92694031636007c06b853308ea0ce42a4401b99a60e04160801c8013249c3a680d880034f240048001087a51a42f685fb003606140ec8237068d006e243801a8003002423b84c7092605ac034803701ca13c460883472e565c84000834a82d700240b584d9056905ae23b84c709265cacb90800f07360b8c11580e502d60a1ca914009a792176401a8009087a51a42f685fb003606140d583e0830b4f242ec8477098e5cacb9081ab07da0cb41b083f0803711dc26382310902102c13981592e565c8492384170a9e0e6c171801b0b7608ca004c00902fe00dc23b84c709265cacb9081f104a213d41f58503038a06141984503898e11dcb95821289eb10341f6957906590946028869b26720adc1a2864b106907c6b9084c708ee5cac0ac804b042e0c140b5825101fa035c06c8a07066a24d42c585bb03e20812004c03502fe13d4078800905c113d634c80f102b2043481286d283630fbc0d8839289e353d429244e38d360e1226fc8bd2d0513661a38b2504c113361b381b1081913169579682897f058c19844bd82ce0bba257c493095e0a1c11c8b252a46058c16f44af849e5a6416a44ad841e2c94135419b8a16066a1eec4dd2e4637040ed967a8003) (ReplayFast.packedGroup 6 0xf0c1888109024e161413240e5812e065408f8059000229ec07285c482070ddc4a782b681cb1f7404b811f032a29ec40a880f1036200c53e8a7f14e62a0438283d907a61f02070c5990b4a0ea200bc477002d034e3c183e681a3117c33b867527ca10d204fc8472a11021e09a8103006e49fc043409b81fa02b425b80be80df4ac4049405980b2025c20981e680b30fbc02c804100de0e4c0f3809b06620e34155409d82c6027442f80868137026c129809f01a603440e540d3838e06b423540d186b20504049883505ba48bc0f5825d092a1444485409f84a616940a182a3013e0f6c0e5409f838e5c140a88b210e7a1ce42158b0c8137000404d8319071a0a3204dc0010842010c0e381cb01120d4499f84c702ea01dc9c2406f80b201041c9806f001a513c04d9583012604d4182409b906a48bc04d830527c209aa04dc03d06625294155406f8286024c41e8835107621ac43180890396026c08a806f060a106c135406f828616942ef86830efe1e14037833081370544059922f0556541ca849715042502262d283da80df050c915803d02c6049419381b5125607b202cc00100b2121436383ce80b3010402c876707250166020803501120efc0b6820f087a110401e9583049e0f34a52883b091a01640a182d524ba0794a1e806f0696058487981932b81022602080010136022407e80430882097c042843d0d8e013c00081af06a20a3401e9583091a106c41a883b03ca0c64917925d06b607ec03781510395026e363835c811300d4363808880df05042d2806e8113110421e8001084206bc1a895830b4a050c41d886324ba06cc043816102ce0c641ad81932b82072c037d7c708b606ea020c32301e100be0df83b5003f4ce471a84e8802f1dc40684011851e000600f808901a607a4198808901a6025c07080110136000400b815127423b7c059808d001a03c419c850b1b825c8c43787ad0e66010cad987a711f607442608701271615d42e88cb103920bc406a401783960504ad1802f106a48bca8281612e460972008c3ef0112034c33382870926004428c803f2bf209f404f81f525ba00bc09f883d0bc65eac94f92cb2b2a1d64ba19054802302240088017007e07c200bc0110136022403780010cce034c143841f09261a6404b85a50976010400b81cb01ca127424f803f0b21039612885bf0a22015c08e406f807e01ba070d6fd011102660a183d90ad9022606980e107261a64008828702d6026c04c80e5292605cc0e58089028905ce0b98b2504ba092c22a868882e70ed424182ad0d1105ae18d8966828b00440a08145164a12b4257944f04b90516131909f02e64d6a072c24128924f24a3480e504ce1a3c54140998022025c000828701361a64078949302d61814a1f84c305420514075873d0e72026415641458a32169455785c703960f640a28aa914ae031c40c80cb26ce2ad452384ed155905ae0b58263213e4d6c0a18173a46209320b5c0112ca212b209fc91d1246248441b83d72b5e549404940e181a60e4c008809b01c21a6409f87670da904fe0088097050e1a6408e411f82c612f208ec2a1023d0386205849104360e9c08e96930481034e0f380118022026e00f8103006e124c04d905b02c2058cb9183308137007c08180370926026ca5993d32a5a416c417914302c220dc28896a1011d026e01b94b30206069a009c5b10b4a0eca008c0e101e2007c09f85a500220684a4983ef088217fc2c384b702e609b4b4981cb002620ea008c13f0022007c022d6fd072500461518011003e04fc0a18253008a1a641f7826f297a1814a1f8611066a034c0fc4011827e007c3338011262a026a09fc13f02d606863198097035505ae290800c827f025c09f816b027e0034155809703de0ec41378253008a007c34c86172d06541c221861117f222fc46288c704260e4c41b88b321de23cc42587ab2b460b243bd9509038a068c0d0863b0ff107be04b867b047504fe151800d04a60aac23b801f2d320cc426381ad1171038609f80e101e20a8c04b81ef07de524c0d541ef803e0034b49883d1e7a4e7436881c483d709743ec83a8827f038415180f1012e0eac21e839282730fc4a52832c822b098c1c6834481c304e407081eb003e06fc0a1813e81c3045409c80e103d70aac02c9423072507267c784c91e65038607081cb0f5a09c410c826b21de22fcb4140e1803e050409f803d0dea038404a413f843209ac26295a2827304e40e182ab007a04fa09cc633267e112ca278138827f007cb4188bf106e55ac00641398556007cb4c8330822b045404b841322461a6c84a4115822a04e4a27813f003e0fdc1f883b9007a5a0c957956a827f1a6c0e14139803e04e434d83f12d320cb209cc01f04d65a64182411588161a6c0f7401f800205fa00bc13902c65c4c8ce4013a4ba06ea000c097033e04fc0e48001003e095401f84bb002601449f4967d25d222ec0a3883321e649d4036822f01fa108a009c1c904aa00fc0098397022a3a72009c01304aa07240f58017225907ae00f820a804f50b4a00401f83d600dc028819f012e0004024801f0392146409f825527d24d7445d8133028e20cc0e5806d1a860ba407e802683d7067c04b8001003e04fc07886cd03d507260e4800d012e067c08a813f02b21b3c3668009003e11340b58ae30e8a)))) (q (q (ReplayFast.packedGroup 6 0x19ac0484029ae66071200fc6c700370004030801f003a14ec01b8051002616e49aa8029058a0ed41a29339027a20d441c883b245e1ff492e801b039610040ab81d703a6296c07e816100d500a601b8051002600e41e682d51c9e20e441d87fd24ba01b400d80fd2cd2072a00fc061003a00dc364802901aa01d4030801d00d2112c01486c9003e00b40e587b5001a1e24572402d80a200dc009802d018a004c235802f1a86025c3748e4281ab0ed41578345027a1dfc2d189aa818b393c09e88391076532c3fe925d045e01b4b9980fd0136081204fd55f0025025e026803507fa09b46a1815705d23bec3b687af27ba132cbac4061802608c400e80f100021b240148061039600340e285a307b501860098061055a02c2030c01300c202c40ab86e30dda1ce423f842d0f5e04f43bf87451755018623580b08053004caaf8000803b000403a8005a6ee004a000c3ef000a007401480610c66000413a834b08ce1184246933913660d0c41e8835020a03fc14182811e7a22f417c8557120a17a2014c09700524ce204bc00500f308c4009401d800a007487e80790072452a03cc005003a0186009800f07350076002801d0026003c0789339007220d4bc68262803b001403a8013001e093c162844b003a134c1b0804d15b60b54b7380ef27bd00163638004805320d445e96f305550016109800500ea13ec2c6802900a200dc231833b0396018499c8835107222f43fe96f324ea098c11e826a805b0d1400f8061060900a6002858d01e21b2401685190b7a004c2c684fb021a052c0e781d702c200a41a0402d866219841554029a83a092a002c00d0d8e01d42e4807501e2084c04f8013008e025c99f84c705c2056408682a7000a035c06c83fd26d601e4187802d0051001600980352792131c1708159021a0a9c0bd83410bb2572406c822f2486073416b83c3057a0e7c3bd8685121e244c45e886927860014135409fae42004a04ec597267902463bf85a3050901d603a8392811b055cad84075811a01d41f78825038600dc0288013009202448cb92e3136620e42ec84b7094a03f43fe88b502b248fc93a937f04f204b204dc15701890236009823100eb06c40094039806e4ce411f80388027004c0bf40598a2a11d2009c01100160004009828e80af08e4541401789b603bc738401380b2015c02c8017002601d4046809d011a005c0098075028616940098017013e058c27f809b00dd027e19182e2811b016400b801300ea1694000808d00b2005c00980750552050c0a8827714a902360a8835903c60ba40a18a63011a16fa009c0590026005c006809f013b1694154827706622a7c0b18a712f4a2a7427f85a5013a139c15f409f813e0e34198409f8b4a0b7c0b184ff013a026eb2c809b057d02362ac8a5914c6171c3ee87cb14da206c52d83df07a60b644a487c4810f098c11c826a80270164009805780ae16941f781cb07b20aa43c48087055209e2043ca97153e0a445524057802e0032009c059002e004c04b81512742003402b82a904ee050c52a405786720096059808d00960cac17486df0bea0774441820c8027005c012801300ea169402b84bb08e643ac17140578732021c19b401380ae01641548017013e072c1ec86c5002653aa04fc15100ae009400b80750b4a050cbb58a6280eb0c8c1204057804a005c04f807500ae16940e080870731027e02c8025089a005c04f82a92df5027e226815114ba050c03a4025804a005c006833103820e4a03bc04302220cfc03f405f94922b442738ace80af0cb419b894f0689009602f80b3002e016415480570026171c0e283e315a6009420788a90821015e154805702a209e403b405788fa0aa4288849507d2015c13b80778d8a08a203ac3790772253c1da405f802e16fc05980590552025c02f801300ea0f8c569840f13c60544ad9870b022e104202fc0170b7e1b1408185990245010623b804b098e054c0598771031e0bdc06e8e6d2d95005e020805900be027c24a8017087a025c03b811c813f131c28c80970336039203ac2692a0e092202fc07500be0e1401f813880bf025c02c805f00ea01dc04f80d507c6010c03481152bf2253c41e92cb11465d0c1588281045e01fc01092e3232e12dc12180d70266057441881ca822b0cdc1c68382813f025c02f807500b203f403b84bf013e16c406ac2e504925c7c1b6409f813e0f8c0db885f10ba20dc91795092bf20e0a04fc2e5049204d404f4077855216d408d88a52be2072c1f2884c80eb017c282849500b2025c021815301664e841f780750b1616c499580d501ae12dc08d807681ab5c8c0c481530a0a23ec059808d022204549c5811e80eb3704b9180b302a6010c154807501ae035425b811b28c20ae41bf8077084a28fc4294077a5c60db203ad7230312054c28288fb1b8202cc04682a902220454208811d00ea12a437187390e7610b4212834f153101d608e81112e46062403b811f07c62b4c2b880750cb62b442128ad50a7a1394567411f885a0db41ee882504090476154853a822b04442828495008616d408d853f265657c42a880dd19e24e2c3ce887303b628e202fc059012e146402f80e5823e03942cc82ef04ea04d41ea405f80860aa4b918dc10d0e1e2c1e1805f2b86049c32f81148207040c1f6411582a65c8c6e086870f16) (q (ReplayFast.packedGroup 6 0x11424b8505114a16d4a5580490302564a022c045008e11dc21784e100aa026c0e5847700ea0284127800f04c20f64023842f0882580ca1f8601010e028c02f936f00fa2fac306405f80ea028402e807f043a523402f405588ee13840e28045008e10bc22096030bb201d4050800f00ba01ec04f8055056a0e7404b8098813f072c03a80a100ba0f641a5813702ea0b5204bc00b287e114419081d880f7011c23b842f0882580c04b881b102a01ea04dc44100ea028402e8099a9861b5204bc0750142003c02e809700f6196438d837a812f4dbc6248408808b011c23b842f088201d4050800f008a14ec3d2971d1f42065a04ac477008e10bc2208075014202263ee853a808b011c23b960300ea01740458089092e141470184750b9e011407993670066088c2af81e0808b125c045850508ea54ec2c485b50d7201143ea408980ea017404480a502ba4eb2044c0750142003c2e287a500ba02940ae861c80f72b3c56a84e515a101e609a82d507c60b9203ac001053900f605081e68007000c17683a9037e560c41a88cb05b60972001c0e106e6050c29588e111d248ac8c9843b000600f418294c5042d01c618c8c9b05bd01b6071828c80d7029c24b81830b724eec08940698002002c015406182824ba2028c667051d012637b850f008a0d8c2bf40458a1e1dbc23a402d8b320594ad188351076232c4318e3b06de4ba2015c29d0027004c00640278a0207fa00fc48519360fc200dc2ab19360a3a009c013003600ac14780e307dd006e00d801f08da050c9ae80372ada20e43fe92770706092c41d925d0b4a00d4050808b046e036c25b84c3004e14aca3a9153003900ae00d817e803f02841aa8c9b04e500761ce835b020209d200dc01f003600b40258157006a0284015801c805b170405084ab005a556c02781cb008a00dc0784045851e01149db832c808b0fbc1558667091604a2016c0a1003b03c4109828f07de0bec155401b803e012c00d83fd02ae00b4138815707fa028402286cf025e007495485bd04660d5410f95b9073501160ab80350057125c71c81831aa200ac116829306720c5a00ec15707fa0dcc36792a90b7a074c0b0801c805f156c5c7826909a6092200ec2132c920aaa00dc5c1014203c400f81cb005e556c0108e390526125c0158d5103061564025803501160a3c19c8331044e4ef420181d50b7207140cc88e111d222f48c9801d003500be25581cb04260aac29c96f3096e22fca1f8837003500b60bb955f0fc2074a00fc1b1051e1b341c980a101e24fa445888bd05460dd4155401b866221440e14013801a004c147801f008a006c017817f0b4a0fcc02e808b005a59842df814309ba02cc0a88b5504ee07f436a802503ee11043af402d82860fbc0498835066213fc016404582fe03c401b956d10721ff493b82aa805f00a400fc01f003605fc022828f2926010c02e85a5005e5a4c41a88bd05460aaca48833904265bd404587bf092e01eca86945f099e51f4155401f803605fc00f85a501b600beb49883b24ba050c11b808b096e130c18395cd233a084c27c82a5092e5984a32847f28e9007eb7e8399006e55b441c87fd24ee0e0a00dc1cb0946006c0e5801f068e02241e7401f8396024c41e883510763cf4431925d003e1694989966502c200bc057804927c61212024c3d90b4a5d8c1f880491c0609fc04c404991960fb42b684fb2dee134c0d2402f88165d8c1aa401f88a25d8c1f0401b83ce072c251801f012620d445e801b0726524c017828f05560a8ca3e9491099e03ec109402f8036072c251809302fe20ec43185a509ae05841ec802f1c0609fc2b6402f82be16940e584a3012620ec43181b90b7e0dcc5bb82bf018e139c2708b8e8037072c251801b01e1007e0e584a326b9006e01b808f10721ff400d834724ee093a00dc037011e20ec431931302fd004e006801f0036003c078828f0052004c083804b005e05340bb86df28a202cc1668349021e119419c803981160332017c037066213fc727883507de00b6b8382aa8053016c1c9401f851e006c009801f067203aa00fc1570092003c69b80f1020e2274024808b003e0ce419881770dbe5144059810f08ca05e4066401f806e13fc09e8e4f26ba20d441c883b06da22f43fe925d0b4614ac71883828037006c006828f0396003c00f80710815007e0e58147006e025441e8f3d0581006e009800d051e003c07881cb003650fc25b80370396051c99c8027106a22f400ed43f08f2022c1558339006a084c06096708037051c9ae83928027003c0e181e701e2037c155401188825c92000c01100160002002c7b526020032000c0010026001400e83b90036003c2058051006e557c19684ff027a393c41a8839107622f43fe925d07e2123421c866b288e01b200dc6c7000a0004009840d0036003c1e7840b047e014401b9275105e20dc00e83b91c9e04c200dc005081a38cc2388001092a01d4009801d0772006c20586c907ce0fc420b848d2abe0cb427f80b10396066447088e9117a22448c985570cca574c30983f7052a042a00dc01300a200dcaaf832d027a393cbbc94cb107220ec1fb822f0ffa497403680fd0ade026c0e586c901a5001600080750036007c0028079006e027c0069339107a20d441c883b1e7a22f43fe925d0d8a00a416f82e5091a) (ReplayFast.packedGroup 6 0x15b41b4827f122e1694ab1832c800f000425b836907d90006003807500620004015802d039600640998033000e01d4050800f00ba0e4c0bf8d0d2b4620f441d92cb10c61064198803d0426125ca5581c50b620c7a01ec0750142003c1d2817e805b00640ae80108033001c1c98001005601d4686802d016a02b400c805d0116010c3df80a1001e11ec045817f06720cc401f96330426125c28284750f4e51d2016c0010032010c01980750142003c06b80fd005600f4686817f051e0cc4b0f81351076218cb1281c52956084c247802c807b001c1c94019800201d4003802b08320062019c03d00e900c600580199a1a0e4a008c0010055001e02b80110546001c2ec805900ae50fc024804500ea34b4050800f003200cc0e58279008e015437186ed08e210541df80310f6e1e241ec8c2280ab0524ad48d7b062d00ce03a8059008e0ce4019404789321572019c047000e176402b804900ea34b4ad480548033011c00385d900b2015c008943f0092011403a8d2d0142003c02e833d079a11ac12e803305da04d49b183a9211a56a400c805585d20154106403380ae50fc022800700ea02841e6800f067a11ac023805900220124696805d031656a459080198bb2072c13c88a707b208245c3863b066a208c6104007808a003402b943f07de01bc03a80a1001e00640bf80750142003c6ec805700b20ce402480451a5a017403b80930f1220f441a883b03963cf4465886324ba0ba433f84530662001c109908d2b5201ecb0580bf016a017a00cc057287e016419c80750142004429d806f093201240228d2d008e003c02e808b031652fcad4807d0b7e138405d807f00321ffc35787fb0f8e311c03396af02d10066a5f80bb00fe56a4008943f006600646c9833504f20e541c3881c80ff181c2148980806702ecad494bf002250fc02380332f8a06a40ed831700fe0cd4404874b1ba21c0423a877908520d34108407faf8a50fc03f867708ea10a4623827907f65ada03fd7c5287e4f740408c4705ce09e43cf816880fb341403a407b80ea01f40538339251101be023842f08be10cc03a80590932015c00880491a5a0284007805d0a7601bc19c807b2446020c35e84e10ad61f1c0cb80bb27b901ee02b805900ea012419c805d1a5a4c9ca71406f80ea028402b8011008e10cc2fa842f08ba016424c800f00ba022c11082250c8618ac3578085015a03cc185922301fa02ccbb981610afe162c1fc814300dd01de988868480b30004022802a80af01d4023805d00ae10cc3a0800100ea011c02c80450056015c03d805d086601dc005832f138e0284217845f04ee0124007936713ae021c2df818d048a42341ab807e80f701740508299247901de02389c10e362fac0424057800201d4050804508820124015800b04ee1264696804700ba022c053922900f601dc02b83170222021e0438b15187e13cc61a4087810e2c4c2768c38810f139c2728b1680af01d40508303077e0ab40ce826500ad01de39c8077062d01fe00580750142017404580830b9a174c3058729017a0c7202cc001008a0164015407b81e617549b34059ab7a01d2024c0751aa2000403a8049008a00ac04383110602011c050800f0b7e01fc49a80590cb24f6413240598002011403a80a1001e16fc0238049005601fc043893500f6110402c4087893203b203fc311011603e42e584da80f70c54188830d060234b4023808b02de10ca024c001008a00ac0248d5100e9017e214820127b9016619a965a809301d4024845d00b2061c05b90150256596c186837d20a61bdc387405980ea02840078045289a057cae4404980ea1264008831506220c040228d2d008e0284007808b086a4a8c30385bf0ea6012423794bf075a01fc02c8811100a1af402f807b03ee21dc49a407b80ea028400780c70602004402384350c0e1d4c02285bf00f60e24b2d407b80ea017404583a1101a03a449a405f8eee5afa02cc011008e10d403a8d2d0c0e0114050800f0b7e0c043a9804900fe126402c92d926ad01666968315297e11bc023843500ba022c02c84b3101a596a024c07509320c5402e808b08ea374405c84b501ee1ab49114045808a363c02283012c0601d402e808b0972596a022c04708ee10bc220960300ea34b4050805d008a0c3c03d84e100be012404386d50f4258fa043c477008e10bc220960306164a8c1878d2d00ba022c24c829b0ad61af423785cf0a9a1e7407a407f80ea028429d405f80ea01740239603008a01ec050800f00be171203dc30b0116125c846850525d60644ac985890b9e03cc9b380330dee5ec4a1f867880bf01d423b805f008e10bc2209603008a0c2c9518d2d0142022c3d2807b078e0f2c03f86d50932046435e407f861e1a2203dc47700be011403a830f008e10bc2208d2d0142017404592d10d121b5202fc04505fa011c23b842f0882580c03a80a100ba072c024807b25a21b5402f83c1014501ee02481cb08ee011c21784412c060bf403a80a1078e0f0cba4805f901e08d402f4049812a0712022c04708ee10bc22080750142022403a80a1001e01740e28045009205d40cb405f8d1e206cb004049808e11dc21784412c0634b404584970a0a16d4a5580492b26153499585cf0f3a182c38080b500ba022c019880d00ab076c09d4045838a11dcb0180750116))) (q (ReplayFast.packedGroup 6 0x3e00180f12b0620d441c88bd0ffa14b400180f1000e5bcc006400580ea001402d400d800a0d2a004c1e7000b01d4004800b000a001c00d400580121b3403a80a108960014004800b00320042002c0050662002400582130022246c0068159055601d405080f10012002c1098011006e014cb7984d3285622fc25b883711660b242ec975f19f2072a004c0130012001c1094009855601d401a83ef000a028407883710726003c23f8f91001258f427b82ed00e60c12007c17f00ea02840788037001d004e00a807507de007400f828d0cce092c0d8801108ee004c2ac8035014203c401b804b267e4f240ac84c7089617b42fd8017248e1554a2f877b0f363e040e5401f80ea007400983ef014203c40288026803b01d49dc81610026140405080f1055659242cb86c903890056009800d82fe003403a4013800a0cc2007c1352999003609a80a101e200dc280938f02ca030a004c07500e2001603a80050012072c00f80a101e200dc006800b001e0e4c9a68141011e20ec431801302c206341b883e701ce0fb2009c0750012072c006800b001e00141c9934d028202840788037011e20e43fe82972dfe488a007c2cf00e9003603a801102a6001400681770012072c00a80a1088e11b40a08a5c801b01d4b918012800b01d40028177277224a4008400580ea02840208075000a002c00940058012007c3da81cb001a00141f383b90f0652c2006c075003e162c0b884970019001600f85c7003e002400281ca801301d400782cf00ea003c00e81551142002200ec075002a007c05096610b8605c4234400980ea007c2e2800b002a02840208009072611341b883ed081a02741f3400f802a007c3698075003a05dc008800f003e085200ec0110a16570200ac6c7002201d449486c70d9a01d423680a101e2003c00e93fd0029007e00f86c90021007e367802100460e4c012801e802b01d40368014804b01d4050804100ea00841c9802500164d32012c00b001e0284078837107da4ff41f8402380ea0284020402180ea05dc20393b90026053c2dd81d2803f0dc400ac01f00e900360c680a9052e0032007c075001e004c24b818d277d003e4508074800f01d4007801100424b1c00a800f092e35449f780068043003c1618010802b00d400a8497001e004428287cd001e060c24b81f3053d00562dc8183092e003c00893490f92141401280152f32022c203817d019e55646a8963926ce49040e5835301921beca55867904f611d42a59600802b00d400a80252482060c2dc9799092e58e200ac1830b72003c00a804d287e125c04580110a0a4d24b0b95930f92469200ac025030616e4bcc800f092e556c010801500460194031801126ce1414a5586ff0f9a101401c839300b638e4123957b06660acc10340258b72060ca9d8011001f00a4015845d0962556c031802f2776003c2ff8203006a0962007d3bb006a00a40159529290a00b4078845d0a8e556c012847904ee12c40318065009e00540108317277a02340e587b5001e1e0c552402f805654a422e85470a7500aea42955b002a00b40148201001600ac2589529092e022c23a8675005e151c078804f006a03442ec85ff004a079c99c945b107a003c90983f6805f112c217803527c900ae28682010052556c01180152a525214078802f006a0efc01593a327ba01ac044802480571434237802a805f521401680f10a1a11bc10080292ab6008c00a8031005e11ac1db825d075e00ac1da40318a1a11bcaaf82f505be11fc1d7802b068900bea4280f1006e556c0278e4f10721ff4b1a800b0a1a11bc10080292ab6008c00a9485005e11c4719802b081900bea4280f1006e393c41d925d107a3cf4286846f040200a4aad8023002a060c0178031006600f40159733089d00f6b99842c80574e9c21a843127ca00ac2eb40338b725512018c029290a120c9d182ad0bb2501403582ae805f556c0319366805354a4014402daa52022c409805b07264b1c2db808b10261414aad8063030611dc9b38ec70dd2056c596854c8057188c2254029801600a2012c249040a037c882400f879a516c0df400d990e0f144a340078faa064400340038006003a003c3c90151000e0508074800303c400084b7030a000c0788001098e1694006400381e2000425b80030022131c0c2400381e201d400080070396002c6868393098e000cb30800d000212dcb1884ff0661000e0788001033e01d40058d0d0726130c263849900ba022c02187bf096e001c0e584db004a000c0a880b309ba3b7c0c595b3005600b493081df27c900b618993508057017426e80b30116010c3df80ab1a8e00e4377950a804b03c4000819f00ea002c6868393098e130c2df84db0996017404580430f7e028400381cb0056096c220893f0d8a17fc6cf82c70ebe02143a8802527ca0424065866320261abc96883bd089201e4017402b81e200ac9ab8074805703c4000819f00ea002c6868393098e16fc26580a1000e00ac213842b011201d40e582e90932000425b808b0d661ab423a84f9005a095c088864902665734006402d85d21d4c55e8afd15f62be431a83fe805701d4000819f001634341c984c72ea1006699f8392800f03c40038001098e0e4c25b8060800f01a40198141001a000425b9693060e001c41d925d07b2000425b807500ba) (q (ReplayFast.packedGroup 2 0x114c244800d07da0ebc00782b70efe004a004c00301e2001c004803700164ce41d7883d106a20e441d8f3d117a1ff492e96f30cd60fb415b809100271b148a7400f800606f407840058006003c17b8393000603c400380050016246c01d933925c620d441c88bd0ffa19aa007c00301e2001c00782eb042d) (ReplayFast.packedGroup 1 0x556000c0bf8001006e0482001c007000603c4002801100120bac1d440098016000c07880070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36906 : (runProg 6 (evenMask 217) (s36906,get4 s36906 0) p36906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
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
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h36 h38 h44 h72 h74 h85 h99 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s36906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3297,(R Z7368 u99 99),(R u1 Z3 1)⟩,⟨Z926,Z4536,(R Z7811 u104 104),Z926⟩,⟨Z1648,Z5390,Z1648,Z1648⟩,⟨Z2584,(R Z6580 u99 99),Z2584,Z2584⟩⟩,⟨⟨(R Z189 u72 72),Z3551,Z7476,(R Z189 u72 72)⟩,⟨Z1154,(R (R Z4783 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u37 Z1959 37),Z5796,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6791,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z582,Z3786,(R (R Z7575 u21 21) u85 85),Z582⟩,⟨(R u91 Z1381 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),(R (R Z6242 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),Z7076,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z758,(R (R Z4020 u8 8) u72 72),Z7675,Z758⟩,⟨Z1534,(R Z5152 u36 36),Z1534,Z1534⟩,⟨Z2430,(R (R Z6410 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3173,Z7162,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,Z7400,(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4644,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1732,(R Z5461 u22 22),Z1732,Z1732⟩,⟨Z2618,(R Z6608 u104 104),Z2618,Z2618⟩⟩,⟨⟨Z346,Z3602,(R (R Z7498 u21 21) u85 85),Z346⟩,⟨(R Z1197 u85 85),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5973,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2824,(R (R Z6812 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R Z639 u5 5),Z3824,(R (R Z7593 u21 21) u85 85),(R Z639 u5 5)⟩,⟨(R u27 Z1398 27),Z5021,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2341,Z6276,Z2341,Z2341⟩,⟨(R u121 Z2977 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z780,Z4126,Z7720,Z780⟩,⟨Z1551,Z5177,Z1551,Z1551⟩,⟨(R u44 Z2446 44),(R (R Z6434 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3198,Z7305,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R (R Z7420 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1011,Z4730,Z1011,Z1011⟩,⟨Z1860,(R Z5487 u22 22),Z1860,Z1860⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6626 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u74 Z489 74),Z3645,Z7530,(R u74 Z489 74)⟩,⟨(R u120 Z1245 120),(R (R Z4838 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u74 Z2150 74),Z6006,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u120 Z2887 120),(R Z6851 u99 99),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u6 Z685 6),Z3879,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u6 Z685 6)⟩,⟨(R u91 Z1430 91),Z5081,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2369,(R Z6320 u104 104),Z2369,Z2369⟩,⟨Z3052,Z7115,Z3052,Z3052⟩⟩,⟨⟨Z809,Z4278,Z7754,Z809⟩,⟨(R u91 Z1590 91),(R Z5314 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2484 u108 108),Z6469,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3233,(R (R Z7326 u21 21) u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3471,Z7448,(R u65 Z117 65)⟩,⟨Z1035,(R (R Z4760 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1893 101),(R Z5712 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2693,(R (R Z6735 u21 21) u85 85),Z2693,Z2693⟩⟩,⟨⟨Z512,Z3742,Z7556,Z512⟩,⟨Z1344,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1344,Z1344⟩,⟨(R (R Z2221 u99 99) u108 108),Z6125,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 Z2929 57),Z7054,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z724,(R (R Z3988 u8 8) u72 72),Z7647,Z724⟩,⟨Z1506,Z5112,Z1506,Z1506⟩,⟨Z2398,(R Z6370 u104 104),Z2398,Z2398⟩,⟨(R u57 Z3117 57),(R Z7139 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4384 u36 36),(R Z7787 u99 99),(R Z878 u85 85)⟩,⟨Z1624,Z5354,Z1624,Z1624⟩,⟨Z2557,(R Z6536 u99 99),Z2557,Z2557⟩,⟨Z3267,Z7347,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3301 120),(R Z7374 u104 104),(R u1 Z9 1)⟩,⟨Z931,(R Z4556 u36 36),(R Z7815 u104 104),Z931⟩,⟨Z1653,Z5416,Z1653,Z1653⟩,⟨Z2588,(R Z6586 u99 99),Z2588,Z2588⟩⟩,⟨⟨(R Z193 u72 72),Z3568,Z7480,(R Z193 u72 72)⟩,⟨Z1167,(R (R Z4790 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u37 Z1969 37),Z5820,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2784,Z6796,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z593 74),Z3799,(R (R (R Z7579 u21 21) u85 85) u99 99),(R u74 Z593 74)⟩,⟨(R u91 Z1385 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),Z6250,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),(R (R Z7082 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z763,(R (R Z4028 u8 8) u72 72),(R Z7688 u99 99),Z763⟩,⟨Z1538,Z5162,Z1538,Z1538⟩,⟨Z2434,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2434,Z2434⟩,⟨Z3178,Z7168,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,Z7405,(R u65 Z29 65)⟩,⟨(R u91 Z980 91),Z4664,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1750,(R (R Z5465 u22 22) u36 36),Z1750,Z1750⟩,⟨(R Z2641 u99 99),(R Z6612 u104 104),(R Z2641 u99 99),(R Z2641 u99 99)⟩⟩,⟨⟨(R Z350 u72 72),Z3615,(R Z7503 u99 99),(R Z350 u72 72)⟩,⟨Z1201,(R (R Z4815 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u57 Z2067 57),(R (R Z5980 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2831 u56 56),(R (R Z6816 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z665,Z3835,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z665⟩,⟨(R u27 Z1402 27),Z5033,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2350 u38 38),Z6294,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2981 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z787,Z4170,(R Z7735 u99 99),Z787⟩,⟨(R u27 Z1558 27),Z5184,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2450,(R (R Z6441 u21 21) u85 85),Z2450,Z2450⟩,⟨Z3202,Z7310,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3388,(R Z7426 u104 104),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1018,(R (R Z4740 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5496 u22 22),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 Z2678 120),Z6656,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u74 Z497 74),Z3661,(R Z7536 u99 99),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4846 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2162 74),Z6018,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u120 Z2894 120),(R Z6855 u99 99),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z694 u10 10),Z3883,(R (R Z7621 u21 21) u85 85),(R Z694 u10 10)⟩,⟨Z1476,Z5086,Z1476,Z1476⟩,⟨Z2374,Z6332,Z2374,Z2374⟩,⟨Z3074,Z7122,Z3074,Z3074⟩⟩,⟨⟨Z819,Z4303,Z7762,Z819⟩,⟨(R u91 Z1597 91),(R Z5318 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),Z6485,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3240,(R (R Z7330 u21 21) u85 85),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z141,Z3491,(R Z7456 u99 99),Z141⟩,⟨Z1040,(R (R Z4765 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1897 101),Z5737,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2706 37),Z6765,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3749,Z7560,(R u91 Z541 91)⟩,⟨(R u74 Z1350 74),(R (R Z4869 u8 8) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2229 44),(R Z6136 u99 99),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2933 121),Z7058,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z737,(R (R Z3996 u8 8) u72 72),(R (R Z7652 u99 99) u104 104),Z737⟩,⟨Z1513,Z5125,Z1513,Z1513⟩,⟨Z2406,Z6378,Z2406,Z2406⟩,⟨(R u121 Z3136 121),(R Z7143 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z905 u22 22),Z4444,(R Z7793 u99 99),(R Z905 u22 22)⟩,⟨Z1630,Z5362,Z1630,Z1630⟩,⟨Z2565,(R Z6540 u104 104),Z2565,Z2565⟩,⟨Z3274,Z7351,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3305 120),Z7384,(R u1 Z16 1)⟩,⟨Z935,(R Z4572 u36 36),Z7834,Z935⟩,⟨Z1657,(R Z5441 u22 22),Z1657,Z1657⟩,⟨Z2593,(R Z6594 u99 99),Z2593,Z2593⟩⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z3575,Z7486,(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1180,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1973 37),Z5851,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2793 120),Z6801,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u74 Z605 74),Z3811,(R (R Z7584 u21 21) u85 85),(R u74 Z605 74)⟩,⟨(R u91 Z1390 91),Z4913,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R Z6261 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),(R Z7087 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z770,(R (R Z4040 u8 8) u72 72),(R Z7699 u99 99),Z770⟩,⟨Z1542,Z5167,Z1542,Z1542⟩,⟨Z2438,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2438,Z2438⟩,⟨Z3183,(R (R Z7294 u21 21) u85 85),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R (R Z7411 u21 21) u85 85),(R u65 Z33 65)⟩,⟨Z990,Z4672,Z990,Z990⟩,⟨Z1761,(R (R Z5470 u22 22) u36 36),Z1761,Z1761⟩,⟨(R Z2646 u99 99),(R Z6617 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3632,Z7510,(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R Z4820 u8 8) u72 72),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u121 Z2106 121),(R Z5993 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2838 120),Z6823,(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z670,Z3859,(R (R (R Z7602 u21 21) u85 85) u99 99),Z670⟩,⟨(R u91 Z1422 91),Z5065,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2355 u38 38),Z6301,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7106 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4246,(R Z7739 u99 99),(R Z798 u8 8)⟩,⟨(R u27 Z1565 27),Z5199,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2454 44),Z6449,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3206,Z7317,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3446,Z7432,(R u1 Z89 1)⟩,⟨Z1026,(R (R Z4748 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1879 37),(R Z5612 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2684 120),Z6672,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u74 Z501 74),Z3689,(R Z7541 u104 104),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4851 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2172 44),Z6105,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u120 Z2903 120),(R Z6860 u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u74 Z703 74),Z3891,(R (R Z7627 u21 21) u85 85),(R u74 Z703 74)⟩,⟨(R Z1495 u85 85),(R (R Z5092 u22 22) u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2378,(R (R Z6349 u21 21) u85 85),Z2378,Z2378⟩,⟨(R Z3101 u108 108),(R Z7129 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z826,(R Z4322 u22 22),(R (R Z7773 u99 99) u104 104),Z826⟩,⟨Z1608,(R Z5326 u22 22),Z1608,Z1608⟩,⟨(R u121 Z2523 121),(R Z6500 u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3257,(R Z7334 u99 99),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3512,(R Z7462 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨Z1136,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1902 101),(R Z5771 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2732 101),Z6773,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3754,Z7566,(R u91 Z550 91)⟩,⟨Z1355,(R (R Z4876 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u44 Z2236 44),Z6149,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2937 121),Z7065,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z749,(R (R Z4004 u8 8) u72 72),(R Z7657 u99 99),Z749⟩,⟨(R Z1522 u22 22),Z5135,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2415,Z6394,Z2415,Z2415⟩,⟨(R u121 Z3143 121),(R Z7148 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z910,Z4478,(R Z7803 u104 104),Z910⟩,⟨Z1635,Z5370,Z1635,Z1635⟩,⟨Z2573,Z6568,Z2573,Z2573⟩,⟨Z3283,Z7357,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3309,Z7388,(R u65 Z21 65)⟩,⟨(R u27 Z954 27),(R Z4584 u36 36),Z7843,(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5452 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2604,(R Z6600 u99 99),Z2604,Z2604⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3591,(R (R (R Z7493 u21 21) u85 85) u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨Z1193,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z1193,Z1193⟩,⟨(R u101 Z2000 101),(R Z5922 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2806,(R (R Z6807 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z619,Z3817,(R (R (R Z7588 u21 21) u85 85) u99 99),Z619⟩,⟨Z1394,(R Z4964 u22 22),Z1394,Z1394⟩,⟨Z2329,Z6269,Z2329,Z2329⟩,⟨(R u121 Z2973 121),Z7092,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z774,(R (R Z4048 u8 8) u72 72),(R Z7703 u99 99),Z774⟩,⟨Z1547,Z5172,Z1547,Z1547⟩,⟨(R u44 Z2442 44),(R (R Z6429 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3193,(R Z7299 u104 104),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,(R (R (R Z7415 u21 21) u85 85) u104 104),(R u1 Z38 1)⟩,⟨Z1002,Z4722,Z1002,Z1002⟩,⟨(R Z1787 u36 36),(R Z5478 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2656,(R Z6621 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z447 65),Z3639,(R Z7523 u104 104),(R u65 Z447 65)⟩,⟨(R u120 Z1236 120),(R (R Z4827 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 Z2119 44),(R Z5998 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2847,(R Z6840 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z675,Z3868,(R (R (R Z7607 u21 21) u85 85) u104 104),Z675⟩,⟨(R u91 Z1426 91),Z5076,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2362,(R Z6314 u99 99),Z2362,Z2362⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7110 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4271,(R Z7744 u104 104),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),(R Z5214 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2471,(R Z6460 u99 99),Z2471,Z2471⟩,⟨Z3210,(R (R Z7321 u21 21) u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,Z7441,(R u1 Z101 1)⟩,⟨Z1030,(R (R Z4755 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1889 101),Z5677,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2688,Z6696,Z2688,Z2688⟩⟩,⟨⟨(R u74 Z508 74),Z3694,(R Z7545 u104 104),(R u74 Z508 74)⟩,⟨(R Z1328 u10 10),(R (R Z4858 u8 8) u72 72),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨(R u120 (R Z2910 u104 104) 120),Z6870,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z3980 u8 8) u72 72),(R (R Z7632 u21 21) u85 85),(R u74 Z710 74)⟩,⟨Z1500,(R Z5099 u22 22),Z1500,Z1500⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨(R u57 Z3106 57),Z7134,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z830,(R Z4362 u22 22),(R Z7783 u99 99),Z830⟩,⟨Z1620,Z5349,Z1620,Z1620⟩,⟨Z2541,Z6513,Z2541,Z2541⟩,⟨Z3262,Z7340,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z177,Z3542,(R Z7466 u104 104),Z177⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4776 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1937 101),(R Z5776 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2748 u85 85),(R Z6785 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z558 91),Z3775,(R (R (R Z7570 u21 21) u85 85) u104 104),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6233,Z2276,Z2276⟩,⟨(R u121 Z2941 121),Z7070,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z753,(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z7664 u104 104),Z753⟩,⟨Z1527,Z5145,Z1527,Z1527⟩,⟨Z2420,(R (R Z6402 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3155,Z7158,Z3155,Z3155⟩⟩,⟨⟨Z918,(R Z4514 u36 36),(R Z7807 u104 104),Z918⟩,⟨Z1642,(R Z5377 u36 36),Z1642,Z1642⟩,⟨Z2580,(R (R Z6572 u99 99) u104 104),Z2580,Z2580⟩,⟨(R Z3290 u56 56),(R (R Z7362 u99 99) u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3298 120),(R Z7371 u104 104),(R u1 Z5 1)⟩,⟨Z927,Z4542,(R Z7812 u104 104),Z927⟩,⟨Z1649,Z5400,Z1649,Z1649⟩,⟨Z2585,(R Z6581 u99 99),Z2585,Z2585⟩⟩,⟨⟨(R Z190 u72 72),Z3563,Z7477,(R Z190 u72 72)⟩,⟨Z1156,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1156,Z1156⟩,⟨(R u37 Z1960 37),Z5799,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6793 u21 21) u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u44 Z583 44),Z3787,(R (R Z7576 u21 21) u85 85),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2296 37),(R (R Z6244 u21 21) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2946,Z7078,Z2946,Z2946⟩⟩,⟨⟨Z759,(R (R Z4022 u8 8) u72 72),Z7676,Z759⟩,⟨Z1535,(R Z5154 u36 36),Z1535,Z1535⟩,⟨Z2431,(R (R Z6412 u21 21) u85 85),Z2431,Z2431⟩,⟨Z3174,Z7163,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3321,Z7401,(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4648,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5462 u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2621,(R Z6609 u104 104),Z2621,Z2621⟩⟩,⟨⟨(R Z347 u72 72),Z3603,(R (R Z7499 u21 21) u85 85),(R Z347 u72 72)⟩,⟨(R Z1198 u85 85),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5974,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R (R Z6813 u21 21) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z640 u5 5),Z3825,(R (R Z7594 u21 21) u85 85),(R Z640 u5 5)⟩,⟨(R u27 Z1399 27),Z5022,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨(R u121 Z2978 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z781,(R Z4130 u22 22),Z7721,Z781⟩,⟨Z1552,Z5178,Z1552,Z1552⟩,⟨(R u44 Z2447 44),(R (R Z6436 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3199,(R (R Z7307 u21 21) u85 85),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3384,(R (R Z7421 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1013,Z4732,Z1013,Z1013⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z5491 u22 22),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u120 Z2674 120),(R Z6627 u104 104),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u74 Z492 74),Z3647,(R (R Z7531 u99 99) u104 104),(R u74 Z492 74)⟩,⟨(R Z1248 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u74 Z2152 74),Z6010,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u120 Z2889 120),(R Z6852 u99 99),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u6 Z686 6),Z3880,(R (R Z7618 u21 21) u85 85),(R u6 Z686 6)⟩,⟨(R Z1469 u21 21),Z5082,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2370,Z6325,Z2370,Z2370⟩,⟨(R u44 Z3066 44),Z7116,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z810,Z4286,Z7755,Z810⟩,⟨(R u91 Z1591 91),(R Z5315 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2485 u104 104),Z6470,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3234,(R (R Z7327 u21 21) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3472,Z7452,(R u65 Z125 65)⟩,⟨Z1036,(R (R Z4761 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1894 101),(R Z5714 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2697,Z6742,Z2697,Z2697⟩⟩,⟨⟨(R u27 Z518 27),Z3743,Z7557,(R u27 Z518 27)⟩,⟨(R u74 Z1345 74),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2224 44),Z6130,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2930 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z726,(R (R (R Z3990 u8 8) u22 22) u72 72),Z7648,Z726⟩,⟨Z1507,Z5115,Z1507,Z1507⟩,⟨Z2401,(R Z6371 u104 104),Z2401,Z2401⟩,⟨(R u57 Z3118 57),(R Z7140 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z883,Z4412,(R Z7788 u99 99),Z883⟩,⟨Z1626,Z5356,Z1626,Z1626⟩,⟨Z2558,(R Z6537 u104 104),Z2558,Z2558⟩,⟨Z3268,Z7348,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3302,(R Z7375 u104 104),(R u1 Z10 1)⟩,⟨Z932,(R Z4560 u36 36),(R Z7816 u104 104),Z932⟩,⟨Z1654,Z5417,Z1654,Z1654⟩,⟨Z2589,(R Z6588 u99 99),Z2589,Z2589⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3570,Z7481,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1168,(R (R Z4792 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u37 Z1970 37),Z5841,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2790 120),(R Z6797 u99 99),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z596,Z3805,(R (R (R Z7580 u21 21) u85 85) u104 104),Z596⟩,⟨(R u91 Z1387 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),Z6252,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),Z7084,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z764,(R (R Z4030 u8 8) u72 72),Z7691,Z764⟩,⟨Z1539,Z5163,Z1539,Z1539⟩,⟨Z2435,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2435,Z2435⟩,⟨Z3179,Z7170,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,Z7406,(R u65 Z30 65)⟩,⟨(R u91 Z982 91),Z4666,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1752,(R (R Z5466 u22 22) u36 36),Z1752,Z1752⟩,⟨Z2642,(R Z6613 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z352,Z3616,(R Z7504 u104 104),Z352⟩,⟨Z1206,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1206,Z1206⟩,⟨(R u121 Z2093 121),Z5982,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2834 120),(R (R Z6817 u21 21) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z666,Z3841,(R (R (R Z7599 u21 21) u85 85) u99 99),Z666⟩,⟨(R u27 Z1403 27),Z5039,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2351 u38 38),(R (R Z6297 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7103 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z789,Z4178,(R Z7736 u99 99),Z789⟩,⟨(R u27 Z1559 27),Z5190,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2451,(R (R Z6442 u21 21) u85 85),Z2451,Z2451⟩,⟨Z3203,(R Z7311 u99 99),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3390,Z7428,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1019,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1019,Z1019⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z5506 u22 22),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u120 Z2679 120),Z6660,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u74 Z498 74),Z3663,(R Z7537 u99 99),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4847 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2163 74),Z6022,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u120 Z2896 120),(R Z6857 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u74 Z698 74),Z3885,(R (R Z7623 u21 21) u85 85),(R u74 Z698 74)⟩,⟨Z1477,(R Z5089 u22 22),Z1477,Z1477⟩,⟨Z2375,Z6340,Z2375,Z2375⟩,⟨Z3091,Z7124,Z3091,Z3091⟩⟩,⟨⟨Z822,Z4304,(R (R Z7770 u99 99) u104 104),Z822⟩,⟨(R u91 Z1598 91),(R Z5320 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2499 57),Z6489,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3245,(R (R Z7331 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3495,(R Z7458 u99 99),(R Z162 u8 8)⟩,⟨Z1041,(R (R Z4766 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1898 101),(R Z5761 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2708 37),(R (R Z6766 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3750,Z7562,(R u91 Z544 91)⟩,⟨Z1351,(R (R Z4870 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u44 Z2230 44),(R Z6137 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2934 121),(R Z7059 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z739,(R (R Z3998 u8 8) u72 72),(R Z7654 u99 99),Z739⟩,⟨Z1516,Z5127,Z1516,Z1516⟩,⟨Z2407,Z6382,Z2407,Z2407⟩,⟨(R u121 Z3137 121),(R Z7144 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z906 u22 22),Z4464,(R Z7794 u99 99),(R Z906 u22 22)⟩,⟨Z1631,Z5364,Z1631,Z1631⟩,⟨Z2566,Z6548,Z2566,Z2566⟩,⟨Z3276,(R Z7353 u99 99),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3306,Z7385,(R (R u1 Z18 1) u5 5)⟩,⟨Z936,(R Z4578 u36 36),Z7836,Z936⟩,⟨Z1658,(R Z5443 u22 22),Z1658,Z1658⟩,⟨Z2594,(R Z6595 u99 99),Z2594,Z2594⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z3577,(R (R Z7489 u21 21) u85 85),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1182,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1182,Z1182⟩,⟨(R u37 Z1974 37),Z5852,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2794 120),Z6802,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z608,Z3813,(R (R Z7585 u21 21) u85 85),Z608⟩,⟨(R u91 Z1391 91),(R Z4957 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),(R Z6262 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2954 57),Z7089,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z771,(R (R Z4042 u8 8) u72 72),(R Z7700 u99 99),Z771⟩,⟨Z1543,Z5169,Z1543,Z1543⟩,⟨Z2439,(R (R Z6425 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3186,Z7296,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R (R Z7412 u21 21) u85 85),(R u65 Z34 65)⟩,⟨Z995,Z4688,Z995,Z995⟩,⟨Z1762,(R (R Z5472 u22 22) u36 36),Z1762,Z1762⟩,⟨Z2647,(R Z6618 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3633,(R Z7513 u99 99),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u120 Z1231 120),(R (R Z4821 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u121 Z2109 121),(R Z5994 u99 99),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2839 120),(R Z6830 u99 99),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z671,Z3860,(R (R (R Z7603 u21 21) u85 85) u99 99),Z671⟩,⟨(R u91 Z1423 91),Z5066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2356,Z6305,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7107,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4250,(R Z7740 u99 99),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),Z5206,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,Z6454,Z2455,Z2455⟩,⟨Z3207,Z7318,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,(R Z7435 u99 99),(R u1 Z92 1)⟩,⟨Z1027,(R (R Z4752 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1880 37),(R Z5616 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2685 120),Z6680,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u74 Z504 74),Z3690,(R Z7542 u104 104),(R u74 Z504 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4852 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2175 44),Z6109,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z6861 u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z3974 u8 8) u72 72),(R (R Z7628 u21 21) u85 85),(R u74 Z704 74)⟩,⟨Z1496,(R Z5093 u22 22),Z1496,Z1496⟩,⟨Z2379,(R (R Z6350 u21 21) u85 85),Z2379,Z2379⟩,⟨(R Z3102 u108 108),Z7131,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z827 u72 72),(R Z4326 u22 22),(R (R Z7774 u99 99) u104 104),(R Z827 u72 72)⟩,⟨Z1614,Z5340,Z1614,Z1614⟩,⟨(R u121 Z2529 121),Z6509,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3258,(R Z7335 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3515,(R Z7463 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1139,(R (R Z4773 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1903 101),(R Z5772 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2734 101),Z6779,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3756,(R (R Z7567 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),(R (R Z4878 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2239 44),Z6153,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2938 121),Z7066,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z750,(R (R Z4006 u8 8) u72 72),(R Z7661 u104 104),Z750⟩,⟨Z1523,Z5136,Z1523,Z1523⟩,⟨Z2416,Z6396,Z2416,Z2416⟩,⟨(R u121 Z3144 121),(R Z7149 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z911,Z4480,(R Z7804 u104 104),Z911⟩,⟨Z1636,Z5371,Z1636,Z1636⟩,⟨Z2574,(R (R Z6569 u99 99) u104 104),Z2574,Z2574⟩,⟨(R Z3285 u56 56),Z7358,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3310 120),Z7389,(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4610,Z7845,(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5454 u22 22) u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2606,(R Z6605 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3593,(R (R Z7495 u21 21) u85 85),(R (R Z322 u5 5) u8 8)⟩,⟨Z1194,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1194,Z1194⟩,⟨(R (R Z2009 u99 99) u104 104),Z5946,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2817,(R (R Z6808 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z621,Z3818,(R (R (R Z7589 u21 21) u85 85) u104 104),Z621⟩,⟨(R u27 Z1395 27),(R Z5013 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2332,Z6270,Z2332,Z2332⟩,⟨(R u121 Z2974 121),Z7093,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,(R Z4084 u36 36),(R Z7704 u99 99),Z775⟩,⟨Z1548,Z5173,Z1548,Z1548⟩,⟨Z2443,(R (R Z6430 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3194,Z7301,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3376,(R (R Z7417 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z1003,Z4724,Z1003,Z1003⟩,⟨(R Z1788 u36 36),(R Z5480 u22 22),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,(R Z6623 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z450 65),Z3641,Z7525,(R u65 Z450 65)⟩,⟨Z1238,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1238,Z1238⟩,⟨(R u44 Z2128 44),(R Z5999 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2852,Z6844,Z2852,Z2852⟩⟩,⟨⟨(R u6 Z679 6),Z3873,(R (R (R Z7608 u21 21) u85 85) u104 104),(R u6 Z679 6)⟩,⟨(R u91 Z1427 91),Z5077,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2366,(R Z6316 u99 99),Z2366,Z2366⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7112,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z804,Z4272,(R Z7745 u104 104),Z804⟩,⟨(R u91 Z1584 91),(R Z5215 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2477,(R Z6461 u104 104),Z2477,Z2477⟩,⟨Z3211,(R (R Z7322 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z7442,(R u1 Z104 1)⟩,⟨Z1031,(R (R Z4757 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 Z1890 101),Z5688,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2690 120),Z6698,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u74 Z509 74),Z3696,Z7552,(R u74 Z509 74)⟩,⟨Z1329,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1329,Z1329⟩,⟨(R (R Z2217 u99 99) u108 108),(R (R Z6117 u21 21) u85 85),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u120 (R Z2911 u104 104) 120),Z6872,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z713,(R (R Z3982 u8 8) u72 72),(R Z7643 u99 99),Z713⟩,⟨Z1501,(R Z5100 u22 22),Z1501,Z1501⟩,⟨Z2388,(R Z6366 u99 99),Z2388,Z2388⟩,⟨(R u57 Z3110 57),Z7135,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4366 u22 22),(R Z7784 u99 99),(R u65 Z859 65)⟩,⟨Z1621,Z5350,Z1621,Z1621⟩,⟨Z2547,Z6525,Z2547,Z2547⟩,⟨Z3263,Z7341,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z181,Z3545,(R Z7467 u104 104),Z181⟩,⟨(R (R Z1146 u70 70) u85 85),(R (R Z4777 u8 8) u72 72),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1939 101),(R Z5780 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2753,Z6787,Z2753,Z2753⟩⟩,⟨⟨Z560,Z3776,(R (R Z7572 u21 21) u85 85),Z560⟩,⟨(R u91 Z1378 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z6237,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),Z7071,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z754,(R (R Z4014 u8 8) u72 72),(R Z7665 u104 104),Z754⟩,⟨Z1531,Z5146,Z1531,Z1531⟩,⟨Z2424,(R (R Z6405 u21 21) u85 85),Z2424,Z2424⟩,⟨Z3158,Z7159,Z3158,Z3158⟩⟩,⟨⟨Z920,(R Z4516 u36 36),(R Z7808 u104 104),Z920⟩,⟨Z1645,(R Z5379 u36 36),Z1645,Z1645⟩,⟨Z2581,(R Z6577 u99 99),Z2581,Z2581⟩,⟨(R u120 Z3292 120),(R Z7364 u99 99),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3299 120),(R Z7372 u104 104),(R u1 Z6 1)⟩,⟨Z929,Z4546,(R Z7813 u104 104),Z929⟩,⟨Z1651,Z5401,Z1651,Z1651⟩,⟨Z2586,(R Z6582 u99 99),Z2586,Z2586⟩⟩,⟨⟨Z191,Z3564,Z7478,Z191⟩,⟨Z1157,(R (R Z4787 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u37 Z1961 37),Z5805,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6794,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u44 Z585 44),Z3789,(R (R Z7577 u21 21) u85 85),(R u44 Z585 44)⟩,⟨(R u91 Z1383 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2304 101),Z6245,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),Z7079,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z760,(R (R Z4024 u8 8) u72 72),Z7678,Z760⟩,⟨Z1536,Z5159,Z1536,Z1536⟩,⟨Z2432,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2432,Z2432⟩,⟨Z3175,Z7165,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3322,(R Z7402 u99 99),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z4652,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5463 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2627,(R Z6610 u104 104),Z2627,Z2627⟩⟩,⟨⟨(R Z348 u72 72),Z3613,(R (R Z7500 u21 21) u85 85),(R Z348 u72 72)⟩,⟨Z1199,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1199,Z1199⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z5977 u21 21) u85 85),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2829 u56 56),(R (R Z6814 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z642 u5 5),Z3830,(R (R Z7595 u21 21) u85 85),(R Z642 u5 5)⟩,⟨(R u27 Z1400 27),Z5026,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2345,Z6285,Z2345,Z2345⟩,⟨(R u121 Z2979 121),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z783,(R Z4150 u36 36),Z7723,Z783⟩,⟨Z1553,Z5180,Z1553,Z1553⟩,⟨(R u44 Z2448 44),(R (R Z6438 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3200,Z7308,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,(R (R Z7422 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z1014,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1014,Z1014⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5493 u22 22),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2676,(R Z6628 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u74 Z495 74),Z3649,(R Z7533 u99 99),(R u74 Z495 74)⟩,⟨Z1254,(R (R Z4840 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2160,Z6014,Z2160,Z2160⟩,⟨(R u120 Z2890 120),(R Z6853 u99 99),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z687,Z3881,(R (R Z7619 u21 21) u85 85),Z687⟩,⟨Z1470,Z5083,Z1470,Z1470⟩,⟨Z2371,Z6328,Z2371,Z2371⟩,⟨(R u44 Z3069 44),Z7118,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z813,Z4288,Z7756,Z813⟩,⟨(R u91 Z1592 91),(R Z5316 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6472,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3236,(R (R Z7328 u21 21) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3475,(R (R Z7453 u99 99) u104 104),(R u65 Z126 65)⟩,⟨Z1037,(R (R Z4762 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1895 101),Z5735,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2700,Z6743,Z2700,Z2700⟩⟩,⟨⟨(R u27 Z524 27),Z3745,Z7558,(R u27 Z524 27)⟩,⟨(R u74 Z1347 74),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2226 44),Z6132,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2931 121),Z7056,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z728,(R (R (R Z3992 u8 8) u22 22) u72 72),Z7649,Z728⟩,⟨Z1510,Z5116,Z1510,Z1510⟩,⟨Z2403,(R Z6372 u104 104),Z2403,Z2403⟩,⟨(R u57 Z3123 57),(R Z7141 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z898,Z4416,(R Z7789 u99 99),Z898⟩,⟨Z1628,Z5360,Z1628,Z1628⟩,⟨Z2560,(R Z6538 u104 104),Z2560,Z2560⟩,⟨Z3270,Z7349,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3303,(R Z7376 u104 104),(R u1 Z11 1)⟩,⟨Z933,(R Z4564 u36 36),(R Z7817 u104 104),Z933⟩,⟨Z1655,(R Z5431 u22 22),Z1655,Z1655⟩,⟨Z2590,(R Z6590 u99 99),Z2590,Z2590⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3572,Z7482,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1170 u21 21),(R (R Z4796 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1971 37),Z5845,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2791 120),(R Z6798 u104 104),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u74 Z602 74),Z3809,(R (R Z7582 u21 21) u85 85),(R u74 Z602 74)⟩,⟨(R u91 Z1388 91),(R Z4906 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),Z6254,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),Z7085,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z765,(R (R Z4032 u8 8) u72 72),Z7693,Z765⟩,⟨Z1540,Z5164,Z1540,Z1540⟩,⟨(R u44 Z2436 44),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3180,Z7172,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,Z7408,(R u65 Z31 65)⟩,⟨Z985,Z4668,Z985,Z985⟩,⟨Z1755,(R (R Z5467 u22 22) u36 36),Z1755,Z1755⟩,⟨(R Z2644 u99 99),(R Z6614 u104 104),(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨Z406,Z3619,Z7506,Z406⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z4818 u8 8) u72 72),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u121 Z2096 121),Z5986,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2836 120),Z6819,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z668,Z3854,(R (R (R Z7600 u21 21) u85 85) u99 99),Z668⟩,⟨(R u27 Z1404 27),(R Z5058 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2353 u38 38),(R (R Z6298 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2998,(R (R Z7104 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z793,(R Z4216 u36 36),(R Z7737 u99 99),Z793⟩,⟨(R u27 Z1560 27),Z5191,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2452 44),(R (R Z6444 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3204,(R Z7312 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3441,Z7430,(R u65 Z71 65)⟩,⟨Z1021,(R (R Z4744 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5546 u36 36),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u120 Z2680 120),Z6664,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u74 Z499 74),Z3665,(R Z7538 u99 99),(R u74 Z499 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2164 u108 108),Z6026,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u120 Z2898 120),(R Z6858 u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z700,Z3886,(R (R Z7625 u21 21) u85 85),Z700⟩,⟨Z1483,(R Z5090 u22 22),Z1483,Z1483⟩,⟨Z2376,Z6341,Z2376,Z2376⟩,⟨(R Z3099 u108 108),Z7126,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z824 u72 72),Z4307,(R (R Z7771 u99 99) u104 104),(R Z824 u72 72)⟩,⟨Z1603,(R Z5321 u22 22),Z1603,Z1603⟩,⟨(R u121 Z2516 121),Z6496,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,Z7332,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3508,(R Z7459 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨Z1132,(R (R Z4767 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1899 101),(R Z5763 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2722 u21 21),(R Z6770 u99 99),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u91 Z546 91),Z3752,Z7564,(R u91 Z546 91)⟩,⟨(R u74 Z1352 74),(R (R Z4874 u8 8) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2233 44),(R Z6138 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2935 121),(R Z7060 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z742,(R (R Z4000 u8 8) u72 72),(R Z7655 u99 99),Z742⟩,⟨Z1519,Z5129,Z1519,Z1519⟩,⟨Z2411,Z6390,Z2411,Z2411⟩,⟨(R u121 Z3138 121),(R Z7146 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z908 u22 22),Z4468,(R Z7795 u99 99),(R Z908 u22 22)⟩,⟨Z1632,Z5365,Z1632,Z1632⟩,⟨Z2570,Z6556,Z2570,Z2570⟩,⟨Z3277,(R Z7354 u104 104),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z3307 120),Z7386,(R u65 Z19 65)⟩,⟨(R u27 Z941 27),(R Z4580 u36 36),Z7837,(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5445 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2597,(R Z6596 u99 99),Z2597,Z2597⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z3579,(R (R Z7491 u21 21) u85 85),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨Z1183,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z5882,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2795 120),Z6804,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R Z616 u108 108),Z3814,(R (R Z7586 u21 21) u85 85),(R Z616 u108 108)⟩,⟨(R u91 Z1392 91),(R Z4958 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),(R Z6263 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),Z7090,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z772,(R (R Z4044 u8 8) u72 72),(R Z7701 u99 99),Z772⟩,⟨Z1544,Z5170,Z1544,Z1544⟩,⟨(R u44 Z2440 44),(R (R Z6426 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3188,Z7297,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R (R Z7413 u21 21) u85 85),Z35⟩,⟨Z1000,Z4700,Z1000,Z1000⟩,⟨Z1763,(R Z5473 u22 22),Z1763,Z1763⟩,⟨Z2649,(R Z6619 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3635,Z7516,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1232,(R (R Z4823 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2112,(R Z5996 u99 99),Z2112,Z2112⟩,⟨(R u120 Z2840 120),Z6833,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u6 Z673 6),Z3861,(R (R (R Z7604 u21 21) u85 85) u99 99),(R u6 Z673 6)⟩,⟨(R u91 Z1424 91),Z5072,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,Z6308,Z2358,Z2358⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7108,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4252,(R Z7742 u104 104),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),(R Z5211 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,Z6456,Z2464,Z2464⟩,⟨Z3208,Z7319,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,Z7438,(R u1 Z99 1)⟩,⟨Z1028,(R (R (R Z4753 u8 8) u22 22) u72 72),Z1028,Z1028⟩,⟨(R u37 Z1885 37),(R Z5667 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2686 120),Z6688,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u74 Z506 74),Z3691,(R Z7543 u104 104),(R u74 Z506 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4856 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2179 44),Z6112,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z6862 u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z707,(R (R Z3976 u8 8) u72 72),(R (R Z7629 u21 21) u85 85),Z707⟩,⟨(R Z1498 u85 85),(R Z5095 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2380,Z6354,Z2380,Z2380⟩,⟨(R Z3103 u108 108),Z7132,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4330 u22 22) u36 36),(R (R Z7775 u99 99) u104 104),(R Z828 u72 72)⟩,⟨Z1615,Z5341,Z1615,Z1615⟩,⟨(R u121 Z2532 121),Z6510,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3259,Z7337,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z175,Z3538,(R Z7464 u104 104),Z175⟩,⟨(R (R Z1142 u70 70) u85 85),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1904 101),(R Z5773 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2738 101),(R (R Z6780 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3757,(R (R Z7568 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R u27 Z1367 27),(R (R Z4880 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u44 Z2242 44),Z6154,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2939 121),Z7067,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z751,(R (R Z4008 u8 8) u72 72),(R Z7662 u104 104),Z751⟩,⟨(R Z1525 u22 22),Z5140,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2417,Z6398,Z2417,Z2417⟩,⟨(R u121 Z3149 121),(R Z7150 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z914,Z4508,(R Z7805 u104 104),Z914⟩,⟨Z1640,Z5372,Z1640,Z1640⟩,⟨Z2577,(R (R Z6570 u99 99) u104 104),Z2577,Z2577⟩,⟨(R Z3286 u56 56),Z7359,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3313,(R (R Z7398 u21 21) u85 85),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4616,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5457 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2613,(R Z6606 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3595,(R (R Z7496 u21 21) u85 85),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),(R (R (R Z4805 u8 8) u22 22) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5965,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2819,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2819,Z2819⟩⟩,⟨⟨Z622,Z3820,(R (R Z7591 u21 21) u85 85),Z622⟩,⟨(R u27 Z1396 27),(R Z5014 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2333,Z6272,Z2333,Z2333⟩,⟨(R u121 Z2975 121),Z7094,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,Z4114,Z7718,Z776⟩,⟨Z1549,Z5175,Z1549,Z1549⟩,⟨Z2444,(R (R Z6432 u21 21) u85 85),Z2444,Z2444⟩,⟨Z3196,Z7303,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3378,(R (R Z7418 u21 21) u85 85),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1005,Z4726,Z1005,Z1005⟩,⟨(R Z1789 u36 36),(R Z5481 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6624 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u74 Z486 74),Z3642,Z7526,(R u74 Z486 74)⟩,⟨(R u120 Z1240 120),(R (R Z4831 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u44 Z2131 44),(R Z6000 u104 104),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2858,(R (R Z6848 u99 99) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u6 Z680 6),Z3874,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u6 Z680 6)⟩,⟨(R u91 Z1428 91),(R Z5078 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R Z6317 u104 104),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7113,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z806,(R Z4274 u36 36),(R Z7746 u104 104),Z806⟩,⟨(R u91 Z1585 91),(R Z5221 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6462 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3219,(R (R (R Z7323 u21 21) u85 85) u99 99),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3469,(R Z7445 u104 104),(R u65 Z115 65)⟩,⟨Z1032,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1891 101),(R Z5709 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2691 120),Z6733,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u74 Z510 74),Z3726,Z7554,(R u74 Z510 74)⟩,⟨(R Z1330 u10 10),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2219 u108 108),(R (R Z6118 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2918 57),Z6873,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z3984 u8 8) u72 72),(R Z7644 u104 104),(R u74 Z716 74)⟩,⟨Z1503,Z5106,Z1503,Z1503⟩,⟨Z2389,(R Z6368 u99 99),Z2389,Z2389⟩,⟨(R u57 Z3111 57),Z7136,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4368 u22 22),(R Z7785 u99 99),(R u65 Z866 65)⟩,⟨Z1622,Z5351,Z1622,Z1622⟩,⟨Z2553,Z6526,Z2553,Z2553⟩,⟨Z3264,Z7343,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z187,Z3546,Z7474,Z187⟩,⟨(R Z1147 u70 70),(R (R Z4781 u8 8) u72 72),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R Z1957 u70 70) u104 104),Z5789,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6788,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3783,(R (R Z7573 u21 21) u85 85),Z565⟩,⟨(R u91 Z1379 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2284 37),Z6238,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2943 121),(R Z7073 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z755,(R (R Z4016 u8 8) u72 72),Z7673,Z755⟩,⟨Z1532,(R Z5150 u36 36),Z1532,Z1532⟩,⟨Z2427,(R (R Z6406 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3167,Z7160,Z3167,Z3167⟩⟩,⟨⟨Z921,Z4526,(R Z7809 u104 104),Z921⟩,⟨Z1646,Z5382,Z1646,Z1646⟩,⟨Z2582,(R Z6578 u99 99),Z2582,Z2582⟩,⟨Z3294,(R Z7365 u99 99),Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3300,(R Z7373 u104 104),(R u1 Z7 1)⟩,⟨Z930,Z4550,(R Z7814 u104 104),Z930⟩,⟨Z1652,Z5415,Z1652,Z1652⟩,⟨Z2587,(R Z6584 u99 99),Z2587,Z2587⟩⟩,⟨⟨(R Z192 u72 72),Z3566,Z7479,(R Z192 u72 72)⟩,⟨Z1158,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1962 37),Z5818,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2781 120),Z6795,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u74 Z592 74),Z3792,(R (R Z7578 u21 21) u85 85),(R u74 Z592 74)⟩,⟨(R u91 Z1384 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),Z6249,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),Z7080,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z761,(R (R Z4026 u8 8) u72 72),Z7680,Z761⟩,⟨Z1537,Z5160,Z1537,Z1537⟩,⟨Z2433,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2433,Z2433⟩,⟨Z3177,Z7167,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3326,(R Z7403 u104 104),(R u65 Z28 65)⟩,⟨(R u91 Z979 91),Z4662,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1749,(R (R Z5464 u22 22) u36 36),Z1749,Z1749⟩,⟨Z2633,(R Z6611 u104 104),Z2633,Z2633⟩⟩,⟨⟨(R Z349 u72 72),Z3614,Z7502,(R Z349 u72 72)⟩,⟨(R Z1200 u85 85),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z5978 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),(R (R Z6815 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z643 u5 5),Z3833,(R (R Z7596 u21 21) u85 85),(R Z643 u5 5)⟩,⟨(R u27 Z1401 27),Z5029,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2348,Z6289,Z2348,Z2348⟩,⟨(R u121 Z2980 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z784,(R Z4152 u36 36),(R (R Z7733 u99 99) u104 104),Z784⟩,⟨(R u27 Z1554 27),Z5181,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2449,(R (R Z6440 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3201,Z7309,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3386,(R Z7425 u99 99),(R u65 Z65 65)⟩,⟨Z1016,(R (R Z4737 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5494 u22 22),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2677,Z6654,Z2677,Z2677⟩⟩,⟨⟨(R u74 Z496 74),Z3651,(R Z7534 u99 99),(R u74 Z496 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4842 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2161 74),Z6016,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u120 Z2892 120),(R Z6854 u99 99),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u6 Z691 6),Z3882,(R (R Z7620 u21 21) u85 85),(R u6 Z691 6)⟩,⟨(R Z1473 u21 21),Z5085,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2373,Z6329,Z2373,Z2373⟩,⟨(R u44 Z3072 44),(R Z7119 u99 99),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z815,Z4302,Z7759,Z815⟩,⟨(R u91 Z1596 91),(R (R Z5317 u22 22) u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6473,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3239,(R (R Z7329 u21 21) u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3489,(R Z7455 u99 99),(R Z139 u99 99)⟩,⟨Z1038,(R (R Z4763 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u101 Z1896 101),Z5736,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2703 37),Z6764,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3746,Z7559,(R u27 Z531 27)⟩,⟨Z1348,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1348,Z1348⟩,⟨(R u44 Z2227 44),(R Z6134 u99 99),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2932 121),Z7057,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z733,(R (R Z3994 u8 8) u72 72),Z7650,Z733⟩,⟨Z1512,Z5119,Z1512,Z1512⟩,⟨Z2404,Z6377,Z2404,Z2404⟩,⟨(R u121 Z3132 121),(R Z7142 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z904 u22 22),(R Z4432 u36 36),(R Z7790 u99 99),(R Z904 u22 22)⟩,⟨Z1629,Z5361,Z1629,Z1629⟩,⟨Z2563,(R Z6539 u104 104),Z2563,Z2563⟩,⟨Z3271,Z7350,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3304 120),Z7383,(R u1 Z15 1)⟩,⟨Z934,(R Z4568 u36 36),Z7833,Z934⟩,⟨Z1656,(R Z5432 u22 22),Z1656,Z1656⟩,⟨Z2591,(R Z6593 u99 99),Z2591,Z2591⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3574,Z7483,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1174 u21 21),(R (R Z4797 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1972 37),Z5850,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2792 120),Z6800,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u74 Z603 74),Z3810,(R (R Z7583 u21 21) u85 85),(R u74 Z603 74)⟩,⟨(R u91 Z1389 91),Z4910,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R Z6258 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),(R Z7086 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z768,(R (R Z4038 u8 8) u72 72),Z7695,Z768⟩,⟨Z1541,Z5165,Z1541,Z1541⟩,⟨Z2437,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2437,Z2437⟩,⟨Z3181,Z7293,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,Z7409,(R u65 Z32 65)⟩,⟨Z989,Z4670,Z989,Z989⟩,⟨Z1760,(R (R Z5468 u22 22) u36 36),Z1760,Z1760⟩,⟨(R Z2645 u99 99),(R Z6616 u104 104),(R Z2645 u99 99),(R Z2645 u99 99)⟩⟩,⟨⟨(R u1 Z417 1),Z3620,Z7507,(R u1 Z417 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z4819 u8 8) u72 72),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u121 Z2102 121),Z5990,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2837 120),(R Z6821 u104 104),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z669,Z3858,(R (R (R Z7601 u21 21) u85 85) u99 99),Z669⟩,⟨(R u91 Z1421 91),Z5064,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2354 u38 38),(R (R Z6300 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2999,(R (R Z7105 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z796,Z4242,(R Z7738 u99 99),Z796⟩,⟨(R u27 Z1564 27),Z5192,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2453 44),(R (R Z6445 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3205,Z7314,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3443,Z7431,Z88⟩,⟨Z1025,(R (R Z4746 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u37 Z1878 37),Z5587,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2681,Z6670,Z2681,Z2681⟩⟩,⟨⟨(R u74 Z500 74),Z3670,(R Z7540 u104 104),(R u74 Z500 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4850 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z6028,Z2170,Z2170⟩,⟨(R u120 Z2900 120),(R Z6859 u104 104),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z701,Z3890,(R (R Z7626 u21 21) u85 85),Z701⟩,⟨(R Z1494 u85 85),(R Z5091 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2377,Z6345,Z2377,Z2377⟩,⟨Z3100,(R Z7128 u99 99),Z3100,Z3100⟩⟩,⟨⟨(R Z825 u72 72),Z4308,(R (R Z7772 u99 99) u104 104),(R Z825 u72 72)⟩,⟨Z1606,(R Z5322 u22 22),Z1606,Z1606⟩,⟨(R u121 Z2519 121),(R Z6497 u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3251,Z7333,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3509,(R Z7460 u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨Z1134,(R (R Z4768 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1901 101),(R Z5765 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),(R Z6771 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3753,Z7565,(R u91 Z548 91)⟩,⟨(R u74 Z1353 74),(R (R Z4875 u8 8) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2235 44),(R Z6140 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2936 121),Z7062,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z747,(R (R Z4002 u8 8) u72 72),(R Z7656 u99 99),Z747⟩,⟨(R Z1521 u22 22),Z5131,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2414,Z6392,Z2414,Z2414⟩,⟨(R u121 Z3142 121),(R Z7147 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z909 u22 22),(R Z4476 u36 36),(R Z7796 u99 99),(R Z909 u22 22)⟩,⟨Z1634,Z5366,Z1634,Z1634⟩,⟨Z2571,Z6562,Z2571,Z2571⟩,⟨Z3280,Z7356,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3308 120),Z7387,(R u65 Z20 65)⟩,⟨(R u27 Z945 27),(R Z4582 u36 36),Z7838,(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5451 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,(R Z6598 u99 99),Z2600,Z2600⟩⟩,⟨⟨Z300,Z3589,(R (R (R Z7492 u21 21) u85 85) u99 99),Z300⟩,⟨Z1184,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1999 101),(R (R Z5902 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2804,(R (R Z6806 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨Z618,Z3816,(R (R Z7587 u21 21) u85 85),Z618⟩,⟨(R u91 Z1393 91),(R Z4963 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2325,(R Z6264 u104 104),Z2325,Z2325⟩,⟨(R u57 Z2956 57),Z7091,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z773,(R (R Z4046 u8 8) u72 72),(R Z7702 u99 99),Z773⟩,⟨Z1545,Z5171,Z1545,Z1545⟩,⟨(R u44 Z2441 44),(R (R Z6428 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3192,(R Z7298 u99 99),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R (R (R Z7414 u21 21) u85 85) u99 99),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,Z4704,Z1001,Z1001⟩,⟨(R Z1786 u36 36),(R Z5476 u22 22),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2651,(R Z6620 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z443 65),Z3637,(R Z7522 u99 99),(R u65 Z443 65)⟩,⟨(R u120 Z1234 120),(R (R Z4826 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2117,(R Z5997 u104 104),Z2117,Z2117⟩,⟨(R u120 Z2841 120),(R Z6839 u99 99),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z674,Z3866,(R (R (R Z7606 u21 21) u85 85) u104 104),Z674⟩,⟨(R u91 Z1425 91),Z5075,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2361,Z6310,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7109 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4267,(R Z7743 u104 104),(R Z802 u8 8)⟩,⟨(R u27 Z1572 27),(R Z5213 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2465,(R Z6458 u99 99),Z2465,Z2465⟩,⟨Z3209,(R (R Z7320 u21 21) u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,Z7440,(R u1 Z100 1)⟩,⟨Z1029,(R (R Z4754 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5675,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2687,Z6694,Z2687,Z2687⟩⟩,⟨⟨(R u74 Z507 74),Z3692,(R Z7544 u104 104),(R u74 Z507 74)⟩,⟨Z1307,(R (R Z4857 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2188,Z6113,Z2188,Z2188⟩,⟨(R u120 (R Z2909 u104 104) 120),Z6869,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z3978 u8 8) u72 72),(R (R Z7630 u21 21) u85 85),(R u74 Z709 74)⟩,⟨(R Z1499 u85 85),(R Z5097 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2381,Z6358,Z2381,Z2381⟩,⟨Z3105,Z7133,Z3105,Z3105⟩⟩,⟨⟨(R Z829 u72 72),(R Z4338 u22 22),(R Z7782 u99 99),(R Z829 u72 72)⟩,⟨Z1617,Z5345,Z1617,Z1617⟩,⟨Z2537,Z6512,Z2537,Z2537⟩,⟨Z3260,Z7338,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z176,Z3539,(R Z7465 u104 104),Z176⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R Z4775 u8 8) u72 72),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1936 101),(R Z5774 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2740 101),Z6781,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3763,(R (R (R Z7569 u21 21) u85 85) u99 99),(R u91 Z557 91)⟩,⟨(R u27 Z1369 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6162,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2940 121),(R (R Z7069 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z752,(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z7663 u104 104),Z752⟩,⟨(R Z1526 u22 22),Z5141,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2418,(R (R Z6401 u21 21) u85 85),Z2418,Z2418⟩,⟨(R u121 Z3150 121),(R Z7151 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z916,Z4512,(R Z7806 u104 104),Z916⟩,⟨Z1641,(R Z5376 u36 36),Z1641,Z1641⟩,⟨Z2579,(R (R Z6571 u99 99) u104 104),Z2579,Z2579⟩,⟨(R Z3289 u56 56),Z7360,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z7399,(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4638,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1712,(R Z5459 u22 22),Z1712,Z1712⟩,⟨Z2616,(R Z6607 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3596,(R (R Z7497 u21 21) u85 85),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),(R (R (R Z4806 u8 8) u22 22) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5966,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2821,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2821,Z2821⟩⟩,⟨⟨Z628,Z3823,(R (R Z7592 u21 21) u85 85),Z628⟩,⟨(R u27 Z1397 27),(R Z5018 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2339,Z6273,Z2339,Z2339⟩,⟨(R u121 Z2976 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,Z4116,Z7719,Z777⟩,⟨Z1550,Z5176,Z1550,Z1550⟩,⟨Z2445,(R (R Z6433 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3197,Z7304,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3380,(R (R Z7419 u21 21) u85 85),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1008,Z4728,Z1008,Z1008⟩,⟨Z1791,(R Z5485 u22 22),Z1791,Z1791⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6625 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u74 Z488 74),Z3644,Z7529,(R u74 Z488 74)⟩,⟨(R u120 Z1242 120),(R (R Z4836 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2148,Z6005,Z2148,Z2148⟩,⟨(R u120 Z2886 120),(R Z6850 u99 99),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z681,Z3875,(R (R (R Z7610 u21 21) u85 85) u104 104),Z681⟩,⟨(R u91 Z1429 91),Z5079,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,(R Z6318 u104 104),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7114,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z807,(R Z4276 u36 36),(R Z7747 u104 104),Z807⟩,⟨(R u91 Z1586 91),Z5282,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6464 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3232,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3470,Z7447,(R u65 Z116 65)⟩,⟨Z1034,(R (R Z4759 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1892 101),(R Z5710 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2692 120),Z6734,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u74 Z511 74),Z3729,Z7555,(R u74 Z511 74)⟩,⟨(R Z1331 u10 10),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6124,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 Z2925 57),Z6878,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z3986 u8 8) u72 72),Z7646,(R Z721 u70 70)⟩,⟨Z1504,Z5108,Z1504,Z1504⟩,⟨Z2392,(R Z6369 u104 104),Z2392,Z2392⟩,⟨(R u57 Z3112 57),(R (R Z7137 u99 99) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z872 65),Z4380,(R Z7786 u99 99),(R u65 Z872 65)⟩,⟨Z1623,Z5352,Z1623,Z1623⟩,⟨Z2554,(R Z6534 u99 99),Z2554,Z2554⟩,⟨Z3265,(R Z7344 u99 99),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3550,Z7475,(R Z188 u72 72)⟩,⟨Z1148,(R (R Z4782 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1958,Z5793,Z1958,Z1958⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6789,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u44 Z574 44),Z3784,(R (R Z7574 u21 21) u85 85),(R u44 Z574 44)⟩,⟨(R u91 Z1380 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),(R (R Z6241 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2944 121),(R Z7074 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z757,(R (R Z4018 u8 8) u72 72),Z7674,Z757⟩,⟨Z1533,(R Z5151 u36 36),Z1533,Z1533⟩,⟨Z2429,(R (R Z6408 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3172,Z7161,Z3172,Z3172⟩⟩,⟨⟨Z924,Z4528,(R Z7810 u104 104),Z924⟩,⟨Z1647,Z5383,Z1647,Z1647⟩,⟨Z2583,(R Z6579 u99 99),Z2583,Z2583⟩,⟨(R u120 Z3295 120),(R Z7367 u99 99),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36906 ok36906)
