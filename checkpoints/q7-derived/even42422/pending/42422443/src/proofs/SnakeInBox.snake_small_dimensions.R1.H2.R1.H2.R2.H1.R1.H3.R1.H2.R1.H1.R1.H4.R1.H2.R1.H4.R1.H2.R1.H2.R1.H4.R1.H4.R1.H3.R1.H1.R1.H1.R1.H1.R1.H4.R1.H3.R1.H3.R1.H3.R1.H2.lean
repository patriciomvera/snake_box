import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s15867 : Store4 := (node (node (node (node (node (lf 90117) (lf 663623) (lf 3326229) (lf 891789696731217932)) (node (lf 1253401) (lf 191323345518685) (lf 3219847) (lf 999880488385232916)) (node (lf 123708011454621) (lf 1974441) (lf 139649520730238) (lf 9445624766435030515744)) (node (lf 3825639465) (lf 16980598971) (lf 936836691409895456) (lf 936845486764720176))) (node (node (lf 106507) (lf 7583965263) (lf 3260715) (lf 7674692288364302270476)) (node (lf 88521223397517) (lf 140202833862871) (lf 105564660170816) (lf 8781442897289941483546)) (node (lf 10994736874783047434250) (lf 110620845065368920025317422) (lf 864790096044884020) (lf 120952453414948)) (node (lf 855787295844221082) (lf 2089087) (lf 936852088599216188) (lf 8117504244514963456060))) (node (node (lf 1425566) (lf 14765670548) (lf 3260747) (lf 8781641047976964751372)) (node (lf 6936696433977169445004) (lf 6510321745) (lf 1135012668878323776) (lf 8781641055673546145818)) (node (lf 1071961176731410598) (lf 62129856946225) (lf 1144052855360962684) (lf 122053039210532)) (node (lf 9298023808194401697948) (lf 70927023808577) (lf 999913478498795600) (lf 8781587036667273412678))) (node (node (lf 14161240211) (lf 1794139) (lf 3424615) (lf 7305703368091958116372)) (node (lf 14966841503) (lf 141302345474257) (lf 1116987275789402136) (lf 7674638256163890004000)) (node (lf 33538661720085) (lf 8389599349) (lf 9298240000213807661152) (lf 999920069864292394)) (node (lf 106115691421857) (lf 141303419248833) (lf 135804585082974) (lf 999913473734066256)))) (node (node (node (lf 286739) (lf 647179) (lf 3293467) (lf 936825693676060684)) (node (lf 12416393365) (lf 16980386013) (lf 3383707) (lf 6493974574551758274586)) (node (lf 11946737827) (lf 7449976939) (lf 864793393506025530) (lf 8781587015776552484896)) (node (lf 8120639529) (lf 70926889607277) (lf 135803645329444) (lf 8781641067768174051376))) (node (node (lf 147335430619140) (lf 132506252353681) (lf 3178801) (lf 7674737324360576057356)) (node (lf 121506572230805) (lf 1144037465621479582) (lf 136350985748600) (lf 7674737332057157451802)) (node (lf 12617908397) (lf 140203907735787) (lf 1008911881190768704) (lf 1071953475719790628)) (node (lf 1126004372998078618) (lf 115457138711701987074490430) (lf 103366106382396) (lf 9445669817824467091516))) (node (node (lf 1319057) (lf 122609976533143) (lf 3211601) (lf 9445732841830971326476)) (node (lf 8117414157133615890572) (lf 53332555735073) (lf 1117024658647875696) (lf 1071941381092376602)) (node (lf 62126769446953) (lf 70926084186193) (lf 8855446067257749012544) (lf 1071953475719790634)) (node (lf 8523341855) (lf 70926889590849) (lf 114357196128336) (lf 8781641079862801956934))) (node (node (lf 1243022085866012676) (lf 14967087323) (lf 3309933) (lf 8191201126827155750932)) (node (lf 53330676293657) (lf 1153045214564942032) (lf 8855401009271242670104) (lf 8781442900588476366880)) (node (lf 93696104730989123072213014) (lf 1040503) (lf 9372081032898448162936) (lf 7674692308155511570480)) (node (lf 141300197695649) (lf 9482770504547611443392) (lf 7674512144379207122956) (lf 1153035862406955088)))) (node (node (node (lf 1409392645) (lf 1917146) (lf 3211553) (lf 6936768482219049484300)) (node (lf 10404368998033136959498) (lf 1135030266232520860) (lf 3309953) (lf 720660610022637594)) (node (lf 11745435815) (lf 16846282987) (lf 1035933477881299008) (lf 8781641058972081029152)) (node (lf 12953526441) (lf 68726792364093) (lf 1112492473865175088) (lf 1153018270220910640))) (node (node (lf 95118293082253) (lf 131956429430928) (lf 3178813) (lf 8781541968785162420236)) (node (lf 88521223348365) (lf 53332690051153) (lf 1135006071808557108) (lf 8781541976481743814682)) (node (lf 1433647) (lf 140203773485231) (lf 1144019870012129344) (lf 990900775847247908)) (node (lf 68723570860085) (lf 140204578824415) (lf 1112511167039520838) (lf 999902478617788476))) (node (node (lf 10805715085) (lf 1108007568553853078) (lf 3195229) (lf 7674566191972782178324)) (node (lf 10805829787) (lf 8657838113) (lf 1144050654458658936) (lf 891800691847544864)) (node (lf 1369155863667154984) (lf 17248952559) (lf 9298239982621621616704) (lf 990900775847247914)) (node (lf 12819325087) (lf 116061638510497148122693696) (lf 1153035862406725683) (lf 9445732873716808532038))) (node (node (lf 10537345173) (lf 14967070931) (lf 3285391) (lf 891794097328144404)) (node (lf 1297089473536073758) (lf 1153045214430625952) (lf 98967590502452) (lf 8191201133424225517600)) (node (lf 1515671) (lf 2023639) (lf 1112503466565697548) (lf 7674737344151785357360)) (node (lf 9445602263833815416992) (lf 3195149) (lf 6493974566855176880140) (lf 9445732885811436437596)))) (node (node (node (lf 11275534480) (lf 6375989319) (lf 3227941) (lf 8191147079233580695564)) (node (lf 981871590655615122) (lf 105784551419033653416149022) (lf 864774701003046936) (lf 936833390257455130)) (node (lf 1384489) (lf 1639378441600868458) (lf 1117024659453182064) (lf 9445732852826087604256)) (node (lf 16711622809) (lf 141304224522429) (lf 1153057306105086000) (lf 8191246184813662093372))) (node (node (lf 11678236816) (lf 1810643) (lf 3408201) (lf 936825695555420172)) (node (lf 121508719763613) (lf 6510338081) (lf 1135009370343440442) (lf 936833392136814618)) (node (lf 11142328850567594852390) (lf 1144046262788341934) (lf 1135030262943416416) (lf 999913472794427428)) (node (lf 103916399599773) (lf 70927023841393) (lf 1153057307581481030) (lf 9445804925813288452156))) (node (node (lf 1204243) (lf 8120885273) (lf 3162463) (lf 936830091722522644)) (node (lf 10671579287) (lf 123710025212065) (lf 810742501127651352) (lf 87968178323488)) (node (lf 1532083) (lf 1153054011731607728) (lf 9372081002112122585152) (lf 999913472794427434)) (node (lf 1581121) (lf 141304224686273) (lf 1071977664975962163) (lf 8191345275000580702288))) (node (node (lf 10671562903) (lf 1810525) (lf 3408249) (lf 8191291198819703324692)) (node (lf 106113677910169) (lf 16040911015) (lf 123156846313568) (lf 8117459193125526880288)) (node (lf 2023591) (lf 2056315) (lf 1112477079225761818) (lf 8781541988576371720240)) (node (lf 56630687948871) (lf 3326221) (lf 8191075021639542636556) (lf 1153043558988349534))))) (node (node (node (node (lf 155653) (lf 22012362822) (lf 3162395) (lf 936825693676011532)) (node (lf 2214797333) (lf 15101305051) (lf 3391869) (lf 8781650059574266019860)) (node (lf 123705863905425) (lf 2039977) (lf 837768497206870068) (lf 8117504229121800667168)) (node (lf 8120639541) (lf 17114816699) (lf 1112503467907874848) (lf 8781587024572645507120))) (node (node (lf 221195) (lf 62128917192783) (lf 3309867) (lf 8191201122429109239820)) (node (lf 121506840682651) (lf 123710025162911) (lf 117659288076374) (lf 7305757414586021543962)) (node (lf 10994736881380318601226) (lf 110621361578709332567638062) (lf 963869287847215156) (lf 891809487940616228)) (node (lf 1126004373065261234) (lf 70927023726687) (lf 1112503469786923068) (lf 8191291220809935880252))) (node (node (lf 1187981) (lf 1761367) (lf 3293515) (lf 9445723834631716569100)) (node (lf 8117288054694580748428) (lf 8657838173) (lf 1144019868133081152) (lf 9445723842328297963546)) (node (lf 1450033) (lf 70926084202577) (lf 8855401024664405458996) (lf 891809487940616234)) (node (lf 9298023808193998979228) (lf 70927023743073) (lf 1112511167710609488) (lf 9445669823322025230406))) (node (node (lf 7748434236364146507923) (lf 6376104027) (lf 3178861) (lf 7674638249566820237332)) (node (lf 8191210140627843104918) (lf 123709890896033) (lf 1135001674298916888) (lf 8117360113933724549152)) (node (lf 103366442524850) (lf 8121131061) (lf 9298276037806919712880) (lf 122053039210538)) (node (lf 141300197744801) (lf 9482770506747171700960) (lf 130849266565171) (lf 8781650092559614853200)))) (node (node (node (lf 548883) (lf 876635) (lf 3326235) (lf 990868890009813004)) (node (lf 12416458905) (lf 15101304989) (lf 3441023) (lf 7305631313796454940698)) (node (lf 1315073083908046852) (lf 8255283307) (lf 1080966175620202554) (lf 9445669802431304302624)) (node (lf 12416622761) (lf 70926889492573) (lf 135802974158890) (lf 999895881548021808))) (node (node (lf 147335430619140) (lf 16107962577) (lf 3211569) (lf 8117459182130410602508)) (node (lf 103914386186381) (lf 1144036915530088606) (lf 138550009004156) (lf 8117459189826991996954)) (node (lf 11812577420) (lf 132507192090799) (lf 1035933478955040832) (lf 936852081955274788)) (node (lf 1548349) (lf 115457101795695841518534718) (lf 135802303381564) (lf 8191345264005464424508))) (node (node (lf 1450129) (lf 1108007568553951430) (lf 3293521) (lf 1071933684510982156)) (node (lf 1302559) (lf 70925010313249) (lf 1135039057157390448) (lf 891800691847495712)) (node (lf 1369129474381430824) (lf 70926084186161) (lf 9298167925027583557696) (lf 891816085010481194)) (node (lf 12953575599) (lf 70926889525345) (lf 135803645558864) (lf 9445723866517553774662))) (node (node (lf 1243022086067363844) (lf 14832853203) (lf 3342701) (lf 846758101054357524)) (node (lf 1297071879269629976) (lf 1013431976714698912) (lf 9150548914451132366872) (lf 9445525687243228184608)) (node (lf 1515699) (lf 2040055) (lf 1112497969007476748) (lf 8117414165925346115632)) (node (lf 7121298999747529801888) (lf 9482761497348356702400) (lf 6493947545257412608012) (lf 9445804936808404729936)))) (node (node (node (lf 2483134469) (lf 5436465223) (lf 3277089) (lf 7305703363693911605260)) (node (lf 10404369013426501148682) (lf 1826911) (lf 123155772080195) (lf 8781370839695903424538)) (node (lf 15503532199) (lf 16779165931) (lf 1080969474155085888) (lf 9445723845626832846880)) (node (lf 12953526425) (lf 114852675792889672658288700) (lf 1112497971423395888) (lf 9445804919216218685488))) (node (node (lf 10470162573) (lf 1761491) (lf 3277117) (lf 9445624755439914237964)) (node (lf 121506840682645) (lf 53332690051105) (lf 864793392700719162) (lf 9445624763136495632410)) (node (lf 26941189349415) (lf 1144046262788374758) (lf 1008923975818674262) (lf 999907975236206628)) (node (lf 68723839311925) (lf 9445881521099733975230) (lf 108863664521286) (lf 8781650081564498575420))) (node (node (lf 11879456909) (lf 794711) (lf 3277149) (lf 8191075026037589147668)) (node (lf 10805829783) (lf 70925010214945) (lf 94568470216728) (lf 936836688792338464)) (node (lf 106114751766697) (lf 16175194321) (lf 9372026958916594040896) (lf 999907975236206634)) (node (lf 17114325179) (lf 116061638501487749844697152) (lf 1153035865829670992) (lf 1071965570348187718))) (node (node (lf 12147957909) (lf 16846151899) (lf 3309935) (lf 8781541973183208931348)) (node (lf 1297089473536073752) (lf 1892455) (lf 102266125385786) (lf 846764698124124192)) (node (lf 2023609) (lf 13872528070710259515448) (lf 1112497969544347668) (lf 8117459201921619902512)) (node (lf 581699) (lf 3244301) (lf 7305631306099873546252) (lf 1071977664976093276)))) (node (node (node (lf 1245328) (lf 7449731143) (lf 3309861) (lf 792710507479302156)) (node (lf 981886983952629915) (lf 105785658228184424664121374) (lf 11544002704) (lf 7305703371390492999706)) (node (lf 1384615) (lf 200119438647402) (lf 864785697058848798) (lf 1071944679627259936)) (node (lf 1531963) (lf 140754468946108) (lf 891816092325429308) (lf 891816087560699964))) (node (node (lf 1294480) (lf 14832787605) (lf 3490121) (lf 8781587004781436207116)) (node (lf 103914386137229) (lf 70925010329681) (lf 1008911879311720512) (lf 8781587012478017601562)) (node (lf 16040468655) (lf 1974385) (lf 1117024660526923888) (lf 114356457701412)) (node (lf 106115557073053) (lf 70927023841345) (lf 990906273405468723) (lf 8117504250012521594950))) (node (node (lf 1812111379) (lf 991329) (lf 3318163) (lf 891794094777778196)) (node (lf 12819095707) (lf 141302345490641) (lf 864785696656195608) (lf 1071944679626719264)) (node (lf 1466531) (lf 2023635) (lf 9150593984532266614870) (lf 114356457701418)) (node (lf 35738221944865) (lf 141304224555201) (lf 1071977665580089436) (lf 990906274479308880))) (node (node (lf 14429659287) (lf 191321466445914) (lf 3449251) (lf 936830093601931284)) (node (lf 123705863954585) (lf 15503777959) (lf 131952939335792) (lf 8191246169420499304480)) (node (lf 2023575) (lf 8523849851) (lf 1112503467505221658) (lf 9445624775231123537968)) (node (lf 1753287) (lf 3195157) (lf 720652913441243148) (lf 9445804944504986124382))))) (node (node (node (node (lf 286725) (lf 745551) (lf 3195163) (lf 1071933684510392332)) (node (lf 10805780631) (lf 123709890977949) (lf 3416479) (lf 720660605190799386)) (node (lf 1335331) (lf 136355549855912) (lf 864790094971142196) (lf 8191291205416773091360)) (node (lf 8120705081) (lf 16846250171) (lf 1112510064977739808) (lf 9445669811227397324848))) (node (node (lf 352267) (lf 7584096337) (lf 3326251) (lf 846753703007846412)) (node (lf 86322065875085) (lf 1144037465621479638) (lf 123156846215264) (lf 7674692296060883664922)) (node (lf 10994736881380117200906) (lf 110621361578709332299202606) (lf 1008908582655885370) (lf 936845484885409828)) (node (lf 9224227824150620029082) (lf 115457138711704186634747998) (lf 999902483382517820) (lf 936852083834486844))) (node (node (lf 10805715085) (lf 6376054855) (lf 3342667) (lf 999876090338721804)) (node (lf 8117414157133615939732) (lf 6510321697) (lf 1080981567977685078) (lf 999883786920116250)) (node (lf 62125695688745) (lf 70926084202545) (lf 9150666023434607001652) (lf 936845484885409834)) (node (lf 8523358271) (lf 70927023743041) (lf 114356457701427) (lf 8191345269503022563398))) (node (node (lf 1243006692703223812) (lf 6241869851) (lf 3195245) (lf 7305757411287486660628)) (node (lf 1318945) (lf 141302345474209) (lf 1144008873553674264) (lf 8191147090228696973344)) (node (lf 101167217918100) (lf 8389566517) (lf 9372063014101892137072) (lf 130849266565162)) (node (lf 106115557171361) (lf 9482770506747171700928) (lf 130849870561388) (lf 9445732879214366670928)))) (node (node (node (lf 548899) (lf 12175328519692063621130) (lf 3490079) (lf 999876089398771724)) (node (lf 828750302635278484) (lf 139103322218653) (lf 3506559) (lf 7674566195271317061658)) (node (lf 1315079680977813508) (lf 7315742763) (lf 1135009371148746810) (lf 8191345248612301635616)) (node (lf 12416622745) (lf 70926889492541) (lf 135803645329450) (lf 8781650074967428808752))) (node (node (lf 17985282058) (lf 15034097808) (lf 3309873) (lf 8191246158425383026700)) (node (lf 121506572230797) (lf 1843297) (lf 837768496401563700) (lf 8191246166121964421146)) (node (lf 103365905588364) (lf 140203907735727) (lf 1080969475228827712) (lf 999902477677985828)) (node (lf 35738222026805) (lf 141304358985967) (lf 936857586157355078) (lf 990895279363031100))) (node (node (lf 1712273) (lf 1108007568553951382) (lf 3342673) (lf 7674539170375017906196)) (node (lf 52229017165851) (lf 8657838161) (lf 1144046256412147824) (lf 936836688792289312)) (node (lf 1369155862660497448) (lf 62129722499121) (lf 9298194946625347829824) (lf 936852081955274794)) (node (lf 12953575583) (lf 70926889525313) (lf 1071971072536854608) (lf 999907976175927366))) (node (node (lf 10268876947) (lf 16846135515) (lf 3162479) (lf 7674737328758622568468)) (node (lf 1297089471455674392) (lf 1153045214564941984) (lf 9150593950447406153752) (lf 7305757417884556427296)) (node (lf 1564857) (lf 2089207) (lf 936847138179645452) (lf 846773494217146416)) (node (lf 9445602264933595545776) (lf 3318163) (lf 7305604284502109274124) (lf 999920070803832924)))) (node (node (node (lf 2483200005) (lf 6376005711) (lf 3293473) (lf 7674638245168773726220)) (node (lf 10404369013426299748362) (lf 69825364353055) (lf 131952938975243) (lf 9445453626350655242266)) (node (lf 11745419427) (lf 68727060930667) (lf 1135012669683630144) (lf 999887085454999584)) (node (lf 16711688377) (lf 141304224768221) (lf 1112503468981616688) (lf 7674737350748855124028))) (node (node (lf 11543904397) (lf 1794259) (lf 3309885) (lf 8117504218126684389388)) (node (lf 103914654638221) (lf 6510338129) (lf 1008908580776837178) (lf 8117504225823265783834)) (node (lf 34637904994347) (lf 1080995317913796782) (lf 1080981569856733270) (lf 108858899480612)) (node (lf 1423205656265465914) (lf 2105473) (lf 135802974470214) (lf 9445732868219250393148))) (node (node (lf 11879587985) (lf 991319) (lf 3293533) (lf 720657311487754260)) (node (lf 12819112095) (lf 123710025212113) (lf 963856092365504536) (lf 990879885126090784)) (node (lf 483379) (lf 141303419363537) (lf 9298276011418640646208) (lf 108858899480618)) (node (lf 12819226783) (lf 141304358904033) (lf 1153035862407045200) (lf 1153030364848816198))) (node (node (lf 1237015) (lf 14967070875) (lf 3252619) (lf 9445624759837960749076)) (node (lf 106113677910173) (lf 13208400242012120989734) (lf 105564660269120) (lf 8781496943784004911136)) (node (lf 1564823) (lf 17249018041) (lf 1112503467102568468) (lf 8191246178216592326704)) (node (lf 5839118407) (lf 3260685) (lf 7674566187574735667212) (lf 9445804943405474496604)))) (node (node (node (lf 1376400) (lf 7449862223) (lf 3162411) (lf 8781442889593360089100)) (node (lf 981886983818403986) (lf 105785658228184424395685918) (lf 105563586428992) (lf 7674638252865355120666)) (node (lf 1450153) (lf 200119438671981) (lf 837765199745728558) (lf 1153009474127888416)) (node (lf 33539064422427) (lf 139104999932092) (lf 891816088298897468) (lf 8781541995173441486908))) (node (node (lf 1425552) (lf 1728661) (lf 3162443) (lf 9445669791436188024844)) (node (lf 121506572181645) (lf 53332689952801) (lf 1080969473349779520) (lf 9445669799132769419290)) (node (lf 16040452263) (lf 70926084202605) (lf 1135039059036438640) (lf 1071971067906097188)) (node (lf 139101174472877) (lf 70927023808625) (lf 990906275217506384) (lf 8191291226307494019142))) (node (node (lf 1812127763) (lf 794649) (lf 3342687) (lf 936830091722571796)) (node (lf 14966579355) (lf 123710025113761) (lf 1008900884732313624) (lf 6936768493214165762080)) (node (lf 1466515) (lf 2056403) (lf 9150666042126304673878) (lf 1071971067906097194)) (node (lf 70922862567473) (lf 141303956250849) (lf 1153042459476590643) (lf 8781641085360360095824))) (node (node (lf 14429642899) (lf 1567320846489067610) (lf 3506553) (lf 8781587009179482718228)) (node (lf 106113677893785) (lf 1974503) (lf 136350985846904) (lf 891800694397911072)) (node (lf 9076653869361316282518) (lf 17114833147) (lf 135800423792672) (lf 8117504237917893689392)) (node (lf 1884359) (lf 3227925) (lf 8781370831999322030092) (lf 1153052355081388140))))) (node (node (node (node (lf 548869) (lf 876623) (lf 3277083) (lf 891789696731267084)) (node (lf 10805780629) (lf 16980353243) (lf 3359103) (lf 720660605593452570)) (node (lf 2885984291) (lf 1925227) (lf 1135006072613863476) (lf 936836690671697952)) (node (lf 3825541145) (lf 2072701) (lf 114361222430756) (lf 8191345257408394657840))) (node (node (lf 1155085) (lf 1513271053890756686) (lf 3440943) (lf 8781496932788888633356)) (node (lf 103914386186389) (lf 1008928926708973726) (lf 131952939237488) (lf 846761399589240858)) (node (lf 103365905588364) (lf 132507192090855) (lf 1080966176693944378) (lf 999895880608120868)) (node (lf 1126004373065261210) (lf 115457138711704186634616894) (lf 1112511166368432188) (lf 8781587031169715273788))) (node (node (lf 14026940557) (lf 122609976631495) (lf 3178833) (lf 8781650055176219508748)) (node (lf 8117414157133615939724) (lf 70925010313297) (lf 1080987065535823968) (lf 9445732849527552720922)) (node (lf 62126769446959) (lf 62129856716849) (lf 9298122889031309770816) (lf 990888681219162154)) (node (lf 4228341807) (lf 70926889590897) (lf 114361222660176) (lf 990900776921169990))) (node (node (lf 1243022086067363858) (lf 6376087579) (lf 3260781) (lf 7674692292762348781588)) (node (lf 53328528793625) (lf 141302345375905) (lf 8265105198911463276568) (lf 792721502595579936)) (node (lf 103366241173652) (lf 991351) (lf 9372081028500401651824) (lf 7305757426680649449520)) (node (lf 141300197728417) (lf 9482770506746634698944) (lf 7305577262904345001996) (lf 1071971067906326608)))) (node (node (node (lf 1327250) (lf 1925339) (lf 3178785) (lf 1071933684510441484)) (node (lf 1269787) (lf 16980353181) (lf 3211649) (lf 8191075029336124031002)) (node (lf 3154452519) (lf 7449960491) (lf 963875883843240000) (lf 990879886200242208)) (node (lf 16711622837) (lf 70926889361469) (lf 846775148047990832) (lf 1071953475720282160))) (node (node (lf 147335430619140) (lf 16107839632) (lf 3424567) (lf 891789699281633292)) (node (lf 121508719730843) (lf 6510338141) (lf 864790094165835828) (lf 891797395863027738)) (node (lf 103365905588364) (lf 140203773485287) (lf 1135012670757371968) (lf 936857579513495588)) (node (lf 68723839311931) (lf 141304358887647) (lf 1112503470458011718) (lf 8781641074365243818044))) (node (node (lf 14027071633) (lf 1108003719927611542) (lf 3178845) (lf 7305631310497920057364)) (node (lf 10551960982613777399830) (lf 6510223393) (lf 1135043455203901560) (lf 1071944679626670112)) (node (lf 1369155863667154990) (lf 70926083956785) (lf 9150666030031676768320) (lf 936857579513495594)) (node (lf 12819325103) (lf 70926621089857) (lf 1112519963803762768) (lf 8781650087062056714310))) (node (node (lf 12147925139) (lf 14832853147) (lf 3211631) (lf 8191246162823429537812)) (node (lf 10625756967207516225560) (lf 1153045214564843680) (lf 94568604467230) (lf 7674692299359418548256)) (node (lf 1515687) (lf 2023655) (lf 936825696293617676) (lf 8781496952580097933360)) (node (lf 9445602264933595480224) (lf 3178765) (lf 7674539165976971395084) (lf 8781650099156684619868)))) (node (node (node (lf 11342651537) (lf 7449747535) (lf 3326241) (lf 8117360102938608271372)) (node (lf 85232590957989897410068490) (lf 105785658228184424664186958) (lf 131952938975299) (lf 936833390257405978)) (node (lf 15503515811) (lf 200118633341034) (lf 1080981568782991446) (lf 8781650066171335786528)) (node (lf 12416524441) (lf 139105067049149) (lf 1153019922709741616) (lf 8117459208518689669180))) (node (node (lf 11745353873) (lf 14430134419) (lf 3350935) (lf 8191291194421656813580)) (node (lf 121506840682637) (lf 8657838175) (lf 1080966174814896186) (lf 8191291202118238208026)) (node (lf 61026184060971) (lf 1144046262788374702) (lf 1080987067414872160) (lf 990906273405468708)) (node (lf 1423205656265465908) (lf 70927023841401) (lf 1153030368271532102) (lf 1071960072790048828))) (node (node (lf 14027071633) (lf 712729) (lf 3342685) (lf 891794094777729044)) (node (lf 14966595743) (lf 141302345490653) (lf 1080949682677350424) (lf 999887084515049504)) (node (lf 1482931) (lf 17248952529) (lf 9372062987713613070400) (lf 990906273405468714)) (node (lf 17114325151) (lf 141304224686305) (lf 1153057308252569680) (lf 9445804931310846591046))) (node (node (lf 10268893331) (lf 16846119067) (lf 3375481) (lf 8117504222524730900500)) (node (lf 123705863954589) (lf 16040911047) (lf 117659288174678) (lf 7674737335355692335136)) (node (lf 1368215) (lf 140754200477880) (lf 806232304564568090) (lf 891809490490933296)) (node (lf 6912860231) (lf 3293453) (lf 8117288045344570212364) (lf 1071978764487721054)))) (node (node (node (lf 1376408) (lf 1712209) (lf 3195179) (lf 7305757406889440149516)) (node (lf 981886983952621714) (lf 123710025195735) (lf 131951865495664) (lf 8117360110635189665818)) (node (lf 1515689) (lf 110621361578709332567834702) (lf 864786797510000686) (lf 114354578341924)) (node (lf 138001394393243) (lf 140754468700348) (lf 1112497972228702268) (lf 9445624781828193304636))) (node (node (lf 11678236816) (lf 1810581) (lf 3195211) (lf 8191345237617185357836)) (node (lf 121508719730829) (lf 70925010329633) (lf 1116998270368809024) (lf 8191345245313766752282)) (node (lf 16040583343) (lf 62129856946257) (lf 1135043457082949752) (lf 1071977664975962148)) (node (lf 9298023808194401697964) (lf 70927023808609) (lf 1112510068198965328) (lf 936857581392625734))) (node (node (lf 10403094675) (lf 991257) (lf 3514795) (lf 6936768486617095995412)) (node (lf 14966579351) (lf 141302345490593) (lf 1080958478770372632) (lf 7305703374689027883040)) (node (lf 1482805) (lf 137455463973042) (lf 9298239994716249522262) (lf 1153035862406725674)) (node (lf 70922862469153) (lf 141303956119745) (lf 1153042459476811868) (lf 9445723872015111913552))) (node (node (lf 14429708439) (lf 191323345494106) (lf 3187075) (lf 9445669795834234535956)) (node (lf 106113677893777) (lf 1892521) (lf 138550009102460) (lf 8781541979780278698016)) (node (lf 1515577) (lf 16980599019) (lf 1112497970349654048) (lf 8191291214212866113584)) (node (lf 15436792007) (lf 3277077) (lf 9445453618654073847820) (lf 15436792007))))))
set_option maxRecDepth 524288 in
private def p15867 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20041ec81430dee21dc37d804708c6119c10e847f08e21bfc2018453115e032c44e868b115607bc38081dd093a1304056839e915708141aa8231055a0b8413e86f8913b0824102889c90d70ab415f88470fa91a8e21584b7829e04c401e43d990020f4c1ec8795008e12dc351886381ba00ea25bc20707b21e6c18c8465090210ac231847f080620041e98795008e1bb40a18209040a12dc3cf81ef03be13040a7839f026210bc01f8665019620ca25bc04706ad0f6640088630196038406e886b03b622ac0ed83d30286081c44483190f7e011c2b18755033a12cc25b84b907b207ba444c1db04120814231846508fe1204201842b0126053c0ce81310e9e011c01e486b90d6218e400886303b60f4c103888906321efc457c047007522264448464915b06743aa486390020f4c37b8877008e119401f8481026210ac0a781dd0e020d5e1ab82db04612006104820710021e6c431861e90030f4c103880103b622bc314862f06321194240842b115a053a457c80103b60f4c1048207005a0fdc22d8469085a0c640a787bf115b04c444bc04d007920061048877100217ca440c43707f111ee065847a8917082401643d387a6032c10a848b01ae03443cc88790d5a118c23f8403041208140498753833a1d4a245c3d30196085410388810f321e6c37680dd01be0c64351846308ca119c23f848108e2100c2088453091500a610482050051122e2cf82170f3a08543cc8209040a024402d866509161e5c449879f05a6077c0784893875e09a416b889f0549220610a820911021bec43c81db08ca11a4240845b08560fdc0a78131007a010c016862c882711c4209488187a6032c06e889303b6220444b88ab840e1abc18c804308ca00f42408131113310ac0a7489783b6081c44b8319008600f409888991153053c20e88a788fe10a244bc1db112d22060ed83d30196082410388810bda218c35748818412081c45283190c5e00b444083f0914b08241028463005211fc2018093033a181a449c3d310d7032c104820510ee21ac231847f083a224c01e8043005217ca451c48108a1142e0ce8750834f1abc0a7813106a20cdc18881a70eaa067428584b70062149a450c40301960824102886b113b2274049489f8476093a44ec19d0da1225e23288818902104423dc2cf01e10f4e10b83d3042a081c23d87990f3e1e6c3ce8319111a119c3cb847108a6122c44586ec8917081444b447b91162202230c46108f6122a44dc371049d22661048207026222443aa488187a621d44404897859209f244ac467101e09f2449c209040e04c43688891833a048a440c88f03b62224103846506322202446c269075e2232447c215042e082410387010df61bfc43683af0df209a4446c2d7055121d6021803a87a7081c1e9831908ca120421588751117012401d4875808204c40a781dd03be1bb21e9c79b03ba222c1e98491808a00ea1e9c79b03ba0f4c10a87cd076a087c0a181ef0dfa0b4c24887c704d221d2445c88111131204215814f110f04c402048818c5e08241f8802c87a71e6c0ee82150f9a0ed40a18209055a12443e382d907a607bc234888108b618bc442c3f70059220e02f827501311246248862f040a09f422a845b085a053c0988043007d1246104820510250f4e156820706321e6c0ee83b5042a21e40a1820905b221dc0f788810c5e00b41fb83f108b61204248841107a6097c079488183ba21f443fc28d0a5e00c4260487d808600ca43dc79f075e1e7243cc20706321f3240fc045103d21de10383190df921d6154854906520d62433c20710cd21ce1b8836d055521c61b8836d054921be36d819d0de921b637e88650be521ae06b80dd0d1520be41c805b105d101e238840690d30ebc154402988c611a423f845b08060fdc014486790be00aa432c39110c70c64400c801005907a6426845483c7078c0f4817c90c305740ad800e90bf200418c485d8116006a42dc45b0859216642b811b02f9215e08f8089003d215600e801b032e0232429c0d301aa05f2428c011005e213e4008316909b116c234432986520842425c07d04990ece1b681d30765212602f800e834305640d0484786aa08c2422c23d06bd210e08387fe90830d5c115483f86ae08c241ec2d905211116222820c90770fe421b844c834307440d0437786d60dda41cc011005520de0c8801e905320a4243483589021192080c10103dd03fe07f81ee9067016c04840298052000c0484831805220be048882d90060fba415c233049d0d161a7834b068a1f9a414c48908ed059e0ab816686fb0df41cd482781da0fc4412c48108210ece1c183b290470be40be416382ae058a0b2c15702c90ffe23883fe904309bc04c456586e201ec119824c8ac705640d041f186ba09020f7c1f102da07ba2a7c54f0ac60eec2b2481f816e00ca40ec0b10065206e0388032885f02f40194427884e11ec217481987e212042154113807600f400e801b00fe07540cb8112902f0094090481588fe1072409c02d04fa20461fa880f88e2114a1f6c3ed0845203622d841a883f120420f47ff80261ffc015c0210055202e18781370241047608e801c90130d0418b4807861a0c5a17bc2f703f9201620e847f07dd0216042817c900711fc201480188d2116c1fb47ff821610661f984750831044e1b7811302f9) (q (ReplayFast.packedGroup 6 0x10543ea4671911e0ab445082090f96105617388d108290fee24083fa8b6f0a5417180a30b6e228442087d48b6f0a5417188a107221f2c42080a28b67013c41f417582ea07aa171c2e30146011c2d9828b006516ce171887701450b8e17185b70f9a08743e9862f0b6616d405188cb04de1abc3808209040a0334417823f0ce11c0646986fc85c7028c14a8209071a1f4415682e305c21c0431988d183b600b444ec3f10902104407880cb034d1f4614a80a30b6e0e3446988d10286076c3e8889c91b3081c05947d1825a23641aa81ef0fa20ae429448d9809a08c244ec38d1082227246bc08311ab0fd420980f291a7013c45b48d18df61c0410e86ff119f0d5411548cb8472229a45cc08300c922ae1a9822a915311d41fe45b781460b542db8877808e08b22dbc0a307a20a541c380a305aa09a414885b701ba08fc06045b7834e028a24fc1590345069e026803a81470a5405181a70f7e21b41c687c3103e0e1c37b81db10ea16dc056826f0522010c24f83e1093916de37b81db0d5216dc359465b88fe103a2dbc0cb006e10bc32d442990ea032c419840308fe10a435841a781460a5410a85b70d56069c41ec0450d5b035c01d46ab8f8a0e443e644158dfa0e4437c41a7852a16dc4508217014622ac06580e101ba1aac37e87c70fa61f540ed82c9075e11ec20a845b085a069a355c3910df21aac0ed86ad0d67010c01e46ad826222a445c45b78146207c2db466f84d220f22dbc0a3042a0a541c385b70df6076c43a80cb0cde1ab4056826f05220ab423d841508b610b4358c151023219d6021801c8cdf076c10a88cb0cde16e6021842e882f10dc20b45b7842e028c14a83870412081445580cb01ba037c2db838d0dfa1abc169847b0822120420288768b6f09a4358882b0e0216dc2dc86b303b6232c33a88cd8476229e3eb8210905709a416b83af054a0dc441547d786220d7a32dc131029e229c32d46b184d21f5c37f86b105ae076c14880bd0ce6232e419840308fe10a4207815101d60464040804300312326056887c915721d4051450b8856107c1e940a3852a028c447886d042a142c1f588aa917304c41e987509157082410388b891430e341c787c690db1efc1c887ba8a170a54051888f0412081443681db09160fdc1f783f108b611fc240842d080610440a781311156010406580dd08f60b24355850b0125223e31783910c5521b6104820710da1be223dc1db01e1028e14a847b07d6028c3df83750c511d4e1e9819d0842101c0494375840e213c24540b388d20c5a051c209042a18b43e6838d0fa20b94051826f0d5a00b41f7847f080602cc11f866e81670824102805b0ea60252051c3870412081414880b3014600b433786ad0022016c1f783f308fe11d420183fd06e90fae06b888a86eb02540d8806883c7078c0be837507d511ee455847b0c521bdc24581db07ee0fc422d8481085a10440a781510262046437b8041019603ac040801e88f7223c23d489f819603c223dc6fd03b611ec317488f852a0e3410b8387111e2284134856b0c6618c416b888d075e0a4406e80df054a227c06048a183b611ee23d848a911f223c2f9848b07de11fc45048c783de231609684f4918308543e648ab8412230431486f70f7a00b40ed83f707e2116c240842d0822053c0988041019622aa460c209042a1bec460862c91871f3c3e0821d0f791f3e10b82150f9d23060ed802d08f70fdc1f8845b090210b4208814f026211ec02048bf86a20cda45ec32d117704b4296437d84d222341be82a891731f3443287c4916f0b8c1164527825a158c29348b5875e0cda458c355115f04b427d48ad858a09f2452c0a10065196e201841d10660f4c32d489d8fa208743eb489186560842433c19303d520060ce83d3036a107423f843087a708241038890852b0f4c14a880110ce1e6a43cc40b063210dc2354867840e081440f87970d470c6425bc46708e2114c13f43d387a6200414a8045040e1a8c06580d701a2219c40e889d10f20c6410e86af0ce21f4c419840308fe10a425b87d5108f0b9c423489d852a200402283d30d46032c06b80d110ce207423284810856227425bc04503ba12da44ec46308fe100c44e821d114a20cc45888ad0d6520ce1048205106522964528675115b0b9c11848a58ce60d5433a489d8fa20b9c11648678412081c10287bf0d520c64231847f0806024c0ce874e90030a541e988010f36187c3ca8867009e00443328889810e006a442c3530461200614a8209040e081435180cb01a2200418c862f0d5e00b41f7847f080621de45680929003082423488a508b622142f646a391160a52247c35507b304b425343d1809e0b7616e822c852b0f4c10383d910021a8c3cc879b0dda1e54023831908ca119c24084710822123c229821d0f3a21dc3cf81df057e0f4414a80f090ef08141aa8231055a0b8413e879690d7011c01946a387a620041ec8207040a21dc0ed889d019622bc02388890d461204232845110f20c6410e86af0fa621ac13e87c7116702b401946a3808e1a8a458c6b106aa1aca444c80107a60f6443b889d019622bc02381db0412081c102888910f20c6410e87d310d603c42088481080a1144048827d00b61f1c2178670915f076c10387bd0f7e0c642328481082222ae15c80f0913b21d4400487787a6) (ReplayFast.packedGroup 6 0x14c40e48369074a033c246845f0819038e0a182130436018404b8041025a04fc0ed80e3018e09d4434810e81c713d427784f903d6039c0c984d2812f082410387dd10ca18ea030c209040e1c1c38188650be9017602e80e305de038c051805d02d20ab403081db012e084c43a80430196037421786b901de19ea04bc0a300ba05a4071814303de01840ed82690436084c1ac88750196037415180970a26143c10881f9064e144204bc2ad042602f41468097071a15442a3821103f20c9c2a640978cfe03bc35e40618426082410382050e0e1c2c1c6831908c611fc201841d00c221d406580dd0d1a025c00481250da50186134819b0da6067434680dd00c1038e051805d02d2084c10c82d70e0a076c2e1821b0fc6050c43a80cb01c60a0c0c340e385ae0f841ef81cd03d605c40c980e304a202b428b84d704b214620c3c2d70b86170415688cd0e0a19e407786b7015a0cac28940ef9066020c201865b01dd05a6156828705ae084c0c381db06ea18e40b4848a86eb084c10d82ad050e0b5c0c381db04d2050c103842b019603741ba838d06321194240841108f510ae0f7804106b204b4448852c86b31fac1ac838d0a260a342a842878432084c38281db085205a61fb83f108b612042168411029e03c40aac1310196010202ec0a302d20172030c0ad013501760aa814303de0864109820700ba1f943f0838d03ba0c64231846708fe11c4201843310ea032c10c821b04261f8c0da806104de1adc4198679017a0a1c28a40618336170c2e08759033a1adc056809d042201843eb405d80ba09a41074427836a024c401843086fb06743ad420f8426086c3f385cb0b8e232a0e3c331042101761348155040e01740c0831908ca1204215850a836f086c10986bb106619f20c0c21b04260e342eb87eb0ba6232a02ec14303de086c10982070e161c241c681dd0632118c232846708fe12042388403085610cc0c080cb01ba1a34109858102a201740a7418184d20aa4194837d0aa105560aa82190426081c3f287e1071a217c21441558436084c134818703b6043c09cc5c50b9218e424583f708b610b40a781310082032c06e80eb0d71043e0ed821b0426081c10780cb01ba0dd41c6831908c61194233846908fe1204238845b080610ac21983f7091605440a7856f0bde0176087821b041208140da81b702aa06040e38091033a017409c43758c7a17542e880eb0d79083e0ed81430436084c1038041055204c4107838d063211942408898841f07bc45e87ea830f081c383870b0bea0e3418c846908b60fdc24541698146086c10c8213041e1f8417187e681d7076c104820509160fdc1f783f108b611fc240842d080610440a781510122024c075810f038e01740ce8187027305a42138138841f028c1078375040e0c6423284810856086410984990a161c1224cc20706321194240842b08c611fc20184990a17076c35844998436084c2c18709111a032c06e80df0d1a224c419865086eb081c107831908d2116c1fb80a306ea10a610c8213091618da1bac0a3040e083c18c846908b60fdc173846308fe100c1098209040a223406580dd091617bc049819d0c110b9e10d8213091618ea107c20f070e028c173821304321c140ed85c30b82086c3f188cb04de1adc3598131029e142c3ac42e78436084c13482e305221c2405e80ad03b619f421486ba841f028c10d82190426083c1ba8636852b0fdc22d88d8841f0b8c31d870903b6122c1fb83f108b612042168411029e04c402080cb01d609740784135875e083a099c19d0eb9028e14a80a30f3604cc09a84990f2e0e2c3cf82e70b65126609a88d3026504d609980a30f360a5409a879707161e7c1ba861f10ee0b6c3cc821d0f3a0eae1aa82bf808e08ba09ac13301461bb40a181350f320eac023842f0cca0afc170879f03de118604181df07cf011c24c887507c701e442a42bf808e08743ce86ed028608c41aa879f03de077c15f84ba8757028c09986ed0c3e0eac15682e10f3e077c11f866511ae20e21d5c0a30dda04cc09a8799043a1e740a183ab0f3e07bc0ef82bf06a615221d5c21d119e1e7209ac2d510ee1bb4104861f005a0fc42408411026a1e7c0ef823f0cca0b4416fc08301e504d616a88408267028c2cd859f0f360a543ca82150f3204cc3cb838b0f3e04d41d582df10ea010c07080df003a216442a43ab826a028c3ca8217042a1e643cd829502661e5c1c5887b0f3e0e1c41e82150f32085c3ce814306a2083a1c4c0dd11050bd623284810891083e1f383e3032a07ac070813f0552083c19b41358146187c1ba879a8267028c3ca82150f32085c3ce8295070e050c1348133103e1bb409a82d70f3e07bc0ef82f50657084419586b285eb010c25e41358dda09a40a1829105c61e7c0f781df05a614a401884ba8267028c3ca82150f3209a410b879d0b3a1e6c14a81430b6e0b5c16c879f0dda07bc1c481df11760844194832b064e04b43a5851f0a5614c4099813505ea11841d545b781461e5410a8799042e1e7417183eb0f3e1e540a186ed03de077c1698415825a14a2171c88d01be20aa051c29505c6228405185b7082a011c38087d505b61aac10e86710fa51c06051829505c616dc20a804711420e443e582db0f8a08743e4867186aa08ba20ac2ad1142082444786710722))) (q (ReplayFast.packedGroup 6 0x21ac050884701ee013c44240f7855a03dc14f803f0fe21afc09881dd071a20043b040f58432086c06788d3009e050c0d3803d01960354068812d03ee0e7c07a832d04b20e340ca80f709fd096610387f10c921b1c1c8835681eb04b429384fb0a7a03d40d7852c83ef013c42341ed87220c620e8c14307b106560a181dd071a14bc2a0853903da0efc0ca853e819f081c10287f711a6033c3f7418782da050205ec819029d00be02e83d1005300bc014805d0146086c10c8143017a076c0e88047030e1fdc0fb83ab05d907de3f6823106aa07bc1cf82d50ff1061e02e81d1008e028c10c821b005200bc05e8143030e0ab414f87ef075607bc1cf81f6830f011c05e814304b207bc1cf81db030e07de0ed81f70fe10966023823106aa09643f741d18146086410d805d005200bc05e81db03a20ab414382850c890a1e15681db053e18fc142c89d091507460518219043600a4017805d1156074212cc2c5053d074610482070fde1fdc4328646817b1c3438b8715053e0ab405e804704620d541618718817b081c10488650bf100be014805d01460b8c10c821b02860b840f78329005e21ac05e80ad051a0a140e887150d02076c19341d1808e08640e8835304b1074638c81d103ba0e3406582a50aa100be10c821b02860b840f78329005e0a1c38a402f8432086c0a182e103de0ca4143802e845308a414288c4805f082410385f90e320e3418c846308d211fc22d804d083a0fdc01e802f0262001409086d686530b8410387170fee1fec0ed838d063211a422d83f70916191c023842f0d060c9e04183e683a3081c329868f0e3220cc1c68878834b05640e881a485c7017405180290432086c45587f705c621dc32342e3840e122c1fb845b08d20c641c688410ff50b561c783588053017401480470286039a14fc207040a0e44030425983b612f20fbc38d0981061e1c884c081d70674077402981d600a40c3805d03ee076c02e80a30286096406e80c71162231a12cc14306fa07bc12c829f045322ec11482a5912200fa12cc14304b108ee06388c483ef050c38781f701ba031c45881ef073e1c740ee838f0a2907de387814306fa07bc1cf871d03ba0e3c1ae40eb8286028c0c380eb05c607bc0ed82691176076c0a1812d04220c9c0fb852a81d703ac065805d05aa00a40c3814301ba037c34882e303de1c740ee88bb04760e1c077819d0db103ae02e82d504d200a40c38143111a0aa40f780eb050f076c15240eb828607bc143871c8053061c02e80a3043600a419480eb06550d66165854a81d7032c0ed814301ba031c45881ef073e14541c683910bbe190c2ee80eb0d850cae0ed814304b20b6c0f7832a853f09d414f80c703ea143a195c1db02860a9212cc37503de096413a80c706a6144a12cc25905510ca602e802903b6061c0a1832b03de0a961a988ba847709a414880c104760ca444d82a486570b544674029830e01740a182070656069c06580dd018e22c40f7839f06b2145418c81dd0d2a00a42ff437d85b60dd61d78355055209d406388ae86bb04b42974359871a0e44389432b830e017416a8269009a08c4448803c850f077412cc12d065214b20c3c05d0146086c0c380cb05de0cac12c871b0fe60374364804703b60a1c077819d0ec9096610d832b02860d640ed887704360a8c16d81ef073e09640fa854686b3032c1048207040a1c4406e83910d260c64231847f080621bc049432b81960d642f1871b0c96179406e832a86b3032c1ac80dd040e081406785db0bb2190407586c086b3032c10385fd0e2203741c8869306af00a418c42ef80ba0b54177432b81d61b22177c04d04590a1e1c783570ff909661c683910fe9061e0d3805d8146061c02e821304320fac3d1418780ba061c0518219042608241038205050e032c06b80d10fc21adc40f87d907220c6412c8462850f0174248818685070f4c3ae418780ba028c10c8213030e032c06b80d10d6e18dc1048205005a0fbc12cc47f0806093e04981f9833a1d620c3c88b00b905a6119835e80bb01740a181398086039e09480348167118c18b4061912a0c6202ec0a3042601743108209005a0fdc22d8060811f09a44654061840e02cc3d2405d814608641098207040a017403087d9019e1f82030c0610146084c047870703b621d406580dd0d72039c087c37d01df0824102842681cf028c109808f00ba018443a80dd0d72032c38381db0fb60e1c1c787e906fa084c10d87e70e0e050c104820501dd023e030805d0146023c43a80dd0196076c1098207040a039c087831908ce11c42198453036a09fc04b410f83b6050c1048205070e0e341c887df0d6a025c077c093080611fc2078351026a0ab407840e78436084c1038205019e1f72071c6bd033a1d7a04bc6b5033a1d5a047c05d0146084c103870307220c64233847108a6028c109805d0e06081413f406180ba028c10c82130412081c03087d90c6e21943f040618146084c02e806103b6086c09c80a304260174030821b040e081404780cb01ba025c067c3910d45025e2de85bb0c6a03ac35a408f8146084c10d805d00c2025c0ed82190286010409f812d01c6023c0f7839f0a5e0e341c887de811f0ed41d7807509ea0f8427d4075818e0324047827500be21cc155809f02b2068c1ae8379049e01d40b881eb0a36) (q (ReplayFast.packedGroup 6 0x30613788ca812f0824102824e812700fc02180758dee1ef4065862909160fc42408411057211ea027c029005e00fc027804304320824103842900820fdc098845b0eb2108c09081070e71013e0218029005e00fc10482070c520104245813107ee1d3c22d84230242041c39740479186086410d87e2807f084c10a834d0f9900be01786ad0052011c0308213009e076c0a181ef005e01d401f8093009e050c0f7886303b609a40a184a1093a04b443f82a90196038a01fc2130436033c02781db028607bc01f8093873e130201fc04f03b603d401f40758052011c0308213039206941348181041d00fe13481c7007d011e014810f00ea081406080cb01ba011c15680eb03b6024c0bf80968127076c104820503a207d40ce8093080611fc20780f083eb1ad41c886b883a31d6c1c8875681d707dc075404780ea043c02380c1019603740a18029067604d41c380eb03b6025c070802f058a12ec0f58193032200620d1c1e90635025e35a809701dd03ae10482050da603ac34681470ea50306017803a808f043c03a8029008e086c3ee87090fce076c1c881a3018221d20dbc11f02f9068e10d87e70fba0e44384820502660b9a087c02f005208241028213069a088c37e87550076032c06e847b0d5e10440ce810e80eb01d40a1802906760b5c09a802f0252028a054c3ed0811028e147849a80eb028c03a802f04361c240ed803b0196037435d80a9043600ec06e86bb0196068c21781b708121acc22d813108460a0a0d1c21b0412081417383f707de116c23f841b0806024c04881b10012000c086873c814701d416b80290676050c023888d026a032c06e8387014501d616b802f0052084c1a68223008e223407080dd0eaa158c357819d096900be024802f0052050c03a80610426086c02780cf03b606940e481ef073e14bc0d180310a2907261c783910fd106963ed834b0fbd068e0f781a301ba08ea0d1c1ef008204fc09684f5018e032413a805f001e027c0ad81a307620bc41544075808601d20bfc0f1036a09f2075c6d301d61a32087c0930902101203ac1d1021e00bc0a1807505460374063812d03ea13da03ac1d1055a043c10981a5075e086c1da802f0526050c020813f025a05fc0e481db00ea13fc1ed84f4839308241028703102617d20bfc143025a0ed414981f703b601d4277850109ea0da40e483a907be07ac24384fd02fe12241b0847706e507de38383910e0507460d283af005e00a419d8143026a074401b833706220e720e8c029005e06940a1833b026a0ebc154827307390696087821b042600bc3ee8043034906d64128450834b086c10987e70722081c0ca82e6821f00bc087886d0f76010c37b82050c52122c099c3f9086e115c456410f844200a2017c049005d03d606580dd01c7038c1a5810e81c71af407180ee819f0d143f5402f808600ba060c0cb01ba1aec054c13301dd00be01480cf042603d402781db028607bc104802f055a03041a58639005a0fdc1f8845b0902108c208847b01e6032c04180410cf604c4096875b09ea0f4c05486b88183076c0a181ef041218f401683f707e2116c2408423082211ec07980cb0106010433f8131025a1d7c27a83d301521af2027c70706961c2a017c14301ea07bc02780cf042600a401787070fd2076c06083c3079604b4297853107620e6a060c1db02861052017c0f5009e033c1098269005208241a5863d0e1600b40ed83f708b610d406081b501c600bc10840f5809e033c10980290676050c16b888d026a032c06e8037070e0e540d2812d01ea07440ed810f821e1ae20e8c21301ea076c0e8848b0bde03ac30441d1840e06561fb845b08d20c6a07ac68d0da6067407781470a39033e02780290286018409682d70052018444680dd01960cec0a18135070e0e540d280a3069a088c3578755033a1492051c6f70d521d3c0ed80ea80c301843df834f0fa901861a5834d0f85013e0148209008e084c10d863b0e1200b41f9847507fa08fc33e873d00220584041806a808f011c3df82170fa5011e1a0834d0f8100a6014805d0146086c10c8207040a03d43d887b3009e011c06787ab00c2211c3da838b0d4501863d587b1008e081c1028195055a0eac03041958de21eac3d8814304620d541cf87b503de0652067c219009e011c0a1886b085e207c33486f110ee0b8408084610f69013e10d82190f66013c02680ce80c31ed41c58060819f1eac3d886230286081c24583f708b611a418c838b091e1ed2027c04f116e033a07bc48107e1033e02782190c46086c3d981430de2122c1f88481082208b415682e10f6a07bc0ef889f0451013e10c821b0f66050c02786f106a608ac17080cf0f6903d602e80f5014600a417780f706a60afa0cac1df05960e2c2a540f7808e0b7410d80470f5e1edc0a186f5045a0b6c0f787b9073e077c1c584c081eb028c02e802905de013407a835303a103d610d82070f6e189c3d7848b07ee116c234831907161ee416d8840819f07bc0ef88ba81830e1c1348291047e0844060802f81ba0aa4198804080530174014804f0146086c10c802f019e234c07a87ed01ee21ac42380a10ff21b140ee838f032a00fc06580ef033a1d8a0cac13110021d8a07bc2190fda013c0a18847073e1fe41c7812d009e12aa07ac2190436033c469804f01ea) (ReplayFast.packedGroup 6 0xca61588327842a089a191c217067e089a084c023061a067408480f1080e0fb404a800905a90c6611382f5062d00de01b84108143028422b42f9808600d212dc46b00260282036c06d001d089611284a482b313cc27881ad09e9055e0ac815704b50976039816480ef01dc007425b8172079c1cc81c084a7094c12e84e704b613aa12ec25f04ba156a129c25304aa095c276418386c6060a170c2e100590bbe184821701dd0bb61a68226853b032c121829c85cf099404842e390720b86408827a85bb099413e40f584c6085407a42db80f2006a110c26504410b5e41d822685ab0c3409242bf84d20842152c0130055081e1038316853f0164410428d84de0272091c26504f5042e083810a812704c409140298052024c143c043050b206c00d415b80460c34222814702b6092c0484115822a036a141c30d01dd09ce43a81d50d6509661868816822707f408981fa8497002440b418383060602118c05b049d04ee06e8874812700a4049804310ea03661f1801a80a7014c08e4029805203640fe823100be003c08bc11701b504161a081a480530364310813b0ed208c439580130056017c0078105047e1e841f7879503e600843a687a50052092c186819b04b109b606a82450a6508c635280d9047e1e8413280930c421cac00986ef00560fd440782c504f5071e184880882771cac0e386210e56004c025803d0056201409d40d98c421cac009823104e6199c310872b0026024c37785a10b4609bc136821107ee0fcc041880d115208e4032835f00b200241c2800f0216027c06d811901b205bc046801e836f046c0db42738cce09cc35241ef84ca093c159880303dd09ce02d86210e56004c04986ef0106019445483f304db20e4310426b843a03ba09ac13508ad04f609e813f02f9037e06f80e102f90966077826104c6027c06e87a2846318843d080930dde00ac1fa880f08260fcc45482c50cce020c13d80ed04c2099406582310d49094602f809c849f03341338090827704c409d87a70e9a093618788168463024c37780c90462199a125c30d024a2014016423b875e0bc2118c09900b222e2115c05b00c908a602c809e84470144019420987fe0fd20fac049012e214c44541638316058a0c7c18f06ed071e083874c81af004c083802b100a0652067c0f70059022e11980ce810b022c04240b184c60822050c8810055024e0498621008a02840e3803a8143024c3108045006607d406b87a301a21a9413380930c42011406587a501421a94011840708120fb43a6830d0212003401e8131102d028605080b10d4a199c110c05b0121083e1c5834b06390836083881684130abc13d41f987160d2c18c41f7803615940fd41f58126124431041ef889e09ea0e3c1ef0f4e035c0e341ef843a035c3d141e38632074e105827c8017200c1328091001603ba0e3c7a30432071a0e8c0491111024e2d085a31116034435280930cce012404380190236047c42941c98706074c24f41c785ee1e520d4c2070349024e06580d70126099c3d141a580422142049c011012504960128124824700940914195804a202a0c0c36706e505fe1b483a6812b008c04a409180460242016c0210059057610987ce82b710dc2124147886e102a09ac437080103d624080f48267117c21d412d890a120a077c47f01dd048623f846c821f11fc22c41098882083207ac43f041903c6221820c81df10f410640eb846e212a071c1590351018e0ae806281b7056c08440d586e2092a067c3710499028e1b882508127008402d883080eb09b4067406188b611ca027c021061a214201fc3a3064500de24083f1005500be1c8827c805300bc01f879504321e8c01b86ad005e00fc01485a10f2a086c3d38037012e168c10c87a3009e038406f80f0809f086410d88750f4e1e9419d834b0f521e8c0a1812d0076037424d80c705ae028c09a404784e209cc1af4037805e00fc3d2802906761e5410d87a706961ea410c87a3075e168c2d080470196038406e80df006e1a9419c82f902fa010c10482050c4220bc42b8666808f010c3a68209040e1884020802d02620fdc22d84230242041c395403f8052084c1a6879a805f00a4017803f008e018410c87e106961f92023c029005e00fc02780470126035410c80db01960344354874f033a01d40a380ee81b7024c01d40d58076032c06886b701c6051c3ac8075841208143a94047809e00bc014803f008e0cec1c3807505ca024c04b80db043216b42d780d481b7025c19d85c10b86035601d80d501a6078a04bc13d0079024e024804f805200bc01f8047009e01d404b82190e0a1f640ed809301d621d406580e30d66036406d82190b86170409e80f182fa047c00e40eb84321c1410281330851024e014802f007e013c04b80750086024a04bc03f00ea081c10287bd0dee1efc3dd82b3034609f203ac86d04321f641c887e0809f03ac065804f005200bc01f804700ea086404b842f0cf203c445986b681e320cc20486b308b604c421183d30eb1025e065809680eb03ac065804f005200bc01f8075085e19b407888b30d5103c641984090d66116c098842307a61d3a075c04f0075038e35b81f901dd033e135835e812708643f08207032a10a2027c02f005200fc023804f0196024c02180978432170c2e0842907de11fc20180970d6e)))) (q (q (ReplayFast.packedGroup 6 0xb1e02180ba82a3076c0a8427d8612213c15241b1836213c2107c2c704fa083a12dc25b038d05f6172817c85af0b5c1524363805620ec17640fb847201d41e8829081131a1434880890d1a03ec0258689038e118c40a8362811315e42bb808886c70d4c34340fb840203ea198c077011903ee34582f70d250016002802a81f303e407d4299806a0a6401940858036007408d808485eb022c2078558853712c40d684b884fb0bd417640b5816a00ca0e6c6e504fa1b8a0e5c1cd039600e213ec2b305621b8211bc391046d055613e876702aa0e6a13ec5910b1e08041b9802882ab013401481550535065e116831504f905560218611019e01340148155042e0bdc3b74155809a00a402486dd02aa1dac19882f7032d0b76161838b05b905560268049005208fc32f86dd0106055414dc2010ecd055616785910b1e07f417982330ede055402941978536014a006c00d04b101e604b801b003a00f403c819681a3010c1cd40b181a2222a050c0a101610bbe17783fe80af0e841b180570f090d8e1b181f707430e842cc859706e50e861d087850dd60b3c3c9878506321e421d0c78504020bdc3bd436384021dea196c083045501b60fe824105f60bfc00f80db00d90c4e045854f065a154a14dc34d067e1dba119c075119507de1f581f681170e841dc407f80fe022a08ec21d0535044e16282e080a7014c01485ab0b520dca052c2c104f5014e2d585a902261bcc052823f0cd608e4167808300a61894008883908160fcc06588a904560194353805904de027c45383130421014e0298138814b105408986f30f5a0b241b1862500a61db408e844911461eb42d585a904f6098413282110d4e07ec119835f04820e140524363805a1eb407b8449023a012c3b6411d882a047410b8362823b044c379841506620d1c1b14113823a0fac089411d882a0a4c0fb405580aa047220ac2010f350d8e17b87b681df07cc0774113822610620fac1f5009221720fbc04903ed0a8e1b182a48227044c31187b1054600a439681a7854a0fdc42681a6832b06540fe411380860a8c2d28113082a1e6220cc7b305ee1e641518415840200a2200c3f707ea2134407840106350a8e2d385a506e5022e151808a881f0cb42a7840d865a103a1dcc3b90a9e0cb420643b9877a0f141dc8554881f0f342b4432d879e0f04196440d877a0edc2a8432d8792159a13bc2b90659017e13b805e8817209c41c4095812a113a05dc0bb006507b6184834103d90aa606e82a883c70b241a683310892228c41a81e2880f0d1c10b8226846f00b41fb83f5109a203c0e9831a80f301e401d403d807a075401d407d846e01f4031419585e60512002c00503291016022881c86030ac41804403895e12cc0d884c08803082c13f42d583620b521f1c01507c50ffe223832287fb033c11343a98a2a06c4284409590060252075c1fb03fa03ac17d831e813b0164007405f80be067c04e426b84d60fba0aac33f0646112c226841700c203b40aa83a887f3002412c43f181ba0102153c27501ba0a9a114c19b019608a21f3c887039d0b4e1698343044d0f7e13a80dd01310976065803a8463037412e414787220a02051c0a30461033641c83df07e9028e066814708b901ee03d80a286c703dc224836287c7058408642db82c20b6c01543df901e02c21edc2c9056217e21e9c217042a191a1e8c39706bd089611284a6879706cc27f43c3832602320b7c17702de02321bec19b06f90dbe1b7836b06090efe057882087670ecc0e043bb86d60db41f441a786120cfc18b4089809a225c04481a6841b0ae4106427d856609f21d4c21707510ec610a87f687530c24190437b83d20c72141c24301960dea128c0250505086e1c8813e829f0d040a740ef8612086c07741e38722078a0a7c137029d02960528250861f0b243c34299817e04a204ec0a70139083612280cc839f0c3410641b584ca04220a0c1cf0281051618783a882172134186880707da20340858145041904fe07981b5050101a6004806881c304fc070804080170cc40058446819b03341338298875702b404dc26f0135097613a825c875304dc190424d8e6e1f741268756874f0dbc1b881fe874b085c10a87ee87372184089424d820e09321c6c26504c61ada193c2bd064d0e26224832887070b5c015425d80be027a090c121088d00fe10e803e81f701e4046400b8046002a04ac2650129015e02b80fa838b0114452417f838a05fa0c6c18d04b903ae1b880ea86fb0c3c092437b84c60a621bac0cb013d0c4e1c283128603098c171422f860208ba1b9c04d034e00f40ea81b686d3033c1984367859e0c8c067c0cf0891012e025811c8633085c19f830906310d8e167822684fb098c13e422d83e6098c10c80ee81ab08cc06a40fb834e08b407d801a84d7098c135435d860200720c4c18903010d661b2839282ff0eec1bd817e86af07040e780e285b71064086409184ca0244416802c82fb0e641484111839e158a044c1d50036007416d80d9011204440be41b7803a0b6c0db415182a220640164197832e05f21aac2b5044d0d4e083819486630b24113432d810603b218fc0db001d0a6e225829b00c2082c18f419d810203ca04ac19d01290cae0538388864b2044016429b8896111c030810f05360a5c0658243008207fc09882f30649) (q (ReplayFast.packedGroup 6 0x98c157802e810f0094186810b01e101ee131811280ef03540b38522802f005c02280170037010c33a82850036046c08f80db0661005e07580b70682005c31d8097002e18a403c8245016e0d0431d85710ada17d415c823305d6060c03d812b0a65005e03c8017016e025c1a0873d0fd6173c2e6801300ee021c33e80cd0fba01d40be8069005101de024801a802f01e405b81190102052400b836f00ee04f6430823280ef046403c80b7002e02040a4807710c20dbc0a88857027a01040ab83111089055e19a81d51045054603c8081029201dc175828b011a00ac0c98199060a09040a8823507d20cbc108407782ee036c03b414986821c2439e818105720a940a488d4802f01ec00b8156823302dc08c807882af0c0c09584a304aa12a208cc861003e04640c0818302ae08ca0c1c01f05d60354181825283030d04384873d00260a941f98181115208fc33e808300ca00243ff418187ea203c1f780210e121f040cb87dc82af1624421858c82a30fbc01087df0f8608b418a840082670914274825f0ab902de05b81f70092006c00e807b060604b62628255099102de05b807901d6035411f811d10c208e413c81510266060c0c08479025a062409781ab02ae18a431e8571048a0e641af85430abe0de41ac4157851600ac1fb884d062e0c7418581570725062612a8534830309540c041838aba09141014151847e0c0c00f8199011a0cc40bb80da826704cc23e8181048a18a40a882b6830315740c1854282a304cc23e8439025a0a2c01583f7109a0c5c18e830b02ae0e4c0d58151025e062429d415786ca0d842a2411d831a060400f40b7816e1c0c03c82eb057209fa05bc079055e0bac13f407980f202dc08e815704020b6c3ba4157816e01e43c5861904021dd417b878d034e1c9a05bc2a3023a01e414e87f910c21784172815700ea089405b829104720e541af4225825e0124112429d8546047440f829c82af055c0be81e7077601d216dc05107350a8e151804502390b0643081fb03e205a2151c079053a19143f682010f9a0bdc3fb8347042e1d0416082d6853b01e408e815d869a07fa08ec079023a1b943c582010eea0bdc139878c823b047411d8079023a010c06880a905d608043e687c5069a0b24263411d80f2047410080eb0ee9047603c811d040203ac3e6411d80f204741a6829d01d608040ae80a90e660a8c316429d90c20bdc10085b10465047603c80eb069a02a410087c50c5a039c0ad836880f31f8414e877f0e7201e43f1811d038d01e62e185c100f107fe02481fe857700b41fb884d038d0a7631b877f0fc21ce401683f70026042c3ac41ff8256129a08ec463102a0d4c3ac403f8746085415d8447007e0474087813105e6010414e81fe84e3001423742438c0e0d4c300403f86860aec10e83a30896111c08e8061021e0bcc01f81ff0416090a134c26904e105a61b8816881870f0406142b781521bda155c7710c260aac3b9429b856e0b343bf41af835e0a6c1e683cf099d0a6e25f83c7098107360e682bd061d075e0eb829b079e0f14268429b89920f0426641af899613241e484bc82e305c41e141ad835a140c28381af0a09075e25e84bf077a130a0d9c403053606bc0d984ac83ab075c0ea8336836313fc0d884f28117022c17a831307520f1c2ab424384860a5a16ac0110cad052e0bf814a812b055434d8661012a1d0a155c7750602198204ac05b012a0292034c161054a0b6c03483f28517004c0088658833b0be41638128800b03dc20f800481eb0ba426340d381ea0e2204bc0b11116012443081f503a2034c04b835b00c60c7a0bfc1190292067400f408f84d221c404740bf817e21f2073c2c901510116022817f01cd053622684170896216c0a6427f825614da139c2cf0631096e025823b80860a62110c1db05bd054e0e5815284270d341dc414d80861acc43a8131019605341d080ec82eb00540ba41a38722068c0a341c3906a201a06cc13704b1033e00a832c80f3010c03c40a9809608042bf886101b202a411986f88153080436f86fd015217cc16080cf02b7081417040cf840202a42f980cf05d9036610086fd015217cc36f86ff04b61b2a054c04b008621d4054842f01b102a60e186b3026221d40658273008600cc09c82c70156022411d827f04ca0a2c0ad864f0d96088405481ce82b707cc109815a851719541108803089e029213fc8610b0a06da11dc8610afa01e20e1c0430476080436f86ff0da2070c14c86f883870d3401981c30516022405586ed072209fa145c6cb06a6108440780a48477080437e41c384ca098c04488630df5062e1ed85f6830b08ec15540df81be0102086c31b05aa04320c0c18b02c901a6454806882ff011405a417582c201a41f1406b85160a240e1406780d6000c03340c386c205d2018c0c5018600c40df4175830a0604414817e82e305c40ba43b9867e18721b6c36b06da0f9216dc01505b50e061a7838082fb02e40be43a9878a0ea2106c219041903e60c980f887530cec20642d3842e0b4a1d0c11901020062138c27104810e061a483430f1d06b61d481ad036614321bdc4f1079613d2052c265014907260e4819084ff0dec13f41d383a607e2154c381073909d637182c10dc1064613a82a881fb03f443341538322054c0f5437384d20a421aac21506a9) (ReplayFast.packedGroup 6 0x184190813100820fc4065802d0be2002c2f54025809600043c4804b01a218740fe802d07ee0fb402587490e52045c0e7800f0262016402083f101960244350400d85fa07f2000c0d100da0d340008205042e0f4c1d281210049000603680d1001a0d34000807501fa1d8436a82bd05ae1c8203ac06d01a20034000834d0fde1c4415e82d7020500061a68369004a0c2407e86d7056200041b140258db601dc38b400d83fa0bcc1a6800d0c82182c05e80ad064500360fe82f3069a0f6c176844b088e0184087800d0612051419080fb0c1900361768447021e112420f834d0c1e191c012830d01a6003403a4121859e0b8208cc0dd07ce042640a80b28207181439f83690d9d01b60fd824700d90036098800c8187139406184e0820303fc319406390c2018a07fc351002d03f61388217068e065207dc13100e9018e03180ea800f050c10f833b069e001a056c121028901fe10b82150f19018e15f823f03fa07ec11c811702d20924007837f070a01fc031403f807e005a049c19b012501fe05683ab06e601fc0fd40f582c21362078c217076102f608c863e807f0b4c1a1803e817700d405d81288173187401f8618816309e410f80b0816b087c19d8349002d02c61648274812f087c19d8381002d025613282e280ef0ca422480f700ed022e0918085826a08aa00cc15301fa0062024c2d70e6a0b5c16a8362805f00bc024835c80d708043154069802201a2029c0bd00590146224841f048500be0fb80b1005e07dc029881f012a01441a780b1009201ac3178735059a131c16b82d9118101ae100805080a70254028834f076a01241f582cd01e9014604a8051012e0d12028c0b100a2207c2e58861012a0ed402980b9016a08fc07d808505b20a240b681e100d6022c0b283b2816b02c43df805100a602e440f85cb10c202541da80fb05b2040c06a87e100d604ca029c0b100a2207c04a8053025e077429683d9076a03fc27d4051816202541da87db01e2014411180b500a60e7c1c781dd0aa204040a840f181621f6c2e58861012a0ed407882c3009202140b681e106ee02540d78387076a131c265812d02120a8417440f1876a014c1c780f082a30b0c2b04109894e06f40eb40b1808a0424058815103ee05220a8c1f7016204240a88095016204241a48201054a03dc224835507d61dd2058c109012a1c9430a80b102aa0bdc13e878282ab0cf417b87828163042404a80b1067a025c3c140b18212185439282a5016204243928615002608fc3318069005202e43b88095076a0fdc1f7884d021e081c18e8317070e082c337806b01aa1dfc14d8245052e0edc2ae40b182121854392877d012a0a941fa880f05ba02c434e406b81720dac0c7837702d6079407d812b00d5042604a834b03fd03c6097839f0a7902561f5801680f308043e44017800e005c3c0820101d61dda017c78104021dda00bc0170036005c0038079005e025416d821500a2207c0e280b50ee61a7c0aa81f304ce04243a3409580f2001c00b809504f203c204ac02f0402014420281c5016a02520a8c2010e4500be028881f0efa02d40e2839b02aa1a743b881f3043206d43a24017800e00bc00b820101d6184a00bc079000e00bc00b80eb056a085443082010b2605d411f866100220e0c19f815082eb02a4100807b0ee5057610a836880ef0c34000802a802f001c02b801700ee00ba0a4c2010c2501de430814903ce0e641b68076829301241cd81d104020aaa017c017000e01e401786e10c2a0524075877105720864122823f0cc620e4041801101460fcc1fa869d1152104c057827701960a7c03241498dc2185403d877c805f001c00b805700f21654430802f0efa01de17280b901f500be0fb87710c2a098c10c81f30e4a05241524017800e015c03c8017005e01dc430820101d6184c10086df0b260af401680f708920c8c0a8c2330ef101de017801705ca012415a812f094900be00b80eb02aa1dc4122823f025e1c9403b8662802f00bc0ba81cd02a2185c0e6801682a3055410081510ee600b407b844906460572017c02f02ee185c158801784c6080430982f7025e084c00b861c82ef00bc0aa820102a207dc3b9402f8c2a05543be8263055e00ba0bac1550efa18543708263056600ba0aec2f70f11054613182b1005d05261f782510e89005e24b849505dd001e03c8017000e218407581490476085415a82010c5e16d439a82d7068e08cc3e941498292006c022814980f2005c00380eb10c2085410087c70c5e1cd415882d7068e1f4c0a4807b0151052610085b503e9047e15882bd0e1d001e08f801b008a047a000c001000e034a08fc01700f2047c0a480eb02a1055e100856b027905460548201069a0c9c22481c30c0d052608f8017069a01e410a820101d602a415e836905ae0d8c3988011047e195a08fc15d002d046615e818a80eb07ec1418040802f005c00d8045002f005c03c86390e76004c03a870701d61efc10c8119047e19ec15c82450106028c01586b907ee0fcc1fa880d1152104c0ba806504ee014c02c80cb077d046603c801700ea18e4383807b0fb501d600b873b0fd221842e5807902321f6c0fb87bf048a08fc33d807502fa00a4097807782c201da08cc639019a074433d40378442004401b402f864a00ba07ec1cb01f903c620282c0816f))) (q (q (ReplayFast.packedGroup 6 0xa4c06184da824b04940bb411b80a6046c16282c7030e05f40cc818b0151061e02982c702360b140c3818b86560bac053812b09f1061e1638187057604260b28341061201240848352830f0b140bb81970159046e029817501020b1c0b680d700b902de13582a4816302c406b80a480a7014c068814502920c240c9802880a7014c01480b7058a006c0bb817d03da07a40a340b782da05d40a8818708ce203c0c580b704ca046c09d808880a700a402980d102920b1411b4053805200b41fb83f5109a104c0c382c508f6032c16280530081061e0ba81ed02a1014e098805281bf0fdc1f680df012204dc0c341b587f6107c1258064827f0b2c09f40ff876a03fa0d7c38b0586074a0d4c26f0421069e041883900220fcc454822a83370b14041819a83470ae416281208337076c10d413f83be0e2c09f40478fae011c1084199858a065e13282e0832b209c016412582aa05340088083058a20e417183f707e60fd40a9820b04c20fb44548413020e22e407682290249052e13c82c5019203b40dc837480a7076c029802d07ee0fd442d8413029504b616882c50259064e16281a2831f137427182f107ae137a0c6c06b06a602120c5c1ed072212da00cc1bb003103d604180f480030004145418980020e320c3c0010499061600087e6830700042bd4181800216fa014c001005105fe000856c82fb000431d4177800218e20bac0010e1105b600085f482d700042f74165800218220aec0010c79056e00085c282af00042c1415580021cea0a9c0010eb505460008706829b000433d414980021e020a2c0010f05050e000877c826b000431a413380021f6a096c0010fbd048600087d8823f000431b411b80021c1208cc0010cb9044e00086788207000433e4101800219da07ec0010bd103ee000857481ef000432840f18002198a073c0010fc5037e00087dc81a700043bf40d180021b8205ec0010e1502e60008702816b00042c640b380021932058c0010d3102b600086b88153000435d40a580021a5a04ec0010d69025e000869c812700043a2409180021d5a042c0010eb1020600086d280ff00043ae407d800218a203cc0010f7501de000877080eb00042d7406b80021ce2030c0010e49017600086cc80af000438f405580021cda028c0010cb101260008602807f000439e400d8002161a005c0010c29001e0008570800b0fc405780dd0126026a000c00105ee00fc10f800b0092001c025800d0402001401780a902ba1f32024c04b0402001400082f70eed003600082f7001a0144164800b009600141008049000e18bc3e6814d064d0146002821f009600bc03a80a880931ddc068861a8017000417b821f000a012c0248201005e02a401f87770e6a0a941fa841301ce1d54005817f1085002e10f804b009200bc054800b007d01261008001000a218417b80e10c5e16d402181b710e900fe00082f70402001443080010b6a08cc3e3400d8402001400082f70c5e096c3e34005800a000410f804b005e2184054800d040200fc1a68049059e014439882a5052a0b5a024c233047e162c0278572807f012c01f800d04020004024833b016a0d2402b83af005a0fdc1f783ed10061d0c39181cf026201041f8833901961a6c08b809d05cd012601f804b001a087c017800b015100fe000804b0402164c43082330ee500360308201001a1802012c0dd030a0a9a006c21f00960094035800d0402000401f862d02020854107403f801a0d3410f804b005e0094035803f015208042b582cf10c2181c18680490bce0cac42b85ed016620540e781310082037c065811b003e020407684111146048a024c21f009600bc054800d040200940358607061a0d3400a8049023217b2024c083010a029201fc21f0096080402e803e804b055c000400d843e012c017801b00960522002c2f70003012c0248201043e00bc0068001047e001410f802f01521de43e98673004a0d3416781a906c50126025821f005e080400d821f009600bc0068001000a18c2006c2010019009600982d4801b012c006821f00a90036025800d0002087c01780a9004a085c11f80770eee18bc167804880ef087c017827301510036000821f005e001611f81fb03fa03ac124811705fe0bec007801f00fa02340c383f080030004006807904020014030c21f00960156017801a800b0004025800d0ee618ac10f802f01520b3c2038449000a1d42006c201001a000410f804b005e02a43bc87d300a2006c3184051869a002a01fc21f005e02a4309861f03c618ba006c201000200340258025042e087c025802f06d202a2012c347067e1dda006c001043e012c017801b043e00bc073861300a2101a000c055004a012c0368001043e1fcc3f6870f001a00fa02ac07700c20094025806d00021c54373871b023e015203bc061004a012c036800101e2025c1b4406180c20094000807581a217ea030c02500020184068864a80c301b402580250002087c068800d007e191202ac4070892001436c4025843e005e02a802e801700b407b84490592056c11340018002087c02580d10016025c03f800d039a089c00b80b90096087c0e683fc8017012c000800b040a085c3c486e900960344089861c8017012c0688001004a002c37183670c2d002e19f830903fa0bcc02580d101620c8c224844b01ee) (ReplayFast.packedGroup 6 0x54002810b010e102412e8832803f003400e800902a1006e000816c8033018c1604013801603da007c00102a1001600e800d002e0012006c01d0001002e00b8001050e08fc010815102da02e44308157047a1f5c002805d054a0fdc1fa884d07da203c0d780bd00160d4445a8131039e0202005c04b01fd00260258044800f012c14c400580960342001c04b02510006006802901ca000c003800110c2002c00480af03520304183837102f605cc05a80fb003e023441c808309aa0fdc12283ed000a056a004c00b01ca21840f8800902020b14170807b04c2006408940098016004401683f707e60fd41f688a90826003c04180650012004c06580dd034603b2009c133008204c412c8090801f00b41f988a90022020c16288b9032a01640658013001d002e005813d03e2006c08081990165006e0728083002200b41f983f51152104c40780670456057c04e82c505c6065414080f30312032c1c381d901c20104017803a801703ec0d381828003001c00d80210002002c00180230152040a011c083002220e41fb83f307ea0fb4454841300ca016441083df019609dc011401b8042002c000804b000e000c0a280f10106012c008809300560fdc1f983ed1152019402c800900ed0006025800700060002005c003000e00340148021015e012c000c0010126054c03f80530231000602580010016006c04b80f1054a0824067401b8056035c1fb805b0309002e0308155007e01441a0804e800f0034014801b004202fc0bb804902fe006c010800704720d7c001811d01fa0054025808302fa0034014800b003600840068029072e000c07e808302fa047c07582b9043a01f406a8245014605ac057819f0136135407c81c080170e5c005834106120afc1c2812b02ca06fc09b81b503b2226200dc00300960394430801b01fa001c00581770092020c09e81f1026a013409f816b02ba03fc134801982d20092001c003001a00a40728019058e08fc09a82c5047a012c02481650256009c175811f01d609b403e4027820e003401482c702ee0c3411f8861047a001c3eb81350096002c195816b0246115442683ed03f209640ae813106a222d2001c003047e008411e823f10c20b140d1812d03020ebc3eb802d07ee0fb402a88bf026604c40e780908007000c00cc23f0041000e430800d005208fc11e80030656011c0c081970305000e11f802710c2003401480031092017c422817901b5004e08a8040801b004c0068018803f0e9c03a400d809606ac09c804b00c2015c0ed800d009208fc0288001006e01b401582ad00d60fdc047885b007e053c0aa40198026006402a8287009200b41fa880f058a051c0aa401980260154028804b00c2066c0aa401383560394009804b003e07c40b3839d0252006401e8035093e03240d84019809606ac094801f01ca006417580430192068c27c401f8032012c0d58287025e03ac06a80e505d6068c27c853300e2095c26e401981ca012c0d5801f008602ec00c401f8042039401c82f1075e012c0d5812f00d2007c1eb839d055207c418882310666031c08b815900de003a00fc04b035604bc072803100f2031c1bd807302c6007a03cc849022a0fc2034c0e1009606ac034403980420384072804b035600e4034c1eb10ce20da01cc0e50042012c0d58069073e0e741d682a903e206440ce812f018e13e427a803902b101a6072804b035600c403c819d0356039409780c700d101e60e4823080d30dec27a84f9007301cc07484d28063012c0d5816700320324097837a803304ec03c401381ca012c00985b9119221f4021828f006a00640d58167036606840888038802708fc02581ab02ce049c0348013035603940a68031029101a60d580e501fa002c018c16101ea076c0b885208027004c01583f7109a20341f6801300d200c408c4079818a21f203bc37d051901b615c8036805f038c017405b909a071c085807e809b0b140418015011500c618681070219000e001809d026a048402a82a507de043c10680eb00f1000e0d1818904f6113c22b8803021e2204001816b023e0834075807c800700ac0018013014a093c035402f80620d5c0d68028803b0134117801c804706340734021809600bc010801b0045014e18481048047050c09a80df005900860178053010a03440a482c5004203c404a80230132025a011c1450046099402d812303de113c06980ef00da01da04ac0d100160b1404180110116025c050883901a60fdc1f983f107da22a409888b9001209640494021829205140298095012e0cac17582c70656034c05380d1058a0c240058021092602dc0304095858e03441628197001502160178053012a021404cc0ab10f902160178095023605d4092808502fa040c0088839019a0fdc1f980e700fe0fb445483f1117204c41fc4085805e046c0ba8095024a042408d8175012a0494056808306820b1400882e3107203340ca826107ee0fcc1fa80cb07da22a420988b900b2002404c809f01b2052c04280c307e205bc0a040ad81fa02a608c80d700a1025600d811b02ea0b14056817d0206025405440ad823605d405682c5030e062c058816a83170b1413282e30211061e07e8197016502b6162814d015a02540bb417582ea054407b83090682006c0d2816c8187137426f818f05e20bac1f083d507ba)) (q (ReplayFast.packedGroup 1 0x40098011001e020400283f702160172001c043003a00340048081003e002c0198035000e000c05c80ab0112099400a8019056d005602e81f30026) (ReplayFast.packedGroup 0 0x1003a005a000c003003a000400d8013002200ac001801d0036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15867 : (runProg 6 (evenMask 217) (s15867,get4 s15867 0) p15867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h22 h36 h38 h44 h68 h71 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u116 (R u114 (R u98 Z2570 98) 114) 116)
  have u118 := (R u116 (R u114 (R u98 Z2579 98) 114) 116)
  have u122 := (R u116 (R u114 (R u98 Z2581 98) 114) 116)
  have u82 := (R u116 (R u114 (R u98 Z2583 98) 114) 116)
  have good : Claims4 f s15867 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u44 (R u36 Z1823 36) 44),Z3420,(R Z6950 u82 82)⟩,⟨Z565,(R (R (R Z2355 u14 14) u38 38) u42 42),Z3868,(R Z7284 u118 118)⟩,⟨Z819,(R u116 (R u114 Z2686 114) 116),(R (R Z5101 u14 14) u22 22),Z7460⟩,⟨(R u27 Z1396 27),(R u121 Z3138 121),Z6319,(R Z7664 u118 118)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u36 Z2017 36),Z3522,Z6984⟩,⟨Z699,Z2414,(R (R Z4802 u8 8) u22 22),Z7341⟩,⟨(R Z1065 u22 22),Z2829,(R Z5432 u22 22),(R (R Z7495 u82 82) u85 85)⟩,⟨(R Z1494 u85 85),Z3211,Z6502,Z7706⟩⟩,⟨⟨(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3666,Z7025⟩,⟨Z718,(R u44 Z2446 44),(R Z4857 u8 8),Z7386⟩,⟨(R Z1196 u85 85),Z2863,(R Z5508 u22 22),(R (R Z7558 u82 82) u118 118)⟩,⟨Z1549,Z3271,Z6610,Z7774⟩⟩,⟨⟨(R u65 Z450 65),Z2276,Z3787,Z7229⟩,⟨(R u71 Z770 71),Z2475,(R Z4963 u22 22),Z7426⟩,⟨Z1324,(R u57 Z2947 57),Z5848,(R Z7618 u85 85)⟩,⟨Z1635,Z3310,(R Z6680 u118 118),(R Z7809 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u37 Z1881 37),Z3447,(R Z6963 u85 85)⟩,⟨(R u68 Z605 68),(R u106 Z2367 106),Z3881,Z7295⟩,⟨(R (R (R Z878 u82 82) u85 85) u113 113),(R u37 Z2703 37),(R Z5127 u14 14),Z7466⟩,⟨(R u27 Z1403 27),Z3160,(R Z6372 u82 82),Z7676⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z2057,Z3545,Z7001⟩,⟨Z704,(R Z2432 u103 103),(R (R Z4810 u8 8) u22 22),Z7362⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z2834,(R Z5457 u22 22),(R Z7510 u82 82)⟩,⟨(R Z1499 u85 85),Z3236,(R Z6522 u118 118),Z7711⟩⟩,⟨⟨(R u71 (R u68 Z384 68) 71),Z2214,Z3690,Z7030⟩,⟨Z723,Z2450,(R Z4898 u8 8),(R Z7395 u118 118)⟩,⟨Z1219,Z2873,Z5734,(R Z7576 u85 85)⟩,⟨(R u27 Z1572 27),Z3277,(R Z6619 u118 118),Z7785⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R u101 Z2304 101),Z3816,Z7243⟩,⟨Z796,(R Z2482 u108 108),Z5032,Z7432⟩,⟨(R u27 Z1377 27),(R u57 (R u27 Z3012 27) 57),Z5872,Z7635⟩,⟨Z1651,Z3315,Z6909,(R Z7816 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z3470,Z6971⟩,⟨(R Z640 u14 14),(R Z2379 u102 102),Z3891,(R Z7304 u118 118)⟩,⟨(R u91 Z967 91),(R u101 Z2740 101),(R Z5143 u14 14),Z7477⟩,⟨(R u91 Z1425 91),Z3178,Z6452,(R Z7686 u118 118)⟩⟩,⟨⟨Z287,(R (R Z2061 u102 102) u103 103),Z3598,Z7007⟩,⟨Z708,Z2437,(R Z4836 u8 8),Z7368⟩,⟨Z1148,Z2847,(R Z5463 u22 22),(R Z7533 u82 82)⟩,⟨Z1507,Z3251,Z6584,(R Z7724 u118 118)⟩⟩,⟨⟨(R u68 Z390 68),(R Z2221 u108 108),Z3743,Z7194⟩,⟨(R u71 Z752 71),(R u44 Z2454 44),(R Z4902 u8 8),(R Z7414 u85 85)⟩,⟨(R (R Z1227 u8 8) u22 22),(R u116 Z2890 116),Z5748,(R Z7599 u85 85)⟩,⟨(R u91 Z1591 91),Z3288,Z6625,Z7790⟩⟩,⟨⟨(R u106 Z498 106),(R u101 Z2313 101),Z3823,(R Z7262 u118 118)⟩,⟨(R (R Z801 u8 8) u14 14),(R Z2487 u108 108),(R (R Z5089 u14 14) u22 22),Z7439⟩,⟨(R u91 Z1381 91),(R u121 (R u91 Z3041 91) 121),Z6072,Z7652⟩,⟨Z1658,Z3373,Z6934,Z7836⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R u37 Z1969 37),Z3491,Z6977⟩,⟨(R Z666 u69 69),Z2404,(R Z4740 u8 8),(R Z7324 u85 85)⟩,⟨Z989,(R (R Z2777 u22 22) u38 38),(R Z5187 u14 14),Z7482⟩,⟨(R u91 Z1430 91),Z3200,Z6492,Z7700⟩⟩,⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),(R u106 (R u98 Z2148 98) 106),Z3653,(R Z7013 u118 118)⟩,⟨Z713,(R u44 Z2442 44),(R Z4847 u8 8),(R Z7374 u118 118)⟩,⟨(R Z1174 u7 7),(R Z2857 u103 103),(R Z5492 u22 22),(R Z7541 u82 82)⟩,⟨Z1534,Z3266,Z6600,Z7732⟩⟩,⟨⟨Z406,(R u44 Z2233 44),Z3750,(R Z7207 u82 82)⟩,⟨(R u71 Z761 71),Z2465,(R Z4953 u22 22),(R (R Z7420 u85 85) u118 118)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z2909 u118 118),Z5752,(R Z7607 u85 85)⟩,⟨Z1606,Z3305,Z6665,Z7803⟩⟩,⟨⟨(R u91 Z544 91),Z2329,Z3859,Z7267⟩,⟨Z809,(R u116 Z2627 116),(R (R Z5095 u14 14) u22 22),Z7455⟩,⟨(R u91 Z1391 91),Z3105,Z6236,Z7658⟩,⟨Z1782,Z3380,Z6941,(R Z7847 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52),Z3441,(R Z6951 u82 82)⟩,⟨(R u44 Z578 44),(R u106 Z2356 106),Z3874,Z7285⟩,⟨Z821,(R u116 (R u114 Z2688 114) 116),(R Z5115 u14 14),Z7462⟩,⟨(R u27 Z1398 27),(R u121 Z3144 121),Z6320,Z7665⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z2019,Z3524,Z6987⟩,⟨Z701,Z2415,(R (R Z4805 u8 8) u22 22),Z7344⟩,⟨(R Z1066 u22 22),Z2830,(R Z5435 u22 22),(R Z7503 u82 82)⟩,⟨(R Z1495 u85 85),Z3219,Z6504,Z7707⟩⟩,⟨⟨(R u71 (R u68 Z380 68) 71),Z2170,Z3668,Z7026⟩,⟨Z719,(R u44 Z2447 44),(R Z4858 u8 8),Z7387⟩,⟨Z1201,Z2867,Z5628,(R Z7569 u85 85)⟩,⟨Z1552,Z3272,Z6612,Z7775⟩⟩,⟨⟨Z455,(R u37 Z2278 37),Z3810,Z7230⟩,⟨Z773,Z2476,(R Z4964 u22 22),Z7428⟩,⟨(R (R Z1355 u82 82) u122 122),(R u57 Z2950 57),Z5869,(R (R Z7624 u85 85) u118 118)⟩,⟨Z1642,Z3311,(R Z6701 u118 118),Z7810⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u37 Z1885 37),Z3449,(R Z6965 u85 85)⟩,⟨(R u68 Z608 68),(R u106 Z2368 106),Z3883,Z7298⟩,⟨(R (R Z906 u22 22) u50 50),(R u37 Z2708 37),(R Z5134 u14 14),Z7467⟩,⟨(R u91 Z1422 91),Z3172,(R Z6416 u85 85),(R Z7679 u118 118)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z2058 u100 100) u102 102) u103 103),Z3546,Z7003⟩,⟨Z705,(R Z2434 u103 103),(R (R Z4811 u8 8) u22 22),Z7364⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z2836,(R Z5459 u22 22),(R Z7514 u82 82)⟩,⟨Z1500,Z3237,(R Z6524 u118 118),Z7718⟩⟩,⟨⟨(R u71 (R u68 Z385 68) 71),(R Z2217 u108 108),Z3694,(R Z7034 u118 118)⟩,⟨Z724,Z2451,(R Z4899 u8 8),(R Z7402 u82 82)⟩,⟨(R (R Z1222 u8 8) u22 22),Z2874,Z5736,(R Z7579 u85 85)⟩,⟨(R u91 Z1584 91),Z3278,(R Z6620 u118 118),Z7786⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R u101 Z2307 101),Z3817,(R Z7245 u118 118)⟩,⟨(R (R Z798 u8 8) u14 14),(R Z2483 u108 108),Z5033,Z7433⟩,⟨(R u91 Z1378 91),(R u121 (R u91 Z3029 91) 121),Z6068,Z7637⟩,⟨Z1653,Z3316,Z6920,Z7817⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u37 Z1959 37),Z3472,Z6973⟩,⟨(R Z642 u14 14),Z2382,(R Z4163 u14 14),Z7305⟩,⟨(R u91 Z971 91),(R (R (R Z2748 u85 85) u113 113) u118 118),(R Z5144 u14 14),Z7478⟩,⟨(R u91 Z1426 91),Z3181,Z6460,Z7687⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R u121 (R u106 Z2093 106) 121),Z3602,Z7008⟩,⟨Z710,Z2439,(R Z4838 u8 8),Z7369⟩,⟨Z1149,(R Z2853 u103 103),(R Z5481 u22 22),(R Z7534 u82 82)⟩,⟨Z1513,Z3260,(R Z6590 u118 118),Z7725⟩⟩,⟨⟨(R u68 Z391 68),(R u44 (R u36 Z2228 36) 44),Z3746,Z7197⟩,⟨(R u71 Z755 71),Z2455,(R (R Z4906 u14 14) u22 22),(R Z7415 u85 85)⟩,⟨Z1238,(R u116 Z2891 116),Z5749,(R Z7600 u85 85)⟩,⟨(R u91 Z1592 91),Z3290,Z6626,(R Z7794 u118 118)⟩⟩,⟨⟨(R u106 Z501 106),(R u101 Z2316 101),Z3824,Z7263⟩,⟨(R (R Z803 u8 8) u14 14),Z2594,(R (R Z5090 u14 14) u22 22),(R Z7441 u118 118)⟩,⟨(R u91 Z1382 91),(R Z3074 u52 52),Z6200,Z7654⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3375,Z6937,(R Z7840 u118 118)⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u100 100),(R u37 Z1970 37),Z3495,(R Z6979 u118 118)⟩,⟨(R Z668 u69 69),Z2406,(R (R (R Z4753 u8 8) u14 14) u22 22),Z7334⟩,⟨(R u116 (R u68 Z1025 68) 116),(R (R (R Z2778 u22 22) u38 38) u50 50),(R Z5211 u22 22),(R Z7486 u118 118)⟩,⟨Z1447,(R (R Z3206 u118 118) u122 122),Z6498,(R Z7702 u118 118)⟩⟩,⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103),(R u106 Z2150 106),Z3658,Z7014⟩,⟨Z714,Z2443,(R Z4852 u8 8),Z7375⟩,⟨(R u71 Z1184 71),Z2859,(R Z5503 u22 22),(R (R Z7543 u82 82) u118 118)⟩,⟨Z1540,Z3268,Z6605,Z7770⟩⟩,⟨⟨(R u1 Z411 1),(R u44 (R u36 Z2240 36) 44),Z3756,(R Z7218 u85 85)⟩,⟨(R u71 Z764 71),Z2469,(R Z4955 u22 22),(R Z7421 u85 85)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u121 Z2937 121),Z5820,(R (R Z7609 u85 85) u118 118)⟩,⟨Z1620,Z3306,Z6667,(R Z7805 u118 118)⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z2351 u14 14) u38 38) u42 42),Z3861,(R Z7269 u118 118)⟩,⟨Z810,(R u116 Z2630 116),(R (R Z5098 u14 14) u22 22),Z7456⟩,⟨(R u91 Z1392 91),(R u57 Z3106 57),Z6264,Z7659⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3413,(R Z6943 u118 118),Z7848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u37 Z1879 37),Z3443,(R Z6957 u82 82)⟩,⟨(R u68 Z596 68),Z2359,Z3875,(R Z7293 u82 82)⟩,⟨Z830,(R u116 (R Z2698 u100 100) 116),(R Z5116 u14 14),Z7463⟩,⟨(R u27 Z1401 27),(R u121 Z3149 121),Z6328,Z7666⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R u36 Z2028 36),Z3525,(R Z6989 u118 118)⟩,⟨Z702,(R Z2429 u103 103),(R (R Z4806 u8 8) u22 22),Z7345⟩,⟨(R Z1067 u22 22),Z2831,(R Z5447 u22 22),(R Z7504 u82 82)⟩,⟨Z1496,Z3232,Z6514,(R Z7709 u118 118)⟩⟩,⟨⟨(R u71 Z381 71),(R u44 Z2175 44),Z3670,(R Z7028 u118 118)⟩,⟨Z720,(R u44 Z2448 44),(R Z4879 u8 8),(R Z7389 u118 118)⟩,⟨Z1208,Z2868,Z5647,(R Z7570 u85 85)⟩,⟨(R u27 Z1560 27),Z3273,(R Z6617 u118 118),Z7782⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R u37 Z2285 37),Z3811,Z7239⟩,⟨Z777,Z2477,(R Z4965 u22 22),Z7429⟩,⟨(R (R Z1357 u82 82) u122 122),(R u57 Z2953 57),Z5870,(R (R Z7630 u85 85) u118 118)⟩,⟨Z1644,Z3312,(R Z6703 u118 118),Z7811⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R u37 Z1888 37) u38 38),Z3465,(R Z6966 u85 85)⟩,⟨(R Z614 u108 108),Z2371,Z3885,Z7299⟩,⟨(R (R Z908 u22 22) u50 50),(R u37 Z2710 37),(R Z5136 u14 14),Z7474⟩,⟨(R u91 Z1423 91),Z3173,(R Z6420 u85 85),Z7680⟩⟩,⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R Z2059 u100 100) u102 102) u103 103),Z3550,Z7004⟩,⟨Z706,Z2435,(R Z4826 u8 8),Z7365⟩,⟨(R (R Z1145 u85 85) u118 118),Z2841,(R Z5460 u22 22),(R Z7517 u82 82)⟩,⟨Z1501,Z3239,Z6570,(R Z7720 u118 118)⟩⟩,⟨⟨(R u71 (R u68 Z386 68) 71),(R Z2219 u108 108),Z3696,Z7180⟩,⟨Z728,(R u44 Z2452 44),(R Z4900 u8 8),(R Z7403 u82 82)⟩,⟨(R (R Z1224 u8 8) u22 22),Z2875,Z5745,(R Z7580 u85 85)⟩,⟨(R u91 Z1585 91),Z3279,Z6622,(R Z7788 u118 118)⟩⟩,⟨⟨(R u106 Z489 106),(R u101 Z2310 101),Z3818,Z7257⟩,⟨(R (R Z799 u8 8) u14 14),(R Z2484 u108 108),Z5039,Z7435⟩,⟨(R u91 Z1379 91),(R u121 (R u91 Z3038 91) 121),Z6070,(R Z7640 u118 118)⟩,⟨Z1654,Z3326,Z6923,(R Z7834 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1960 37),Z3473,Z6974⟩,⟨(R Z643 u14 14),Z2402,(R Z4353 u22 22),Z7306⟩,⟨(R u91 Z973 91),Z2755,(R Z5146 u14 14),(R Z7480 u118 118)⟩,⟨(R u91 Z1427 91),Z3187,Z6464,Z7697⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R u121 (R u106 Z2096 106) 121),Z3603,Z7010⟩,⟨Z711,(R u44 Z2440 44),(R Z4842 u8 8),Z7371⟩,⟨Z1150,(R Z2855 u103 103),(R Z5484 u22 22),(R (R Z7536 u82 82) u118 118)⟩,⟨(R (R Z1524 u14 14) u22 22),Z3264,(R Z6592 u118 118),Z7726⟩⟩,⟨⟨(R u68 Z396 68),(R u44 (R u36 Z2231 36) 44),Z3747,(R Z7199 u118 118)⟩,⟨(R u71 Z758 71),Z2463,(R Z4913 u14 14),(R Z7417 u85 85)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2893,Z5750,(R (R Z7602 u85 85) u118 118)⟩,⟨(R u91 Z1596 91),Z3298,Z6627,(R Z7795 u118 118)⟩⟩,⟨⟨Z512,(R u101 Z2317 101),Z3854,Z7264⟩,⟨Z806,(R Z2619 u52 52),(R (R Z5091 u14 14) u22 22),Z7442⟩,⟨(R u91 Z1388 91),(R u116 Z3096 116),Z6204,Z7655⟩,⟨(R u36 Z1770 36),Z3376,Z6938,Z7842⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u100 100),(R u37 Z1972 37),Z3517,Z6980⟩,⟨(R Z669 u69 69),Z2407,(R (R Z4757 u8 8) u14 14),Z7335⟩,⟨(R u116 (R u68 Z1034 68) 116),(R (R (R Z2779 u22 22) u38 38) u50 50),(R Z5419 u22 22),(R Z7487 u118 118)⟩,⟨Z1455,(R (R Z3209 u118 118) u122 122),Z6499,Z7703⟩⟩,⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103),(R u106 (R u98 Z2152 98) 106),Z3661,Z7015⟩,⟨Z715,Z2444,(R Z4855 u8 8),Z7376⟩,⟨(R u71 Z1193 71),Z2861,(R Z5504 u22 22),(R Z7544 u82 82)⟩,⟨Z1541,Z3269,Z6607,Z7771⟩⟩,⟨⟨(R u1 Z417 1),(R u44 (R u36 Z2241 36) 44),Z3757,(R Z7219 u85 85)⟩,⟨(R u71 Z765 71),Z2470,(R Z4959 u22 22),Z7423⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u121 Z2940 121),Z5832,(R Z7610 u85 85)⟩,⟨Z1621,Z3307,Z6669,Z7806⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z2353 u14 14) u38 38),Z3863,Z7270⟩,⟨Z815,(R u116 (R u114 Z2674 114) 116),(R (R Z5099 u14 14) u22 22),(R Z7458 u118 118)⟩,⟨(R u91 Z1393 91),(R u121 Z3132 121),(R Z6300 u85 85),Z7661⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3415,Z6944,(R Z7852 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u37 Z1880 37),Z3446,(R Z6962 u85 85)⟩,⟨(R u68 Z602 68),(R u106 Z2361 106),Z3880,(R Z7294 u85 85)⟩,⟨(R u1 Z836 1),Z2700,(R Z5125 u14 14),(R Z7465 u118 118)⟩,⟨(R u27 Z1402 27),Z3158,(R Z6370 u82 82),Z7673⟩⟩,⟨⟨Z247,(R (R Z2035 u8 8) u38 38),Z3539,Z6990⟩,⟨Z703,(R Z2430 u103 103),(R (R Z4809 u8 8) u22 22),(R Z7350 u118 118)⟩,⟨(R (R Z1142 u82 82) u85 85),Z2833,(R Z5450 u22 22),(R Z7507 u82 82)⟩,⟨(R Z1497 u85 85),Z3234,Z6516,Z7710⟩⟩,⟨⟨(R u71 Z383 71),Z2207,Z3689,Z7029⟩,⟨Z721,Z2449,(R Z4885 u8 8),Z7391⟩,⟨Z1210,Z2869,Z5730,(R Z7572 u85 85)⟩,⟨(R u27 Z1564 27),Z3275,(R Z6618 u118 118),(R Z7784 u118 118)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R u37 Z2291 37),Z3814,Z7240⟩,⟨Z784,Z2481,Z5029,(R Z7431 u118 118)⟩,⟨(R (R Z1358 u82 82) u122 122),(R u57 (R u27 Z3003 27) 57),Z5871,Z7634⟩,⟨Z1648,Z3314,Z6908,(R Z7815 u118 118)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u101 Z1901 101),Z3469,(R Z6969 u85 85)⟩,⟨Z618,(R u106 Z2374 106),Z3888,Z7302⟩,⟨(R u27 Z941 27),(R u37 Z2716 37),(R Z5140 u14 14),(R Z7476 u118 118)⟩,⟨(R u91 Z1424 91),Z3174,Z6450,(R Z7685 u118 118)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z2060 u100 100) u102 102) u103 103),Z3575,(R Z7006 u118 118)⟩,⟨Z707,(R u44 Z2436 44),(R Z4827 u8 8),(R Z7367 u118 118)⟩,⟨(R (R Z1147 u82 82) u118 118),Z2843,(R Z5462 u22 22),(R Z7531 u82 82)⟩,⟨Z1504,Z3245,Z6572,Z7721⟩⟩,⟨⟨(R u71 Z388 71),(R Z2220 u108 108),Z3742,Z7193⟩,⟨(R Z750 u7 7),(R u44 Z2453 44),(R Z4901 u8 8),(R Z7409 u82 82)⟩,⟨(R (R Z1225 u8 8) u22 22),Z2879,Z5747,(R Z7597 u85 85)⟩,⟨(R u91 Z1590 91),Z3282,Z6624,Z7789⟩⟩,⟨⟨(R u106 Z495 106),(R u101 Z2311 101),Z3820,Z7260⟩,⟨(R Z800 u14 14),(R Z2486 u108 108),(R (R Z5058 u14 14) u22 22),Z7436⟩,⟨(R u91 Z1380 91),(R u121 (R u91 Z3040 91) 121),Z6071,Z7641⟩,⟨Z1656,Z3372,Z6924,Z7835⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),(R u37 Z1961 37),Z3475,Z6976⟩,⟨Z644,Z2403,(R Z4355 u22 22),(R Z7312 u82 82)⟩,⟨(R u91 Z977 91),(R (R (R Z2776 u22 22) u38 38) u50 50),(R Z5168 u14 14),Z7481⟩,⟨(R u91 Z1428 91),Z3194,Z6490,Z7699⟩⟩,⟨⟨(R u71 Z334 71),(R u121 Z2106 121),Z3613,Z7011⟩,⟨Z712,(R u44 Z2441 44),(R Z4845 u8 8),Z7372⟩,⟨Z1152,(R Z2856 u103 103),(R Z5490 u22 22),(R Z7540 u82 82)⟩,⟨(R (R Z1526 u14 14) u22 22),Z3265,Z6598,(R Z7730 u118 118)⟩⟩,⟨⟨(R u68 Z397 68),(R u44 (R u36 Z2232 36) 44),Z3749,(R Z7206 u82 82)⟩,⟨(R u71 Z759 71),Z2464,(R Z4917 u14 14),(R Z7418 u85 85)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u116 Z2902 116),Z5751,(R Z7606 u85 85)⟩,⟨(R u91 Z1598 91),Z3304,Z6628,Z7796⟩⟩,⟨⟨(R u91 Z541 91),(R u101 Z2322 101),Z3858,Z7266⟩,⟨Z807,(R u116 Z2626 116),(R (R Z5094 u14 14) u22 22),Z7453⟩,⟨(R u91 Z1390 91),(R (R Z3101 u108 108) u122 122),Z6234,(R Z7657 u118 118)⟩,⟨(R u36 Z1771 36),Z3378,Z6940,(R Z7846 u118 118)⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z191 u66 66) u67 67) 68) u100 100),Z2011,Z3519,Z6983⟩,⟨(R Z670 u69 69),Z2409,(R (R Z4764 u8 8) u14 14),Z7337⟩,⟨(R u116 (R u68 Z1035 68) 116),Z2827,(R Z5420 u22 22),(R (R Z7493 u82 82) u85 85)⟩,⟨Z1483,(R (R Z3210 u118 118) u122 122),Z6500,Z7704⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),(R u106 (R u98 Z2161 98) 106),Z3663,Z7022⟩,⟨Z717,Z2445,(R Z4856 u8 8),Z7383⟩,⟨(R u71 Z1194 71),Z2862,(R Z5506 u22 22),(R Z7555 u82 82)⟩,⟨Z1548,Z3270,Z6608,(R Z7773 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R u44 (R u36 Z2243 36) 44),Z3763,Z7227⟩,⟨(R u71 Z768 71),Z2471,(R Z4962 u22 22),Z7425⟩,⟨Z1307,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z5833,(R Z7611 u85 85)⟩,⟨Z1626,Z3309,Z6671,Z7807⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z2354 u14 14) u38 38) u42 42),Z3866,Z7271⟩,⟨Z817,(R u116 (R u114 Z2677 114) 116),(R (R Z5100 u14 14) u22 22),Z7459⟩,⟨Z1394,(R u121 Z3136 121),Z6316,Z7662⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3417,Z6945,(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15867 ok15867)
