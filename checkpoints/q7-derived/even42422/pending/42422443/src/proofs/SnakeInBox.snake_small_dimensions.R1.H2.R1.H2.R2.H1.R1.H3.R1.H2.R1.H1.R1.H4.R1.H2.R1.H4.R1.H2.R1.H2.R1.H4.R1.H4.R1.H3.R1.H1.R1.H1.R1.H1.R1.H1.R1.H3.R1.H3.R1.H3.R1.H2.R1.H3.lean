import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s39606 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 114358605185036) (lf 155655)) (node (lf 53328528777241) (lf 16107266160) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325179) (lf 139650460008506) (lf 17114325179) (lf 17114325179)) (node (lf 129757943210210) (lf 936847138313863182) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 918828891447050372) (lf 3244301) (lf 7674566191972782178324) (lf 918828891447050372)) (node (lf 1044931881915957384) (lf 107214464712756) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 860169) (lf 7084360458003596869660) (lf 860169) (lf 860169)) (node (lf 68727060930667) (lf 16577331248) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14429708439) (lf 3359035) (lf 8560280126788628873242) (lf 14429708439)) (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 9150666016837537234984) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507057660081) (lf 1112518865097424988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103914654638235) (lf 3309933) (lf 8560226107782356140102) (lf 103914654638235)) (node (lf 138001528627387) (lf 116558702215196) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025195679) (lf 9372081013107238862932) (lf 123710025195679) (lf 123710025195679)) (node (lf 1153058410315284664) (lf 108860778528776) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597603) (lf 70926889525313) (lf 81373390077966) (lf 1597603)) (node (lf 123708011454621) (lf 1026927927625547800) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288241696) (lf 125359358771296) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 936847138716516372) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3408153) (lf 9445624759837960749076) (lf 1543675923)) (node (lf 129754184654988) (lf 139649520590974) (lf 129754184654988) (lf 129754184654988)) (node (lf 1053962173263921290) (lf 8855446047466539712540) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 9298240007368016167116) (lf 936857586157355078) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715631349909) (lf 3178821) (lf 9445624766435030515744) (lf 101715631349909)) (node (lf 516153) (lf 1144031966183538774) (lf 516153) (lf 516153)) (node (lf 8255168603) (lf 1116998272247857216) (lf 8255168603) (lf 8255168603)) (node (lf 2023651) (lf 76974940848136) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730837) (lf 3408249) (lf 122059750096976) (lf 121508719730837)) (node (lf 68723839311925) (lf 131951999451166) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051105) (lf 720650710592782344) (lf 53332690051105) (lf 53332690051105)) (node (lf 16846250171) (lf 140746616209416) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 141304358772929) (lf 8560081961807954444302) (lf 10134560903)) (node (lf 1368103) (lf 1008892087766876188) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 5829873772398985314328) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258153) (lf 10335739930) (lf 7047258153) (lf 7047258153))) (node (node (lf 46732801187861) (lf 3277089) (lf 9445795896623801139220) (lf 46732801187861)) (node (lf 12819226767) (lf 1026927929504596020) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 7822176178857304195102) (lf 7583965263) (lf 7583965263)) (node (lf 131957100691630) (lf 13959299123) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 10404369013426366930962) (lf 3260753) (lf 8707908125872637149216) (lf 10404369013426366930962)) (node (lf 1368215) (lf 1080990367493259366) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 1035953270164340836) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566517) (lf 6936642379230459625480) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 3441023) (lf 129757271130206) (lf 52228882915351)) (node (lf 139100906021021) (lf 11678351406) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345490593) (lf 1112510063367127048) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224768237) (lf 7305577262904345001996) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 83572078723204) (lf 9482761497348356702400) (lf 140747018862606) (lf 83572078723204)) (node (lf 2751782921) (lf 1116979578335592478) (lf 2751782921) (lf 2751782921)) (node (lf 6912925767) (lf 774711505353768988) (lf 6912925767) (lf 6912925767)) (node (lf 1080992019110461608) (lf 10738393120) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7822230220957885309074) (lf 3326251) (lf 8560136011600552755226) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 1135009370007896122) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569875) (lf 954857690277511208) (lf 14698569875) (lf 14698569875)) (node (lf 13577380161131920359472) (lf 14899634270) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 33537051025421) (lf 3211615) (lf 8560280138883256778800) (lf 33537051025421)) (node (lf 12416622761) (lf 86871619387416) (lf 12416622761) (lf 12416622761)) (node (lf 8265136760400524181660) (lf 8486457139288823463994) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 974951) (lf 6936696422425988169736) (lf 974951) (lf 974951))) (node (node (lf 122608365592731) (lf 12080734260) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808193998979228) (lf 138550143057966) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772442787) (lf 12013633548) (lf 15772442787) (lf 15772442787)) (node (lf 9445872513900345131228) (lf 87970325725196) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204357) (lf 70927023841377) (lf 8707800028486463782924) (lf 1204357)) (node (lf 10625756950164884652056) (lf 16912572540) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 9530433550) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750407) (lf 3162383) (lf 8707583860102396117012) (lf 25840603750407)) (node (lf 7181131823) (lf 116561320181844) (lf 7181131823) (lf 7181131823)) (node (lf 876623) (lf 9297996768450533867548) (lf 876623) (lf 876623)) (node (lf 1639371844329750628) (lf 1044931877552939056) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 18143619768341) (lf 3522875) (lf 9445777885523826507802) (lf 18143619768341)) (node (lf 3825639445) (lf 1035944475614822484) (lf 3825639445) (lf 3825639445)) (node (lf 122609976533143) (lf 954862088592457780) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419117745) (lf 1044957167327445086) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 121506572230805) (lf 3408241) (lf 122059079008326) (lf 121506572230805)) (node (lf 1126004373065261234) (lf 136349911810076) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699612375) (lf 9150666050922397696102) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523849851) (lf 8707754990291166740488) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10000375941) (lf 70926620958785) (lf 7674539167076483022862) (lf 10000375941)) (node (lf 8265006124671624773784) (lf 711654512359882780) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691421873) (lf 138553498501216) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273498665) (lf 990890334245060628) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5570256915) (lf 3522841) (lf 8560226080294565445652) (lf 5570256915)) (node (lf 1433647) (lf 954870335063883822) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 8855464061865049227292) (lf 15906611405) (lf 15906611405)) (node (lf 9298226494919463764140) (lf 13288529990) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 720660063086346376) (lf 3293509) (lf 8560226086891635212320) (lf 720660063086346376)) (node (lf 93696104730989123072213014) (lf 1080987068958376032) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 1026937274816561236) (lf 16846135515) (lf 16846135515)) (node (lf 2056371) (lf 8707493781512778776584) (lf 2056371) (lf 2056371))) (node (node (lf 8117414157133615939732) (lf 3506553) (lf 8560280156475442823248) (lf 8117414157133615939732)) (node (lf 11658900736126696767540) (lf 11544100904) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 70925010313297) (lf 846751500763291656) (lf 70925010313297) (lf 70925010313297)) (node (lf 68727731888189) (lf 9445723832432693313544) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 11208351879) (lf 141304224686305) (lf 8117459183229922230286) (lf 11208351879)) (node (lf 11342766243) (lf 1116978478823964700) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 1144008873553674264) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032745) (lf 1112510064575086618) (lf 8121032745) (lf 8121032745))) (node (node (lf 10182981059645553180693) (lf 3227941) (lf 8117288053041151606810) (lf 10182981059645553180693)) (node (lf 62125695688745) (lf 1144021519816441908) (lf 62125695688745) (lf 62125695688745)) (node (lf 131956429430988) (lf 963864888861179934) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974385) (lf 990906273405468723) (lf 1974385) (lf 1974385))) (node (node (lf 8043492070650799079562) (lf 3391829) (lf 108863462883376) (lf 8043492070650799079562)) (node (lf 1515577) (lf 1117024662070427760) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 1144039661221429348) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980582645) (lf 8117233999950018412552) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615247) (lf 10201686040) (lf 140753327095916) (lf 88521357615247)) (node (lf 106115557073053) (lf 14228488276) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345375905) (lf 1153019920025387016) (lf 141302345375905) (lf 141302345375905)) (node (lf 139105067180221) (lf 8559955859918876213260) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 92369178402948) (lf 3252619) (lf 8707908115977032499214) (lf 92369178402948)) (node (lf 7046766601) (lf 1144021518340046878) (lf 7046766601) (lf 7046766601)) (node (lf 127008023044231) (lf 9150341751067296202780) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 1044923081459916832) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3244337) (lf 114359544709146) (lf 1237015)) (node (lf 864788446912544936) (lf 1008911878976176192) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7852499029) (lf 1135001675372658728) (lf 7852499029) (lf 7852499029)) (node (lf 16175177905) (lf 15570231400) (lf 16175177905) (lf 16175177905))) (node (node (lf 33537319477269) (lf 3440993) (lf 108864268189756) (lf 33537319477269)) (node (lf 12953526425) (lf 105563317338136) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976408625308) (lf 9298113881832055013440) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023655) (lf 8191075019440519381000) (lf 2023655) (lf 2023655))) (node (node (lf 8191075032088930599054) (lf 12886040640) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 123157382692916) (lf 4362592287) (lf 4362592287)) (node (lf 7315693667) (lf 1112510063635562508) (lf 7315693667) (lf 7315693667)) (node (lf 9335178535360133824700) (lf 7674638245168773726220) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204359) (lf 70927023808577) (lf 127552744914956) (lf 1204359)) (node (lf 88521357631641) (lf 878287699444989976) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222010401) (lf 123159530176596) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638257891) (lf 999897533097164814) (lf 15638257891) (lf 15638257891))) (node (node (lf 1216014783430770703) (lf 3293455) (lf 8117360107336654782484) (lf 1216014783430770703)) (node (lf 19999309882) (lf 125357413204068) (lf 19999309882) (lf 19999309882)) (node (lf 1794253) (lf 8855301932278463594524) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 891816092325429308) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10330428900450345598996) (lf 3309885) (lf 103364830920736) (lf 10330428900450345598996)) (node (lf 103916265447573) (lf 1135023663659057236) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553853078) (lf 864793394579767354) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007715) (lf 1062977067421630568) (lf 1007715) (lf 1007715))) (node (node (lf 88521223348365) (lf 3359091) (lf 8707854103567829532742) (lf 88521223348365)) (node (lf 1548349) (lf 11544018974) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479638) (lf 135798813253640) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8255266875) (lf 8191291192222633558024) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1543577607) (lf 141304359002353) (lf 7674566188674247294990) (lf 1543577607)) (node (lf 15235080355) (lf 783712106397941788) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744817) (lf 138553766936676) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121032807) (lf 1153019920830693396) (lf 8121032807) (lf 8121032807))) (node (node (lf 10403111059) (lf 3277083) (lf 122055723565076) (lf 10403111059)) (node (lf 3154436111) (lf 1080971124630487086) (lf 3154436111) (lf 3154436111)) (node (lf 5436465223) (lf 9150620974244193681436) (lf 5436465223) (lf 5436465223)) (node (lf 16175161519) (lf 999907975236206643) (lf 16175161519) (lf 16175161519))) (node (node (lf 828750302635262088) (lf 3162443) (lf 122056528871456) (lf 828750302635262088)) (node (lf 1515671) (lf 1135030264486920288) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 1144030865128407124) (lf 14967070875) (lf 14967070875)) (node (lf 9224480056518695862450) (lf 7305550239107557474312) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302559) (lf 3375485) (lf 8707908152260916215888) (lf 1302559)) (node (lf 106115557187765) (lf 116559507521576) (lf 106115557187765) (lf 106115557187765)) (node (lf 12987084341976450695200) (lf 1112497968739041288) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889492541) (lf 8707908112678497615880) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 7305658333200028598407) (lf 141303956250817) (lf 8191291195521168441358) (lf 7305658333200028598407)) (node (lf 11745419427) (lf 94568604327966) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 8265096191712208519192) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789404841) (lf 1062947928685772826) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516071190661) (lf 3424553) (lf 7305703371390492999706) (lf 99516071190661)) (node (lf 1369155862660497448) (lf 954870335869190202) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16107962577) (lf 1144008873956327454) (lf 16107962577) (lf 16107962577)) (node (lf 70926084186193) (lf 999913478498795600) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1286173) (lf 3490135) (lf 8117504237917893689392) (lf 1286173)) (node (lf 8120639541) (lf 1144046259834699888) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977949) (lf 1135043457082949752) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549861) (lf 7305604282303086018568) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 10604339230) (lf 9445795942803289505896) (lf 122606352326807)) (node (lf 139100905971885) (lf 15436447846) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564843680) (lf 806232303625043980) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224719037) (lf 7305604284502109274124) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1155085) (lf 3514795) (lf 6936669407425293664276) (lf 1155085)) (node (lf 128104984289447) (lf 954870334661230632) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575395639430) (lf 864785696924631068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 876643) (lf 1153019921635999776) (lf 876643) (lf 876643))) (node (node (lf 84023517438318590189256710) (lf 3424565) (lf 8707800036183045177370) (lf 84023517438318590189256710)) (node (lf 1080969475564880040) (lf 1080969473014235200) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 134705007206549) (lf 7822257249148155150376) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248952529) (lf 17180917811) (lf 17248952529) (lf 17248952529))) (node (node (lf 51131384602653) (lf 3359079) (lf 127555966140476) (lf 51131384602653)) (node (lf 16711622809) (lf 136349643374616) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 9150666030031676768320) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950943288) (lf 7674638242969750470664) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140077751713934) (lf 14362435670) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 105565599039546) (lf 4228243487) (lf 4228243487)) (node (lf 860261) (lf 1062947927746248716) (lf 860261) (lf 860261)) (node (lf 115457138711704186634616894) (lf 8117414146134136815628) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1335435) (lf 70926889590897) (lf 8560280119092047478796) (lf 1335435)) (node (lf 123705863954585) (lf 878300893584719896) (lf 123705863954585) (lf 123705863954585)) (node (lf 35737953509409) (lf 138552693194836) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108608413863) (lf 806229005626982420) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95667109314694) (lf 3277077) (lf 7674737328758622568468) (lf 95667109314694)) (node (lf 130304007577741) (lf 136350985707640) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925315) (lf 9298113862040845713436) (lf 1925315) (lf 1925315)) (node (lf 139104127590605) (lf 990895284127760444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520954929301) (lf 3408193) (lf 8707709967489032486944) (lf 88520954929301)) (node (lf 1098981675520925874) (lf 1026938375871692886) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869907) (lf 1135009372222488634) (lf 6241869907) (lf 6241869907)) (node (lf 2007267) (lf 5903588682303826657288) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682637) (lf 3506547) (lf 8707908146763358076998) (lf 121506840682637)) (node (lf 33539064504349) (lf 116558836432926) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915530088606) (lf 806222407751811080) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16980598971) (lf 120955406614536) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4764852231) (lf 141304358969569) (lf 9445453619753585475598) (lf 4764852231)) (node (lf 19596607528) (lf 864776899690758172) (lf 19596607528) (lf 19596607528)) (node (lf 141300197728441) (lf 139654083887216) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161893) (lf 936847139119169562) (lf 7584161893) (lf 7584161893))) (node (node (lf 46732801122323) (lf 3359007) (lf 8560280123490093989908) (lf 46732801122323)) (node (lf 105015240155279) (lf 878307492533633076) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181903) (lf 9298275991627431346204) (lf 5302181903) (lf 5302181903)) (node (lf 15772475567) (lf 1112516664597741638) (lf 15772475567) (lf 15772475567))) (node (node (lf 32437673615379) (lf 3293515) (lf 8191345248612301635616) (lf 32437673615379)) (node (lf 1466519) (lf 1080989267981631588) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 1026943871886327904) (lf 1810525) (lf 1810525)) (node (lf 8121131093) (lf 8190993954647226564616) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165847) (lf 3539325) (lf 127558113624156) (lf 52229017165847)) (node (lf 103916399665325) (lf 131952670539816) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490653) (lf 12013600776) (lf 141302345490653) (lf 141302345490653)) (node (lf 68726792364093) (lf 78074720927756) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1188972293469052934) (lf 9482770506747171700928) (lf 120955809267726) (lf 1188972293469052934)) (node (lf 15503515783) (lf 954870333990141982) (lf 15503515783) (lf 15503515783)) (node (lf 1859779) (lf 8264852999531353325596) (lf 1859779) (lf 1859779)) (node (lf 136904835899561) (lf 891800691847618592) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136348821) (lf 3195179) (lf 8191147086930162090010) (lf 117110136348821)) (node (lf 106114751783085) (lf 1080966174479351866) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 9150539910550412492830) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 14764703795) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 51129505521691) (lf 3277149) (lf 122057602613296) (lf 51129505521691)) (node (lf 3825541145) (lf 1144050657881211000) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 9298113875234985246772) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547829) (lf 8191047997842755108872) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 1409163) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 17047060606) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 1112492471449255948) (lf 15504023779) (lf 15504023779)) (node (lf 139104664527069) (lf 8191048000041778364428) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 17985404941) (lf 3211529) (lf 8117261028144852451348) (lf 17985404941)) (node (lf 128104984289417) (lf 1116999921246863400) (lf 128104984289417) (lf 128104984289417)) (node (lf 7047094343) (lf 1080958479038808092) (lf 7047094343) (lf 7047094343)) (node (lf 16846266603) (lf 936845484885434416) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429659287) (lf 3408183) (lf 127553684439066) (lf 14429659287)) (node (lf 483379) (lf 1135012668542779456) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 8855464068462118993960) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856721) (lf 1112511168515915868) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 51131384569869) (lf 3178861) (lf 8707854098070271393852) (lf 51131384569869)) (node (lf 4228341787) (lf 95667980976156) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664121374) (lf 8855464092651374805076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141303956283625) (lf 103363220307976) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 35736342749209) (lf 15301959780) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 126456320278586) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132963) (lf 846775145766289422) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249067199) (lf 8117459182130410602508) (lf 17249067199) (lf 17249067199)))))) (node (node (node (node (node (lf 17314234374) (lf 2105473) (lf 8117504218126684389388) (lf 17314234374)) (node (lf 53330676293661) (lf 16107724912) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226783) (lf 116561118134336) (lf 12819226783) (lf 12819226783)) (node (lf 134155989721314) (lf 936826795805245454) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 918828892453707914) (lf 3260685) (lf 87970862596116) (lf 918828892453707914)) (node (lf 1044936279962468488) (lf 102266125246522) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047094281) (lf 8264979100320919928860) (lf 7047094281) (lf 7047094281)) (node (lf 68726792478821) (lf 990888681219186736) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429642887) (lf 3391803) (lf 8707854079378573721626) (lf 14429642887)) (node (lf 1466515) (lf 1008922874092453972) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 1026916384095633454) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303419314385) (lf 1153042462899437660) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 121506840682651) (lf 3342701) (lf 8707800060372300988486) (lf 121506840682651)) (node (lf 138001394393243) (lf 123155772080156) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862871) (lf 8855473108646722584676) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521933496) (lf 8117459179931387346952) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 7158066364012550996100) (lf 70926889394241) (lf 8559955861018387841038) (lf 7158066364012550996100)) (node (lf 123708011454617) (lf 1035935126880305176) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288176160) (lf 126458870415456) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 62129454243941) (lf 1112503467102568468) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812111379) (lf 3424537) (lf 114359142055956) (lf 1812111379)) (node (lf 1062952877965025420) (lf 139651064365182) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832771277) (lf 9150593952646429409308) (lf 14832771277) (lf 14832771277)) (node (lf 9298240007368016167084) (lf 1112503470458011718) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715094446217) (lf 3195205) (lf 114359947362336) (lf 101715094446217)) (node (lf 466967) (lf 1026943873429831776) (lf 466967) (lf 466967)) (node (lf 6376087579) (lf 1135012670757371968) (lf 6376087579) (lf 6376087579)) (node (lf 2023635) (lf 8117197971152999383048) (lf 2023635) (lf 2023635))) (node (node (lf 121508719730829) (lf 3424633) (lf 127557308317776) (lf 121508719730829)) (node (lf 68723839311901) (lf 136350046027806) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329681) (lf 806232303356608520) (lf 70925010329681) (lf 70925010329681)) (node (lf 16846119099) (lf 8191345235418162102280) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208302727) (lf 141304224751857) (lf 103363622961166) (lf 11208302727)) (node (lf 3154452519) (lf 1008913529384468508) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 7084252369413516525592) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121098345) (lf 16577151002) (lf 8121098345) (lf 8121098345))) (node (node (lf 10182836931263069331474) (lf 3326241) (lf 6936696432321592819738) (lf 10182836931263069331474)) (node (lf 855780697969049742) (lf 1035935128759353396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7584096337) (lf 837764099294576670) (lf 7584096337) (lf 7584096337)) (node (lf 139654084772014) (lf 13960110160) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 102815008792731) (lf 3293521) (lf 9445777888822361391136) (lf 102815008792731)) (node (lf 2023591) (lf 1117019164512288870) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 1080989266438127716) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564565) (lf 7305577260705321746440) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882915343) (lf 3473791) (lf 140752387571806) (lf 52228882915343)) (node (lf 106115557138605) (lf 12081004596) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345474257) (lf 1044933528968298504) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224768221) (lf 7674512144379207122956) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 92368171745412) (lf 3162371) (lf 8560280120191559106574) (lf 92368171745412)) (node (lf 3825606697) (lf 1116999920575774750) (lf 3825606697) (lf 3825606697)) (node (lf 5839052807) (lf 6862945485923151052828) (lf 5839052807) (lf 5839052807)) (node (lf 1117020816129425576) (lf 16577200160) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822230218758660702340) (lf 3440943) (lf 7674737332057157451802) (lf 7822230218758660702340)) (node (lf 132503030833321) (lf 1144021520219095098) (lf 132503030833321) (lf 132503030833321)) (node (lf 8043744303020015894674) (lf 1008900885806055464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177961) (lf 16577708126) (lf 16175177961) (lf 16175177961))) (node (node (lf 51129237069837) (lf 3277151) (lf 8707854091473201627184) (lf 51129237069837)) (node (lf 12416622745) (lf 92369177608216) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344028) (lf 9150539925943575281722) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974935) (lf 7674566185375712411656) (lf 974935) (lf 974935))) (node (node (lf 122606218043535) (lf 13087703092) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 102266661453876) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 9396215820) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345131196) (lf 8117288045344570212364) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1335429) (lf 70927023841345) (lf 9445669791436188024844) (lf 1335429)) (node (lf 10625756967207516225564) (lf 16913031292) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356260913) (lf 136352327729216) (lf 35738356260913) (lf 35738356260913)) (node (lf 13208400238713586335782) (lf 16577052686) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1215997190170861574) (lf 3211535) (lf 9445453623052120358932) (lf 1215997190170861574)) (node (lf 19998916654) (lf 117659288035414) (lf 19998916654) (lf 19998916654)) (node (lf 876635) (lf 9371783744745506291740) (lf 876635) (lf 876635)) (node (lf 1639378441600868458) (lf 1044933531652653104) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 18143619751945) (lf 3178813) (lf 7674638256163890004000) (lf 18143619751945)) (node (lf 4094074901) (lf 1080980471888609364) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568553951430) (lf 1026919682630516788) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818463007429755056) (lf 1062971569863491678) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 103914386186381) (lf 3441009) (lf 127556637229126) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 138548935098396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099679) (lf 9298276037806919712880) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389615723) (lf 9445624753240890982408) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 81373256810629) (lf 70926084087873) (lf 84671925010446) (lf 81373256810629)) (node (lf 1008911880453079196) (lf 878288799225069596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421857) (lf 139653010145376) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642343) (lf 1044916484390150164) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10134659219) (lf 3162395) (lf 8707800032884510294036) (lf 10134659219)) (node (lf 3288719399) (lf 1008913530592428078) (lf 3288719399) (lf 3288719399)) (node (lf 14832738445) (lf 9150611967044938924060) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007367613317292) (lf 16577511494) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 828750302635278484) (lf 3342661) (lf 8707800039481580060704) (lf 828750302635278484)) (node (lf 1515699) (lf 1117015862219309152) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 1080980470345105492) (lf 14832853147) (lf 14832853147)) (node (lf 1859795) (lf 5682236760618164142088) (lf 1859795) (lf 1859795))) (node (node (lf 8117414157133615939724) (lf 3539321) (lf 8707854109065387671632) (lf 8117414157133615939724)) (node (lf 11658900736126696767516) (lf 95668786282536) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 53332555735073) (lf 846775145363636232) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889558125) (lf 8560289124092278980616) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355835527) (lf 141304224686273) (lf 8191246159524894654478) (lf 13355835527)) (node (lf 11745435815) (lf 1116999920441557020) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 7084360455804573614104) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835916005) (lf 1112511164086730778) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516071190675) (lf 3309861) (lf 8560009910810986151962) (lf 99516071190675)) (node (lf 62126769446959) (lf 864793392365174842) (lf 62126769446959) (lf 62126769446959)) (node (lf 15034097868) (lf 1008900885134966814) (lf 15034097868) (lf 15034097868)) (node (lf 70926084186217) (lf 990906279244038224) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 8043618172539944263818) (lf 3359063) (lf 8191246178216592326704) (lf 8043618172539944263818)) (node (lf 4362543157) (lf 1135039056821846128) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 1117019162968784998) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114405) (lf 8191020976244990836744) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282395) (lf 13087473688) (lf 8560289170271767347292) (lf 105014166282395)) (node (lf 139101174472877) (lf 14362706006) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564942032) (lf 806222408020246540) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139105067049149) (lf 5903651734897633214476) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1155211) (lf 3293443) (lf 9445777878926756741134) (lf 1155211)) (node (lf 57727649128457) (lf 94569275416616) (lf 57727649128457) (lf 57727649128457)) (node (lf 126458200121538) (lf 783720903631814684) (lf 126458200121538) (lf 126458200121538)) (node (lf 7315742819) (lf 1044933530578911264) (lf 7315742819) (lf 7315742819))) (node (node (lf 2080579607) (lf 3309873) (lf 8117504225823265783834) (lf 2080579607)) (node (lf 8855301943827497320616) (lf 1008913531800387648) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241820693) (lf 8412499016312405999656) (lf 6241820693) (lf 6241820693)) (node (lf 17248952553) (lf 16577790056) (lf 17248952553) (lf 17248952553))) (node (node (lf 51129505521685) (lf 3490145) (lf 114361826410556) (lf 51129505521685)) (node (lf 16711688377) (lf 116558433779736) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 9371900858127027437632) (lf 1826911) (lf 1826911)) (node (lf 2023639) (lf 8560009900915381501960) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843104918) (lf 13087801408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 125356405981236) (lf 8523358271) (lf 8523358271)) (node (lf 827491) (lf 999897532962947084) (lf 827491) (lf 827491)) (node (lf 9445872510601273245884) (lf 96766418878476) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1335431) (lf 70927023743073) (lf 129751768203276) (lf 1335431)) (node (lf 106113677910173) (lf 711652313336627224) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 125358553464916) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108608643271) (lf 1044933529370951694) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9961593105864873598982) (lf 3326223) (lf 103364025614356) (lf 9961593105864873598982)) (node (lf 163834346553390) (lf 126456924831846) (lf 163834346553390) (lf 163834346553390)) (node (lf 1925325) (lf 9150449837458353291292) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 12616958003) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330428896601853558792) (lf 3326269) (lf 8117414157129253093408) (lf 10330428896601853558792)) (node (lf 134702591025301) (lf 1135023667417153620) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 954865387127341114) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 1153049059969204328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638229) (lf 3391859) (lf 9445723866517553774662) (lf 103914654638229)) (node (lf 35738222026805) (lf 98966650126366) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008928926708973726) (lf 135802974158899) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17114833147) (lf 8560226073697495678984) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4764803079) (lf 141304359002337) (lf 87970459942926) (lf 4764803079)) (node (lf 124256760676515) (lf 878297595318222876) (lf 124256760676515) (lf 124256760676515)) (node (lf 141300197744801) (lf 139653278580836) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500754985) (lf 792718200235491354) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161240211) (lf 3293467) (lf 127553281785876) (lf 14161240211)) (node (lf 11142112670088899641358) (lf 1116999921649516590) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6376005711) (lf 9150666010240467468316) (lf 6376005711) (lf 6376005711)) (node (lf 17114734823) (lf 999907980940656710) (lf 17114734823) (lf 17114734823))) (node (node (lf 1269787) (lf 3195211) (lf 127554087092256) (lf 1269787)) (node (lf 2023609) (lf 1144037459983581280) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 1008923975818674262) (lf 14698569883) (lf 14698569883)) (node (lf 2007157) (lf 7674485120582419595272) (lf 2007157) (lf 2007157))) (node (node (lf 18144022454287) (lf 3391869) (lf 9445777915210640457808) (lf 18144022454287)) (node (lf 106115557187757) (lf 123156577386536) (lf 106115557187757) (lf 106115557187757)) (node (lf 12987084341976450596896) (lf 936847137911209992) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926889361469) (lf 9445777875628221857800) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1122313) (lf 141303956119745) (lf 8560226076996030562318) (lf 1122313)) (node (lf 15503515811) (lf 878300893987373086) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 7084261378811794538524) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835915945) (lf 1153019921233346586) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117110136316053) (lf 3457321) (lf 7674638252865355120666) (lf 117110136316053)) (node (lf 1369155863667154990) (lf 1008908580441292858) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5839167571) (lf 7084387480700872769566) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 999913474472263760) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143888236565) (lf 3178845) (lf 8191291214212866113584) (lf 18143888236565)) (node (lf 4362543145) (lf 1135043454868357240) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 1144050656337707128) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549845) (lf 7674539163777948139528) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282383) (lf 13087522846) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 16107536496) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214430625952) (lf 1112477078286237708) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304224653533) (lf 7674539165976971395084) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 17985404941) (lf 3547567) (lf 7305604288900155785236) (lf 17985404941)) (node (lf 128104447402121) (lf 1008913530189774888) (lf 128104447402121) (lf 128104447402121)) (node (lf 663623) (lf 954857689472204828) (lf 663623) (lf 663623)) (node (lf 1007723) (lf 1153057305031344160) (lf 1007723) (lf 1007723))) (node (node (lf 10268893331) (lf 3473717) (lf 9445669799132769419290) (lf 10268893331)) (node (lf 1080969475564863656) (lf 1080971125838446656) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134155184283858) (lf 8412580081105698816040) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248952497) (lf 17181335680) (lf 17248952497) (lf 17248952497))) (node (node (lf 33537050976269) (lf 3424615) (lf 129754989428796) (lf 33537050976269)) (node (lf 1531963) (lf 86871887822876) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 9298239982621621616704) (lf 69825364418591) (lf 69825364418591)) (node (lf 13872528070710259515448) (lf 96766150443016) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1318945) (lf 14362894422) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 116560715481146) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 1153019920293822476) (lf 7852630117) (lf 7852630117)) (node (lf 14093889002893308837950) (lf 8560136003903971360780) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 1597579) (lf 70926889590881) (lf 8707908114877520871436) (lf 1597579)) (node (lf 123708011454623) (lf 878307490654584856) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862469153) (lf 139652204838996) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504007367) (lf 1112477078823108628) (lf 15504007367) (lf 15504007367))) (node (node (lf 95668115988618) (lf 3326229) (lf 108861583835156) (lf 95668115988618)) (node (lf 130304812884109) (lf 136352529481848) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925339) (lf 8265105201110486532124) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 1112510066856788028) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84122774184073) (lf 3440961) (lf 7674737335355692335136) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 1035945575126450262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255152219) (lf 954868685662224448) (lf 8255152219) (lf 8255152219)) (node (lf 2007251) (lf 6936606350433440595976) (lf 2007251) (lf 2007251))) (node (node (lf 121508719763613) (lf 3539315) (lf 9445777909713082318918) (lf 121508719763613)) (node (lf 68723570860085) (lf 117658348077086) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 806225706286743560) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 122054918258696) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4764917767) (lf 141304358969537) (lf 7674638246268285353998) (lf 4764917767)) (node (lf 160535408967720) (lf 954848892238331932) (lf 160535408967720) (lf 160535408967720)) (node (lf 106115557105825) (lf 138555109113976) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129454227497) (lf 1112503467505221658) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 29139004497941) (lf 3440927) (lf 8707854076080038838292) (lf 29139004497941)) (node (lf 12819243183) (lf 954870335466537012) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 9372062967922403770396) (lf 6375989263) (lf 6375989263)) (node (lf 17114685615) (lf 1062958375723958342) (lf 17114685615) (lf 17114685615))) (node (node (lf 10404224882845128286226) (lf 3342667) (lf 8560280130087163756576) (lf 10404224882845128286226)) (node (lf 1564839) (lf 1117018065000661092) (lf 1564839) (lf 1564839)) (node (lf 68725718605909) (lf 1117015864433901664) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131061) (lf 8559928836122088685576) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121423) (lf 3359103) (lf 129757136912476) (lf 34636831121423)) (node (lf 139100906021045) (lf 136350717116456) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 16577003528) (lf 123710025212065) (lf 123710025212065)) (node (lf 114852675792889672658419804) (lf 5682263784414951669772) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 92919001325703) (lf 9482770506747171569856) (lf 122055320911886) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 1008913529518686238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 827477) (lf 8412426952121298173980) (lf 827477) (lf 827477)) (node (lf 136905372803241) (lf 936847139521822752) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117110136283269) (lf 3244331) (lf 8560081968405024210970) (lf 117110136283269)) (node (lf 106114751783081) (lf 1080971125435793466) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916691) (lf 810742502201393192) (lf 14295916691) (lf 14295916691)) (node (lf 70926083956785) (lf 14765416540) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 15944730714125) (lf 3293533) (lf 127555160834096) (lf 15944730714125)) (node (lf 8120639529) (lf 1144052853146370172) (lf 8120639529) (lf 8120639529)) (node (lf 121510330736797) (lf 9298185932829023305780) (lf 121510330736797) (lf 121510330736797)) (node (lf 16443416757) (lf 8559982879317617229832) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218076311) (lf 1597612) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697948) (lf 102266258800686) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789603) (lf 891811141905858572) (lf 15369789603) (lf 15369789603)) (node (lf 139104664527037) (lf 8559982881516640485388) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 95118293049477) (lf 3227913) (lf 8559982885914686996500) (lf 95118293049477)) (node (lf 128105521160329) (lf 1135014319756378152) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047012361) (lf 1116987276057837596) (lf 7047012361) (lf 7047012361)) (node (lf 1925347) (lf 936847140595564592) (lf 1925347) (lf 1925347))) (node (node (lf 10671546515) (lf 3424567) (lf 129752707727386) (lf 10671546515)) (node (lf 417811) (lf 1135014321366990912) (lf 417811) (lf 417811)) (node (lf 134155184283796) (lf 9150611973642008690728) (lf 134155184283796) (lf 134155184283796)) (node (lf 132507057856689) (lf 1044956066809086003) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85837127663781805736280084) (lf 3195245) (lf 114362497499206) (lf 85837127663781805736280084)) (node (lf 8254873627) (lf 98966515908636) (lf 8254873627) (lf 8254873627)) (node (lf 105785658228184424395685918) (lf 9150611997831264501844) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141303956185273) (lf 8117414143935113560072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53328528793625) (lf 15302418532) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 131953878499386) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 891811142040076302) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358756543) (lf 8560181039900245147660) (lf 141304358756543) (lf 141304358756543)))))) (node (node (node (node (node (lf 1106053) (lf 70927023841401) (lf 8191291194421656813580) (lf 1106053)) (node (lf 53330676293657) (lf 16644137080) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325167) (lf 123158187999296) (lf 17114325167) (lf 17114325167)) (node (lf 134156258156770) (lf 9529876494) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 7527046286980775231620) (lf 3293453) (lf 8117288049742616723476) (lf 7527046286980775231620)) (node (lf 8560118009301034123400) (lf 105564660129856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1477237857751449608) (lf 8412553052910864777244) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 68727060930661) (lf 990890336124108848) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7895918115861830975622) (lf 3440955) (lf 9445723842328297963546) (lf 7895918115861830975622)) (node (lf 1482805) (lf 1008922877850550356) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 837768498280611892) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419314353) (lf 1153057309057876060) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 86322065875085) (lf 3285391) (lf 9445669823322025230406) (lf 86322065875085)) (node (lf 138001528610971) (lf 125354795368476) (lf 138001528610971) (lf 138001528610971)) (node (lf 123710025162911) (lf 9150621013826612281444) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315186360) (lf 8191246156226359771144) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 9463472261) (lf 70926621089889) (lf 9445399576558056931342) (lf 9463472261)) (node (lf 864779649745649816) (lf 1080971123154092056) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268019740704) (lf 131956428636256) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500755045) (lf 9932529684) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5570207763) (lf 3473689) (lf 8117504222524730900500) (lf 5570207763)) (node (lf 129754989961356) (lf 878300895061114926) (lf 129754989961356) (lf 129754989961356)) (node (lf 15906513101) (lf 9298167905236374257692) (lf 15906513101) (lf 15906513101)) (node (lf 8855504637150434525356) (lf 13288128563) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101715631349897) (lf 3227973) (lf 8117504229121800667168) (lf 101715631349897)) (node (lf 417831) (lf 1035951072684589152) (lf 417831) (lf 417831)) (node (lf 14967087323) (lf 963886880033259604) (lf 14967087323) (lf 14967087323)) (node (lf 2056419) (lf 8190984947447971807240) (lf 2056419) (lf 2056419))) (node (node (lf 6936696433977169445004) (lf 3449251) (lf 129756331606096) (lf 6936696433977169445004)) (node (lf 68723570810909) (lf 138549069316126) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689952801) (lf 792708304630841352) (lf 53332689952801) (lf 53332689952801)) (node (lf 9372081034554964132026) (lf 8560280116893024223240) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13355786375) (lf 141304224751841) (lf 8560136005003482988558) (lf 13355786375)) (node (lf 6912548903) (lf 1026927927893983260) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 7822122132363240767512) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642281) (lf 990876586591281178) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10182981046451145187346) (lf 3178789) (lf 7674566195271317061658) (lf 10182981046451145187346)) (node (lf 1450033) (lf 1080971125033140276) (lf 1450033) (lf 1450033)) (node (lf 1513271053890756686) (lf 864785697058848798) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139654084739246) (lf 13959618640) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 120407194837147) (lf 3342673) (lf 9445795903220870905888) (lf 120407194837147)) (node (lf 2023575) (lf 1135033563021803622) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 1117018063457157220) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 7674512142180183867400) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550765582) (lf 3539327) (lf 129757942218856) (lf 86441664369572614550765582)) (node (lf 106115557138589) (lf 12483657786) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709890896033) (lf 1112516660436992008) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224768189) (lf 81373255860236) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 756688309476966532) (lf 3195139) (lf 9445723835731228196878) (lf 756688309476966532)) (node (lf 3288670217) (lf 1134993976845107230) (lf 3288670217) (lf 3288670217)) (node (lf 6912794631) (lf 7822176177757792567324) (lf 6912794631) (lf 6912794631)) (node (lf 1117024664621465768) (lf 990879885126164512) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 108861986488346) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 954870336271843392) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 1026915284315570216) (lf 1744981) (lf 1744981)) (node (lf 17248952557) (lf 15570108467) (lf 17248952557) (lf 17248952557))) (node (node (lf 51131384569883) (lf 3318163) (lf 8560289146082511536176) (lf 51131384569883)) (node (lf 16711622837) (lf 11543969816) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 9298185936127558189114) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2040055) (lf 87970057289736) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592719) (lf 12483387450) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 105565196386356) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 16577036300) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 8560009903114404757516) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597573) (lf 70927023808625) (lf 120955675049996) (lf 1597573)) (node (lf 10625756967207516225560) (lf 17046790270) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738356260897) (lf 138551351017536) (lf 35738356260897) (lf 35738356260897)) (node (lf 108203214755541699262988326) (lf 990890333842407438) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1216014782356905990) (lf 3244303) (lf 7305703368091958116372) (lf 1216014782356905990)) (node (lf 19999309870) (lf 123156846174304) (lf 19999309870) (lf 19999309870)) (node (lf 181426532859982) (lf 7822284264148849655836) (lf 181426532859982) (lf 181426532859982)) (node (lf 1639378441399517284) (lf 1062947930162167856) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 31338296188949) (lf 3195197) (lf 96767761055776) (lf 31338296188949)) (node (lf 7852236853) (lf 1117009265149542484) (lf 7852236853) (lf 7852236853)) (node (lf 1108007568553951382) (lf 1135006073687605300) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007733) (lf 1153043562411065438) (lf 1007733) (lf 1007733))) (node (node (lf 121506572230797) (lf 3457393) (lf 129755660517446) (lf 121506572230797)) (node (lf 1126003273486450842) (lf 139648446742556) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699612319) (lf 9372063014101892137072) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389615675) (lf 114358336749576) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1105927) (lf 116061638510494949099438144) (lf 9445426598155821203470) (lf 1105927)) (node (lf 1008911880453079192) (lf 94568470110236) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744829) (lf 131956697071716) (lf 141300197744829) (lf 141300197744829)) (node (lf 7584161895) (lf 1044933529773604884) (lf 7584161895) (lf 7584161895))) (node (node (lf 10403094675) (lf 3195163) (lf 9445669795834234535956) (lf 10403094675)) (node (lf 3288719375) (lf 1026927929101942830) (lf 3288719375) (lf 3288719375)) (node (lf 15906480269) (lf 9298185919634883772444) (lf 15906480269) (lf 15906480269)) (node (lf 16175161575) (lf 990900775847247923) (lf 16175161575) (lf 16175161575))) (node (node (lf 828746454143238280) (lf 3162439) (lf 9445669802431304302624) (lf 828746454143238280)) (node (lf 1564857) (lf 1117015865977405536) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 1117009267364134996) (lf 14967070931) (lf 14967070931)) (node (lf 1859763) (lf 5903597689503081414664) (lf 1859763) (lf 1859763))) (node (node (lf 8117414155484147122316) (lf 3187075) (lf 9445723872015111913552) (lf 8117414155484147122316)) (node (lf 11658900734477227950108) (lf 102265856147496) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 70925010313249) (lf 891787497708085256) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889558109) (lf 8707863076682223829000) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 13355901063) (lf 141304224555201) (lf 114358739402766) (lf 13355901063)) (node (lf 11342766215) (lf 1134992877333479452) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545760) (lf 7822284261949826400280) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608659625) (lf 1044919782925033498) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516339658901) (lf 3326245) (lf 8707583863400931000346) (lf 99516339658901)) (node (lf 62126769446953) (lf 878307492936286266) (lf 62126769446953) (lf 62126769446953)) (node (lf 16107839692) (lf 1026915283644481566) (lf 16107839692) (lf 16107839692)) (node (lf 62129722695761) (lf 1112510068198965328) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8043618171440365453450) (lf 3408215) (lf 8560181059691454447664) (lf 8043618171440365453450)) (node (lf 3825639465) (lf 1135039060579942512) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 1135039059036438640) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114389) (lf 8559955857719852957704) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326811) (lf 10470121500) (lf 9445777921807710224476) (lf 122606352326811)) (node (lf 139101174472861) (lf 15033794656) (lf 139101174472861) (lf 139101174472861)) (node (lf 1013431976714698912) (lf 806229005090111500) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224719085) (lf 6493947545257412608012) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1171595) (lf 3318163) (lf 9445795893325266255886) (lf 1171595)) (node (lf 89464347826477860678582280) (lf 107213927809064) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117661100425350) (lf 810742501396086812) (lf 117661100425350) (lf 117661100425350)) (node (lf 8255283307) (lf 1062947929088426016) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838675991) (lf 3375413) (lf 8191291202118238208026) (lf 5838675991)) (node (lf 1080961229026328744) (lf 1026927930309902400) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308438262509879316) (lf 9150368779262130241576) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16175145169) (lf 15839158380) (lf 16175145169) (lf 16175145169))) (node (node (lf 33537319477261) (lf 3514795) (lf 120958896275516) (lf 33537319477261)) (node (lf 12416524441) (lf 123155503644696) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 9150611986836148224064) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 8707583853505326350344) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104910) (lf 14228217940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 131953475846196) (lf 4228341791) (lf 4228341791)) (node (lf 7315726437) (lf 1112511163147206668) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 8117360102938608271372) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597575) (lf 70927023743041) (lf 140746884644876) (lf 1597575)) (node (lf 123705863954589) (lf 94568201674776) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567473) (lf 126458065109076) (lf 70922862567473) (lf 70922862567473)) (node (lf 15638257863) (lf 1062947927880466446) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 3178773) (lf 8117414150532183326740) (lf 96217938911367)) (node (lf 103915728511117) (lf 131952939196528) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679499) (lf 8412670146501176623132) (lf 1679499) (lf 1679499)) (node (lf 132507057823917) (lf 12617932860) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330428900450345598984) (lf 3350935) (lf 8191201133424225517600) (lf 10330428900450345598984)) (node (lf 134702859460757) (lf 1144030866671910996) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 1026922981165400122) (lf 1794139) (lf 1794139)) (node (lf 2023669) (lf 1153051258992459884) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682645) (lf 3424627) (lf 8560289158177139441734) (lf 121506840682645)) (node (lf 35738222026781) (lf 102265185058846) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144037465621479582) (lf 2023475) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16980599019) (lf 8707800026287440527368) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1543626759) (lf 141304359002305) (lf 8560009904213916385294) (lf 1543626759)) (node (lf 6778429481) (lf 878300893853155356) (lf 6778429481) (lf 6778429481)) (node (lf 106115557171377) (lf 136355548954736) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047274537) (lf 1112492472388780058) (lf 7047274537) (lf 7047274537))) (node (node (lf 7748434236364146507923) (lf 3326235) (lf 129752305074196) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 1135014320159031342) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 9298239962830412316700) (lf 5436465167) (lf 5436465167)) (node (lf 16175128751) (lf 1044943972181000243) (lf 16175128751) (lf 16175128751))) (node (node (lf 32437673631771) (lf 3244363) (lf 129753110380576) (lf 32437673631771)) (node (lf 1564851) (lf 1144037463741677664) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 1026938374328189014) (lf 16846119067) (lf 16846119067)) (node (lf 8389599349) (lf 78074452492296) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165851) (lf 3416479) (lf 9445795929609149972560) (lf 52229017165851)) (node (lf 106115557187741) (lf 125355600674856) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976316379168) (lf 1112503466297262088) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 68727329366109) (lf 7305550241306580729868) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2751537159) (lf 141303419248833) (lf 8707800029585975410702) (lf 2751537159)) (node (lf 11745419399) (lf 837756401438113822) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 7822131141761518780444) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 1153057304628690970) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516339626117) (lf 3522857) (lf 96767358402586) (lf 99516339626117)) (node (lf 1369155863667154984) (lf 1008913531397734458) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 12470404365078758055954) (lf 8855301933377975222302) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 62129722499121) (lf 1044949474772582480) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18143888236557) (lf 3195229) (lf 8560226095687728234544) (lf 18143888236557)) (node (lf 4362543129) (lf 1135043458626453624) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 1144052855360962684) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549813) (lf 84671522357256) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 11275427880) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905906333) (lf 16644407416) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040483) (lf 806241099718197260) (lf 6913040483) (lf 6913040483)) (node (lf 141304224653501) (lf 84671790792716) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2195469) (lf 3383707) (lf 7674539170375017906196) (lf 2195469)) (node (lf 101716705222793) (lf 1026927928699289640) (lf 101716705222793) (lf 101716705222793)) (node (lf 860231) (lf 1008900885000749084) (lf 860231) (lf 860231)) (node (lf 1941739) (lf 891809487940640816) (lf 1941739) (lf 1941739))) (node (node (lf 10671562903) (lf 3522869) (lf 120956614574106) (lf 10671562903)) (node (lf 1466419) (lf 1116998270033264704) (lf 1466419) (lf 1466419)) (node (lf 120960574963860) (lf 8412670153098246389800) (lf 120960574963860) (lf 120960574963860)) (node (lf 16174948529) (lf 17181892736) (lf 16174948529) (lf 16174948529))) (node (node (lf 51129237020685) (lf 3457383) (lf 140750105870396) (lf 51129237020685)) (node (lf 4094124059) (lf 92369446043676) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424664186958) (lf 9298276011418640646208) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 13872496543863466164280) (lf 8560081958509419560968) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 35736342749213) (lf 15033524320) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 123157785346106) (lf 12953575611) (lf 12953575611)) (node (lf 893029) (lf 806232303759261710) (lf 893029) (lf 893029)) (node (lf 17249067259) (lf 7674737324360576057356) (lf 17249067259) (lf 17249067259))))) (node (node (node (node (lf 1335443) (lf 70926889590849) (lf 9445777877827245113356) (lf 1335443)) (node (lf 106113677893785) (lf 954870333587488792) (lf 106113677893785) (lf 106113677893785)) (node (lf 96716463925156082222497824) (lf 123159664394326) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15503777959) (lf 891794094777851924) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 3227927) (lf 8117459186528457113620) (lf 783713206178758790)) (node (lf 103365905588364) (lf 138550008963196) (lf 103365905588364) (lf 103365905588364)) (node (lf 1794187) (lf 9371909845535072895004) (lf 1794187) (lf 1794187)) (node (lf 130307497500845) (lf 1044938479656304700) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520954929289) (lf 3522881) (lf 108862389141536) (lf 88520954929289)) (node (lf 1098979476296319124) (lf 1080981571400237142) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869851) (lf 1026926279700283456) (lf 6241869851) (lf 6241869851)) (node (lf 2007219) (lf 7305541231908302716936) (lf 2007219) (lf 2007219))) (node (node (lf 103914386137229) (lf 3252619) (lf 9445795924111591833670) (lf 103914386137229)) (node (lf 68723570860061) (lf 123155906297886) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 693629112828510216) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816731) (lf 127552476479496) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4765048839) (lf 141304358904033) (lf 96766553096206) (lf 4765048839)) (node (lf 19596607540) (lf 954870333855924252) (lf 19596607540) (lf 19596607540)) (node (lf 141300197728433) (lf 139654620758136) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121032805) (lf 10335182874) (lf 8121032805) (lf 8121032805))) (node (node (lf 46731190542357) (lf 3178785) (lf 8560289130689348747284) (lf 46731190542357)) (node (lf 11879702671) (lf 963877534721294388) (lf 11879702671) (lf 11879702671)) (node (lf 1712209) (lf 9372080982320913285148) (lf 1712209) (lf 1712209)) (node (lf 17114652847) (lf 1153030364848504883) (lf 17114652847) (lf 17114652847))) (node (node (lf 10404368998033204142098) (lf 3178833) (lf 8707854082677108604960) (lf 10404368998033204142098)) (node (lf 1564823) (lf 1135032463510175844) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 1135030262943416416) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389566565) (lf 8707502788712033533960) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 3383707) (lf 140752253354076) (lf 52229017165839)) (node (lf 103916399599773) (lf 138549740404776) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490641) (lf 990866690986631176) (lf 141302345490641) (lf 141302345490641)) (node (lf 114852675792889672658419772) (lf 5903624713299868942348) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 92919001325701) (lf 9482770506746634698944) (lf 127552879132686) (lf 92919001325701)) (node (lf 1384489) (lf 1080950781316562974) (lf 1384489) (lf 1384489)) (node (lf 21744091220) (lf 9297870667660967264284) (lf 21744091220) (lf 21744091220)) (node (lf 1117024664621465828) (lf 10737836064) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 6641530511650192507012) (lf 3260715) (lf 103364428267546) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 1116994971498381370) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602707) (lf 837764099965665320) (lf 14698602707) (lf 14698602707)) (node (lf 13577380161132188991568) (lf 16577691740) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 33537051025429) (lf 3342685) (lf 129754184122416) (lf 33537051025429)) (node (lf 8120639513) (lf 1144052856904466556) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 7896161328929044070458) (lf 139103053717661) (lf 139103053717661)) (node (lf 991351) (lf 8707556831907562078216) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 11678081070) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 105564793733166) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 936847138179645452) (lf 15772475619) (lf 15772475619)) (node (lf 139104664395965) (lf 6936696424625011425292) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 774704907278172292) (lf 3178765) (lf 6493974571253223391252) (lf 774704907278172292)) (node (lf 828759099802173576) (lf 95669055479854) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 860241) (lf 1135001674567352348) (lf 860241) (lf 860241)) (node (lf 2056427) (lf 11811577904) (lf 2056427) (lf 2056427))) (node (node (lf 14429642899) (lf 3506487) (lf 140747824168986) (lf 14429642899)) (node (lf 1482931) (lf 1144019867797536832) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 8855473075661373751336) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 1044956071842349148) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88521223397525) (lf 3244397) (lf 8117504250012521594950) (lf 88521223397525)) (node (lf 94905178124558541550665754) (lf 102265050841116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195735) (lf 9298239993616737894484) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153058410315284712) (lf 8560136001704948105224) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 53330676293663) (lf 15436177510) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 136351925076026) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 1112497969141694478) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17114816735) (lf 8707754992490189996044) (lf 17114816735) (lf 17114816735)))))) (node (node (node (node (node (lf 1138821) (lf 70927023841393) (lf 8560226075896518934540) (lf 1138821)) (node (lf 10625612834976808796184) (lf 16644595832) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325151) (lf 125357211287616) (lf 17114325151) (lf 17114325151)) (node (lf 134156258181349) (lf 12013649934) (lf 134156258181349) (lf 134156258181349))) (node (node (lf 1171471) (lf 3326221) (lf 8560009907512451268628) (lf 1171471)) (node (lf 1044936280432255112) (lf 116559776407636) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 745551) (lf 9150422815860589019164) (lf 745551) (lf 745551)) (node (lf 13429788193594314408036) (lf 1112510066051481648) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1253401) (lf 3506491) (lf 8560289133987883630618) (lf 1253401)) (node (lf 4094107701) (lf 1026937276360065108) (lf 4094107701) (lf 4094107701)) (node (lf 118211661586583) (lf 864790096044884020) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 1044957171353976926) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 103914386186389) (lf 3375473) (lf 120959567364166) (lf 103914386186389)) (node (lf 855787295844221082) (lf 131951865233436) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 9150666049822886068324) (lf 140202833862815) (lf 140202833862815)) (node (lf 2056315) (lf 8560181037701221892104) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 70926621089857) (lf 6493947546356924235790) (lf 10000343173)) (node (lf 1008894837821505688) (lf 1116999920173121560) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228420168508112928) (lf 136354475212896) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7047274597) (lf 12013699092) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812127763) (lf 3490073) (lf 8191291198819703324692) (lf 1812127763)) (node (lf 1062952877965025420) (lf 878307492130979886) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027432077) (lf 9371954881531346681884) (lf 14027432077) (lf 14027432077)) (node (lf 9298240007368015970476) (lf 13289021510) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6789122479188201341064) (lf 3260741) (lf 8191291205416773091360) (lf 6789122479188201341064)) (node (lf 417815) (lf 1080987065200279648) (lf 417815) (lf 417815)) (node (lf 14832853203) (lf 1008922876307046484) (lf 14832853203) (lf 14832853203)) (node (lf 2056403) (lf 8559919828922833928200) (lf 2056403) (lf 2056403))) (node (node (lf 8117288054694580748428) (lf 3473785) (lf 140751448047696) (lf 8117288054694580748428)) (node (lf 11658630518499585720348) (lf 139648580960286) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 70925010329633) (lf 806241099449761800) (lf 70925010329633) (lf 70925010329633)) (node (lf 2072701) (lf 8707854069482969071624) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 141304224751809) (lf 108861181181966) (lf 10134610055)) (node (lf 6912598055) (lf 1080971123422527516) (lf 6912598055) (lf 6912598055)) (node (lf 141300197630113) (lf 7822131139562495524888) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584161833) (lf 990890334647713818) (lf 7584161833) (lf 7584161833))) (node (node (lf 10182981059645553156114) (lf 3195173) (lf 87971265249306) (lf 10182981059645553156114)) (node (lf 35737416622121) (lf 1116999922052169780) (lf 35737416622121) (lf 35737416622121)) (node (lf 132506252353741) (lf 954857689606422558) (lf 132506252353741) (lf 132506252353741)) (node (lf 139653682086062) (lf 16577593424) (lf 139653682086062) (lf 139653682086062))) (node (node (lf 6862900449933387776138) (lf 3227987) (lf 103365904662576) (lf 6862900449933387776138)) (node (lf 9076653869361316282518) (lf 1117024658312331376) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 1135032461966671972) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7852433461) (lf 81372987424776) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357615255) (lf 3309953) (lf 140753058660456) (lf 88521357615255)) (node (lf 139101174472885) (lf 12886310976) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345474209) (lf 1062947927477813256) (lf 141302345474209) (lf 141302345474209)) (node (lf 139105067180253) (lf 8117234002149041668108) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 92369178402950) (lf 3227907) (lf 8560289127390813863950) (lf 92369178402950)) (node (lf 7046832169) (lf 1144001176099864606) (lf 7046832169) (lf 7046832169)) (node (lf 12027736550504854511622) (lf 8486258964412544385052) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1117024664621449384) (lf 1112510064977739808) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7822230220957885309060) (lf 3211569) (lf 8560181047596826542106) (lf 7822230220957885309060)) (node (lf 132504104607913) (lf 963877535526600768) (lf 132504104607913) (lf 132504104607913)) (node (lf 6241820755) (lf 1035922483570327592) (lf 6241820755) (lf 6241820755)) (node (lf 16175177937) (lf 15570722920) (lf 16175177937) (lf 16175177937))) (node (node (lf 18143888187405) (lf 3342687) (lf 8707908134668730171440) (lf 18143888187405)) (node (lf 12953526441) (lf 98966247473176) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 8855392024062220468288) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089207) (lf 8117288043145546956808) (lf 2089207) (lf 2089207))) (node (node (lf 7010483411371519295630) (lf 13087752250) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592303) (lf 116560312827956) (lf 4362592303) (lf 4362592303)) (node (lf 7315693667) (lf 990890333708189708) (lf 7315693667) (lf 7315693667)) (node (lf 9445872513899808129212) (lf 9445453618654073847820) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1138823) (lf 70927023808609) (lf 122055186694156) (lf 1138823)) (node (lf 10625756967207516209176) (lf 17047249022) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738356162593) (lf 139650862661696) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238713586106406) (lf 1112510063769780238) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 1216014783430647814) (lf 3260687) (lf 96766955749396) (lf 1216014783430647814)) (node (lf 163834346553390) (lf 123158389948512) (lf 163834346553390) (lf 163834346553390)) (node (lf 1679555) (lf 8265006121918684200988) (lf 1679555) (lf 1679555)) (node (lf 1639378441600868452) (lf 891816085010481203) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10330320810210796666888) (lf 3277117) (lf 8560081971703559094304) (lf 10330320810210796666888)) (node (lf 93091568025198314593337364) (lf 1117009268907638868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 1144013272942362676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958547) (lf 1153057309192093790) (lf 958547) (lf 958547))) (node (node (lf 121508719730843) (lf 3482023) (lf 140750776959046) (lf 121508719730843)) (node (lf 1126004372998078618) (lf 92369580261406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 9372081028500401651824) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523833403) (lf 8117504215927661133832) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1006706695) (lf 141304359002361) (lf 6936696425724523053070) (lf 1006706695)) (node (lf 1008911880453062808) (lf 107213927710748) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115691323553) (lf 136354743648356) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243881) (lf 1044916485397217300) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161191059) (lf 3244315) (lf 120956211920916) (lf 14161191059)) (node (lf 26941189316623) (lf 1035935128356700206) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298815628) (lf 9371972895929856196636) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17114734827) (lf 990900781685899334) (lf 17114734827) (lf 17114734827))) (node (node (lf 828750302635278472) (lf 3490121) (lf 120957017227296) (lf 828750302635278472)) (node (lf 1515687) (lf 1135030260728823904) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 1135023665873649748) (lf 16846151899) (lf 16846151899)) (node (lf 1728691) (lf 6936615357632695353352) (lf 1728691) (lf 1728691))) (node (node (lf 8117414157133615890572) (lf 3219847) (lf 8560289163674697580624) (lf 8117414157133615890572)) (node (lf 11658900736126696718364) (lf 105564391079976) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 70925010214945) (lf 891811141637423112) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889492573) (lf 9445732839631948070920) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13356032135) (lf 141303956250849) (lf 8117504219226196017166) (lf 13356032135)) (node (lf 15503532199) (lf 1135014318951071772) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 8855301930079440338968) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136905372803303) (lf 1044933530176258074) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117108525703317) (lf 3375401) (lf 6936768489915630878746) (lf 117108525703317)) (node (lf 1369129474381430824) (lf 954865384912748602) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 131956429430988) (lf 1080958479173025822) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722695729) (lf 999913472794427443) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8043618172539877081226) (lf 3424599) (lf 114361021104176) (lf 8043618172539877081226)) (node (lf 3825639449) (lf 1144046256076603504) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441811996) (lf 1144046258291196016) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114357) (lf 6936669400828223897608) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357582479) (lf 13087506460) (lf 9445795936206219739228) (lf 88521357582479)) (node (lf 103915996946589) (lf 15302230116) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214564941984) (lf 1112473779751305228) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719069) (lf 6936669403027247153164) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1269899) (lf 3326211) (lf 5903651739295679725588) (lf 1269899)) (node (lf 97318121824393) (lf 878307491728326696) (lf 97318121824393) (lf 97318121824393)) (node (lf 126457193447558) (lf 837764099160358940) (lf 126457193447558) (lf 126457193447558)) (node (lf 893035) (lf 1112518861070893088) (lf 893035) (lf 893035))) (node (node (lf 5838725143) (lf 3391797) (lf 8560226083593100328986) (lf 5838725143)) (node (lf 1080969475564880044) (lf 1035935129564659776) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510330785941) (lf 7084387486198430908456) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175145137) (lf 16577822828) (lf 16175145137) (lf 16175145137))) (node (node (lf 51129505521677) (lf 3309923) (lf 122058407919676) (lf 51129505521677)) (node (lf 16711622825) (lf 125354526933016) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 9298185939426093072448) (lf 53332690001951) (lf 53332690001951)) (node (lf 13872528070710259515496) (lf 9445453616455050592264) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8191210140627843072142) (lf 14228676692) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 138550545711156) (lf 8523341883) (lf 8523341883)) (node (lf 7315726437) (lf 1044933529236733964) (lf 7315726437) (lf 7315726437)) (node (lf 14093889002893577470014) (lf 103363488743436) (lf 14093889002893577470014) (lf 14093889002893577470014))))) (node (node (node (node (lf 1204363) (lf 70927023611969) (lf 8191345237617185357836) (lf 1204363)) (node (lf 106113677910169) (lf 878297595049787416) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 131955623329876) (lf 70922862567457) (lf 70922862567457)) (node (lf 15638257831) (lf 1153019920428040206) (lf 15638257831) (lf 15638257831))) (node (node (lf 86871016292486) (lf 3227925) (lf 8560136008302017871892) (lf 86871016292486)) (node (lf 130304812916909) (lf 131954482970736) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794243) (lf 9150539909450900865052) (lf 1794243) (lf 1794243)) (node (lf 139104396091565) (lf 16577429564) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330428900450345582600) (lf 3375425) (lf 8560136014899087638560) (lf 10330428900450345582600)) (node (lf 846777897163571348) (lf 1008923977362178134) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6376104027) (lf 1116994973712973882) (lf 6376104027) (lf 6376104027)) (node (lf 2056437) (lf 5682227753418909384712) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638221) (lf 3473779) (lf 8707863110767084290118) (lf 103914654638221)) (node (lf 68723839311931) (lf 105563719991326) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621446814) (lf 806221308240166920) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16980599003) (lf 9445669789237164769288) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2617368583) (lf 141304358969585) (lf 8707583856803861233678) (lf 2617368583)) (node (lf 19596214312) (lf 837755301926486044) (lf 19596214312) (lf 19596214312)) (node (lf 106115557171361) (lf 138554572243056) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642341) (lf 891797393312735258) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1220629) (lf 3490077) (lf 140747421515796) (lf 1220629)) (node (lf 11879702695) (lf 878304193998700596) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 9372026939125384740892) (lf 6375989319) (lf 6375989319)) (node (lf 17114734767) (lf 1044943977214443590) (lf 17114734767) (lf 17114734767))) (node (node (lf 32437539397651) (lf 3260747) (lf 140748226822176) (lf 32437539397651)) (node (lf 1466535) (lf 1035953271707844708) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 1144031964640034902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131109) (lf 8117206978352254140424) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022421519) (lf 3441021) (lf 122060555403356) (lf 18144022421519)) (node (lf 139101174472891) (lf 126455112319016) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212113) (lf 9127223304) (lf 123710025212113) (lf 123710025212113)) (node (lf 68727329235005) (lf 7674485122781442850828) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2751668233) (lf 9482770506747171700960) (lf 9445669792535699652622) (lf 2751668233)) (node (lf 15503581351) (lf 864777999202385950) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 7895918118056491204636) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 846764694902824992) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108525670533) (lf 3162411) (lf 8117360110635189665818) (lf 117108525670533)) (node (lf 97318524526761) (lf 1026927929907249210) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 9150449838557864919070) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153393) (lf 1062963873282097232) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 33537319477275) (lf 3244381) (lf 120958090969136) (lf 33537319477275)) (node (lf 8120705081) (lf 1144050654123114616) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 7822284277342989189172) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547861) (lf 8117261021547782684680) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 13087604776) (lf 122608365609119) (lf 122608365609119)) (node (lf 7084401006900703232156) (lf 16912842876) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1594332549051351139) (lf 846775145632071692) (lf 1594332549051351139) (lf 1594332549051351139)) (node (lf 141304224522429) (lf 8117261023746805940236) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 17985404941) (lf 3178761) (lf 84672327663636) (lf 17985404941)) (node (lf 128105521225897) (lf 1080971124227833896) (lf 128105521225897) (lf 128105521225897)) (node (lf 581641) (lf 1026915283510263836) (lf 581641) (lf 581641)) (node (lf 15906726115) (lf 891811144321777712) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893319) (lf 3359031) (lf 122056126218266) (lf 10268893319)) (node (lf 434227) (lf 1116999922857476160) (lf 434227) (lf 434227)) (node (lf 134154714497172) (lf 8486529186987256873000) (lf 134154714497172) (lf 134154714497172)) (node (lf 141303419347177) (lf 999920075568562268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 51131384569877) (lf 3539303) (lf 8560280145480326545468) (lf 51131384569877)) (node (lf 8254890043) (lf 11544002588) (lf 8254890043) (lf 8254890043)) (node (lf 105784551419033653416149022) (lf 9298167936022699835476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 13872528070710259417144) (lf 7305757404690416893960) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 53328528793629) (lf 15033983072) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 125356808634426) (lf 12953575599) (lf 12953575599)) (node (lf 958565) (lf 806241099852414990) (lf 958565) (lf 958565)) (node (lf 17249067231) (lf 108861046964236) (lf 17249067231) (lf 17249067231))))) (node (node (node (node (lf 1597587) (lf 70926889525345) (lf 7674512145478718750734) (lf 1597587)) (node (lf 123705863938201) (lf 1008913529116033048) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288241712) (lf 139652339056726) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076843046387410583718) (lf 891811142442729492) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 3375385) (lf 8560181044298291658772) (lf 1204243)) (node (lf 129754989985965) (lf 138551552737404) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925259) (lf 8412724189696705167388) (lf 1925259) (lf 1925259)) (node (lf 139104127393965) (lf 936857579513495603) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520954912905) (lf 3547567) (lf 8707755003485306273824) (lf 88520954912905)) (node (lf 1098981675319574676) (lf 1117010368419266646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6376087635) (lf 1080969475228827712) (lf 6376087635) (lf 6376087635)) (node (lf 2056439) (lf 7674476113383164837896) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 3375481) (lf 120960238452816) (lf 121506572181645)) (node (lf 35738221977629) (lf 125354929586206) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329693) (lf 806229004821676040) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114816699) (lf 129751499767816) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9597689991) (lf 141304358904001) (lf 8191147080333092323342) (lf 9597689991)) (node (lf 160535408967720) (lf 963877533110681628) (lf 160535408967720) (lf 160535408967720)) (node (lf 141300197728417) (lf 139654889193596) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500738601) (lf 12013748250) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801155093) (lf 3211553) (lf 9445777882225291624468) (lf 46732801155093)) (node (lf 11745419407) (lf 1008913530995081268) (lf 11745419407) (lf 11745419407)) (node (lf 6510223439) (lf 6862945487022662680606) (lf 6510223439) (lf 6510223439)) (node (lf 139654084772070) (lf 1153030368271532102) (lf 139654084772070) (lf 139654084772070))) (node (node (lf 10404369013426501156891) (lf 3211601) (lf 9445723845626832846880) (lf 10404369013426501156891)) (node (lf 2023615) (lf 1144039662764933220) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 1144037462198173792) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566549) (lf 9445372551661757775880) (lf 8389566549) (lf 8389566549))) (node (node (lf 52231030448159) (lf 3408255) (lf 127558247841886) (lf 52231030448159)) (node (lf 139100906021037) (lf 139649252048936) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025113761) (lf 990890333439754248) (lf 123710025113761) (lf 123710025113761)) (node (lf 114852675792889672658288700) (lf 6936642381429482881036) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 756688309476966532) (lf 9482770504547611443392) (lf 129751902421006) (lf 756688309476966532)) (node (lf 3288670247) (lf 1080971123556745246) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 9371657643955939688476) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 12013797408) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7822122132367603810436) (lf 3309867) (lf 8117414153830718210074) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 1116999922454822970) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 864785697729937448) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132188991536) (lf 14898937907) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 51129237069845) (lf 3162463) (lf 140749300564016) (lf 51129237069845)) (node (lf 12953526453) (lf 85772107743256) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 8412670162993851039802) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1040503) (lf 9445426594857286320136) (lf 1040503) (lf 1040503))) (node (node (lf 122606218076303) (lf 13087653934) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 131953073193006) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 9395658764) (lf 15504007331) (lf 15504007331)) (node (lf 139104127525053) (lf 7674566187574735667212) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 918820095354028164) (lf 3195149) (lf 6936696429023057936404) (lf 918820095354028164)) (node (lf 1044936280432255142) (lf 107214062059566) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 663561) (lf 1144008873822109724) (lf 663561) (lf 663561)) (node (lf 1941613) (lf 12013928496) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3522871) (lf 8191345245313766752282) (lf 10671546503)) (node (lf 1532083) (lf 1144021520621748288) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 9150620980841263448104) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419347121) (lf 1044956067815817308) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521223397517) (lf 3260781) (lf 8191291226307494019142) (lf 88521223397517)) (node (lf 105016045559963) (lf 105563585773596) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862875) (lf 9372026969911710318676) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445854497302812360888) (lf 7674737322161552801800) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 35736342732825) (lf 15436636262) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325087) (lf 138550948364346) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611234) (lf 936826793187762190) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17114587327) (lf 9445624755439914237964) (lf 17114587327) (lf 17114587327)))))))
set_option maxRecDepth 524288 in
private def p39606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac50692fb0ebe1e243f88917261326f44dd49fda1b210240f9806f00d606c41f489fd10064b9496481ab034e0e4405b80cd019e27844f6834b0e8e0c3c947841e93fb457c410880b103a409c0d8801b001e4b945008a0d140a1d9c2c1846d24a627c48a4864f08c227f286cd30921b216e48af92e51042202c40e8a01141a28143b3837124a61e0432d86550e9e27544fc823513c14366984903f93a2409e037806d204e43640d9903ea04f01bc03681b5037a409a984c1f300de01b495e81e90b72457c4058a0ca60f4a9457a53058eca0dbc3bf53038a46070c09e5301867a114297fc221089d4bf6051813ca5f701bc03680f5019a079c4f083ff07f227948ea89e8924726bc49152f987f2114419881e6a5ef04f497ad1f710f94bce08092f189ae143a977c887122a24aa976c007002e08bc1e380dca5d7100c161834103cd4ba60f9806f00360064003800f00da4b9c0f4858f080e079c92a89f5040a2722973c9d103fa27d2972c9d103f22722478c9a511e14b8e05f830e920326f448052e188060b0a96cd2d915414b7e2ac92c9939a4b244e852dd8ca24b5a902c06f077648128a6d15508e6453296dc9e9140a204450652d9950a204454c52d7849e187a969c3f725a54b562fc8730a54f4a9c18748a191420c3a969c24b05b60b0a968c7650cb21dfa945c765251549f63b2836f0e92196c3bf4b27880a1b02578d27d164e2d1c4148af0a4fb49f4968882515d14b464138829164d496e1b383fb05ce112a599cb3324b54b3e0698560a59b1d7439c91e70eea252e961894aa52b1d5418e4b33a52a2cca965c1771fad4aee40c8a9491eb100495d487390e623d2187c2f7061d4b260fa89e8929326d44a452c780de01ac11083c503494abe9578112a58b0bf41e3835f0eaa0c6a961c9bd133d2d2e5a5881d10322bc25a5cb4b104e2be2469c35b0eba234a960ca09103a27a295fc32f05854af6037806d0b0e07a295dc06f25730bfc3cf838ea56f1a5c3f352b58182150409a907896672bf44148b32a567246c4d1c9a513454ac63a887e4a55f21c44d4431f85fa0c7a94ac80f10222ba24c7c06f05fe4a52469c26d0eea234c4c789a6a55b0bf41af831aa5571a5c15152a9878e0f44542882915194a9e47789a0a54b4a94597881d15d14a9640d882915f14a8e546881b153907b620381e683d307a419e81eca543057c7e5529f84124a7643f929b935e22fa93dc40724f541c6838816321294a663aa87e4923b21cc48e5297a20240640aa913a91472694451529587ea0e1a93dc06f00da040493d4975931e25d2949c7650e964a44197877e93231d943a783650efd2286450811090eb21d44c88712914323bc45052918bb2187a947c91911df26d4477528d8f3e200247bc87511ee0ca2468c9a511a125c64de8970a4170444194920b113d4a2e3a4877e931b263c4c6506f82de41ba944c729068d22961ac826d022a234c4c788a4a50f185c1a352858eb20c72941c91708394a063b3840510021ca493fc2b7068d49f657a882b1655229e0b18155210921c643888a6a4f7163c0f8527985fe1d9c3cf8730a4ef0bf418c431d85fa0c7293acb5316ae202c57a527390462d4a938c66f0d1549be4de894aa4db0654117526b818a249c44cc9851131494626b84f68fd714ac0a4431785fa0c5a3f3c7eb0e2e1f9a902c2ff0f320e326c6c2ff070d181e3a987e88c030f9c21283292416245a229c76524a104c630087190c0d04a609883310251113e229832d089d362e28b8179091a01e490289309ae335c46c5880b1b1949a642083fb1001499e0c8926580d600a403f5263825e075c1a34443888610c41a3526192fa24964ce8924a4bf12ac014819f00fd238e1b5878485670acc19488e3134a23ea237c45508dd49763b2836f0f09496e5ab8b2b102e2bd227dc36706da08b227ac4f50e3613ea92cc7170e4e13ca143c0f9025d0a06140832f050d495e1b78782a4ab03d40798593093a008a929c3710f0949461b88782a49f01b404c524d8e961df2925c1010b1e101c28687271001492603a924785a2491643f89af11cd490e03680970132018c030810108060db48f152418d9e47a28f7c06b23dd48fe4d688d6a47b042c85b523b82f21ee491cc077246f152c91ac883246726144ac52318366237e01c84b9011921b643688dea45f19d4250522d823e0372434c869124948ae38084cea45324a4465c9651195489e2968730a44b47cc14648d9935e23628f9d1f311b1488e29884a0a4431bb4266521f8e921e0290ec2670be208e290dc0130016486613c8062a42f0dbc13e521580c60184909c36d04fd48464da8992919308e4464886990d2220403a492d935a24b2907c66f0d11483619488ed241726f447b520988ee463a903c8d7240b26b443e52038bda471a900c039011d47fe25286e709994796203879323c947f60478489051947ee43e8889935a22228fcc11d068d47de4d688aaa3eb22b48f9c9af111547c64c08965110947be2538080a3db22048f5c99d119147a62f7868892d725b44b551e789a614028f2c7670b0e20cc40051e38ed2093c1a351e188021e7c1c551df86d2087409551dd87d207f421251dba3b6362431d8cfea3b7188c3148d00a3b303e428651d784ee09c41a351d586960e4c20f51d38baa182a3b7c75d0edd) (ReplayFast.packedGroup 6 0x26b445e50cf8a4a433a461c91511854bc63b592f0a74319f433d8730a73f01b404d539d8826082a9acd35906ea2374458813ea73711141a3877b10c14e660d8820aa72f0a8c5e353958146030a9b5c19926d54cde2e09336a7271ffc2ca53918e321c943f4538f89461714265538d8de24e2e3fb86c2a7130a8c63c53878e921fa29c2c79907114e0e22c8730a703009403f490d91ce26bc486537f86d211229bec59f0a954dee182823ea6b312249ac5379a47e25e29bbc5c915f94dd624392fca6e717242675371823e01829b7c2a908120b4a9b6c2a317a54dae14f8082a6d300fc927490f930a243a443c915110d4d9e0b08076a6b7082c460c985118123ae4b288eb26b54d964d78954a6c714b49b0c76b0a1d4d7e1ba8bfea6bb25fc919854aa6b7099416a535986ea0a3a9abc5250b294d5629287f70b7216529a9c7530fc54d2e035934aa6a305c42a5534f80de02b43f5534d80da4d2e01f8096a69302b42988148a68f05e491c5345895601b49a1c19900fd4c962449324a6831dac3b38598a67f1dac3b38590a67b124c30a86ef0d814cee0aa92fb01464bda458c98511614ce637986c2a66f1fdc2ca47c58f8a1f44398533585861b1a999c26724914cc624986eb0c2a1afa992d32500e94cbe3dc8179265b1a2c995d1f100ed11162198445068d4ca62478495264f0c0c1808022a64b47c4345498192ca2604345532188720d1a98fd1b70b5644c298ec26b24914c6e3d3868a90b7218435b885aa6332594475530f88e6463a986c017001212b4042530b84f64c1e0918064a5f7059c03952eb80c601841b6812aa5d3073c0e98346a58709148e952c180f247c434452a592ca2602357c6af09414a3607e850ca4eb1d9c200928c90031d9c4004b5b877e1e643f1431985fe0ee418c4b538f121d7c40387ee96970bf4066836306352d1e037838785fe0e1a57ec6f1099d2be693a8b4715f2201457e4b47902220745ad4af596962bd45a98821168d49ce1588600a43f1c0c2674b2ba60e4a949398b2aa1af0cc419681f094cb4b045024a6194ae299440e8a60a19f16ec2b2493b927612327f6c887122a25121c3c3ff070d1e063b287809f9b2a0c09a8a5093fb27f4037921f22be28247e682210436433c4e689d1086e10ac7f689e505fe23d41c78a0d0e3e1c5c402878114093fb6037813521a93f36504921f22be27f424e849500de01ac003801713ea4b0c404836b141a23d41fd844b263615944e685431fda435c0ad8fcd2122276410b92df8786037243dc99d10f54b0e502881b13e94a3e0e189d08f0b1d943c2521f93fa10fc03590d9853a2762867c98f13ca01bc110821b139a27441ce8135219d40fe16182570d7d3f364e889e5026a4c6c4e649fda21a07b64fe8a091f9a07b40f983cd207e113a7e6d30d03da07cc7e690d9207f487c0f681f3106a2ccc81f4fcd9f9a487e4fe8a09261a07b40f9884d21b343644e84b33893a165498c859083db27f40f68a0893774b0c4dd4a67935e25ea0f6c1ed03e6299c987921f166607cc037806d093a07a42c8810103ce0ffc1f1856b261e27d44f48a0d13ca080c102875f0f1e27344e487f10256271448e92fa9667200c8138b32a43f27f45048a6703e62ba498781ed093e487c8af88490d85487e40192db204f1d9490f4ae980de01b49754a6783da2ba44f4915f13fa127453390270b322834408876b25ca28149918a0894cf299c532881114c21d9499192e495d307b424e931d13d24b9440189fd03e601bc035903f13a24b2450485b907d2069c0d583c1108a02dc06780cd0722279450289ed13c20d5c39c91d5251e0c3a0f6d2df13fa07cc98592bd03da28244198ae883db07cc98592bd13fa07b441985bd204e299296fd30b03e64af497289e883db07cc0f692bd263d2ba60f992df0ba507b63f681f315d24c848af85ad0b4e07cc037806d03fa080c20b882922b2455c8a3931525d204ac0d081ed14514ba61b8930f14c12ba69748ae8a6470dc490f5321a6424c3452b532180de01b407a90d903ce101c57e531fa61a274298ec595207d4c66037806d07f204040f353178cb64c12985d2e913d14b9e1fd883f08a127f64fe89f525ce4c5c985931d13914c2e81f931725ce27f40f99319261540fe0f9806f00da07a481f531d83e607ec4e8930f07f2112498dc3c913b14c661b49315019e04aa98bc9fd0f4e3f3624e8495139a15947e6531580360064003800f01f24952985c9fd13ea1e9c24e84950abe27b429f9156a5cf27f40f989f513d2208c97492e7040a080c98789c9139a03d4985812a93fb27f4986c06f00da40f40d990d4969f201440c8b4e96af2d5c4038b4693fb27f44e84fcd80de01ac9868fcd02de435a1bec2f9026a0df2988c2f906f927f64fe81f3093e01bc03692bd262227a41fc885503ce0d04989c2c30d854c460f989fd21b227a2987c06f00da4be6198832d03cd4366037806d25f127f60f990d922be202c4fe92bd141927f64fe89d0a1b3200c4fe90d903e601bc035806d13a24af40f4856b141a1d7c3c4930f07d61fc44e489bb03fe0d544de89cd122e06ac1c8841ea61f28343c4875f00de07cc03681e90ad601ac07a81e7065a0f8c1ff812b13ca4c2c3f882f9072e27344df89b512060df4986c15502b23fb2985c06f00da03d40f383e303d2)) (q (ReplayFast.packedGroup 6 0x51d63d786d30d1d51ce341854c915722aca1a547180220182a37c72b0c0951b630a846aa8d7011401154698f5e1b4c34554678bca08e2a32c2ad28c6222c047546391b2518633782ad051921be337886f1275517e3ac945d86c649daa2dc1070189514ea29828ca8b3254c2a45457a84a017aa2ac5f5051a4de4344545391c224eaa28c49b0d7d513e223822ca89b05f49f7544b84f20bc2a24c42112062462a23c87d00ed5116363859728871824a20c4fd08cd50fe28b893aa87b147409f49c592122712a1dc17500f150e6245854aa3a705f48e954378a624cdaa1ac4eb08b950ce3fb885ca86304744de542f913a2702a16c51711f150a628e88f8a7e714749d753ef815a05229d2c42f28514e1608f93f2a6170af492752eda3ae0bc2961c6150d81498e29192f6a4ab00bc0464119823204841a35243857a4e7a8f3c02f011d4756025809ca3a702b406f479f8c2e096a147c66f055a0a3a200c79f08020e225abc1c326062d3e000808c938f185423749bd84de09d41a349b58096025a4d9c2ff27dd26be07a9262935b00fc92149a581ee49524cec1532749266e0c992ec9333200c3c04997804e4c2a4cacb4f16ad264e3b092c2914f056c453496f8ec2474a306c7610c19183e3b0860e8c171d8430545018ec614024b6c76323cd1dce3ae87728eef1d743bb47718eba1dc23bac75d0ee9140e3b185028fe31d7c3f847f38ebe1fca3f7c75f0fdd24d61f291d4923f0bfc9c24909923e242246ac91f11a922a648f88a8922b269449a489d934a2272437c91510dd244e48a891291c3245447048cd922a233245ac9151169226e48a889a9127245444948fd935e23f2001c9af0005231e4d788c692a325b44a8492f92da24ba45bc96d116d25964da899292bf26d44d94903936a240a45cc9bd1171175e4b285d6928f25944e3491192ca244226ac99d09a903c64ce80f090cf267443348f9935a23e2431c9ad10c524e64d6895e8e27266c389493793321c4a49ac9950e2524ce4cb87128baf25bc2eb44d5928e1352246c937091924c649a848c91fb24cc24648fb9272123247cc93109190ca647e8328913b23ec194486591f20ca2078c89d01e1000e432800290df21bc001486b90d6000a433c8670005218e4318002a85701bc03681e8a64705fc03f84910291480625c9200a5bb1d949914b5387e62d4a96bc76925ad4b463b492dca51b137c946529386de4b42948c64b252549f63b49290a4b720fc92d52698ece49a23f5c06f0fd5492e3b3924aa4a71d94929524d8eca4932471c76511c5495e3b29256829701bc0a5414780de051a0a6c06f0299053e037814e88d71154235409d80da02721c7c2ff071d0e3617f838c829301bc0a444e388ae138a041c06b01050216035808480fb01ac03e47838eca1e0a3bfc7650efd1df63b2877c816b0c0c05a431b85fa0c6a30fc7690c3d11c622a847088db115423645e388b2178a119c3010465025e0368096810301ac040407f80d601fa8ecc76b23b1142e3b5850a8a271dac289450d8ed61432288c76b0a21497e421927c930b01ac92f4963930a258a97bc15b01464bdc03c54158a52505215ac2b5068d4b0633792c0a8531104a12c0412849509e21782bb05e150960218346a68701ac2559342a84714942dd8592a70301ac25581992701508643f807280d309e4033c067000a01a2a0fc4a30b86133aa0ec7b90a9548461948713242223e29acc48726b102660368049057e0262a0dc7510fd150661b080dca82f07641a354158a4e1cc2a09d3a10d7d50461af80e2a81f06ac5bb53c784f60d1a862d0c502da4f1a862cfdf02c24312a06c37110bd502e43688b291ff0ca448f88fea70f21749c3885e915b26bc456529ba53605940b890c4a53744940ab90ea92ab4a6c4aa54098ef221829e4c06d0a62077c9e45407a80e3f747e781591fe1501ea03815502de437aa03d11302c6430a43fc9af10fd501622b84a0a807106c8ba534980de4d228f0c2ff23c150065758aff101e2bda4acc959130a249a9ffc5250ac14f269e48148a7fb4ff480b81651fb14ff60b0817921fd4fee3ce8800a7f31ee434553f780ea4eae92282d491af4eac46b53f5807e4fce013805ea7e31fe416086c2a7df4e142b253db87f24f6c0f753bb86d24eec093438b85fe0ffc1c553ed88920cc40f54fcb9f9605b40ab81711fad3f2e9f6817902ca3f2a9f6cfe302c2432295fc3f7257e11229aec489090e1ee49ae53eb8f6646ea9f4c5bd15f94f9e25384cea7cb303c602880f18154f8e14f91ee8137026c9f0c6b70b294f7e2d6854aa7bb0bfc1c553db866211229ecc7312742116425053d78ef6217a4b9c9a512e54f5623d9006a7a7135c39853cf8dd64f3a9e8c77b068d4d769ae868aa79f1dec42c499393261c4a9e6c029030a02b407253cb86ea43ca9e4c011012d4f1e0ab8fd2a78b0aa40d8939ea78711dc7b153c181ea4baa9dfd365127d25ee4bd89af127d4dbe42e936f0d854ef64bc89ad11ae0a329ddc33d08914ee63d8918ea76f220c460820ea5e71dac97953b58dda13229d9c5910a1f1dac080850ea763031c44bc99d112d4ebe0518140a75b268c4b448ab91564eae4d68920a75316dc9d3c4a30995253e4d2894e91d701dc475888487130bfc1c4536b895601ac9b553a582164dd410393a39156) (q (ReplayFast.packedGroup 6 0x588e0c187eaac435094031561fa3f252e2b0ec7b90a99521628e9484ac3725642a6491392262572b0cc43f045d22d645a895cac2f047c013842f08761104a6c9425015652e2b0ac1c9012d584e0e4934cac2312b4932560f9fda1312a3bd47702915836091960b86220372b04c88500e9581e3378290ac0b058c039554b89d605d4039887d1102220c47c8925246651cea39845c912b042c0a980a3018a225444491f72a95580e00280110a5606340a687eb010a15941ff83bf123d554e25695528d571cdc3b746a38d46124c355560188e657fe23b8f8c91a7015c32488d2a4d31e4c2c19268abfb14c40a555fb8b0649a439391d8abf3008c9938251068d045607581fb02291e563ca8797094157de1f987eeabeb0b040e9939eabe701144e355f1895606642b0525790be21743a49256ab3f17bcacf55ef8946171426755ed8e761dd2af5c78f262157a639f85450f7d579e025924eabcb1e243f755e390160fac21055e18e2e1c6c2c1850d067a20025a5c3d31695577e3aa8b4aabbb0fa4aedc81d06ae1dcc9598420abb319d435355d78f262002aeac4a509914df628b937cab07070c29195830119574e29284a0aba31ba436055cf8fee1b12468c8d1136d573601c808cab9719a43d386a6a9b7138ca6d5557aaae4fbaa02c6ef2809572624d86a4ab8f060cae2c52b0ac1570e24d8560ab83011c22155bf8ee24acc20f55bd8b72521aaddc029033e0212adcc5312b6f06149f755b582de01caad9c19929f956c61b995af8a560532ad6c48d2466151aad5c17d039a4fbaa6ac53129a956a60ea8096aaa3145caa855a78fa6171c2b2849b0d412516449894490df028c28e886eab4b06cc04655a38d9a19bc2f78689047256864668982a99319d437482bd01325324352559f8d1247c68f88074ab3b147447e559b83aa490aaccc2d10122239644488e4ab2f16e42b25595897606f404855938c320d1aac8c3630255563e44488deab1b0044032558b8a6207baac4c02f2b0f0a3c156886d1122022aac2c6750d85235e46b8290ab07224c49d534983be4d22ac0c75924ed55fe46d91eb0471549e1549526a7bb1e649ee41e383c6025aabec00100b155ee2ec8730aaf317d422e55778cde23e2abad2590711548e22e84e52a4555ce33788fcaae31fdc35f556fa696100c9b4556d8aee55ae27e846caad319bc1465567829a540c0a45565808a11bc4d6846caac712ac0c6807eaac31ebc2d6854eaabf0d443b8555d8bea51d2468c8d104d954b6a9687eaaab715942b087530f2a1cc2a0bc0a3282d55664b58936aaaf0ffc0a6555592be1ef2aa9c2990101545e0de85a12a2d5546919848caa9f5244a86954d91262572aa5c02f26e952f645694bca7834f040305479807206cc0019478aa93094c2ef8232aa8f0d1c09193f4aa8b040428853c784e64f1aaa1c51d282e16848fb9458aa83221c97d553f8cde490215ac097056a493aa9ec3630635226e44d895caa770afc1608346aa7313bca6d553783c607941a342b588060ad2a9ac4df26c152462d09490aa670aa49275531831254be056814caa5b0774a95c4a1029a1e841c455298a4a157aa93c1b1013954961898346aa47027c07283050479548619681eaa82f06d4291813c929b011c024834692930774a0b44ed89a6140427689491299547e28e81b328fa04f2a8ec1232849233e47b88cf04d952ae33794ab0521546e22a922eaa3306c40465517aa1a545610495139182223aa88c04f068d543625d950ca6eb06cc9ba808caa1f028c062550d837a0232a85c06f095219d4371922308b21f62a84c039097206cc0aa9421a8420232a83c675244701bc91155058ace0534a81c3ff123d54061b1812ea3fb0ab48fe437b804a01fa1bcc37906f64842a7fc6150cc153f62568299010553ee9779434a9f301cca7bc899110553d644b88aea9e71d3c07354f183864bdaa77d4df240153b61b3827ea9d712ec0e18090a9d303743ad80de87171e641c554e783aa4d32a72c09925d24d32a71c5c70ac953861b09276a9bf222ca6ec87f00e9536e33c86770e61536606e80df29af1d6c93b54d5839a0522a69c0a302b64c0aa68c7d30d4d533e272845b26f60382a66d4150e6219e425054cb91fa2582a64d27d0d81531e33a86e3258552fe25d94be81cf0d943c040e181ce002407054c58a661cc2a02d243057a02640e981cf25d2475c22082f08fb312a435087c78fb21f1ca0a94050e61530e0e4944ca9830ff448f52fd82b64bf2a5fc1c3011952f64b08576a97713ac06254b9937a017aa5bc4a9296b1f4c35054b3a9525086a10888aa963218ca2354af89ba162428654ad8f4e1a82a55d23f288d4b562fd92d4a9530ab490054a7905e1f92a52d2070519528e04b8047068d52868f5888100f1527e3d3854ca93b135c286549b8cea1ba4352549991621232a4bc5e50d49525633a86e30d49524e28e8140a923145c2a451f9824a47e2a47c50902095236495948b910e01ca455c8ab29094cc63fb9330a77b17d49de868ca913011403054518dd64cdc3fb9450a90f1fdc2c854858146057c09e49318bea028c337848d127624c445888cd124a04f411e80c108b9520e1a3948181f603fc011547f91120232a3ec8b1111e0232a3dc0bf00b151e6445808ca8ef072c0a68389123e1c9c38b84f70acd) (ReplayFast.packedGroup 6 0x431c07c950d21ee4c542cc859b0fee083c26285d321fa105c36486d121ba43ec14b974d8fbe1a9aba4c363062e01bc83b97492e9713ac87a574983362732ba3c4b506c601bc0a8816702ea05cc86390f521ba5d142cd82230b8e27a487e807513b221fc1e8893f14122084262574580de127424a85650eaa0f443eb90fd25531e049548a98934b0c14083974306c6127424a94f9214612d44d2815102aa05840b19083212642bc03a888510fa21b4444962f211e10ecba289d104324a542b257458362070c85885bb045558be1568091026a0a2a4d2c073060a041cba194f906c62694b179745211d58be1b18305020e5d0ca7c89a510fa2d5c858887f127e2224442886d214612d424e94a9055a426c4ec809123ce06c47a3828b06ea57cc99b9093216642dc4c883c307a21b5c595859b0989269643e8b572162220c460810700360064003812b210603e44d281b32c5d5d1618281072e8653e443e8b572162221c85184b5092a5d1485a866f13b25d1c1e883cf219e24ec28e90aeae8f424c1ba94aaae8b0d8c4ec8297062d5d0e037806b00da40847dc902b29f3028c0ad94f9018559a61b19668abbf033424e849506c6066c18d95df0eb6157a588c15f1fa928ee51d85410a862c4251dca3b0a7e2932ba0c49d092a0d8cb348560ae7f19bc996573d88aa115cb53573b93ee27d40115739905e409a991c1c926464f06008809681ff100c030806301fe4f04091824b068d5cde03180ff278d5cd63fd81d70b295cce929925d00cd5bfeb7f8576ae630f2422756ed804a5bb2b97c2d106a60b4ab96c18d01095cae3ee8730ae4b1494b925729809611bab93c30f0e8e1d042a657258b6e1652b91c18524c95a7e25d969eae431cc49d084592ba55c7e2539266ae3b16ac26253c58a3a0dd49e2571b89321b1a4d9c9b302995c663e18730ae2f16fc265571586c60c5ab89c23300455c460228062ae1f0e5c105570d820e083a9dfd3bf0a955c2e0a88076ae1312640115707857a579a0dbc035036e0232b82c0ad289a14cc3f59703a9d213cc06f5701808a11bab7fc96711260232b7ec02523dd491e9238076adf7072c11256f990da0a42b7bc197052a01f2b7ac37502ca0502b79c4ab031a0dea09ec1b3041622fc45e88ad111202440458487000204f2b78c0b1038e0522b77c361062d5bb60cb807cadd705c49ce56e98096271ab73c18726915b96055811b01c55b8e0b1813cadc30ab404756dfac1e50eab6ec21513695b6e2ce96d989661312ae4c4912b9118361b180d3025917562ea860cadaf13242c1946cadab1be425284ccada719d425495d327f61282b68c66f06ea23ec4369606ad9f12b414d8082ad9b14740ac813ca83b05c42d0851728394f168fb923f027e4f1414556cb8daa19bc262868992f61a22b64c03f27824d2aab6c517127222242d0950d037a00b4ab656c7855a4c72b62c4890d11151e4ac85468d0f24a49528686ad87040428656c1894e132ab5fc06108da03e497556bd82de48e2a45d48b12b902ce05984e2ad7712942de86fd09915ae60ea89b4ac6f10d4175496d8faa1a8a191d63700ed045e077896c821f045c191810ead6f0d443b956b5894e0deaa88c04d2a2157160c695c4ad672d5c43e56b183be053a640c7070ccd312e43e816116ad310e6408c43017a312a6abd6ab2349312e05d8d569887312c62156af88aa1282625cc4b01823132b56c04b08d95aae23f8f9ead530da422656a781f24d82b52c33d065a04bab51c235075d5a8691f828a991b2d7c5bd80bf170132066218c81017e3232b4fc1c324a95a760b98072ad372e0422d8b84ad331ce43b956978aaa1d4c3f050698be217d483456958956068c042569388de4d82b48c75d06ba03ac44e568f89862f32682cd05073231b41c98c70873334141ca83991a0d5a36051966b0281344630a86c10586012c28684709a0b31bc682839f1a215a2eb458d2f0e823422b45c7470e7e3432b44d18d08e64692a04c7cf28115a1e0cd83dcad0b5a146918d0d07263462b42d6851a220e6c6835685872e0e84682568388ee11fc8bd5681a31a11dc7cf567f8ade13b2b34c0d32cd159f6230918a81e703dc0798022acf712d404756798fae158ab3bc93d09892d5e8fb888909762d5ab3ac267061608fab39c6e52bb159c68f588aeacdf17e4a0a566d8c3611c2b35c8b1110601e2b34c75b0639406e2fa901aaccf1f3c3ab8562accb00bc04556638f1257943df895f137d21ce43987128c030b1c1218600acc312d40484093807212e4049565f8936124437286a0aabf1cecaaf565d9346262ab2dc901136133fe31686430c8e33fab2cc49b2caf1da43b386beacab0134237447988f2594eb29847b1f19594e8bd847988f2120c7c05651a9d6593e8fa9302ac9b417c8e090b529e243eab25d64b2c9a191c31c8cfaac9b592c68086411b0d592e32186490c7a33e2b24c87d00e9591e36a84c4ac8b1a0447c5643805e51fea3f887ca6731fdc99c564183be4d32b1fcb4f027958f60b1851d027958ee0128060ac7305d4a1d9637a46a15222b4c04508d9158e2b184910ad158d6253807eac670ab416988e711b255a2b18c15500ed58be2cd8208ac5b129c26640ff81fe03d4030521380c2018c1259212ac5748cc2a75629804a554ab13c1a3052a020ab12c43b05dd)))) (q (q (ReplayFast.packedGroup 6 0x4b6c1888a2d0eb6054424e849514925d142b2815507a21f5c9549136949328dc037899b25b60c449478a2d0eb601b42aa8a49218e4b24a15974313a14b262dc8781149929264cd815100de01b4964815503d216dc52452dba51e43740aa9110a51f05840b690c6933728b43ad81510f5a01bc03681f3133608bc11285550b8a16ec2e38a4921ae1e040b08a6522ea29364f48a0913b2281439a83b92bb60f944f2499b946e05443d6849d092a001c00b835f149a266a597c0070f5a005c1af849d092a266e2b2899b29b1293658185c5043629345244b038762263a524c7ad00de001c00790e908fe01847aa4a37945a1d6c3d68a37255a28ee1e189d8946f01bc51b815100da08bc11285550b76171c86b87811476056c53290fc9477299485b4a2d82a21eb424e849500de001c00b80df0ace1d549628a2d146f28dc0aa815b210528de83b8167218d28b60a88495093a159c2b08017000e037c037806d044a16ec2e391e521ae1e04516815b25b643f2516d2db216d269651d8b2f0a8a2c0a3d6c7ad2e8201ac0378fd5134a0334069849d092a28b47f7837502ca279480692050acd28b64d289d901a627b43d6974100d601bc7ea83d1146e28242a2900c8f5b269406687ad149227323d6ca2d0f5a269403790e9218e047c23f8f549493058c51687ad134a28dc5244a4d93ca04d44e84a49a33e44bc08f8a4188fe3e6251bca2d134a03340698363093a12542b085670eaa481493b87d7078e0f443c08a83026a29448f2821925b244da518c97b0d1528b6ba081f30f5a269406680d3093a1254037806b001e28c48008fd502ae05642398fef201a3fdc2b0856708da1f5c96e83c707a2174451690149463269406984952e8207cc3d680cd06c61274037800f02aa05b40b790e921ba43d423997450ace43943eb92dd078e0f4423685d121fa28b62c192d88f5b269406680d300de01ac03687ad14623f5451b81e9218e28b4bab4a3780de28c43d689a5019a034c00c8007001e005ca7c82192e82290487a4a318f5a269406680d300d60064003800f002e28c4ba08a371fc253e410c900d148327b42a0973a946f5d0451887ad134a0334069849502c628dc10c84ca946f01bc03681e9145a44ba518c7ad00de01b407a81f303ce26940668403080e034c0f48a2d146205544e64a31893e01ac0368fb9201a056451882ad1fd61bd43614a2d893a12542db85608f5b269406680d3093a1254035806d2e921eb45168fb9036628a40ab81591fde4034ba88566945b1eb4947974914822694066836300da0554ba98a292e8616dc2de905920c228dc52687b320860c543c08a49103a28b251bc9a5019a01b49028a3706ea5d6c82147ada51e5d2452089a5019a034c24e849500d601b47f087ad02c2058c888912f0b6e159cba197508f5b4a3cba48a41134a03341b1806d14525d0c2db85bd225e44dcbac8a4d0f661eb488883150f022924aee8a2d945a0f0c51c5759934a0334bae4a41934a0334069849d092a01ac2b097591fc244bc0b18a4114765d769028a3706ea4444badc3d114595d6624e84950ac201ac03697591f7240340d9815914515d6624e84950ac201b40aa9753148228a482c81fd0b5a28ecba18a392eb24182ba4d28f134a0334069849d092a01bc0358fd5218e5d242b090f502de290451485a103fa16b451d90f7147243f4bacc8350b295d26037806b1faa4a3c86389a5019a5d2486e816d13995d26037806b1faa4a3c86389a5019a5d24babd0f502de2732ba4c06f134a4a3c863806d20560334069849d092a16dc2b390f707a206f4528528f934a0334069806f00d653e49478fd521ea27344f681790a8a4374ba48a08a51f269406980cd29f201ac947900d2e8205947f7975713a208ac09a83b113c95d5e4d2806b251e034c06694f9201a5d040b28fef062a01b47dc83630b9216fc11190150f02403c0e18a612ea30f445285741934a03344e6528f934a034c06694f9134a033494754f9893a125498ac5c50ac14a3e4e689d913a205840b1813522da0ee44f249a5ae8201bcbab907729f24a3c98a89a52ea243d40ba89ccae8301bcbab907729f24a3c98a8219139a05d4ba090f4aeaf53e494793152eae08644e697412ea95d5e4d294f9251e4c54ba889cd2eab056c0b190aeaea3127424a85c50aca4b1411554f9a51e4c541b1812b01ea5d44a7c97532106056c4e654f9860a041c98a928f2ea201b4a7c9020aea705540d98a28aea301bc83b90c702ce2732947d5df00de01ac9475743ae8640cc0da905aae87070c0d99130a62b0d8c037806b00da3f147dc8fd5262a5d0c0958fe101ea054c0d98a29079e2942ba7c6f509995d0e035806f1faa3f144d2974302a2057c80685c52e815d0e4e693152bbf0f3c4ec531580d601bc7ea8fc506c60c6c7f7871706ea05741c68a37251f069410f95df035926961b1806f00d626947ea928f06363fbc38b8375071a2792947d31500d601bc4d28fd51f8a0c140839743093a1254ba3815102be4034ba490cf0aca403c10c928eae930f444ec574793b20f3c4e6531580d601bc4d28fd5060a041cba1836302563f8407a81b313a1269618281072e860d8c24f849d092a01bc4d2907721d212d4ba3807310fa2204441887f1112225c460893f0186032400096e1011a43540d897490256) (q (ReplayFast.packedGroup 6 0x26dc4d18772949b0d4c322873b104e56fa136c05704d928ee1fe82c2942b1cd4322877094271d041874a058cb649724f2c35f13bb1d5493b49c9908e0dac81349a5819a04aa4cdc0cd0349266639d96b691eb1d243be48a3a612579242dc3751e3520e611182f28f5b1e34988477787b60ff41c7460f87fa1b0a08ac32910e20452276c62f0c1d108625a8139ac8601ca073d3090fdd00c6073839100d601bc0188fd500da13b47dc40e781ce01ac01895df1fdd039e4e6806b00de00c47ea81390eee039c1e392c51fde055c0b28fe1165e4032073c777027201ac03780311faa1eb40738157045e3f82073d20500d601bc0188fd50f5a3fbc1e88a15151a2a1454183550406039c09a83e5202a108452887d71236245c80688a32612057c2a08111150e03a40768a8b24f6135c550850d0ad628023bbc13900621eb4035883910b63fbc3bb83d11fc228540ff8a8490b704e4035806f00623f543d68007002e05740b28fc511ea40323bbc1f3240a01ac03780311faa1eb47f783d1142a2a145418355026a0f9452891e510b6405421087d5109221142e4891b20262a5454c900113461b343bb485b900653cc96c4839827201ac03780311faa1eb40038017078e4b147f780df02ca1554806413980d601bc0188fd500da3ee424a81391072200ca79885b02ae05941ba8fe1201a433c80781c314ca2c0c10d8a5490b720e440194f3027201ac03780311faa01b47dc8fef10b63f840d98a3b15f24af4530485b80d600c47f7813900de3f5442d8b030786086c7e6485b9072200ca798a64907320e409c806b00de00c47ea90151336213c4cc8fef134a07cc5264839827201ac03780311faa1eb442d901513323fbc4cd89a50b8e40340af89c900d600c40378fd510b640542e0900f0b8e403428e81f313d201ac03680311f7201bc7ea81c31fde40546ef8de306aa12ec2cd8a0913b229341dc883913ca28341f295e31236228c01a811101da5bfa4d2c06b00de00c47ea806d1f721eb47f0815903664034502942b14ae07fc509499b80d600c40378fd5202a26647f787ad1606214c1e1843f153a285454c8a831fc20d7439a878d02b21dcc3df895f134126660ab81651fc2171c806485b80d601bc0188fd5100653cc57a8b0310b60f0c7f7837515b22b7440c8ae090b72a7495d8a98827301ac03780311faa127424a8565201a057c0b28159134a3f147f78fe10eb60c4442d8999202a53cc09c89dc933301ac018806f1faa127424a8565201a05947f781591fc21eb4b0c485b806201ac7788999202a10fc03586e50de61bac150899b10b629f24ccc99902722caa778c06b00da00c47dc82ad1fd610ec379901529e62caa76fc07525de55e2720c075168f47b411e4af18e6a576a09cc3c3078e04e2524c51d2cd65b8a516c4e508b9281624e84950fae565a500c78f0fe127d60de90f693e30d8494249ed88fa456a4eec80329e62bc244ec74f1335039e401882310522a7454c875501cd00d601a8037113927561fc844c93370d943c1498f86ca1d3c93b48f58aaa037a1acc3d10acd04e69518a98821f1bd4af74031821e1eb403681391c0a3824018904306ea27644f288f506b22752018c0312e8d23d624f849500d60d8414e82a524ee0b8c3ac87550d410d664e4835900de23d44c79205168e36341fe8a0d13d2282497289d113ba202c075860089db1eb424e837513ca23d44c79205168e28344f48a0925ca27443af84ed1016070c72e8ef1266e3b7a09cc031139a27641e7810f00de04e41ba89e51b1a0e34196871724ed04e60358031139a27641e782a5053a043c3d68305093e1254003800f00f2221443e88cb111208dc11e825d0bca017c3748f790d4200bc3aa920510c649dc4f2813906be599409bc2a905e1043e0378e411c7a01b481580310f5a0064003800f002e27244e689d9079e4374087813713d213b450487550ab25cec10290c7032a0c7a276c9c906aa01bc1cb89e511ea2d1c6c683fd141a4b944e889dd101603ac1569272826f043c0378031139a27641e790dd060a102427689ed00ee22144418911118204dc1d744ed8eb6036495641378f4e0d7c2048539139a0f3c3d689c900da01bc815849d092a139439f855f0b364b1c11080b7218e082c07581bd21ee13b42dc89f125fe43f42c182e5132a1d3c3c0410f80de00c44e689d9079e4374182806b0032001c0078017035a43d40d580d913da01dc4428911021e102411083af0a7e5cea087c031139a01bc03583cf035a03644f681ab21ea43744f4810f141214fc3d9839713ea43f44f282150b8223d46c6838d13a243dc506833d0e4e15cc28689f0821f1eb44e489e906aa00c44e6806f00d60f3c0d680d913da001c007810f06c20d9402f89d5140a0a9414e8f5504d21ce43ba867f0d2e0b144d38a01131a209c36f410f8eaa00c44e683cf24ed00c63d6806f000e005c0a8899b145a00c487a817502f241dc86e94e9062227244ec83d107860ee45048a4d13d227943c0835507ca1e344019449262100c64cd81632eaa05848b68311000e1eb400b815129d2056c0378a2d139227641e883c3077229344f489e50f020d541f281371006108448d8075114621f4088810f0062218a51bca2d218e058c8974a2d82aa05bc87a499b945a01bc4cd8a3b25b528b651b806f1336) (ReplayFast.packedGroup 6 0x57aa6cec1cd286d264e0af93f28c5318a44c94b4b895656ea4f2c3c713c90dfe42292dc864b1d545a542f581f24bc211dc76b2519030e3a592928113022417d80c304760a5c03a82f510fa00bc431423b811238941bf84a90fbe08ecaec86e71b510bd69038da484770224712837f0fbe030c11d86a30df2481c6ce40c381860c9490382f51d1136a69038e8908fa39e2192c3250cea02246c8c7df09520a5c37486a6864b0b140618d911df611f419240c385f6030c03a887d10c600e4af98da88477179474740c38cea1bec04482970752022414b86fb04f20a4c6c882f71cca08ec06185e51c81030e6c88089052e1bec13c86a50d4612943ed87d51d9211cc75680450186199c4cb87809b3b369423f8e789b2b30f4607881d187d0ea6254974c852710ec179423b85f60be40aa823a8113481c0448d9d1b2a36a42548293075238ca6d4d2071ce936760448e930526364417d8e451d0601d4442887d1222218caee802d005e39946de80871b6e030a044c0891b3a3654b048293119612a433a8da91c9a3ad4037852b2d5d36766c88efb05eb17c474740898526364417d8d95011201d417a887d10c600bc6de8d9d1b5b12a41d4c06f0a56546a17ac2fb1b5a00bcb7d40899b2a1bec13c95cd011254b4af98e9e81130bec03a887d10c63a4c74785e510fe24fc49c8885122221b414986610ed257cc25a84a905ea0be417b8e3705160a44044848b0cd21a84a8587a70fa63ac41d48ebd0b4615e440a84c49c4b57342548e8f0bca526a6cac2fb00725bea452c0f503dd0a4e14981611d250c9e2df922a864b3a0ca968ec885270bec17c974100e6221443e886d23ee04ec0a0808909160a4a11dc1b300e64bd409d40c39c4a08ec19280c302ce05cc72b40c381863892192cd911db21f7c6c88e5d02ce4ec427283268477524c7128d91064a08ea1bfcd91240e3a0a193ced91c7a12a4aed423ba40e39f2061c2fb05ee01cc9d888851102232c44b80c3020e019c12e82f708b608ea192c2c503e6014c19382fb064a0bdc76c8e3d03060dfcb4e81731102225c23e80c3114a3b9413c8b7486ff14acb7884a905ea365474987df052e10ec2b285672d0e0f843ad837f09ee26f426d80670432588aa49d4931d814ec617d82f7276201ca903d6b7240e01d2a49ce25292657366c88ed8a9271294a4984cd0e0239f2ae2c41b05a5524ea4992fb110a21b4b5b5493a71e3972a18c7df2bb53a3e03a888511965afa734c9790d19396628b85769c3b01149b84db7804e4ab40be811f2e0a072c0e3937103dd2236433888c9b27058ca494d919b2236dcae694312c86364cba08073005a22144658e1d2be63a9270ece2b004e018c12e95de8a0f03e428397029b2705440bc816f1b2657cc0228e2b26e239a26c9c2f51b26387471b8e8f1cb24dc401380ad2b8a5834a1255cd9b2250c4b21974505f600e425c88672e8222340a895cd03623b9471e922109224fbc7124db7adfe11dc6db56ff9b2250c4b2182f51c4a36547528e3d1b6e5d24056802f000a013cba0815102f205bc7498e5d2b8a5bfa6c8cd9100e622144658da985ee17c411e4da1804e01826c8d64302a205e40b78475090238946c88db726e239726c8d43105f60044002802d10c624842f8845d09ca039406f83631b22047cba84d9180220bd46d68d911b3a36a46d095c52a215d16b218e251d8211ccba297472ea211f4ba45751805a0114ba0816f1cb15d2675289c71dc95d1eba29747005a4dc2ba3c2fb2df55d1617d97452df7218cb24543182c6581497a9492a74b009c9b8811f02fa50c49d296faae8b00bc6db51d3804e047c8e9549385f60be4a49574185f652c2593cb270d7d20e6034870704f220e426856ffaa220464b05564385f60bdca1d84eb2c8553eea7d943aadc716a426256bf85ee08f2b5bc2f9055a0a2ab21c17527634ec444056198dfa1a9aaf1c4eb2af14d3e0c4934e875b0be417b81790f720eb2aefc2f7046d53dea7b80c2abbb0be417b816d08260e9aaedc52b031e159aae2c18106fe072c0a35431ab8a0184a188062ab8b010c02091f9137a019aadfc1cd0a6206040a455b785360202ad5c5a12b47145cb1c559792ba221ca1d553d8b6e133aa96c4a50e0213329b8c02726e1510630494410b25543e0d78b76aa0b0dc43c054f9ae3a3fb4ada54c1804a0114b5f547ba8c624fa46dd1eb11b548ae252922aa893032c011542b805e5432a0bc5170a954e0e22b9382a80f06c404b52ff831a14ac253806b2c6a0024006952ca5df12ac0cf80ad0a565414adb52e582a6505a96dc1532a1d4b663a6877c91d347ac47452c98a2e12dc47c52c78d821b14203867d257b161c40052bb84d2568a956c5312b554aa6085812916c54a8e28b854ca51f12ecab6527b89565712939c1bd0976168428b96fea4bb052c0a780ad035d481625d808ca3fb00a404251ed90ee222443c88d923f9445638384d0a1870864030503f807e4c2a7e6d47b047d3bc61df94c09bc712b40424ddf815a051a599c0f902552cbe35d84a09657430c0e191148f7f1e343df47458e8a0c3a581c06f00d62be67e5940695c315bc08b4add8eb6034ca9e4aa1893a2ccc10b8594953b1cdc31f8a9986b61dc2545c9a3150f0d74b4c4a85893e01b481f4a65820207c2530c0ed0221295e903956894a3))) (q (ReplayFast.packedGroup 6 0x5e821dbc3b7123d5f760ca8562847f02fc11f57db82ea1ebc99657d9a15246bc93190eeafaf12dcadb57d58836083a106c5a708360832be8c2fd01c5571636995c4ac8b14ac0a75329ac8a152a7bfc9bb0fdd26b61af8346842359649a041d383a608447bf804b138e569a108c9ad2fa20264afa81d3007e00949a58061024a08441bd93291d8e4a4abe9c5f51157147445557cb89ca55e2991d7cb26455f460e99000af9f02bc27957cd8b7614949c955658d6e1af432f41d3935a55940e948b5af8e22d4a42556588e611f423f97cd004a5592be6cf9d2dd23e02ab2c03f26960184092821106f64ca4a7295651d555f2e0029614af93025c00880dd06be0892be3c51d09d6057c2a457c5a6c21662be1c13118595f063b587670b2d074e4d6847f08fa11cc7908de51bc240447fb803f08de26d430c81d32f7f073cbded3c723f2019abddc7b902ca152abdcc5232ae55ede56e831b0eaa158abdac24b04fd5ece1fb844aa72b055c085830b27294986930868caa87135c8ec80dca747055caa193a32f055ec608590a2af5f2154227491392260ebabd6d573127d5eae28b9572ae431f0c3e79720a78b05949e2562bac56249abd4c7a107195e9e30e8470af4b055caa1c3752a855e8e275912eaf4302b40f542878476039406f8363050d4c6e98d97a0a7a31fe49e8437785160a341bb867112c94e862ce8f688fbb1f749d047fd8ffa1e92bd0c4ab033e159abcfc1852a5d5e764ba89a6af3716142e857998fd22162b68c5232da15e5ebb88928af2b17d4bb854cb8a46532cbad579387f20f2422457918fee16e442f578f8162008abc6c361079e0c5abc5c19d00f913fe013811b0156037a084c6db2b8903c619d81ea8143028401d810909fe03c2bc4c18702995e1e07a8346af0b046c0558104af0706d4bbb578183421582bbfc92910da55a2bbec51d2da15dee952920eaef354fc9bcd3792ad14c7e2d2931eab27265cac9846eaeef055c9ce4db1858247524d6c9ad2eee444c6d88db508ee3a8a6d8c47f08e636c2bbbc9ad1d8e1dac3b4803f08e211cc7555771a54a19bcbb8920ea977056408580a329754f060ef93c1029d5dd622d854caee73a8423a8ed4aee321b4465823905920a32bb6c51d2ed95d1615495e6935b26b4761847f08e636e4396871d00da00fcba28ddb1d760094993975f8c0a17d44fd5745807e01b422a9327004a37824d6c9ad2ebe5d147bfd6832c023dfabb7c66f04724bbead0868c92ab083c4aa854e86b34f340c284ab0a562d2c1ac92eeaedb05642a45551aaa25072b96c4ab2e595d16ba2975f20015dae3379454aed3106c2d3820aa8b34b2428b85a102d613aca2c576788260c2c1d7576588e63fdabafc47308fe26b4baf8f80aec70634bb0c52b0acd5d7eba28473135a3fdabaed2a50d195d6e0da85230aed5266291949925c95d5e53388e690cb240c432549182d65242b29c0ad030a037aa48c4eb29214dd62989374935b5ba44d65181aab612827fdc47d1feb11cc8c549ad935a3fec7fa9745200f594c8c084771f253fd680384751fe93fee23f847d08e63e1c7fd9745807e00949a580ff26d126b6025846d08de5d5cbad89ad23461204ba297591ee15d6e80490071fd25d6633792412b424872babc47f08fa3e74025846f08da26b48085755831607aaba9c1851bbd5d4620d82d4ae9b569cba4c47f08fa3e72ba3c47d20215d167ca847d1f615d060b6820a9c7b19d471e55318a5654c2b9ac5ad2e0b105c10550c982da05cc840506f85724e7c1fc82ee914f229c837816702ea4322837c8a720de41e2b7fc16d02f24492b7dc1af26ea06aab7ac1632dcb522cb6c41e3808e078ab6cc51d02c6152ab5fc1df013a00440a756b788760f82b46c49109361a9a15ac0490569590e15c939ea2271da43b5804b08e141fe889817902ea41fa889d11302e64212b13c4d709e5583628e85171eb1580e8ec872f23f13ebe2ce85a91f5d1106220827705e557b676d84eb1c4d4fd608f93f4abd712c42598f84abbf1da423855dd88aa00fc03693272ac9573614b83a8a99b12a4a6655bb82de5242adbc52311f1569e8d184811f19560e28e851721d9550e29181b5027d547e22d854eaa170bf417f83de85f70c0c17f814c8113022470282fb00ea21f4431802d110a21b417c9533051553c614582c9046d53160ef80968307060c0e493c10fd55286a50921ca9470e3c1fe924ea92714d4a62548f807e4dc2a3cc5a52db150de2448290a83f48cc9be53f3ac1e01ca9d8c1d5273d4dd6056814ea5e30f640c0838ea5d31c5c3928602a5274ba4a51528d8ba21592915c76b02020d1a903c3d902860f8271ec6151c793bee17682ef06ce0a0a43bc86310ed3b9625487df0336433a76cc7510c053b2621a82f29d7b046c9fa4eb581ea04aa758c5e50f4e1a8a283c0fd0a0d3ab60be97048c030d4c3004e9f8976560a749c15326e93a3e0ac951e935b00944d64e89897251e204dc06d013529361668a4c9493058c5244e838956580a73ec52329e139e60ad968c9ceb12a4ad34e6582b2550a72ec4a726e513b612284ec9caf1474b7a4e4d8b825cd250ac81914293916013960c9c831c24a0f4e3d857a574271bc04d291d38ce25695b69c4b009cb724a0187de28026dec4ab2c4d36de25380829b530d44af64da587de) (q (ReplayFast.packedGroup 6 0x63c0a683bf2bb562060c393eeb0ff16f4268587d8ed21d94332587b868a0ccc095587985760d1ac3bd1d705d961d61348238b0e7128c2664435886a0bc2c38c44305e1540e9a795312a065d82a9ec4a32a7926b617e89acb0d31c14c34586f826e3d92c36c137223961ae1ba9606b0d310f4175423f8fda4f944088817184d04de09b981b26d208fac33c47d08e611fc7c3423f826e606caf3823f30ce60ac73e5867826e606caf3984c9f173e2c8c284771f2d3e2e239847f1f155dcebb9986588fa11cc75b552faa5e3ecc23a8f8aaa5f1204a97586388e6426aabfc5f52afe55a2a25c4470e0a512abccc7150e3e1d9cbcc586183020892c2fc7150e421d94302865cb0bb05e40b090eab0a714dc250423f826e08fc15e903f30a54ef633787af2779614eaf3941e847f200c09b823f30a5616e7cd84772311616681f984c847f1c1c11f58579f32615623b9186b0a704dc81f96e9309961468d0984f88e64622c26d60130975a0c7c0583da3424ec623f8f9a847f08fc2499220847f0af49d895f52cae08fc361524b8432134211fd4050e52200209bc23f307a04dc925810f237a612c90194fab09749fc8e38475216e38748c7552f88ee466a93fd1c709023e82925c137307a08fc33f870709a216fcba78493252a49fc73ed2091f4104dec1e86f509a2166cad3810f026e08fc33f81310bea39f43d791f10d965bd433f90f9179e30c4a7d87e7077e0f54a9790b29cfb04dcc1e974f0bea19fc09886f509a216fc24995a7021e08fcc2398491f320114b99937108da39f436591b89cfb08ec6a19059237242bc8db964b1cfa0b5c87a924b0d8561268dc8475230d611e24091b8a83f507cc2384751f01611e7ce941f890211dc8c553b98f5e4cf28f8d1f10d1d4cf68f89270826f60f438384d10b7e171411f867f026e5d3c93f8493252a3e647cd87af0bea19bc28b868d12f223e496484bb1e614a5630a946d2caa1afc593850d0e4e2002940c5472af111061ee929507ad04dec1e870709a216fc2e2823f0cfe01c423b974f026e11048c3918922d24ee403a8179283e220a220c4930c2a4cf415296550d7e11049404137b07a1c1c09b524ba49649d40a75845897623e209bc43b00ea221443688cb0bea04dac21d1c71f4257cc8c7577baef62212c20c5830d7d60f6c1e823f234e17d403a88850cde4a94465886d0d1a08f414887a70f621ebc182837322d6467c21d983f83360f6ac1ec47f08fa08fc33f983d026217d482e8f9d238e01d425a86d1110a21fcb9992a5127e30bc347881b098960f623f8473047e1bbc03a8885254a60f47c0918f0bea606c13c86d10d1e0bc421d93b8b07b57cc7d085f50da2483a064c92711320322331c6050cc560ee919854cb073011423858378e4e1f826e2c6cb23d1370e6e28dc3068d60d6a88850908e160ce2e284a30ac960be3b386c4b04b0bf417f83d6ab4f1244266547387b60a9293fc70704f21344033974f023a049411184932896595c93f871d0f0260429e8c5bf09a104deab4813704714cb608f80689feb1ec40b9932c8a7b10ec152423fab4e4f44c1786f3047e11f42f68447305660c47618ec7008a4dc429e9833023a04947fa92570ff226f27fad82b1d8e3b0c223927f05e114f685185c10b8e46848cf9825097650ec0ba84eb0a7908fe33f8131047e047c2fa8ff50b8e087c5c290b302ea46e27fad82b0bea19fc09891a3185a130c610423fb05608fc5b7cff5306108fe2fa806704ba19fc098804526e260cc2e384f5047d14f6a39853c847f01d44428b6f182642cc465823eb0670114033827504de111c92b944f080e1fdc23681010a1a1cbc9155831a34611d48bd582fa7a260ac82e847d209960a63b2876710bd569e9e898292b4d24ce4c68932b05b60b411755a7b056569a93fd42724fd60b607a822ab0571c24c045829a7a25d22c13c47d20b96096abc9823a33e602e27590a2a7a3111c9e887053036512a9e8d80b27a21c14c048f8c8a7b24a4490892b254a23e4443868d0a7a01e2c0ac7050c2a6054b2a981323ad6066b7891d6a7a3602c2398075110a232cc0c870527a15296a528074b02b1c14c0a53d19f0236e46dd8a570c2a271c15496550cca1b1402793d0b043524c0a7581fa09a60762399046b0370aa452b542d897650b252bca5700e9247e48f840110b949b608f926ca8af47e4a2b5817b0221d4433346018c020e9ac05d80b00ea2214465847f302e60662fa825d0471605e38296831d8e3b0cc0ac615138e1994b2a804f0ef60d1cc09c2bb0ff21b12c08c6670cca1764302580f8bea1a32c06c37502c25a84a23413784ba04dac05c705301317242685807855206c40455805891e133ac01c4a33003170c57e57ff82de4f7abfec155036a5da2a39c48b110648cc440892528e54f7e3d793deaff7102410757f9804e5fde01f936901ff03fc9a653b9a77245a290fc4a30b86487abb0c1892ec154a625185b72a51074e0e997f5a29e5fce23f8f732fe311f4bf7c47322b657cc8a457e9a4c643a20e9c1d32fd25f948d254178b42505abf6c47723195fa60e997e900ea221495286d52fd717d490756bf8a625afabf4d7e92dd25a22bf4c1d32fcf5f7cbf2c0752fc75e54442534983124d22bf0c5f123895f7e23e91c4acf30684b3c561d89d6145cb0e57a18156) (ReplayFast.packedGroup 6 0x1b249614301860201ec5a38e3f1b5f0bfc1819644968f0cd419c82ff03ce562ca98818f1dda389c5a38e949b3f0bfc1818e51324e3c2a180d8c51dda01ec18085f513f264a46cf958b02a201cc44089252bda11726cfce4729f63862180c72d0e3a181203dc72d0e3a37ac6f0806b1c3e01ec012946b060200b401c93272ebe3aea180c4b5111202340d8950d1c7e0bfc1818e9880f737ac6f08d9f1c3e01ac25a830106063a440c2818b2ae600b401c802f1b5e366c6e38dab08aa008c03d993eaae7222417f8303011a54340d88e99829e145429895771e153a466f58e3e9b3f562c6cf4e1f9d3237846f589531c3e652cc988e3f030a062c748957308fe366aab9c5ab08fe13acc748daa9d2311fc6e34e1f9d3237840358deb004a51ac71f958b030a062c7148e1f325e254c2d5847309d663a47484e999bc237acc958e3e9bd755cc6f08335067204cc0f381b3096a3bb46f5815301463a642d5851d2d9a22c48fb8941091a254cca2971cadbf0094a354e9980d611fc6df802528d638a62398eae9bd73bb403581b3096a1ca438e830105fe0bf41818deb004a274c5ca8b93004600b4046888b111224f4ca18e292f161fa4b6f8e98b2874d9425a9942b28b1a042a54deb9bd638a4ca28d9a9bd706cc25a8029328e36fc2d581590a3a37ac45e89530412152408384e52fa1651e76d9945896a06cc92a8889127a222c9b299438b56056428e971d0a961a0447e56df87362e92ab9c335067204cc0f38de11b7a65140d982ff17293736ab9888a8277397cc9a8e7f328637346f08e0702aa0cd419c813303ce12d40d996df052e01dc43e888923ee0234000813b328b0dd474a56df83662e426f5c88923ee2d3a6e6d9431cfe397cc9a9945328e65246e68e3f25f621fc49f88832466059c0d880b705fe0c0cac5814f035e14c414b8deb1c1a3844a0b994d2db537ae28a8167096a06f477b85ab2dbe65342a54dcd83620bfc1818dcb1b9a06f40a785311bd56526ca48de0b29b1e9c364968cb2936524ca2594b9c7e562e19a833905fe0c0c0a3958b05f5652697d887d111219d43748e07096a0244c62847d05524b0c77359479c7e14ac037993731896516ca28e26ab1f563c43e5945b266631471f802700de51aaca1ce7f2c5264caca0c2ff0606391cc938ef6b27f19fc396871d05fa0c2c2fa86051a1564f60958066b2774d942a45935b26a39fac9cc6ef0c2a11b42c786c4b26f12a4a8d5935a07e64ce23f8db8b26311fc6df4e1f88e6387ac97c4731d7564b6185837517c5367e23f8d9eaba30af433a95d0a8d70c04181845528d564ae0c6991cb25311541808303004e51aa9e0c5312781649e298814eb24b063cc8e59238e821efac90c12f01b9647e14d8de29d1f028c747591d8a560beaa85c1a30fbe0a6ca85591b81be0d8c07257138096115403696ad08de08ec30c9712b23317eca66591788fa3eaac8ac87d2b695e2605683832f1163a60b898e8b21f1f14c87591380965312c88c45b0d19643e430885d0ef61fec1a3590bb2164682c86c7590e61642e2d0919eb21311f47a64b478bea2d1a91ad2350a9d641e0d08566acdf17ecb37590592a6153ac81c0292f156406465823caf6f0d8cbdb55418f5e16b42a7954112b963fe29881df0b255b7e2d596deb1fb028ca5854ab86e652aac7dc373029d63e60da92629d93475c76458f78b4206d42bc58f58a62077c0a458f383be4dd2c78c0ad2f114f7e28e815927bd616622f9858b1df1ee48ba58bd8f6262f2c76c295031636dac75c2a928a563a63dc854ea97b1c1cb16542f8e361432208c411285d4bf629194bd25f9639e0ad90e8b1cb16bc2625429a852254ac71c6390c8e08e2c70ca81046a2a42c6fc7270fc5637607c8510b1b747e403458d9861608f2764c2971d912d1e0b9830b168e01e2bc5c2952f15635e4658238b1ab502c09d5199a33246c423a9182a33311cc23e9198aaff019c12e957eb1a73fdcc68c4752021373e6e78dcd068d633e3908232876b0ed40d78148b06360c45b7c47d16dd6336b8a80669fe73fcc0ab8fe48cef1a9c35186770c0561860ad90dea40f481c0d3554783926182838d07102c205e483c4ebd9d7a551a736ce6d1cde0d1ac65c4dd0a196326ac089dd0d455e8ebd19082ae5703d40f547cb8f965caa1dac14f02920ed41de82f28cc71d943b487150e42198a944c71f2511583eb07807485d30a9417458c7a30e13ac84d58c588e63a9a057c4ef015e037ac61c75709e61cac30158c1827e62fe2458290b17b105c1d558bbab160532c5cc3cf01c545e627591ba969f06cc5a796cca23344640b681792279446688c816f22f162de1da814eb16b0d04197812ab16708d45e1504babe6412ac58d5f904aa0d1ac57c1b3012162b60b18b56b157517406f58a9805e44cca8691beb14f16bc8c758a582c23d527d7c0ad02fa05327d4cfaf1f46168c7d458a384f21bec14b8292b14324544c586dea91705e4a45989ab13f064c21d822eb13b16a43d9951eb1371ecc9be5899836a40a26fecdfb1bfa1cc2c4bc29712d9625624d8566a7ff16dc9ff5893815a62460be80dcb11f06ccb6647238e4613caa8ec02700c65474033588d86e204aac45c34730f20bc4c44c3fb0d85621e1ff81eeb10b0a9417650c9a19245aac3cc2b730f15f4618197d0b107))))) (q (q (q (ReplayFast.packedGroup 6 0x26140c88f0aa5870bfc18181c902fa051a916c0a310ce22bc72b51e785fa0c0c08f98909e171c7439782fd060613cc0724ef7804e48b25f6c53105fe0c0c5f64ebb975262cc5e74eb78e5a1c743014eb384d2099c6d34e99895a499a728ce5132653a460cb96ce9ca311f44168ee69c5319d425495d29c2309fc02f4dfd911652a26f5d03f03a536ae17f82fd052a36aa6f3c17f06f537260518e569b5710ec1eb4d6d852e58925f6c1cd029d25d61338dc2890f0bfc17e992c82771674ad1407b897a01ec162848703a604ea4a3c97511e5239e1508bd2905b57ccc62413b9c0e01ec156813b00f60b142438337066a0b0c1508bc0890f37242438deb1cbe01ec1628337066a1cbc19c8675105a1b944a3939f1bce64940ef88e710fe24fca3c8ef72e3a12c47598d1108fa3c1a4a3c07b0cfe37ac1c884871b9220b440187d50dca251c6d58e5f05fe0bf45fd8bed17be30dc3c687410f7a01d44d8887f261224fcafb947918721fdc7084947855a2f7a416cdab1bd6397c03d82c5066a0cac17f82fd08a220b43ef992507b6054403b887d1112251c7298d6d1c2e366625a82ad315d35b64168dc91cbe36ac03d82c5066a0cac22882ff05fa37ac3ef83db02a201dc43f893f28f2251c786852500da64dc74849479b5601dc43f893f1106230444293191b92121c72f807b0b5e106c26282d50416083c25a825d0362041c02b939f00ce3662416c07b058a0cd419584511b92397c38e88e7110a4c6441686e30efe3944779841b05aa19243208d210d2a35b2416ce291cbe3724473887f127e37f425a8675090e01ec39483350d861b043f688010c2a39444168e17273e012c2c7846c905b22144a393190b5e106c416864905a938a672f8dab1b92239c43f893f1bfa12c425a88831182121c03d8ebf1d5e38a46fd4e519cbe36ac6e488e710fe24fc6fe84b511062304243807b1e263bf47098e298b5e106c0b79399273d37f6262971d0b5e3c0a6e4c48700f61b2436d86d91b923c4c33a92c31d21372603d84870d9237ac6e486750a721b6436d8e291ca1379e19a8339273e1b0c3fb81ea9b93397c6f38dc90b5601ec16284870cea1b2419b832b1bfa0b2c1668e991755387e02e805b004537f66f584870d9201ec162867f0db61b643ea8dfd1c3e19d419b832b17ba0b245d78e9984fe38a696198c49c3f19d436483c92d1e21043614dfd87220bfc17e83db17162df45bd8b830e821e3442987bd171226dc4d1955e9b9319d403d86d90d92121c6e44de78cea01ec36c86c91b56121c72f816f1b933bf49618e2891cf01d46d544879bd6397c09d807b0552387c6e487df090e0424473931911b2250c74c8dfd1bcd3a6603d8e5f0552121c08494dd11cd121e6f58dc90fbe1f543d38e1f1cbe04ec6f98f030b5605bcada888310fe48cc49f854b090e5c726e4c07b055204ec6e486e30dca3a646f98e191e253a666e48deb05fe0bf403d82c5066a0cac372845107b6054437182a91cbe04ec08488e710fe01dc23e8dee9b930aa46f58e5f00f60b1419a832b05fe0bf46d58dc91006042422888e707b621fcb854dc980ea372470f8deb00f619d41548e5f110a21fc98c886d127e0b441338e511bfb0a34244971c9bb7099c75b4dc980f60b1433a8dfd1bd601ec16283350c42387c1548e5f06560bfc17e845107b605446ed8077110a4c6408482d104ca37226edc33700f60b1419a82c30276376a6fecdfd318937266e495f31d2311cc75f4e518e5a1c747898efd0faa12a4723c6030d4137f619b83350e5e0ce46fe4ddb9bde5ba42398dda9c3f01ec36c8ee700f60b1419b833505865ba4c624e198db24cca472c8e5059d37ae03d82c502760a746f58e949bfb1854ab88d109bd701ec72f82c5066a0cac2248413178d36ae09d8de09b371f54350413b82760094035807b058a0cd419582ff05fa366c6d5803f264e38cc4f389e3089227ac1c98e949b57397c03d82c5066e0cd41618d9b065636ac2248deb055a2f742098e949bd704ec180872d0e521c7439784731bf936be01280809b5704ec0128e329b47104c4f54d9b82760c0403d82c5097a074cc9786d52ed611cc1568dfa827701ec16284bd0276366c14d847f1b8e074c36a8d991b3f0ab4bb54d9b82760cac19b807b058a09f4396871d0e5e0bf46cf8ba9178608d45e786051c66542c0148dbf1b3613e42758bc89b3f0cac19b807b058a09f45f8c265175104ee03d847f058a0cd41958449066e09f4396871d05fa368c6d58413178e04ec5a38c070d3618125f2d1f32ad12d1e17f82fd17ca2fc41cd8c0c89070b0c210c2ad175504ee5d7823517c901ee73f99351cbe04ec03d430180d65b7a03dce0700f60c040aa8077084212d40d9887d111202340168881124a58244658335067204cc0f38483004e367c02e8b4716c1367e241802706560ce4c9e4b479c4e3bb42fa9579017e08f2241c9d313a24c9a210c301036601ec0aa84211b710c06180803900f612d403a887d1112023403d8301007206c40de8d9f1c7e12d417f83032b16054403b887d110621fc4449233127e0234a8681b11b5e053c5a39940860338fc180807b2b160544b85887d10fe222449f84831b712d1e28a85ab26525c72241c4b505fe0c0c017842123ce54340d882a9090636bc0a79941093614c4b8e8eb31e0e) (q (ReplayFast.packedGroup 6 0x3fdc2df900f096e128c2cd8d431a0a11026a1d00d201e145c80990150f5e3f14275866f2b5934166a18d049073129c6b883dd0732634c41c8069043e129c25183dd1ae216fc25285c9088234121eecd710b7e0e6425284a309220f7481f81371b1e46ec8e082d70a2e019c690811f043e08640a4964c999f13acb1c43dd87ba129425382a08883128c08f9371004e3c2c22080670022037c20180dd0e460d84a1244419ae2172408f9371004e0894667801125bd0f766b885bf0b9212942518441237647248e0948b0a2e45cc1ee8215032606049a6964c87bb12946b885c92392128c8dd85bf2382522c8b98eed1dde35d408f9371004e0044021804101be39141a392592d2e0fdc1fe83dc9aeb4a0485a44419ae2131c251844100ce047c10f82231aea2f4c5e3944d859a2ea26bac4f522ae1214847817518e511066b884c70b7e17241cc84a50946092c6ba84410fce2f4c03a8bd70da61a0443e918f23864b248de50c3a69a00fc861528182ea5b32220c24b1aea35c426385bf0b92166c1cc84a309261104b09934d007e5b7c10a821b304a595ca72836107c30f5c1f08799071d110612582a925c20b0c96992370882054403c9281110a21f49528889289a122c28b946923854a0603c887d110622249199281289b461c9009058a50315242a587af09f548de08f8193044935d66b885bf0b92166c251849122ae457c8ac85170f5e5bd46ba90d5211e584c970944c9b1f20e409b8d0e9aeb05d491b943a9ae753cc06e4d7185ba13426a7c4eb182d350e0c982a69a83411c23a905c9a6b404cbbc90109a1f463423a91c485bb1bb416e811f0732129425184a71a1d3486004801100c5347e2758b809a1f6124c698ccd1a1e11d4a7d909a9a1f53ec8594d05a01e40548068fc52026145cc5987af09d64a0216ec6ed05b92cce2fa94fa85bb0e646828b3306621444a7382dd00cd2ccebda806685bb092c59982dd0585341603386f1140a0e6435a82dd094a129c09882a1199a34d4cac967d1a8133362fa97e0989313ac8594b3387ee100c116492f9b2a24bc6b88b33189124be4068815100e35d21ccc399094e1294497806705ae0a82599c82710222cca624c80d100a35ca599c81d1b1d24be1cc970104ae1da4022846d1c3a129425184a7024a24bc68785c90b7e2cccb0191d907fa1c6c393831d0fc251ca27dd1bd09d642da242d15709d6423a1ccd7010732121419e832d07ee100c1fe84fb125f087c68744fb808a11b470e84a50946129c2488061045a00242e485bf029e14340d6871b0e4e0c74a35448587325c0424282151a1d12161cc84a31c3a13d4b80845f094a12f4029892f00ce13ec2e48221098e1854098973318921af42424c49989234b422d8d4498933124695845b1a8531266668643238d12166988d4f189235246a9835d0e861212662c3390e5e143227dc4d109f61944bda492fae02095c3b4804508da124410f960327c213421ccd70104ae1da4022846d1c3a117c0298399198a06c44978d052c0616fc687c6b509a134160228067044a0b6c1b389c704fd333e033822505b60d9cbd9492f894613d425284bd065a0fdc20283fd08820c5c11582251a0a17242df84c723b245d43f3871b2d161e044978ccd1a1e354c1a88484999b203440a8d20925f347c6a6880b1a9d0e66248839908060ff40a5439989220becb7883992e02095c3b4834723f2019c13a82c2890b190c2428775125e26a2662c3990946387427a9701008a11b42528cc5138e1ad409884d10b7e3334220c32d08560ff42204cc58732128c70e84f5008a11b42528cc5107204c437a82bb09a216fc666ca65198e116c6664cc5ae02387412b82c325c21ad435e832d07ee0ff46678cc53012334418b8d05102a45d21ccd70104ae1da4022846d1c3a129425184a729ce584c9a6903f2dbe073c286871b0e4e1cbc1a391f900ce0d9c1b086b5301213443f096dd05420e3cb4283db1fde43741cc8b76a03717c480d548da91a1172caccd410c623512bdac2dd2f69655e2568de691cb0ab447296e0aa2f05aca8b59558a5606242b05953ab762574ca8c8872b695e2629a9788a9c71f4ca71561d82ee5872ca7c2ad14ad653614d9694b29722b44448b4eb2934c6416959478a3a651abc0c5b72f01651e47c887d2c0965160c593c8ace7067493254338b8250caabdc52d0a5e126c3fb86e52ce61a9435f87cd2af5650614d87d52ce564feada888511064a94919946909165ffac9ec2ad28d25d5cae25935936a132c2c296acb26316dc29287df03421592c97c6e7099d5a861ba96a112160e9ac96c2530bbe187ac95c077110a220c9529233287350e4346592786d61d2c42987809667088c1b48b328e471c5439158e98e5e1c742794e3582c638d2650ccb71966203c65058b38b3e40321ccc163073262cc0ad909481ef03d407b8096b1670e647e7cff11f7e057c7e7578baf1646f42ce91a6b15f20146065891847e30aabc5c59f0b46467abafd1c3234216a48db570b8cba2c9c1b79510a5e71494a4392f326a95b7e9278403012d5b3629c84eb09ea31cab47c4a90fa659cab12c19106f5568e2d697d4aae7137c07e80b4a40b00bc902550b8e9a1e025d5cbb9175e0b2c5d548e191c20a42a6ec3fb07ea1e92a35c7e107b14e6691f9606a3cf009c8f353298052) (ReplayFast.packedGroup 6 0x432c0b2913a99ff450c8e6901d276e166c2d584d1236533f60b88157220132c66588cff0c62192467e4d3b8d4e5a34a6d4c8b87f2322a68bc76b2f82315e62b8ee298cf18c43248c6689c7138c3d287309a031d9c1fd89ac99cf0fdc3b48257135932c667f8d890c6a3402645cfcb03cd321e1fc842f1bbe2be2634cc690c6a32c24f2c223025d18ee2f298850c751c0606691de8dff06bcb2281a48c83190437f8fbb02ca3f1a37fc15d259519060b9907088f300c423c86408c7320148ba462d8c7218b46c186431b0918b6318862d1b0d18e631386390c7a3622320c36324ee1c644c795812e2a188432082e10dfe6564313863d1a951bfe1b1828300b6187c22a86fe8c830d8c4c795810c82592a37fd5492891190617286411a8a192467246418c822ea223cd71501a203341b19581131e032c17e8add19ee279493b871508f265ac64e862f05ca0cec8ed86ff0e02189431f8ce68e03354463d839d1a2d1bfe17286ff04465f7422391750bde45cc380916b190e16a48b64c8799c618fc69d46ffad521bfccae4c839906321c4078c8aa3b718bc1728bce9f9762ec0a34c9d84a6327223cc33b091e125c24c8567029a476c17382e1137a1a849328479152265747e589ce88f31154111980508f1476e010801523b6096c16f862ea3b7005422a825723b61bd40318478a3b7126424786a123b5621631f863714ed18ee53c8b490c762cea8edd265310933de1b183f5330249da317ccf723b6361c3178d84a7df15142a18b04993b0964a244c9b8a8a150c6084c5f8f7264aa62cd449092e4fbc87a4c5798ae316464d8573194d31662b8856f1939315e62c8c570ada317acc2c0cb01a22b74a24973b13de273ccc1c54122d9660638b8388b2ff65f45c1853f170165f65c58c190a8230a2966c35b259932663dc817709d63262cbdcc7518fa14fc639544981a25122cb5c24d32d552763c793092bed50660338d052832527235dc49b0d761662cbcc67d094165de0b5954ea6fb1ebc9be5975805e49cacb9c893285565c68fd950cb2df537ca865943964e575a926c77d249a1d2435053b7ab6a05bc9db547b896a51ecb23493d896a06cc046888b111224f4ca1596d88fe3de2cb5c249004565a639b86370ee11fce40683f30ee226ec3f957438bea5232b0cc4a52c3148be036922eab87124cae14511936a025c023851093eb5d0c86389f52055555639d955f2aaa2682cb3c6f90999659646c986ab2c70dd4bd2940ba816581a049c09332c347cc145595f8e121332caec5ef22e5656e2ed8232b2971cac3928536a8734d945339438b28319bc470868ca28317d42f89140b0a716b42d391b688d31c5c23445e1804208cc39587250bc2614ac97c72b0e3213ca92bc0f50b0e07aa67dd25705e118be3178cfaa05f06f40d9910699ef33dc8178cf90c4a33f2817c63f0c66360a67bc6450c5618dc67b4b2b965640bac91c65325ad11a63928604820708ec0118469020614424e1c98d13856466029812ea21345d41ba9108b1df0b8c26658b3846a30c2c4bc5bd27cd47f60ce91fc93070cec196827c91c323844c155a1ab42483ac3bd71f226d348e470895c9a1b16fc0ea81e3273e133c6868d2326c1619e36186bf04ae187aab6c4bb02de55b2c24c15516ae21f4b18582587f2112a97ec1c325f947d6a6991f52d3d5f362539716af271294c97554b8a2e12ecaa5565b89d656aa437c03910dd4f86160809c89b7136c26c814ca3fb12b414d91fc9a4714b49f04d0d8d6e165a683cd0d1a460e946834d0d87460e7c68653eb8f1a1ef4901d65b262147461b089dc9a7f480c8e84d3785fa0d841a3442787f2086c0f74423884e0c842114d338b4245b2668ccd122e61ebc8b64cd18f624faa665c73b254e557a53ec41f2566557a535ca9514d60b2453e4cc9999234cc66585731a7d332669b8cc90ada334269bc56f0ae234dabc2c32f068204ba4a2d50d128a51e2b99c26504ce3df284ac16f02ce4252a71c4a929c55bc61cd9922a9ff1bb4a7f5007b0ce401a0dcc2132f2502860dc80a0a63f07cc98f55ad8b7656b26d5c1971b555b76253974eaaaf02b4aab56cd895a6502b64c6ff312d175e33885d6ad17075cbe6567d80825e12a9ac74d2c4d28561ad8a149ad704046b540fd81fa54d272dc07b1cb53b5e7288ed6aa5701bca95437985f20de2b28c0252d91556e24d955a8f371e6c250564d8146057cb28560384ca2322ab6d56d288d57c60e489b4ab830ab4a5255ad8a4a57c2ac9c56f22dd53262df93e6a93b3414a6c5293813257d494954738b7a45baa38c0452b2551ae49f994b12794b7e2fc9918a5034c2c02382bd0dde41bcc3b4d8fa616012ca644d81a6160264ae04d7f964e0b0a6bec6bf164e4fea6bac6d72ea102c637695ee809b0134058846d02021faa6b8c46b2caa52726b5c5852939359e38198089a871ebcc774d05801251c241cc33d05850f761ee88391ad620846c04839900e20546b443dd9afa359c4058d7e873335c426385c9094a128c25383dd1bc23794809901510723fac36983991a0a350c08f9371004e019c00880dd06c250941fb84030449350e80684f51f8a13ac6954d05894e35c42e483dd202a129480988391fd61b4c251900d0f5e16fc807815126fa11064ad92a524e10e662538d710b920f7425288390732))) (q (ReplayFast.packedGroup 6 0x211c3c04743974e133a355c479060a1d0c35589a50e02266c31c8d1707f2340467b8b8310a7307c4298b7c8e87088c426844e8d5718e44d2870113362e22182cadd19ee340468b83f90c722694380899b06c65604355898f060a321462d8caf192a32ac64f85711c1e2e6a182c98f0d562694380899b0c72345c1fc8d0119ee2b743a18305190626ec5bccdd9194e328a3a1c7370e86325a5a9cb7d183e2e24429cb9b17190c164c78d010e023a1c355847910a60c1408f82a7089e1b9442b49bb96a632f2182c9a50e02266c56e86ab0ac618e468b8363020e0c14095843313752d4e62e8ca5173632e24ddd0fd202a42dc8de80a329ee50ea429c9a50e02266c56e85630c72345c1b1812f086665fc8de46ab934a1c044cd86391a2e315c680847919ee088c643844f1006214c5bc836315ba0f8cac08c890d5632bc64a8ca919562d4c70789ba8d571aac5c348a39532228c4cf46ab86c60f8cac08c89171a2d4c4e089a30d562e22644cc89197a32b465c878f0fde27044d186aa9737203c5cd4e878c722694380899b16ed31ae5c58b8d100a2e22630cc7d18e631fc6378c6b18f6318439f8805293a267c54c4e0f8e721cfc65c4c1da61228024ddc9bb0edd266e10e899a8e031c0460e8e0f04462614bdb4e0f983a2614ac84ded86b65a6260ec36313ba18e46808479183a113c10e8add1702113c10e8223171653cc5c1853f237a376640d8809197530764d282fd1a2e0cfc22280cd183a584423c80d118d30a7c03e4c5d994a31742b88cbc98cf319c6344c9b970a2e2431f8b74983b0d8c17e8d17067e111409540cd819a06a24d2c363183a08744d24c8784465eba60fcb8316e615c45c64c1d99ee345c1fc8fda97371dbc595c9bb140118e668b83f919ee0d8c0a8863904462cac6ef812a96572b7431c84790446113c42681511736124c6808c5710aa321c5954b9b86c62b7423c8d0118ae18e4111844f10aa213459581511a2e3074ac08c211736307a610c4ad0d41307656e84791a02315c31c8223089e21544268b2b1bb211e433f829e973712ac1bd96a49657054457c8cff0d8518e60a88d1707f2315c680847919ee2b7431c844f1736377c5958af90ac6570c42586c2965733dc68b83f9173618e462b8d0115ba0d8c3338c1d23aa56045954c1f983e45cc0b8816521992cae0a885631bbe2e649329611174e307c2fa8b2b1841307e8b9913d02ae440a595cbf7173e30c41ce81f71655307660e8d1707f234041b192770e365a9c2cb856f30a130760a8863906c65ad40974b9bab2218e631c97149733054464d997c954345ac0bb816520e918e667b8d011a2e0fe42198c1f29e605446ef8add17362a842cb973d174e18e45cc8c1d1b9e1e5494c4dcf82a22ffccbe813521e930762a18c1d073a2ff46e0c81b237930762a1917521be206c09a8bfc8c7353cc5fa8c2718561654297929918520e7431c4ba7892216525cdc1511bbe2e6c8b78d872c225c7c3f38e9b17ea0e746144b9b8ade476438d87270fca2e6c5fa8c11173a30a409a8545073a437a5cdcb990ae2300461f8135073a43725cccb9917462e9c2a0880f237915be60e856f174e15b45cd4d87a7fa45ba60fc15115ba0d8c6c3456f8ade15c460f4d1786c611e422489ad0e2a0c6c08f8cf7042e08746ef82230896340456e8d171d2e1c5418d8e432f8205840b28ded1df2373c8ed8e871b82584470783751e02070cac44ef98ed626142b187d3054633226f6cded130a3be262bcd0108f233dc56e836307ee339cbd98449135a088c10b821d0ed61c54be0831b1bbe0b0c8658c5723b7373cb08971f03a5432e2b195c310961afa838c0970585407610b83f903d53fce1fb825513593a6ebc5975e9917085c6454ca7900a329a724c04f2f4d32de65a8819100a32da71ac031004537a606697149bb3054403e80d12e29373e6e78dd91c6a3a6a6ecc17902c239226e7c343067e37a46e781651bb13f3e24784970ac119063208fcf20e205d4c304fcf8c823f3a7edcddf2e29361e4ee8562990f4994b8a466786c6277223cc36324ee199c38a8fdb2e2a034417280cd00fa032c67b836305fa2ddc64389ad1b0e1bbc23c4d879bbe085c15a8c8a88f3199c7ed971508f203341728d8716ed3f6eb8a8add0eaa199c172847919ee0334a9889850ac6088c5bb86ef1a9533fe24998948ccf11e467b8add06c651743aa874f0eb25c540668cff2a622614b4d85630446352c3338279025d360e862916a822f15cc08b4cffa8ba1d64b8a80cd0e9e1c5417e8d8309a233fc21796172e9a36268eb86669b0f46e487c816522e133fe6c19715019a0344a2e87590e9e1d5438a847919ee2b741b182fd19fe10c46c2cd51025d33feb54833b1b0a0b843338cff24ca124cc454cffad520fec2048107190e328467f4d83a8ba1d6456e971501a203343a7871519ee0bf46c1866705c2475c6c2c07d190e5a6a6c1c2232e2a517438a836305fa360cb6e812f0446354421885d29b0711e4111945d0eb22b74b8a80cd019633dc1b1812f207e322c6ef8d4b2d3535464de951c983b30ac60e85731739352e6a58ff31fb5352e6a590e102da432a6a5c16102aa445a6a2c7650ece215a65accb51972203465e4ca19942351440f8807194d351665c8825194933f667e911721c205648bb4cfd99fa) (q (ReplayFast.packedGroup 6 0x9341d883c31a261e345228d2d0e6a09641e2839106c6214c4d8890106fa04ac0978cc70196109c4d496e719150fbe3ac8604824f0fec1118587084e200480e9789024d096642a84e3137209642a28a991082093440182230c7229141e183b119c234c46968d13142a1e241f78f7e90ab088c1b1812f06c6093421682fd23c6138c4dc82590a8a088c31c8c15049a0f141e18b11159e27c406580d106c610b417e91e309c626e412c8545153214e442088551006088c31c8a450eb20ec41e38391138a26b49e38b95064265ac380862b1619271658885450ed660e45cc8c1b138a27f46ae49c587de36944e295e4973305640b18dd284b309341e183b1078e3464420824d07860f1c12c8d5493fb118475542599372138c4208855049a10b44018223159e0e441f7878f0fde26fc4818da502b2058c0af8259173226b44fe824b0d892e663ac87211c362fd46e949fd849a0f1c1e18855108210b421e89fd04460d8c1a1812b049a032c068884110aa088c31c8acf0eb20f0c1e3836305fa2e545cc86c484b3210442a824d085a10f4111836305fa1da48f18258953326e42718855049a088c31c83c3078e34ac2a28d4c9373215412683c3078a31e412683c707620f141e18a45100621046378c7b18fa31fc39a878d07de3dfc63d86430edd09664d68259137204aa4f2c6491531138e1118363025609342168acf0eb20d8c06880cb09c601ac5fa8721134a2792271cbf9049a210442a842d044618e4567875907860f141e3836319fe16e409783a909c61c8430244e3849a0f1c1e2896b19fe032c0688acf0eb20d8c17e89a5282a138c2ff4b95ae7a2e525fcc24d019603441e183c507620d8c17e8223201a3b741908a3716ed2fd68fe860497b715ac6648bad87f620025ccc3f71fe657e25cac459091e34ec3024b5387f620ec22840c9a86a13ac06448a7914e2d4c7eb8fc702a63f8a567d669159d2e3e337993c8643377cc788c8b1292125c1904b5396a64a847de4b5382d605647dd4b11804a01f2567c24d07862f3c22d8bc8948b1d3c3b2824d06c60bf444e8781087e10b4095812f135a09cca8e47bf97962f5c5e28bcd148a1efc5ec89b10ada3072535c4a701091506cbd8a6b0a8234f2535c5450a86349a528cbd717aa18fc6e08bcc948b206c4048d5283ef44bc5e68b7703ee2e422a0c5411a5d1efe5eb8bc517aa1cd43df49fd93fa2a1453549b9849a0c5406580d107860ec41e382fd0ed2339c4d682531372127c3d29383193a26ee53589fc893f127cb8449b9893a125c01148a397ae2f545ec8ba90e6a201445149a987f226a40f344e3849a0c5406580d107620f1c1b182fd134a51c4c6e84e2884f0fe421389a9a07e11424d2c45905fa26b4a128231004525ae24a849d0acd2426484895f84465402484c24d078a0f1cb3485628adf5f042b747bb804a378a399c233289118e61b180d3025516d60e188b48adf1d943b5856f1c963c3c31c85b4856b0d0c15a4701a52e43e40ac81631fc90c8602483208c7f2e64cbf46398c7218fc09a8b8310362e2a31fcbff10362fd231ccb9d10362e922dacb8917fa04d45d1432186760d0c19045b1a272405c0aa90fe88f33f14588900c864301b4afc924e860b3a6c2b78b83173246da126c47906c60c1419d84490446085c10e83210cce5c5456e85630492093405b80d10196263c2d88b991c6a123c932801b201a31640b099848b6300c4cb5973d147a28ac5278a43147e383c29f80ef2cfd0c861b189dd131e0d8c23c83050676112410e822315ba158c67b863f06422ffc67b8bfd0c7233dc5d6836308f20c1419d8449044633dc5fa8cf708f20d8c182833b089611240f982170a8a2e5439f88031bda267c4d089a912e2257c4b585b50b6215c48ab836308f20c1419d844b1006090467b8c01107e2fec32286d505921eec5ed871119ce182c5fc43218c7e0d8c23c83050676112431c844b1006085c38085450e7e0e743c68853136e26c44d1890106fa0c8423c8363060a0cec224821717450df61f6837c864337b4b4c8321262204d45c7470186c611e4182833b0892085c5d2863919ee11e41b183050676112410b821d04462b742b197151bbe373a31fcadd18320d8c23c83050676112410e822315ba158c608863906c611e4182833b0896200c224821d042e33dc56e85430c7e33646b183ed026a0e743c6931121be24246ef89b906361ccc429463f8c72150c1b18479060a0cec22588030892085c67b8add0e6a1c041ad89a50c7e18cc4dd8a5110a526ee56e836315a22b3c6af8d610eb2327418d49a59006150c39a8a991342257c5f98853873a1efa380ccc119e20fb409a839d0f1a480c3df463986c611e4182833b0892087456e8b8106c611e4182833b089208741118add0e021e9c2b1898f0c72112c401821703e633dc7078853107e2e0c5c4853f0ede26844d4895f12d616d45be8b870f1a1eec36a915693374eb42d8485397062e243d38e0f10a51c064c7863908f20c1467b83630676112410b844b043a088c56e8b8b106a2e0c60f8b528c73188444e945f06c611e4182833b0892087464d4305860a188444e830508f218e4310836304fd1aae52289f9004518e618289a50e02266c31c945f19350c161b183050eaa26ec35589a50e02266c31c8add183f2e0439c8b889377) (ReplayFast.packedGroup 6 0x158c0fb86c90c72096c182825d0cee1a2c15692488d17385c6fa841b27ed19de6f98dcb1ba2106cb1943058d9207dc2b186e70de2176c31c832b0dea0cd412d8451060a17d433b43058e3a1cb42ff8df31bde17c46e88267083633ca12dc63904b60c1434582671bdd1a2e03a8885254a4e3c133955d1df90c161338f1284b718e412d8de1271e0c1470b8f031c6205d43454305a71e5824952931905a20c141568e0c860b1ebc938425b8e521c7419a832b05fa0c0c013811f01ba05440ca81930fc2112c182868b1be6096c6eb468b855a491a31ccdf11e223854306c2ad2665176e37886e70ac607dc36485db0c1a37c478883212d8e3852306c60d0c7219dc6cb46398c7219dc6e546398c7237bc33bd77b00e918e613582ad241e5d5c168460d8c72183419b833506560ce42f78dc28c1b00bc2f78def00ea221443e92a50cde183231cc5ef1c2518368fb88890d161e9c2f78f1328d21ec477e8e9d09466494727969f1e0e16dc2928565033606847358e931c59176e37a81f70dce1b24306456383ee1b242b185db0dea1b9c306ce8d1d1616c46ea45db8ac615bc6f585630ade3b5c0fb85db0c1a369c95d8e8a8c1b07dc15e95e730c9176e2b1856f1dae07dc3648ed51bba16c6337959e8adf1ba47288e7a8ac707dc36485630cfe1b9c7288ed51bba15bc19085b10096176623d8ea08b6339446ee9533263915be364803f00ea221498c82672a660b422b1c71d03ee1cb42fe82c5066e0cac17e827f05423aea2a0cbbb176e18945da43a99c2e37e42f683a889634da415497791dcd0f8e1338cf4878b12e443743a98e521c7419a832b05fe0bf41c887b108961f8c6b78d5b07263592190ce511b661b9c6e3425184ca0cdc19a832b067225d20fbc1f732661bb476141f78dd61bb437186ef0d9207dc6f58ed704a2457c6fb8e7b096a01ec9c08e850f5e16a4262893f14ce49c2128d5f304a10c1670b8df904b710545a342519dae0cdc19a82c304a201ec9c0825b1c2e37ec70684b10cde16a4a34897b2c8d096e394871d00f64e043f0824d1d7e0ab475787af17c109461288ea083ef1b8c37686ef0d9207da128ce01049b0ab45f294a883ef57cc396871d0c0a0a840fb8ed7066e0cd40e984730bea0b0c73b8dfb055a340a0fbced71cf6074cbb58127855a3802068c58f080e040440087270a25016e2c493fa806300c41b1805b025d032e6138c29100a30aa02dc24d087e016c0188127148a0f0c1e283c70c1a294202dc90900632b3c1b18031023e4a12018c24d00b610b40938a45159e1d641e183c507620f1c1c8836305fa59a406880310196010ca128d010ed615043df40d188b2126430186050dee214a065c363159e4a1406580d10046176cb348127049a016cb3c83c3078a0ec41e3873304a2493c645863f03ed094e434845c80bb115c247856509f1016e567875904a6180c12683b107862b3c1b1805d084e094c1e292850f12032c068966900b6049c52283c705fa1c8439584590e4a17642ed83211352096c1fd8e35008a5a9c2cb830518ce318212dc2fd135a509412d425385fa0d8c12683b1078a2b3c94280cb00ba0f1c522812700b6094c22883e325ce18841e383c311450c162b1854117b616c212cc7a52705094e214903f0eba322c7e587670add01761b18acf250a032c068966900b6049c5228759049a0f0c1e283b1078e0bf402e842904b21994c3e89ad172a50941298023093e1254353886484b309341d883c506c62b3c94280cb05fa0f1c1e18759148a049c02d966901a201743ac860308521c8401889a480bb158c228833b07f20fec1fb8ddf137601743c48259008a49f46588701194218fc8e6425986762a6202ec6650bb25614302405b959e1d6412683c3078e0d8c17e89f100ba016c50a966913ca032c12c83a90c9a09e422883050c0a1a9ccad849e860b0fe412683c5078e049cb3485631a02134439596930b2e0c121d4c677026109664f28a1500b6017424a848f00462a642ed845104f2180a093cacf0eb209341e183c5078e0d8c17e82230c72096409389f101a2032c4f283a91206257c02d8a1513fa125454c848f004611442ed921b0bfd2a6619f8b9532b6008a4fec56713f9285619d826f08a1240e1d48acf024e27c406580d10eb2093424e849732d6181439085db135a387c2148982875309341e383c50786088c31c8363159e096409389e50752240c12683c7078a0f0c111863906c62b3c12c812713ca0ea44fec4cd0ba52796173865708a2271619d827e937314c4c784903894a174a432d811026121564028bbe90a7123c3538604875333fc1d44789a3fa04c23aecd850255138e4038cba824f09341e183c5024e2dda213c3f705be1142093c24d07860f1c5eb8a45049a0f0c5ea824d07860ec45e28427049a0f0c5d4878d0e7e09341c8812706fa24144d1835b0c921dd2093c24d07860e4409384e317b1049e12c824d07860d8c0938b9089c71e3439f88052bd226dc4d189e4884f09641118639148a09341e183b107220d8c6708d2d1a260d6c3c684e31a62201421385390eba0df46d28cc702b2058c0af83f91fce422cc8184508ebb240c4df8a010ad6173a271c2230c7209341d883c31a260be45228d2d0eba09641c883631a0257ec09382411a4a331c1f6837d01de2192213c2230c72)))) (q (q (ReplayFast.packedGroup 6 0xa1a62bc4b52c1d30569928c6682b7315c0ad8c151ea91bdea7186f718b9305660a8c5931cd319e03a8fed2c8d318621f943298bb59bc73a4c5982b6316262dc6e32bb1316662c8c5a8ab713942ad4c5b88fa43e262cd5f308e6439212dc25b09a1315e23f815b21d2305660a816702b64e3c8634c55a82a4602618c76b0ed211aa60fc13722e5307637495d8982b056c0ba90f4980342bc0b1907697ff0cc419681ee97fb030418746918d221a642504bfbb172037a5fcc527093a4b7a5fac5250b724bcc2af4be197c21a9a5f7c35119952fb63a984f297cb1f043e6938297c31f243ed938286371d5418d4bdb8f2a4d4a5dfc58b2d852ede1fc81ee95e30f9c5784b9989d615244a9895711f224943349497286923f69b288fd2b96152a5cac53102912d1e23e9170961b1bbc13c942704e516c62d8956894a32944567d16b08fe3de423e917108e657cc8b44a5194a22a66251974e94a329448b7952d22e65b747f7813722223a5c74a916d1a6605bcada851710fa220c444893924664df48ba8a99208640fc7bc848108ee45c4c0a9168953312eca1581bd0aee3de446f84fd0ad245a2528d6dd1fde54b48b9813722224ea48b695b5110648cc44292a502de1bd426885bd22ea5ffc668956109166442522c2ad29dd28562bc89fd85521fb436149e5808a01922c4c4dd0b1214da4ddc58b136926a63c6837c934b0d9c125827c92f7593cb4f49758a5a12824afd6df03d5252e15697788c3b013c30e846e92131bdca6849038c2a35c2451c4a7244121be33793f890d319d46c848658cea17342e9882d8dca4e2a3dfcb75170e0b345bf47a5842e3ad208bc739022e252c3b9478986d61dfa3aec40329051cce20197868e5f1d34a82472b906a0f1c225403185fa00c41e18341068a5c5408c937e8d17050c1c3431d8e9e0d9418e460d878e211c22543c187824f722edc2792e2117660d196ce84e709cc02180412f7909ce030806304e647e21e2c10b16d504be09783c51dd9156e2f28252878b0f142ed84a50902659c77342518aaa13ca097c3c5025e129c09384cc825f0e64128812f1bc10a0e27e9974825f0f14093812f0ab61764a9e82828bb326d4b56858509a10a0eaf682832e860544ac588a68ab71c74397812f09ee0ce41cc8283078a049c19a82ff06063314b5681ef0ab657b43068151034e01cc0a7887d1106124428a8889246613242ec859b0a9236fa306c339066a07bcac588a713ea31522adc12730e504be19c839905060cac09783c5024e1c7439782fd06061834662846d000a5f4406e84f30aae156c264460d878a049c38e872f0c1a54f4279460d86720e64141832b025e183417e830301c619de00289c68c1b3b9c1cc84811b7117662ec8e5e8bb70e646dc4283850639fa128c2511b710f1676199330733394476183991cfe54b477643999cfe0e641e2872d0e3a19fc302860d0bea049ca9e872f09e63b9c38e832b0f0627e4093872d066e176c30f99292bda35e43218d7a8c1b049c38e832b04f2134464085bd0f010f161cc84831cfe2fb409b8de11cfe04dc81f802506024ca49a1860d1c0218f471c8e21078a3b2a31cc5f518250e661cc862d9ca23b0a306c82d2ee50e6673f860d2e9e0e6431c460d8c1a18b4753463d9bba0c047504639ae9e124c09384d10e5a1ca419a86c10d86200442082f1198a09e42b492d68c5b0114662846c8c1b397c770807b0c1a3b0c73f96dd1bc1183673f903f1c0e17fe01c996e8bb7049c396871d0bfe18b22eccee12856381a2b7c5bf099d150617f83030a625ac2258c5170b3a48e2243d1fb2409120e03d8ec2875338842438e38864318ac50142ddad6601d2142c21b012d0a0e09b8de084d7168472c425ba6d20b74265425188ee3a9a0fbc2fd06063bda0dcc66f265d049e0fb81b904b619fc3738e5106423b542ec81f71d6e096c3738e5103721ba40fb8e7b04a23b54372832b0e3a1dfc19b8285024e012c92786b50a81049e73d8337066a049c161828284b706e40fb83370656096c76b83210dea0a1438e872d0bfe3c44746826b2fc22ed2141cceb0c7a33b212dc1b903ee0ea437a825b00f636cc2408ed484b707dc195871d07521bcc3bf81b904b61cb439483371b561f8c14185ff096217bc17f82fd17d62fdc5e78c31185e0b941cd8483180d12c617e8f131d3a1ec45de98b317dd10863dc935e875306e40fb83a906560cdc142872d0e3a17fc7598420890720748ba44218bde2ed21d4c32b066e06e40fb82850e5a1c7474582510bfe0c162fa8bb4837306e418286f51cfd0c1612d81f706025dca0dcc25b03ee06e418283010752376c13384731da90ea6162832b066e09fc043833509050c160dc8087058a07dc19b825b066a0cac373827f058610841808ddb04ce093478841b984b607dc72883050dce1bc4b5a96fd0372385c70a8e13058a1cb438e85fd075217b40cb83c9180e106c6fa41b986561c74378877f2dfa5ad437382c5004a01ac9a59369096200fc0dc86b71e2a4c9c4f58a0f0ac720445034305858a009403583370656380476a803f264e099c13f89d684b7158c70383050d9207dc12d8de11ca215ba2d8d1f32cf515be3068ed4860b096c2b78ed703ee1b241828de10bb616c476a45db826e01ea182ce7b08fa3a2a12dc6f51cfe176c37886e70dea) (q (ReplayFast.packedGroup 6 0x209c4108b54936706f4a1048f188ea471a1e3c3c713b51f2e1ba98c089f7142c4f943c79a4a40546998497091e007c3e583c709ca620c69987cb078e139427d8497001a007cc788187077203921e3c9b31a66365c3e58cf51b2201d44419233078e003447889b72b763c3478797f6936f3c0c78297f691e326cc3e58d971a660f1c00699251dea5fda3e5c7cb1a9a365c1e3800d1caa394c23b97f71ebd1f2e6c8801508aa05543e588f11cfa273c0678da091e301d444087cb09ca35342398d9102aa225c699848f0042003400a801f1b4e273c1e4855713d65cec265820525b642b23e5cd9102aa365c03a8883118234cc3e58bfb1b4e0e4424b848f002a025c4e789ef03620f541e783c9077a157c50589e313d6279c2cd873f06965bc410489b711e24b8a6d3cd25078e069c4e74bfb9a4a0f1c29c81a709f628f23e5c9ef001a007c6998bfb1b4e34cc24b848f08b2115c8de8ef51de61f2cc834da780ea36440aa8d97110623046998da70a7e273c1ea8a0a9b4f05540838015280e08226d2d7c725b607eca424cf583be33d26cbc455231e003400a8d9708ea11dc6d2906b24323cfa6d2cd9100ea21f44448d332a12237c0d88cf521f9365e8af8a4520c133d624b8cf49b2301d443e8d91078e40cc22a9121111211d48a183c708aa448401c84b9001a005423b8f6f24325b848af4d91878e39c473984552242003423b97f71edd18ce3198a069b0b125cb9e85989aa74b543504d339aa61b246998d5d891e13326adc74b0c05354e6ad915f140634cc1718707001a005422a8d529ab70f1c162844f22ea27ac20991369aa7018ca974d33a34e357422a8d331ab6457c00680151f1611f490c919a9a6711cc8d34d259a4a34cc22a9185001a00546a98f8b08ea018c13c91b29aa734946998d53236a11548c2915f03a6093482b4d539a6634941e3912d001a554c7198d851aa6457a6c2c48f001a020403f95532e6135be247800d010134964d98d6f22ea123cb3996b5034634926b7d6fd2d6a0f1c6c2915f2e62368cb7e8d912daa5ad41e38d8522be11646cb9143061635bc301875913c52b3655c839b15993646b5a83c72dfa3614b98915f1b22368c6cbd87721153646b5a83c72dfa3614b98915f1b22365c09891431a7e104c5764d97ad6a5bf46c2915f078e5cc41858391001a0054b16806100c637a432b8ab91582104c2fa91449b2318840988d6f816e099c2f88d6f2f1a29d26c2d6fd091e63bc6bdc015001a018a6b8cb3914ea191459d4d6f861617c45604d659bd2278a6adcd5b22e9358e3b4833f06861d9c99a4d61891e003404083c900fd357e4f189fb046a275a6adc2c5078e0e446ad4d5d878e115423991209ab7113c6d14d5593c60e4c4f34d539b4645d26a6c455231d2f8624c848f052e2f8269dc75b09ed0f1e1e391a71a6711549874d3188aa401a696c021001a005400f973a9a5729c455d8235160d34660cb9634878f11541e38e7c9367115473e43c793660f1c247800d002a405468c807e9a4b13d469643c7878e003400a89b31a33087c03049b3891e132a1e3c497001a007c4d991751a5660cc2e28d191a4a047c06e83c724d934ae4e78d2b216e05d48de4d2d89f627ba695c00d08ae007c08f97029a4b125c22b84f509ee1d4cc194d19892e123c98a49b3939e0e4424b801f08aa05cc0b081791a3226cc87e8149036234948c98d27807212e4a3f80749a4b007c24b816121fa053417d848f306617143cc85610ea63bd49c14d1982f2058400a9615271e44124d9c497091e007c8329025205a1714aab89b28ee701b4297997886bb03b41ae92af0ee5345e98f990a9a0f0cc49804d039fa63f0c0af90029a03341c5bb4cff8e36637a67bc5bb24d933d600f8149077a053a679c18119e30734afe4ced896e00e40de808d2a264e72675c0e12f9e0372656c4a50dfa4dca643ccad190e05b40b881691f8d339e12b927d0d7d3386275962b2869151e275854728693366acb854c99a3586ca1a4ccb9e9a11dc84f4cc9a89a2f4a663cbd317520b245e04cc589765192660d97125f5275697c89d4997b1a5c42187e698bb0db462e4cbb8f261d2441787e2997302fc64d4cb186ce0b9c9734caf88121b241668baa995b41fc6438fbd02ee3f8a655c7990fd12ad6196832f06560ccc198961e95672ad440e8ab2990f32ac84a8c871fe132ae83f8fdc995301bc020978e994f456c82e903f1f39136626c84f2994b0da41fb8733068e03e42cc4ca387f20fdc9cf4ca181d60fa447b48a187ee0b6c22843a5869e02ec3a083a51141269616d89a490a3214498b4c9f8d36506a303c55d0c0d0f060a183ff078129861e891d0920f009ca0c48b7843a4dfa44fc36705c21122212c357084a4acccb4470f8a4a1592280c35d101e03b4530889f115249bc4d585010e1e1dca0bdc7ad02f622dc4834c9da0f2056c7eb447988f230060ad8c00929b253404e4c9b869e284a64bc54520f1325606080bd1431322e8728c8988e643a239dc73b01764a9c6d443c386be0f0c22542578d7e095c3614c8782d605c47df4c85b25a187c22c8022898b12d4a3584c4919f0f9c1218353119d305636a87af0b523052641c6750dc61afa640c4ef09e24f6263fc2ad2c9931b61cd8c6c98f72fe49174c7982da294262ec24b0e6531664e3946d000a) (ReplayFast.packedGroup 6 0x2c6456b82c70ec218d420e4557955229c45848a1d0c4e2c0456882c70ec2107602b80ed08390abe061826d074a1c5c706930484db2cfc22d8b1481a30f1c41184551b2237c455580d1162e28141e38df114e60abc1a98243058e18843278655164a2c8c70784610e5e175450f897711aa09b20facd97078e208c0fa8df11556296c5028a730aae0abe15782f51645155e16383c71be2364422c84570c42193c59287611c1e1cbc3a68a1f24f203ac02b8ad5083b0be446742af94e626446ed41f581a607d415742f788ae1d340bd8a4b09e50bd632a8d32855f365c1e3882108b2115c5238b511562297c0bd8b4307ce2c2c58e876308b62ce4061874b14ee541493c835304860b1c5128adb03f20be41cb8ca1250507d60698d970042003422b8015003e0abc5258a2f03ea1aac22d8dd714790abe6cb817b0433276c4f7845b13f607d634a85fc82f7115c2ab8dd681d30ef420040d3878e1024006801f02a20e8c07480b711fe26dc5ae80d301be1acc32b40d382a20f1c47f8b5516ba369c20489b7016e0e8c40e84550432298c0fa817b07d2034c17a8ac70eb62c7c17b834b14262b7c3b180ef11da23bc93a88f71172246435b856b038a10741578a7a82f707d405b83a302a2003400f80e5161e37bc2a28adf07ca04d40bd48ff82a2003400f88ff0e5e53cc07248ff82a2003400f8d728caf2bbc32b876102a20f1c5aa8b5d1b4e10244db80b70746207422c84570a7213c493c8adf05f20f943ad80d3144e0d540ff817b026a298c6b586b7163e29ec076824724151d6e05b83a302a2003400f8ac701ba0d2c50988ed120226a45318219880e086492b46578ec20f1c5ae8b55081226dc40e845709e649643ad95e10d6e2b1c58f8a7b05ee0d2c50983e7048e23b447b80ef14c60e9620392bc81d305441e3881d092e123c22a88ff157e03a42b38b0f0cae151470040e9878e207427a80e9157a2b1a074c3c716aa2d7420489b70746207422c845708aa0bdc1a58a1311da0e946ad82f5163e13dc3b187570d6e2cec53d83e7046a29bc968836d15de03a412388f6874b0f1c40e8b5516ba115c0ff84f72bc22c7c07683a48caf05441e38b5516ba369c40e8497091e159c58785451b8e229c7e38455213a0f1c20489b70cae42ec37c8ccb88e6429232bc3c716ba10244db867f026e17d48488657058e1adc53d4abf91fe34ec66594f302a237cc27a83c71042384c695865b0caa2afc247800d00fe3f1a695c45516161514695909c9c2705446f984f5078e208400680151c1a018a707c3c71be22c1432a845b16453836061865b1bf32ce422d8b0a999734ec47f81511be60e8c1e3800d08aa37e485c90971f92332c3d7991f2d6a46626fcc475090211f47e08f432d6a426269dc8ff02a237cc27a84551a7637e4700d09d08ea42e26fcc15108aa4fbc2a28163162a369c839847520f534ee47f81511be613d41e3882108aa34ec9f7854502c62c2c58a864f1b4e2d0c584907308c22c0269dc1511be642ba695c4771e9123fe47f94f31b2d2af60a88497091e115c69d48ff82a20f1c40e8409092e123c22c845708aa2af42b285671be626dc5ae8ac705ee0d2c05d8d5b05ea2c7c27b87630eae1adc59d8a7b07ce08d453792d106da2bbc12380e911fe25dc2f8896e81d303a4077812b0432298a55ec3c7104620846fc84f51bee3254a828abd0e96281455fc5451a55030655f80c116092af664a84552a0a494c3a58a050c9e34ac0608abd230d37ee11a8a709bf3207456380c109ea2c3a64acc95157602ec50e4df7961603045624aff9b222bfc57d880915d537d6072872f01b937ce24b848f08ae159c3a684f69be337c45a6882b166137c6410882316512d665ac94009bdf116422b91e1062a49e26d3c497003e05346e1814896bb369c40e881116b934ee69d85669bdb1d9c3c98127270537a63a98ddf88ae13ca3f1d5bf24e90eee3aa879907761f8a2fec4590e9619542fe4b5996b22cd44088b2c96b320a440b8b589bb708d455f4657936e29bc32b8b3d103a2cea32bc6570261365e6cb83c69687115c22a8b42957b115c22a8abf15922b0c2308b43157937661ea89da9baf1d342794dd588b21d2c3024a4f8e921e4c3f04a4b878e125c247800d08ae007c5278567103a292c39794f30e9a36aa02ec4970e9a017267ac3c7001a007c06e80e504461cbc67a4dd18932373e1fb98889b971a145484dc7891e003403f4dc38b0e49d26e0c2e513b536fe15189da9b7318cc4ff4d71b1c229b231dc63b1ae136ae06e84f6850b00541424d919b222d7440b8b309b23208c4058b3496ab36445aa8829166109463a982509b4f2d644058b549b431264247865b0cb21a826cbc81d140d364640e88231659356e513881d14352d0e2c1850a8c6f2d0c31b8b369a9b1d9c3c9938295672a6c3128a90954f12646588367084e1b1a313c627160d20164028a0694f72acc5534a6f94de29ea319c63313ad34ce22c8d5a8eff1264247928b0efe1d2c3504b45a07e401a577caef168929e6031900694df29bc40e8a7895df2d0c40e8aee9a4b126424b836b29ba11324dbc9b7169a2d2440e8af299eb33d45968b3110322ca267accf5169a20945aa4cf5903e206c5a44b5196a220544108b5c96a32d444058b4c97f7205450749b7936e2bec40c8af6936f))) (q (ReplayFast.packedGroup 6 0x657a194c3a1072e2ada0fbc1f72c2d085e19c821684b7096cbfb42f98e8e2ff217bc45712e90bd61fd872a85cb0d9430642df869e4b8a136d03f1ef1096e861825a83eb14940fa425986d21e92122c4a327fd090e0149652848329448a3422389ba2efa02ec7a700b9088609097c884371244abd4217866260d2109c4932ab507d6251978082f716e497941358eca5e62082d48f2ff1034e0b8973481a3479c9d240c38dda5b5a060c45908aa648a02ec05d0182281a02ec3c700ba2064501405d81860174069849708ae005400f845501a20d9c1738cb11142341c22883f907ea29a404e814f2f8a27d2068c0c10186017408289d7001a005409a836901a104d63598a070e6a0d6c3248135048605ec973844f06be272c3ba89a111de0e444f189db19360f2405d89ce82f70b1446989ca826b1cd409a82c505be285c557824511a504d6324835b0e6a4b9c227835f07221adc5528a170eea268453f88ef0792326c05d8a3281a3115497380630dea6132060c0c101a2086406080d101860dac3b2805d01a604d4692844d066a0fec9c1874b04d904d606080d10186034c09a992704d904d602e80c301820dac5a980d10eca0b140978be11baa03b64fd845b13dd03061e38021001a005400f821701860dac06080ed05ea049c3b280c300ba034c24c849704da2b243a681f504b103b6061805d1b824b9a060c0c306d6017417a80d301da139422d80c104d903b607682f50e9a05ec58340ed81860dac02e82f501a621444eb8235167e030697382e5152102f60e190c680bb030c1be8497091e0dac02e80d10442159c0768105018202f2082c0d3141d02f621583910442007c0688223092e086c0a4836b0eca00545a18105068e090495c89e729e6007c00680df092e05241098a53143228d455d8135017a325a109c2f9003e003406f848f00fe125c0a482f7192a0ca42a28a1d14b22c041a780eb19360fb41094329993a04d44e942f785f228f45158a11147e0fb41a780eb1972084e3b1920c81db088400f800d0446037c247807f092e086c0a4859b0c820ca202ec37d01a6125c22b845500ba0cf419a83fb07f20fd4076842b166a2b8c53485950e9e144c5648b210736564a02ec37d06d60174060c71d0f010176109837d06d6112c1ce800d003e030417b83c9078637d46b083c906fa017400f83b3092e053417a839d0042003400a8d2d074a1aac22d8a3c874b123c22a854309960e940ad900308e63fe21d2cccb21390e7624b848f0336159217bc37d05ea0bdc0c98a91073a116c544439d88ae1d3427c42f781a60df417b94f307bd0bde00f8aa30fc60bda060c0c1078e2a3c40f8a968183084c1be836b08960f1c24b848f07660f241e1856519ea017406083b1083a0e94267839c874b007c24b814d16522b1456d83a5148d10763b2800d002a5cda060c36b078e1e243bf874b0182207c5238df716724fbc85c85ed217503065948a4301822c8c9f7868521750ec624784cf05c10e9658592b514bd0e7640f8a4301824fbc85286db21210b8622a984c842f280c40f973a84270f1c006801508aa10ec10b82131ade371c0cc955305c20874c02805f0739084e10b837d0932123c22a821305b21b0494886a10a7a084a1cec39d0f661ec47d3847723210e768b9916b0f5e11cc23f8f82842710ec1be836b01a6125c00f898f154610041ce821d0426053ca858497091e003400f83b0873b10ec069848f042e0df44c78aa30802125c2b28cf50739085e21d837d06d6034c24b848f001a007c1728d6f131e085c1d28213154610040a7950b0763038c2af81ac874b125c247800d003e1594a6c839d08022a8a1cec497003e05341ce421786fa10ec172898f1ade085c10e837d092e123c006801f0292089c2b2872f01ca0e763208a2e8187030c4f5437d818627ac1e38a071036034c010800d002a007cb9d83c710360ca40a88497003e086c111814913a6283c4e5837d05ee279a1bec3c71032280c17c878d073a0fb41be89052d221acc35b89ff06a7091c4ef43299a5a08844e742f787f64ae2157c58503d5034e0698a0b100a0f1a0fac35f07ea0ec422640ed8932125c19f83f504b1034e1e380ed03ea0abc06882f70652649c0694329878e07d415780d1100e03b4c938df885ef2c4c4038b0a855f0abc403880916510abe5a68813166107d617a81f5167a03b41b5845b2a162c4a0fac2f501da0dac3f683c7093220240fa8b2329e60abc1119253084e193c36342af85ea2b040688b07001a005400f8a2101c602fc471865b00ca29d402b8f4683eb0f1c40480ed06d6116c0fa950b160907d6a7980d1157605ee5028dfa81db1fb406183c715f62bfc40380d115e62b9417a845b15d9030e1e3840901861fb44058aff16ba2d4406882f51626034e22d8b3c8187030c50540d1801a115c00f872f0e9a542c0bd83651b55030e1e380d10186364435b8df0818703440698d9705ee030c07686b704d903b606183c7104237e2061c3c71042116422b845501861d2c948950505ea2d445858a77144a2d045a1927906a61d841228b1d15b6134c07682f907ca0ca44a884610a0503460698d97078e20840fa80d105ee0abc1d28b5105ea09b21d2c3c71042126422a8b431b860e9438b9505083a4a4417a86c0883b37e4359855708b62ab453a8b371442) (q (ReplayFast.packedGroup 6 0x91c12e84e523ca49a44e989f301de0d7450182190d66281c6dc92cc86bb00c417391e513a649a44f980ef07f6096caeb856b0f261d9c123825d08b2115c364835b0e621d443a4863b259a281a1adc031065604bc162844b06a30f2c4ed42e784b60f1c0188a0f05ce280c40682f99392281a173c03108b20d7416dc751050b1a4c302425b848e00c4010800d002a007c4258835109a211c5018a0f2e76281c322835b0e7203fc3f98b9b13be279c1fb83b681ff096c07f424793ae00c422c845505b6049c968884b24be2a9c1e38a07050a091c6a64285941e5c6c40792d3050a27da16dc9d709ca126416d80e905f21afa16dcdd105b60d9c018849908b2005422a88352bae1144ad492d306a10b6e24c845908aa0b9c16d83518d824b5c17cc64d01d9091e01887550ea2497c22c845525a2496c35b8391079a0f2c5498a8114fe28bc5488ab306a2091c17c894712dd0df619a844880bb17d48ae40318062003400a806300b90d7627280ec85c73ec47be87b91f49085623b8214818317c42fa916680bb0304505805d0de20b8212dc56b0ada10744f9421588e63dc207fc57113a5030624784cd018103a624c800d0036005400f845504ae321435f40cd93ae280c16689ea818300c4006801500c60b82018c0c1006219fc1718dbf018200c433f82e3091e003414f8080818300c433f8a0b04b61164060871d0c0a134a060c0cd0182269417183f704b6003400a850f00c103360188a0b04b603341d084d2819b03342858a0b00ba0304125825b05c62164430840501d20bfc1ed8483002a0852074c0ff1416017412d886101d2030442c8405019a092c171801507b6085610a907081d303a419880ff019a0f64060825b1416017442c840510c200c433f824b05c6005416180970b0e157a07fc0310cfe0b8c2a289da81d3030412582e304fa282c02e825b01822164202824b05c60b0c505805d04b614f4060800d002a03fa066c25b006203a406683cf0cfe0b8c247800d0a850ca622c83ee81d3126422c837d0eb2214a066c361006219fc060824b05c6123c00680152dde09f41539625130a5c8c03f80cd00c100c628580e905c6282c12d8499091e0f7c35083a100620ca4060805d10b214f40068457002a1fd496a921305010ca617e82ff1ca20ca48b540e98182096c505805d0062126424783df0d420e8442c840508b21af443086a70a7a142c401824b05c6115c00a839120e20e743fa80e906ba0f9c1ed82ff24f24b5428787570502014c2328a0713c6272c4e7850301762fba1aec45908ae0bf4c8640e98b0e0a6c2f2825d08ae03a41ae827f25aa39444648ddc86bb0f3c1f3821507220174401845908ae0cc4195836d03d64b54398813305021d5c029835d13ce155e1f293ea86bb286c55c8af715ce0d7457243df8062282c02e80c10496096c171801507be155c198832d06de0d8442c886120e2161c4ed855f85c6151415083db0316065c0f5455793b6030412582e304fa0f7c2858ed704b6123c0068015054201fc0ce819700c24bac19e850e8a8b123c00683bd0a8701fc15043df85c60a7c4ed432986522b32018c0c104960b8c1b3827f0c4226941fb8a0b00ba200c12d8499091e003400a85430d4e368450380610062278c1ef8391076655543c689e687bf0fdc006801500c20f7c14e4543934a0fdc00680150a860f7c03045438542276a29ec7650ece2162287c24b09320054838965718b9142e12d8d5c8a0718ac58d8ac316120d74511446596922c745128ac506ba2c2a230c46108ca2d22269c9fb0d0a280a232c4611682189459c44618c6e188c3158b3a884f1e3c1d8cf7f2abd0e962b98d868183096c24c80c10d850e8632c8d328183096c505805d0182210441d80150042003400f973b140e1cd4501805d1006126422c84550d82093c30f86210c9a1dbc4fd89a709861a144c686dc8183282c12d849913d603044ef8a0305960174401849908b21154503873506ae1b04127861f0c4219343b8965d0749030606086c084b7282c1d8845908aa4b44093805d0742109c42785c30b9216f450389ff001a11543188eeb237e462c8dc9133283e1184232927304b63502226c49708ae11542859361020216521aec0bf06b9109e24784cb0741107622b84550202144a1f3c7410e6a2b1a1d0c3a10762116422a92d1024e1fb424c800d002a27fc698806107ce107462e86c6883b27fc3f6845708aa274c6c291d913e611842b9917f08fa46521f3c4550ed61d944f98a0708c218c475c43df891e003403f8d61116d0e8602e83df084e01741d8845908aa4b4417183a1141e20dc41e86b7074627ac0f9805d100600840068015003e11544ff8a072e76277c1ab87350c6207f410183e7229a1dc44e989cf0826267c20380f51202079c09981430f5a279a1d1c021001a005400f841c8743283c35b805d106e003400a844d00c2281c4f589df15e20e441d183a11aca273a226c3b11a61109e00a924f0d6e283a20ec9eb2e7608144e543df907e283a1d8ca0b0dd601721cec45708aa143a1beca9f1b962a5a171c37d073a09e417182e0874b1884501805d100627ec34286de85c70b8c6ae439d86fa115422c92d705c60e7416b89da873b126436042e385c6276a1beca0b00ba123c1be87051af61334170437d801a005422a8a79091e) (ReplayFast.packedGroup 6 0x3ba07fc0cf0062125c24789cf0ac21d4c18783c70fae1f0c3e980e713c60e7c077c25b22e6049c097980514061b548b540e78062033c3e187cf0fae006c22c845705fa1cc4199831b01ce0e8c077855d045e398a077cfcf032a398a073c497091e0c9496740d98f261d24a5340cf8062003424780cf010201fc1ea84970042115c00a801f08aa5cec07380ef0d2e32f41a88a07100620c406c89e301fe26643cc83c1133e181c4e9859524de27bc57084fa81b3033c07380ef0062123c006807f01020d444188a0f003627ac1ea8cbd140e200c34b8021003e0054b9d8755064a03643f489cb13de1e1c1be8a8681df008400f800d002a5cec00d89eb091e020403f8031300a280c41583c7305203bc4f1832514c2017c17040ef803627ac501882b078e00c4006848f010201fc1ea824701de1d24101424780620034247808100fe0f5416d8393048e45aa101c01b13d600c422c8457025e451c39883930f32279a073c01b13d600c4006848f019e020403f83d5058a554c101898f0fce32ec3a489e31006283c65587e907d6279c3c380e6819f006c018845908ae033c16289eb04061d943a4830f078e20bc507812f07d61cc43e287870f32279c07389e306ca49da116c32913f5080e010801f001a0054b9d801b13d60b140188a0710520f1c07789e305fa1d546a686f310bd03be00d89eb140e0d5c4148031133226ac48e91dd126a274c4f383c1139e080c1cf842281cf24d40738916819f006c4f5801b05ca0f1c0679829300a03bc01889db07aa08b48a3916b1406091e36a91731ca22f92116c03101de276c00d82e5078e033cc1482e703e608b41238be505b600c41ea89e714061e641e08cab193e274c3a489fb07d2109450342db8062279c5018ef10596277a123c2ff13cd08b600d82e5078e033cc148031072608b45f282fd13c508b601880ef13b60f5415340cf85ca0f1c17380ef0062210c418835d048e0b6c00d8031092e115c07f83c1045a165406791d9140e283c4e989ef071627ca07fc021001a005400f973b140e283c4f380ff13c62cac4cc42db80620f4c8e8428587d60f945714247848e0d74172803101de0b6c1e980310eaa0f1c4188843024e116422b9277050a0ccc3988787153629b45518a8f15220df454e42db848e00c422c82db1ae10e2e1ab8116850b11641424247806203bc1ea92aa81b30364123437d87d6267c98480ff0fe10b9600d837d13d60b944fb437d80621d24187435187aa4ada173c38b05ce0c3e17c89f685cf03bc0188dd9078e0b9c018830f1086281a187d80506a20c3c4ed4351803604bc03d8e5b1b4645aa187c01b078e60a40188be505450b9e1c580ef003600c43b682e7078e0c3c1be8d4d10be1b241a881510f4e116422b87d50f8a374cb9f8e6e86a3276c1c582e7078e0c3c1be801b0eda00c46a692ab10bd0b9e3b6801b00622d641a88d4d104a20a4173430f806203bc00d83a3019e0c944fb89eb100600c41ab81fd13de278cb4c89d30e7226841e088ef13ce0e4c18780b71bb206ba1c5c0310e920e2c50389f7078e006c41489ea871700c43e687d11b7d0df609398051cb50d7600d89ea86a3006c575803116b22cb46a68827024e2ca217dc7370c4a1dc2173c12715e503be0778031092e00840068015003e273cb9d82e705f20f1c3ea8351024e04bc17d8a03300a3b5c78586d51a06056c71043518042007c00680152e760b9c17c83c70062125c22c84570f8a353499f8a0f01fe3b8a17cc01b13d600c4415881714060bd66f68a0e85cf006c4f580310fa21d241e382e59052281a077c031092e007cab380ee84b7008400f800d002a5cec018849708b2115c6a68731141e4cfc07f916e81df03bc00d80310042003400a801f04560e2c4f389eb139e5cec1ca8de9330627ba077caf9139d006e17c80ef006200840068015003e27bc1ae81f306a2006c56e92c506be0bd44e580b7141e096c172844b140e2134b9d80ff0a0211344f9425b85f200c400d835f05ea283c962835101de27bc56e835d05ce273c247800d00fe125c22b8455067a0fe4aab97c5044e274c2898555074a27ca00dc351006203bc4f7875305ce0be4247800d00fe126422c80210036005400f8ddf0aaa5cec12d837d067e0cd43e38dbe84b7008400f800d002a00c407789ef0ea60d746ef85552e7614e44f181f3100620d450780ff1336096a1bec351006203bc4f7875305f20f1c225832b06d63534503880f141d0d461a8803086bb00c407789ef0ea60b9c4e782f9091e003403f835108b2115c227835d07421cc4195837c87430ccc19f844885f3123c00682e700fe03bc018849908b2115c16282f91096111c21e812f13de273c3a9835d2cae1cc21aec497003e1e643e1814d15f10be61628031025e0e843a98d4d141e0d7401883c7101e0be21aec35d13ed0946018845704a10d76018845704a20e82067c0cf06b90e8607789ee86bb1d4c123435b88ee3e42173c03101de115c4f787530aba13ca12dc031078e26644238a06848f115c2ae84f881df091c01884590042003422b8015003e096c1e382e70ece1e4c1fd80ef2e760d74501835b104a1cc41cec749140d0d7601887930ece097422c8457024e1acc39889ff0ea21d243aa863313f6281c4f186292f3a36a2077c03105ce0fec12d95d70ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36343a78be3005a0c7cad4871b0e2e14da3bfc0390c4e122c3a7477584da3cba3b9c5ab07811dc6019874e8edf065cc8f4763a78a254a3b0c0a306ea395c18588b3119621b4a78475d804a12b471981a900fd1d6e831903f1f491d5e1ba8bf28eab55dc490474f82ba028c1ba8867115e4eba3a6c88d29511cee3378e9e8e73055c0d9923106ea1cde32c888a8e6b06cc1ba815731811cbe2dd86568e5712b4035867509f2595c28a86910a5a4b54a4f8c208e2305fca6a470d853e36ba382c5ef18591bee34885fd0fca1844ab846c789221ffc0eb859884f7539413d93f48d5f14bc21a46ab8de6573a353c5d3089e192c6024695880e5612349c64b191d1a46297867d0869199e1a2833f03ce4d0232dc10b1f890c6625486750dc60c9427c96570631157603684a11bd50c6618c966f0ab9189e31394a88cb322b446c98c08caf149499f84ab00d6115c33e819f1902570a32ac6752969193e33a86e32cae0c3a325c57322be105c8a34649895601ac22b46458cde18da31dc7b902e250e231bc6d10f5e28c4b8e431786be0c5a31ac7f7051616641b980fd029d18c631884912e4518ce2d5947a8c6306140569567171518a69e38ebc8c4f0ab49124625852a062c58846238f724d42306c1850c1702b4aab844c8c0f596499f42eb877a0baa302c0092b1917f622c856c869f12b414c834f1b1d175696a94ac8ae7104ca014571aa26034a2b6d657244e10d22b1c1711226505a2b0c30b0f660eba2afc17102b23d3a121c2430cce4f322aec7df0d4110a615d82ed05e210a4152454983620aa4a22400d801a32a22a2c00d0ee5150e00686908a7b003462a4513801a2f6a287c00d2901142e006875c8a070034c584501801a387a27dc00d32d503ce00680f289f300349174103801a040a269c00d2a0d12860068e288933003496f4497801a5332247c00d165d119600696d288c300349934459801a1e5222bc00d2ba5115600695f8889b0034a95444b801a488a21ec00d0d5d10d600684a080470034011442782c6431a212d4250f3d107ecb2888a883b14c4c5b8b9487df0aa4c0643eb86e657f21f4d6ef31990c6600686e3095248bc5fc831887cf4e7c023840703d50f9657c940e87bf1b348f443658cde0d921edc2ad078d0f360bd8560878f0dd4cb094ea878311cc88e43b789d615221d8c2ad06ea6584a5443a5a8fa50f21d1c34f200d0e86c6a9606873b0034b79956f007e00949a5809900d638a40f58331068a03dc1878e10872b00349a584ad245e05141bd438ba6d2009401f921286fb09dc21a4365a5de63621aec8cd12750c3e0068675095a48bc371806b1c520c3c5fc8611184252dcca18c8286b71e9c61043578ed260ba1a9c29514a10d3e98580050dde4a0404084932cad0ca614a9694864b19d437d95d12cae18441874321aa6e253218dc5252b790c6614e95c885ab105416a430f801a19d403684a918f61f6217dc1c30976058ca1042f9a2ae0bd6b6e900c85cf1d5c9e942e58a3a4cea170c19f169614ac16dc0ad00525e7c0a4955703de2ffc07a94e906320372142d0e9214641348d094d32001096e40588111875094625495030fbe5d82123c00d080a62c2116c64b24f9086600693fb0f362002101c16f136503fe8bc90b481df3e7c076d135021642d2074c34f0e75039e073847308fe3e12073c35b22fd033e94d916a819b062cc8f4031b0c6428a010c367138a227a00fc01f08ee11cc7ca401f9f1211fc8c1401b88e6452200ac78d07ca4c42006c01b001a086400a800d84a2003200ac0ed06ba00541e38563003600c43a882f4803700541e3801b006227ac501801f104e281c3a48d4d06565ce200fc015078e006c4f58bfb14050056006803108b2115c4018849108a20cc1ae8015003e0d5c06682fd0eaa00840738a0f07d6033c20f839101d22f9439887870fde27044d182fb045903a619989dc81cf182422c86210c061182067c9172612246c4d1835d07d6007c1ab88030ee21c343f74021819a00c4006884900360082066c00d006220cc507801f002a0d7400680311092200c1f580cd13b60b6c3c78a0313c618ac1d840cd803e0054018800d1092200c06689e3019e27044d183212abd033e1ae83eb003e005400680311092200c50189e70c561fbcaaf8711133e25c44ed860b1de20d4a066c35d07d6007c00a8609001a00c442288491006278c1ab8459072629f43108ed908c1007e0068031108a281a00ac00d006221145038015006200344248a02802b00544ff8769003e03341ae800d006220cc22c8457141e278c4eb83eb149a355417f87990e621d446af40cd803e03343b4800d006220cc424849908b2115c361812f0f8a276c1ae80311de20b5c6aa9146819b0d7400680311066212440189db05b6283c4f183e5084d00860668a6113b5007e006803110660d743b4875508b2115c17e87310f320a143c38803003e267c98487ef141d007e01887690eaa116422b82fd0e621f0c1ae835710061dc439c925913dd005600680311066212431080e8801b006c4f580cf006200840068015003e5cec07783c70fa6039a077c03105f220a41ce40e7819e00c407f855d13de116422b83c70f9e1f0c07389e3069603bc1c989e705fe0f0493c873113a6283c3b5876513e6045c50340ef8062033c3e187cf0fae) (q (ReplayFast.packedGroup 6 0x39e201dc473229e00ec06342639112237c0d89201055200e425c892d0dc619d436095850c12185c3ff8467132e13f441e425f807211cc891996f2341045646a912281d702b40be94d8818f01d443e888908e652a4826403b919a00f401d891c814b1fdc8d3403b804e01b401f84610dc619d4b2b827b00da1b8c33a8473224600ec360809d2a9206c4011809f015a2924874403b82de11cc03a8ec50112220c919888510da01b403880b70dc6188433f82a905820afc1458373007643a405698f300464684aa4995b0466505c64187250f4e2004351965f31e20a7201dc075110a21b414686730ce2122c145816f11964c64440887d08e6603405285f7007608dc16782d10696106c3a286dd131a23ca01dc25f04c600ec43180a9014e0de201dc00100760de4273846309a9029603a8883246622144658253119208f427484e704c621ccb93403d88e6467c239914f014a2914b008053014a234ca1d88832466220444b887d08e6022418f85630ada13ac8fb81751c0640a428e80a325ee5f1c4c98863018e031407583ed007a0c2408a456d88e6117ca73934d03625fa4c284563863e11cca1d887d23ee220444b8883246613ac8748da522450c7e22f831f2c26607a18fc4eb2876220c919847308be0c7cc2895bb22450c7ea1d888510da11cc22f8531209a00fc0ef809d05520a34145848b06e658e40a7859b01fa63fa052c0a512390856348856c814b0c7c052884f119a251c10a86e30cea11cc31384771ea614742b14627895a19d423984d308ee3e4428b85639bfa13ac2569365124650d42f28c210d4a1e9c14d854d02ee45aa052c31f119a213c4698473004a158c3b7916b014a00e4313922d21a5189e012876f08e645ac3bf8c888ac711cc01280a50c4e00e425c856311ed189e0a8991f1541158e256806b0cea11cc21a85150ac60a6c8b586270efe431a313c039097211cc74790e88ac713ac37195d9292a1e9c2f28cd0814b11cc01280cd22d605dc25684d332ae00e427580a52216553c8a940a588e6655c25684d3004a03348b5867f09d605dc01c862108e60294aa79122814b05dc01c84b908e63b3c769912708265b8431386710ce6158c3cf888b091616b436e93650006262c2a680a50f6e2452395c41b0b5a082a2b1c03909725b84313888b091664ea18fc473063e400c82780b50a8b11dc7c740b5872a02d43ae431f8ac6247c427894708e60c7c23b8f32863f12b446685451d2211dc239916b063e3d4a2a2c47308ee1b8c33a9657095a13e42758db31ea63d8c0af80a31cca3e442a2852d0e564b544a986a523ee0a6c49a494788e611dc7a2491f8ac611cc48f884f004a12b4275875d06f61dbc0a8916b016a40a418580a3018e53d472b40b5804a1dbc25680b509f124d672b916a923f19d480f8fc300da12b401284351c6602d22b1c4730ac6234c48f89352646413249ac473209a12b426988cd0dc619d427c96570a6614d423993c3095a11cc0b584771ee236cc7c892d529223084352895b0f4e0a6c488976722d5247e23984771e3d158e46686e30cea11cc48f8947126a40ec7db9031095a009406684d322d6414418584132922158c4ad87a7119630842f298d8926b11cc49a4947ac26655c7db4935872a400248fd01f072a3f0a48ec473233d2466239915508f63dc2300d6052b6a431a144c2890c0208da48bd8fd218d244e1ba81c30749243601c84732a1a48c4876490586ea23fe0d983a491ef442c74790d291db11cc8a748e39162223c91848d5a342345c67648d388e6428a466c47308ea468a3cfc79f2dc122e60b795b5110a220c98c88c108360b4ca93820a916f16b489148b3a5d222a2270c5370bc2138401148a9b29614dc38d86028ac301bc056802285ab099c0bb82d5082a24342b048a19afe1b0244fc4732099223625b98f690ef16849d142d58dae0b52429d733228d212e42588531f2521d62098cde90d711cc9ea8f1e90a7212c1338f70839f11cc8aa8f93215244a487782650066042c051887700b102d6036803f26d24d2c012837b057e05140d494e7039e178401184e10169051e269880103ba4f84008814690a340342758fc4909f11cc800484d8fee16f42ca484b84ca09a48aa484988ea414a423c87f2c09210e0568187172a17345c1454989361522057c11f015d21062549430907f13c4a9c47bd85760adc0f38443123e54c2389cf252f4a3c5a089c71310ea22a44d887bd0836568c10580eb022520f6b3e834690775a2c223982906364d54bc881d10ef661e491588378c2e1aaa32ac4a90dca1952357c51d2f7519e633c86ae906b0dd454148318dca25b2416c19503ee33da412c6d118ad206ea2086c084e309c413b8320901f1bbc4074813a2e23b948df480f857a0d5ca0240af86364d540ca80af03a24d82402c6d131c9019612e82cd2e1a01923f9c821041d1fc636d96e28fc700e4444892d011e237c15481b10d82510ca1147cf8b46315a3e2c17931351f0e33a882c8f5b1b6c2d48c568a9300e4444892d011e152446f47a5a68600242558dbd0a5651da3cfc891055a65221e6c5b907991e6e25e96888f33145c2ce93bf2db51e5649f8a67241d0f7e33783de8f27222c45688d90e691e3e6de95b322e51e360d1837a8f1300e43a7878790d6122cb7c431f86160dd427c95f50a2a) (ReplayFast.packedGroup 6 0x117c039887d11120696891950d30a10506254803b0a5613e444f96490072222446f81b12c46027c431403b991211cc8b580330dd2050401d81ab253606948018fdf06ea07147db82bd2b0a47845be41c5897200e447f41a580660504239803b035645ac94d86e9301a0aa40d2403b848600cc0a088cd058a04bc3748675038200ec427856b0cea00cc37482c5025e23340e081f308e645ac0b08261209e147403a8375301a221443e8883055221b48fb892d24664e2c36094373182395c82b860907e2000405387b308ce07142a5854d1176253c5704261919a04461319446807711cc8b58111200a400c01d8fb6822302dc239916b061e04420e0d657280904460b081f3058a11cc828904f1bfe380c25b884700ea0dd4c068879110a21f444182a9119621b448891f72b6e48ccc608e570ce219ccc4d83f10382000405490570512512c18683071e6624dc159887104c2044402c424380660504239916b04863f0c1d39003207e14743b88f1e84870504019864104860b440d6847322d61ba4039887d111247dc1d4827b057a0696ac291e103490ea623980392462245c84042d1919a11cc8b580332b360e9c039887d23ee098c13dd04f1b92407a131c88900661ba433a9657058a04bc239920105521b04ac286170ffe636caff4243828219040d680330dd2090c15e958523c211cc8b581a586ea2df20a0c47322d600cc3748675095209ec22b965700da050413181a51f6e21ac41687391fbd069633a84a908ae01b401986e92cae11cc8b58161034a11cc039887d10922224239923108ea44a2131c1410cea12a413d845700da00cc374965708e645ac1318fb706ea06948628fdf03661cdc91842638cea12a422b800f00da00cc374965708e645ac22f8161034a01cc43e981f00661ba433a9657058a04bc239888904c648c49e141a5905a57fa0a0c675095209ec22b806d08e645ac01986e902820e9c0b082d103490e9e7e18fb701460dd43c442d188ae01b4239916b02c201e443e82d11091050633a84a904f6115c239916b028243140d2c1a51399050633a84a904f6115c036847322d600cc162812f0dd25a2c2dd8d8d107605047e18fb720160574185837505a22b64569890b10560e9a0a0c6750952115c036847322d600cc374816100e6221443e886d23ee0b4480f80a306ea62fc0a042d189721f8a13dc47322d600cc13d90c505a20ea48028fdf2f4a22c4435888f207e48c47db43a988be00cc239916b07522d148189051064b59acbd242d188e645ac13d90c500660b14097832505a240147db8fdf11c65e92168c47322d60ea481882d120a10ea623982dd2a12449a13dc4730066117c1e384d521d211cc1d48848848711cc8b5827b08e645ac01c8243007211cc8b5816105ba63f485344d58dd201b415e95d1013257d4ac2927d0caa11921e3c033058a04bc239845f064a607c87483a988e645ac427830f88be058416e9850850b01e443e91f7050909ee7db9051203e148c13d4243a00a3f0c291874e822b05947e940338066580201ed95b2a92197a01dc165007212e4489403388e6453c01988cd0dc600f433a803b095a47f4b128115072a0614269958b0f760b6c29a85332cb24b546108bed04850456019803d007612b4b1291fd00d6009c46686e3123a11cc33a80cf022a595c187904d007e55bc04c81e3073b1184314430f88e60c3c8748039097211cc482916a822b11cc019803d007612b4b1291fd019e45ac48e85cd022a4684239916b061e104c2d0839d269655bc9f68c04873b21dc814430f88e6448a01dc03b109d073e3718675086a13843cb879d0d42193435f40938d224b54a4a40338952024c019852b09f2227a019c093007611cc0198e7f1fd240ec327831f123100ce22f8473073a00ec04983c70952227c1d4830f0ac6099427c8529071a45ac019819f005213543278281039e43a226ac30305fa0ce41959920861f12a43ef829b18b6401a0e7c64f06ea318c0ab847b225100ce22f8473073a00ec04983c70cea12a4035845709aa00cc71d8e390ab500ce22f8473073a00ec04983c70cea12a4035845709aa45ac2b1803309f214543a78e211c460c3c23d81ce8ac736d46d9855b861e401a26acf332052414401985230bb2261426a916a87533a64748916b200e0ea432744d58e9e407a1e3c4731f6e377418c886a873b024c01d8473109e413418fc025270201ac01f84610739024e239914f00760c7c427818d01250c7e254803b08e619d41e3884f00d6115c8d084730bb245ac1ed831e878f00ec239884f004a65348b584d5055a0f1c87444d588e600ec4278025329a45ac33a84a900d6115c9c090ed224e1e4c4864483889e2e5a231d2292ce9024e01c846311be222c15680030126027cad84463807206c43f5809f0e990c7e23984771ea502f60de80bc82b7056c0b09074818f2914476403b91da031cb00803b063e539c9a681b1030611cc24194e7291e118a241c03f00da01c418c84611da238e493180271c41118e23984752fb10c7eb00803b00e211cc22f831f3062448c24185ff063241321f6c29d2d1d0d2e25487df1082156c350431f91da11d4b00803b00e211cc18f91af1da20c645229050863f580401d84a908e619d42ae844b21d2448ca84904c8613174460242d1ac624bd4bd2427b86ea))) (q (ReplayFast.packedGroup 6 0x4e04cab962900d6052caf981cb03a245ac8cf914f03ee428c16a91a683ef42a487791b306161054b5082ad20a5074603584f5060e0744348838d08fa45c485990f909d61d5a0e8ce9b0b9611f46248c10839757cc02281cb24261f0a0e5c6e50cea5abc45986a10f820706270853709ba39220a5c03322f6005c25680250ede58949c099572c5200cc8a482630dc613d48c390e5213645a43b08d4e8277461c82390e5213631fc8c4411da86a25641db40eb89d6334200bc0eb0296047400b900110d23b946d695f30396455482990ef235e12ec03a960910fa21b4444962f16ad005e0a5811d1b5a03acaf9801720020fb48b5813b20a643bc0b0936710fa2d5c0e091ae8277453c8d390e902c21b5c20a8267275601e200bc0eb22d6052c08e8dad058a04bc09d80172002056c14241cb8be2453c0e3c26711910476075814b2be6011480091a326e217c48cf94fb214503ae075830d029503ae0a580eb2be601140298033023a3b940e3974708fa46fc23e81cb18ae168cc2141cb90d2456c36d9842838f1f7c0cd8ee51b5a195437285c7087e599c42e88610c06114c3fc966d14ca08a208ec14b01d604741f68dad2be6014c019974708fa071c8df84a12d16363414e8a8310260dd487c41c7a2b645c4c2190f90db60b420e0c4a12d160aca0d2c6d9096a070c1569598823b052c72880eb002e04ec25a8dad2be601140298033034a5d1c23e846d237e610c85990f909fa168c97e40178dd2011433a84a12d16005c00381c1023a074471b41c1acae26f403141a58dd219542e387d3088e069443083310e961e0a0d2c6e90caa171c3e98447044a21840f8874b08a6513a09dc6750dd2595c0228027023e06549c28ab504de536400b801d01560702075c14b061a03ac1778e51029600cc0fb95f300a604ec183847d22b643e403a87ad02c621f4c218b57034904ee72895f300a6071c183847d22b642cc3d684eb308604ec0d2c1a5237d071e0c08027023e3ab4c4991d3015a53a40e581c706221c8cb138e49068d07deaf986750dd20a5c6b682932cae086c15b91f9137a08543748297052609d421d82c5072207cc0fb8e9b0b961e14c4f8c2716da301461284f5104e108c6088a8b123503ae177814b01d60c34af9805300660c3c183847d22b645c487c80750f5a05e443e984316ae46fc1f787c2861f57cc022830714a205e423e937109ea06b468f90b285a3058416840eb82960bbc075830dabe6609a075d5f3008a0c34075830708fa456c3d691c681d703ac1838a5102f201cc441923308fa471c859989d29f50c36af98d9d060e57cc022847d237e167428b8ccf26e242ca183c47d2371085633a9657042e0744284861b0d7a38dc2cc801709225a343ed821485df052c13dd5f32e8d07de374829704360a4c41881f7318627c40c984fe81d7009c08f8ab501d5052e12f9831029600cc13d8ff71ca200cc1838ee50336607cc2891491d561bdc17743078066411c371803322920fb41779189094216ec14e8a9509862a32177d18f0db61f3a168c4b50b462d5cb3b42b3853a363441a414b84be00cc13d983102963fda144c0df299e0974302414b80a600cc14491870066411c310914900ea1eb4442887d308621b444481a52312052cc5690e482971f547558e5103020ab4145966106e606c40a585330a6a4b54b2f42898066461c019904700ea21f4371862100a600cc33a914922d21eb40bc9843051243945ab918907de4e2a144c1791b3a61442ce85170646139427591d32135098e019826284f709c4162812f0dd200ea138c03322f6098e23e918a84bf00cc8bd422585761fe42188cfa84370aec21782ee842319d410d843483ef10ec14b96c90faa4ba497896b68383047c01386e903ee089428586952971069637287d518c105ce27d827e828300fc013839c81cf12a429584f880d30dd43a780a30f0d00ee13c921b00d2509cc3e811d024a47e4c3c8424806700ec01996292c010346758854e807711cc80080330076117c06880e700ea21f4444892d028200cc33a86e92b9a12e401c88df240206c4154886502e614c440d4173807211cc22f81a481cf00cc01d88cd08e6628caff40d1806619d4374803b2b9a233414b82c5025e117c0738173303e0af4ae8903f06ae561430b8263006619d437495cd04be03420b9c8cd00660b1409786e90cea12e401c81730c0221f4444892d11be48040e081b10552084443286c10c12119c27e8593093a1244296809284c71ffc13896370641097e3f684730c0221f449c84772b063d4c7b1888d1f21070646f80bd08e62434893417388e64494a8490ea81cf00cc33a86e90076573446682c5025e11ccc5181c1113e1514073826310fa581487440e780662334c51807510fa222401c847308be43a4a5f80e68077213c01d803308be0506c2c981e81a311cc2a2403b828211cc8b5803b01a25bfc01c84b900661ba4039942104be21f40d8888924020aa4088c5312b0a100492e40d1919a11cc8b5803301a20444239803322d6233413d80d182f205cc76690a508ee03447c7427b88e601cc43e888924020aa422f98512c02467ca25948b234d050623981412001090e2d39704828312a401d852b09f211cc8268141007611cc12190c9269e09860d88d26848700e40a084a9007619d4037845708e6) (q (ReplayFast.packedGroup 6 0x1284af991be8223394402286752e0211b4618861b09fa04444b0896712c6231c44989412cc251e436482c928ce1f62066c007001a57cc022801703ee11f4066813d237219d4256806b2d5e16ac87c81b308da15f42c58b9c827b57cc33a84ad00d65abc28a80252c520114459902f038233f409e9177239645841129100838312b403581c0827b16acb148cfd042a45bc8b2910708260ab409e4215a1f216ac5ab84c512a61b241ad854a819b0034af9847d03ee19d400384ad00d65abc28a9629008a134c13780cd239606f423684fd042903360068007095a11f4af984d3237e07dc2d5800d000e58a423e95f3019a09bc02281bd2e024a3c45e89532dd65244131909684df57cc8ad41c185360702112c5a516ae22f4bbb42158222259c4498224841306f40b8939d251e22f20e0c6752d5e22cc35484590381044625a81bd0b4a15da003c00d000e0c32068c4b30b4a55acbad4007801a03446d695f3008a005c08882090942001c23e9133042a21a4121c61d242908566a58073110a21f48b8814b21f10826088800d01a236b425495f3002e19d40f481f708fa40bc10489d12d5e145410a815530924cec5b981a121790856af990f8841357cc6d6902f008a19d46a58073110a21f443691f708da13f4104916f0e6a441a104c5a50429044613d800c81a30034af99827001a57cc02281f70222082418384b50b565d1cada816f10fa220c9f9847d111247dc91986c908da2d3c13790f90a62620485980d1199e0a5c24595c122b5082600695f304120c1a10ac4b500e64fcc43e86c9111224e4b3089fd0af5082608881f7096a0034af980450b5609ecada816f10fa220c9f9847d111247dc94792330d925c045a791072a9209c485e80d1199e0a5c24595c122c904460fb800d2be6005c1048307096a57cc02285ab2e8e56d40b7888510fa4fcc23e886d111247dc364970108da2d3c13790f9022255241548271051606bc1f5420983ee0034af9867f042a0a4c044847d239645dc77f8075037a1694cb7816d18ae220c46082430412082c9ce86df081a0d5401a898a852711f480c421583ee12d400695f3008a16ac13d95b502de221443e888327e611f4465888923ee4a3c9199701169e441c8b78f090d92022433f954904e242f40688215058a0a72138c0270ac109be0d8858f2cc20aa4ac24263804e08a200cc0190bc108a6aa4856083ef005c00681cbabe606ee23e91328277232cc71400d84be00cc823800d004a58a4256806b1ca209c437180330cea06ec8fe829b019a5a54a4a8c5b229217ec2fc85fd027506ee00b800d2c5209c401981bb03ee45a403584a1078200cc8c485a5078200cc0de81cb0452055c8724229837a4e7445e8889044b0ab4b3041cb80d612841e084ad006626140c6852b039605a484d41cb83964e7432a87d3117e17942b38923145907de006962903ed06ee1e084ad00d6394437180330cea45240dd86912cae10d429692d518421bec3e698a70d4d06ee8b4918723120ab40b881bd045246248a481bd0b4a4e72006c033002e09c43718675001a06ec8238033078219d41128ff700ea21f4444834b229236646454225896a0f048c385ab1fee05bc039888510fa21b444491f7169e452464582ad051a598424581b1199e210c84d41bb84f2573482384b5052e0f0433f91870b563fdc0b7807310fa220c44491f724662d3c0dd85d318ea03446458187213506ee7fb816f00e621f444484b523ee2d3c442886d0b56315c16283910c42200cc3482a90dbe261c1469661120219cc0dd931105150036019801704e21884006829d13b2098c112904684c70f04019867509522424250844f314e192c184422580660f048b4829d230e16ac3538bcd04c6219420982a904490036019801704e2411c162803307821884029867522d20034254826f052605440ab816d02d23f447e0844b0a5602b4ab3928c852712a414984d31fee01cc442887d02964392149d8a71fee01cc4419189231e23040de8285882e5d02137c4a90caa1f4c2f28bf504de05b4bb2426f896a5d940448073110a21f44418ea92312232c44488c1037a08e40db9661119e1694ba0400d80660f048b48279058a188433a91870b5605c400682630ba609bc6718c750356112c7fb918f2b6a1ecc20b88851a7a244434c96a31a71098e0b885ab096a19fc401826305523a947548ff7294a53e4ada848b0dbe2214191898910da13a42738376801b0f040199169230e05c40068027035e426c27a8d1e84c705c425a867f10061f0c7528ea923123fdc25894f932a61cfc3d48d8b0dbe139c3388932801b00cc1e091691ca216ac0b882630d3e00342e98c290f66463a006c6e30cea595c13c80330cfe003443285cd05760b643fb93cf2c41098e1e081710b5600cc728867504c6174c5c181ab089609be8c48ff72916463a131c2c50dc61884019867f1006003443285cd057615ac26987f7035636345c38b8d16fa1b7c4e18a00801b200c13c82c50c4230945c18bb30dbe06ac4c5897309da308c3b486172a92003422182f10d7a4f5cc3c4229aa265982112c29d17824afc5e340d189d60344a7d4215b1b20edc2f585f7313a146c28c98a0819b009406641f7806645220e8c64b178d072e22785d10d25052e43691f70e69005e00b84ad004a0dec0a8876f2c4a) (ReplayFast.packedGroup 6 0x84630a8c8308e21e742c441cf8d4a4ac4b4641cb805206146f141138c36178c11888a08017595ca49861b0bc6002c03f40d9828a26d202dc021000e11fc72894fd00d619d43749657095a0a64a8d968d08b21a943a887e504220d3c02d815100d612b4b4684590d4a1454728853302fe061496a80d9096a044c0a0c47d1f49044e0848b99321104262d593a081b311f479d405bb02a22a2010c05b0042097a02dc0212002022c02d80ab01b21b8c33a8615164e531c30e82c281b30b1409786e30cea18545939657138e5954764951081175ba4055405b81561b8c33a8615164e320c02d808b21b20a74b4784648117185464186e30cea2c9c162812f0115016e01080ab0dc619d430a94c7000e036402d914f021209947c64109853a22841258ba880b702ac010916b0dc619d430a8b271906595ca638007058a04bc2008109138e51b4c0a86610cca544402d94f306d6003c2a196af0d3a5a12084c27705ae2694c6481091785036601080ab000e38f47c680d904ca453a06cc0ab0c2a320ca6384011c7a0a74010916b0dc6001c03a88851196232411b85e50d460364ab289a502132f141c98bc681a31ecc0698417036263ec1d540b58066001c7c0408b8046003c4e340238cea1b8cb2b84a9086a1194b378654804311f4010808b08fe02d401140cdb02a610a05ac0071e6a3e74a6389c7055200b4a6f967a8157001cba6408b80425ba4044c0072e9100c6b748f9c804711fc0038f20802f11fc00b4021800e613200bc0331f0100360178202800f00cc003800d004201c431e8017207e0e2a010c031000e0034010802300ea221446595f3243a468a018c00d2001008e81f914e8043097c006ce51000e40fc006838b002f4da415f903f063e02d4ab78025072a12b401f806d0cea1b8cb2b8ebd0282078c0e7400d800e003400b8031004207cc88995f3007e40fc03689ed00ea21f449c847d0116128438090f9237201d423e888324662304442886d011219fc728803f00da014c33a85ab2db214740848323199e471c27484e721663ba437287c30fee009c01186be811743e406891be804300c40038017001a01d443e91f708fa0082032c95f012d0086af991332be643e48898e51007e40fc03695f5269a539492781b1004246e4a42948f21650086c9b852904460e3c010403184f6005a010d9370a4e12a433a966d08e2125c3e386b50d4257643ac829d086e60fa00bc007006600842ae9187011600cc003800d00ca008400b807508fa220c91988c1110a21b41e080891ca200fc2d580cd02124394b7a97c72eda13a427386750dc6595c01f806d00a619fc754909b231e009c3e187f71906008eaa48023015600c2084c5ab0db622e2066c033231500c60b782a92a760a2cc06828d06921e4433881128043001c03283c101163944019802108fa00c48c58319230d00860108006814b519c32a4065801a001c01f8033249e0aa4bb280651c324d340d880992bea394433a80a50dc6595cbdf40a5a9ce439c8ca9263291e427a032d34d0362539c81f914b21a2498ca47908c801b001c01980e7001a01940ef939f05520294af99747060e16acada888510da11f4146828b09160dcc66798f32165029615480171fee01d4442931910da042415481df0a6218d48c74065801a001c07380652be611f405291b92be603340448075110a21f4441887f246624fc8df893902de16ac01f84b30a2e12c4add88f90fe21e2c27484e708b65c04236860909fa09ac2ba81bf0ebe1fbc4df85d712c90336af99010814b57cc81f915a80cb001c073800d011600cc8c38021006300cc01f85ab02de01d443f893f110648cc4609189292251e4add803108b623240138064811700cc7fb40218066005e81f9148801b001cb0981cb0781001e00380a5004a022cca6916b019a00346d695f3042a00840ab8016804301ac2508025329a45acb149053235e0f6c8aa4017801a57cc003808b1b5a0334052806b09420854012994d22d658a42f8801720a240ec13382392ce25e9200bc017001a57cc003808b1b5a0334052806b094208540f499370a520094ca6806b094258a40d9916b071a08948a9841304ce0dd46698cbf0042330a112cb57118a48748a74215804a65348b596292052434c87784130be2099c156823911d20b3a052c0cd001a022c6d680072be6005c05281511b061f7c10a84a112d61394800815521de17c412940a5819a00340458dad000e089425085392002090c1c888690fbe07b44e68a0913b20f3c1e489e113d21d04207841b2cc602945064243a2d64134039887d23ee2214436873521d1089600680070116033410acdad044a4002045c00d01160094b1495f303ef0114121408b800e467c003800d2be6468c10a80cd000e00340fb816f008a19d42f88225209a53ecada887d08da18746188ec321d2428c44491f70a1206cc013963d294200048a7808b0dd20aa436187ff068e26f49834225a3424134c2490e8842b001c8cf8007001a57cc8d185f1001a001c02281f729f65c0430e90a30c3608cc13840c9861603220fbc007200104f60ac81b3097616840e097828223118ca1a40cd802e448c003c007061a0032003c00d0cea001c256806b2d5e1454b1495f3019a36b425081f708fa40bc4f681110279070645f88bd115a2224b1f413d80d6)))) (q (q (ReplayFast.packedGroup 6 0x6640e9839487670ecc00b808f07d60e4c25981d3076e16942fa96ca876f4e0481943b387260fac0e98017011e1b541d9408d817a02321d9d3812de6118a047c0170daa239a01ac035011d0b26239847d30850ace0e982c8802f4694258801703a6108c1f58393056644b47cb942b111621fc45680752016261485692e5059243ca159c01708460fac1c981d3093211c42558985059207a41598ba1076626141db87d7174a1a1425d83ec876f45ac2098b9727760fc45b043b39ec6431c84080a3093a25ec002815100fd0b262559563031a002404195af0fd62ffc1db834104fa0a7c1d98a3b059112767b189c7093911c60e9847103d20acc5c88ba1054e1f5c5d2868109c213b4c248e9f005e3c7a276cfd3069e3d4a270cf63069e3f7a238c1d308e206f427084ed17fe0edc1a080fb04fa0a84663818f147656ba1dbc1ef176e260c1db44ed85422e42270d16b054e104c5e393db172111c6ca78fde88470e4c1f5801708450fb6156977107d9108e25881d308465bcc1598470890f12ec2918157090d11c625d8470890f0704bbb44038bea5e5cabc43b788060b2200bd1a703a641341f58017076e074c2118199309a171c1ca4017876e0e4c0e980170976121a00bc0171e65121e243802f28c90ede1f581d3076e4e0480044c58bda094a1f5c3eb1aae13141f584df8f3657ccbef44c5a34a0fae1f584c5148213141f586d5074e135623995f3230d13161f583930daa145c25997ad2db5130e36a83a687d70fac8cf44b183a6413224ec47705a912664258281092f04c418243eb83a641341c984bb0a2e0faa243c94b1f2511c6a3182ad11160242206c5f50819119e26e84df0299003625d800c88cb21f4441984524661a0c9514463817a07a45d04453aa8a1442223c08b10b9109611d954301c9108eca79000880f101c801440f805e3312206c66f2ee223ea203d94f209d0fc6bd88f8c87d719bc1f543ed912202421f5c2ad28a502263608089250d0f1e24988a0876f653c8264393a2b246841c991c102621b5438291be8753552408143a78bea5f0a1cec4f109de14f21cac6150c3a51b4b2a88a10a1a135cae14393b0a257ccc1e438b804a57721c0d271055a4de21bbc53f04a50d6e0ac83b7113652ea1aad7fd253a58c21a7c48700e90d2e23f8f20866f12048e542c997560cdc65782c8866f30241638bde8643016c6c6806f0869096ebd4825a838b05640e2413d8a3a04f218fc17f0f490c661cb8556861f16a445b42e78ed60b9a15ac33705690c26379981285bf1d1c16f42ef9a8a4e6a15ac34105690b663b68cb685af5ae468642c985922f7216ac3c122350b468c98fff29f64282045cdcf0115073e33a87c90702073a159c0bd313240c2131c263056620844138c3a8567302c40c8c0c8517301c6178811186508fe9f2823f312220a461e426b87fe36c2055c0ab04d6209c40a8c3c84d730d44088c3884c730dc61a881d1811097e005916a84b710043078d8c84ab365412d98af1815090e1139825045d08565de8855177508462038218839f14bc3fe414196f22e2a08ac1dd27c1044e3b595de822302b4a49814c816b08fc6ca40ab9812302c4068c0e8117095c9894023804645aa044c40708061b0a011d85d022a400a005c47d0015008663e8c6d18dd002e23f8f7c800f001c12f8021095a01ac33a951b00161284293808901561b8c30a8c83164e04440114089858a04bc089400b804201ac256951b000e02ac005829b2d9a02d4761808a80170084055808900d612b4a8d800b0422012c10a400b8dc619d430a8b2700d612b4a8d85310a66002c088c339066e3442044c02100d612b4a8d80ab0c2a320c3ce86e30cea595c1628299025e60540e740338be2044200bc48120a5001e0038017004201ac01984a11ca212b433a951b0a4e022437180b52cae126432a411380d612b4a8d84a10cea1ba414c8c1d2cae5a3c3e3861b1af9024e0b5811c80b71e8c1c4400b8016044c10a400b80d612b4a8d804b00160842019ce5100b600cc010829b0112022e256867500d610d429686e32cae024a019c02100b65b3414d91fd095a001c019847f1f52022c7c18f851e86145c23e8f87292a316c2f287a70a8d022e003802100b65b3423f84ad00d6546c05a8141000e008402d808b08fe5b3403584ad2a3602d48fe824304c6645c1358e9104a909ae36d96db127e4d9413594911e9909ae36d96db12864c641338d74834b042c0179516816b19d437186151af9022e03584ad2a365b3414d86750dd2526c60e8d7d0fb6185430d860280b7016c05a968300b7001c02d8021095a022c26981a5042a5d220d2c021011601ac256951b13765ab2045c00700b60084045828b042a0a0423f81a51ee609ac13386d917721b947d485cb176506967978f7d22de451c7a788530349085603584ad2a3619d4a6386e304290a2e045805b00423944044811380d612b4a8d85330a6a19d437186152cae35f496a8113184109ae79d8fab07b63d6a131c47d1f65051e200860f0711044e3e68113292503667d9826722bd002e03584ad2a3614cc29a91130cea531c371861525aa0b04ae48c2119060e2406c800b028d095623e8f6a801701ac256951b01b21b9433a869b0f9a002a121c47d1ee908de0eb87ff0b2d089602788a0842b185410882551141) (q (ReplayFast.packedGroup 6 0x11f414440eb824a0104011847301d63fe410e829281d704940758193023e001c11b91ba824b010401181252eca08740209747024b001c01180410372609c36481248513653c8e241b988e6014c31095f30dd6610c60a879a824b12d409297de81d7001c020802308e603ac0dc821d230d06e60758023037208761bb86512e0106e6020847300461b248b4879b03725d92075c21d01d646ea10ec02300821b24bef821d0f722d1a10ec5f523e25d1a0add4e909b2037a092c28918cd01061648007233e0494011815b10060a3c10e81972dda0dec2498d63008246943d784f5304657cc4018301061a11c45c0430d99e60efc60c43019d36172c6084041832e0dec0128127023e0184008804300823914a7480df08560d1cb13822f0d8e172a10ec15b22d61ecc20a88030fce0a3c1f5982309ea35a410e90ab06160c5c6ac421da2d6428c64c821d0815056e01186c902b60494375802283230114b88865108dd056e82b8d9f236904961478131024a608c27a8639234904960118301004a499c08f8191092201f414f8125087e056c91b90d700c2019c021827e851f0a3c186948f1006539c2e58e9b09ea608c608430da002001c1864377804e047c4f2430d880e469401186c927720a3a180c0070e150a3e011828f0dd6469a164c00703a50a3e800800730623874c118ccd04a50a262fa837723e1008e003802281d74164ca7900c80470a2401184df01d5008e07580231bd60a3c186981c851f1b6c6cf4289afe203aa139c6872869093e0ba87af28765f6c441848b307503ae8a780eb23490496c4983b92f3d03ae01186d301d64e0409284f53046305a092cdeb00461b4c0759381004a064409287af1b3e413a092c11f0da617d4347897d1a0a2494be580de81d746940758deb209903ae800802301d61ebc3d38125233e008c3698075110a4c6443682ad051e0b4c1b9840905425a1a11bc0751102249444288cb004e55e4272828881d703ac0114125804645ac3d880eb8da60e02057c5ed01d5008e01180af024a08dc8af930f008a0094035824f32ae15a4b8897012c7655ccaa48500849f4c3c8e486d52be60e9a11bce1d261d049621185c1015e009411b8301008a044c21980af046e011401297012c76018c092824f04fd08de01180af084617040128b6f318a181c139833d03ae4e4c9b18236815f001c2448023084602bc24c8ed723921e6c2e08045022646ec292847d1c9a47142b4846f0a121414164449980461264222c27b2ec90b2630c8613088a0bbca049718815f008c05784de806b00d48c640af80460b2421185c1004602bc21f84992eca378423e90110ad25c0428485050c32184c24e44998846008ca7381ad2be6126224ed829321d126623e994f20b906b6239994f208d02be21180af00461b5429c8d9d035a19049c440af815e1226bf8802288c711f4137442b886e10ac1a340af8046108c05782c902b717040ad42c980a60b22057c02309be008c36a936c806b5c0430a91c48047453c0038023084600d49c091ad236a02bc85683b789d6100a057d4e720ae46d408f82ad2afd00d621185c100464e04a738035032e10fcc1480af076e60b411581d7233e4e0427a980b08c62e042448471004a0c049e39710891343c40af90aa88e311c40af90e888e3426483a901f097214742064463b01604c40c0cccd182500d621180232702467c0c08035008a118c2384433ae2209ccb8087fb0866194c42f44719542602c8b590a3234a1ee4874851d014615344ab963b112e516a231c5c102fe379c0e695fd08022e9a01ac18130164e0427a85c1006a2a848b584630f4e11c48c190e3213214742fa80ea88e3170401a94e7303e43a425c977d2349118e8b590a30816469464c821d2865102e8b58067234a5bbc3dc830b1ab100d60bf8531039a00d45ca4181804a06446344023800e453c011900082b710fc1db40238046469a057c1cd030208aa01ac0fd0b25008e8d28423006a008caf984230fee170403a888526324a948d1840b0d9e49043d3866926dd008ea738023087e50cc3eb840680473674a73916b0046056c8279029015e407cb4e888510da61aa0add16b08c601da011d16b1b3a056c01180af804e02ba231c88510da3674231986b21c500d621184712be600d421f94330f4e4694205d1a3075b1b3c2f691f0806b469421194e7209a45ac29c84231b3a008c23895f30ad607cc03b888510fa220c98c8911111248cc1d682ad1d8a43a48d186af0d9e16cc99782d32e5e25a4244840b006911c66ce94e708e241548c190f102c652ca238d94f29ce41321dbc11f076d118e3fb85c109720fc403b81b110fa152499b4407a356101c8a84423800e005a208c473230d0fce23e91be87e3563c03b41b7924255e201bc4bb0b4206f428b941d02e2254c4ae888912726114461950d036e02442bc866d041600dcafb83f308210fb639d90d487d7064408f8906876f064c1174395a21a3dcc085908e802f005cbf98394876711fc7b94395802e453a047c5170b3a48ea00bc017011e5aac00b808f09bd0e4e79681b51e550ace0e98f34811f074c00b83b3011e036623f8f34811f0fac0478393002e1b541d982b308e60e5406c862108fe610a06cc281026217d467c847f01b10ace0e982b308c50e561f58017011e0ecc261984d0b8e) (ReplayFast.packedGroup 6 0x11f423984bd061a2014066974c806311f401840838a560624305400b803e00241d9847f097a002c003814b01063d847a7877522de45cc25a89851e8219bca4c40839eaa020c0e18157039a12d418b83750cde04220e6c4bd000e3cf40e68f38838712f40038f2d1ed23db425a96d0829704bc23f83b30012007c0058f7900d612ac22b8669097a001c04184730296431c7a88f2b1eba023c25a8f5f100a1b4421d414b8106052c7b2416586ea04220a5c15700d612ac22b86691e6a0dd425a81098366196444595a500026354148408f8a4a199c2dc831b26aa1bcc3fb85090a0a079cb908498810711cc13689852e0e4c2c7a88f43005a01a2005c00b001211fc1208f21314a3d54039888510fa3d940a58f34801711cc00483b308fe12f4003808300163d447c28f772bd65b447c4400b811e5ba4005408f897a001c0478f171e321c4c7928f290a4622c433784b30919023ec52807310fa11f48fb96e91ed63d6cbd28faa810712f4084984c803f11fc7cc847f0766002400f8473010604bc7b284bd309a0c5c2398f35096a11f4618866f0c6e0334ba44083897a001c136970724860f047c481df0cde57acaa88f848083547c346401f80120ecc23f801f1eae3dec1ba8f67038612f40208f37096a06cc0038fa707fa00041d0404188e65c1c7c1401f803e11fc00483b3097a010400380832d5609047aa85ab0439020e7968f61218e3db425a977c808311cc13680832e0e0f043b98f89043a3d4200fc47f0012070c0d58165011e007c7bd8f671eae3c8c1928fa2803f12f4003960d08fa010400f4165801206ac23f81c30766097c0b28f7b1ece3d5c79b81b306ea0e1c5b94165897a070c0d589cd000e12bc348838d16fa05947aa885b2b6a220c919887d23ee222423e85ab097a001cb6c82e30dde2e1c2609947169e1a0479e41659eda3d840b290c684bf0ecc23f825f0212105212fc47f076612f4003847308fa007c12f8f5108563d6a12fc47f097a001c0b28240821310acba4408f83d20a4c5b9404188e6042402096e91eee48ec78e4041897a097c793808f0081007e00f96e91f61070e0e18f7b1ece055c7ab41c384f6157c7b04009876600240e1834b130a0c7a0e1c2d100120ecc23f82dd130a0bcc7a7916f0f1e1dd47a085230966070a179c00905ba0b4423f93b105e607347aa42f3876656ccb5542dd876611fc25e82dd000e130a16ec2d1076611fc7908137314a0bcc1808f5d1f5a0b7479e42f3826e12f41808f5d07de007a168c241001211fc0bf84b109564d0c0cc95ad130a433c00287530f4e11cc20f82f31e8505fe25e83011aad002612084b106020ecc23f812f001205fc7cc96ab0f720b441c084b3097f145c2fa87b90cde55dc73443819e960bce2fa836485a3499c2488faf06e617d4ca0417f82fe3e8c7ab8fa7039b12ccb68417f9f3e11f40e687b92c1a05fc7ac84b30cde55dc0fbc5f51cd10736c8b84b3070105fe40781f71e7212d4168400989620c0423f82f302fe4ab40e68cf1172a002403f8401174e170427a87e71f323e7c64c8f4685e70c0423f8f991f3e3d540b2c16505e6130425f935c870f0e1c5be44c3983e3c6a258c3b306970c0425e8d57026e0d2a1f7c3ef2bcd070e0e1893089330fe442e44898a0a1854a09447180520614b91807d09220b6a21fc7f70dd61afa211c4ab0332433cad685bb0a4a01ac99f8513084605ea21dc7b114610e76249839d2b85091e3b38246843b19bc10e443389024712215c2bd009664e48ea4423895601ac22b867b033256b42dd90cf0426144c282831a883f4944236441588e63e0a205c18d28da271c618981500223a0cbcd87ea880f19dc19443fd883e5692078c34101e10a960c982a487270ff4147421d8a3a087213dc17102ca431a11dc23b0a1a14cc0a44017897a1b243688016806f05c413d803687033d6cbbe8f7c86ef11cc7c0432190fe56d218bc4bd061b001c7cf408f8d9a023c7d54301897a001a179cf9f32da5df47aa42d1a2de3eb4bbe8f5885273e6c05e839283731e840dc428f87121e84190428981be646cbc289ae84f71ebc3688798846f09a48e2421d843a188a0d4c5310c19020e14c84ad2aa6020c01481a8843705fc37781cd0a624d045ca95fd04360024200807f0b32124c35f861501f9086e0bf86ef08760a5404182f304361244c0c421d86ea348a0fdd77d14a107de259977c83731e8c21a411d814614740ac811d286a22ac0fd926a835b17d40c8c131173d04963dc85f52af203ac494848b2eb903aeb0d957880834cbc245923a8047010401180eb0c425fba075c02313da01068a7802381d60104092802305924e0413d8190824b049407595f3000e5f9a092c2c901d6008c36480072be65f948d88125266503ae16480eb00824e0401186c9035a001c2398fb51b3e3ff20d6c0eb00824e0401181918d923edc6cf8007201103ae1648191000e03ac3cd4191800e5f9482a8a4523050496156905481d701049c081ad2ec9010616480eb00820094011819101d6010401281f68083001cc0f802300821b246cf879a81d70b24075900d024a010423980eb000e57cc824994f232104960758307008103ae0758445008103ae00381252be603acc0e804081d70104092802301d657cc23987ad0dd60b442fa919c824b001c02098270082))) (q (ReplayFast.packedGroup 6 0x460a1a5c00923690c96004912a863700248d24317801246aa186c00923510c1e00491ac860300248d042f3801242b2174c00921450b8e00490ee85bb002489642d180124492159c009234d0ac60048ec0853300247624293801241d2148c00921e109be00490ea84bf0024879422b80123d4a110c00921c5075e00491a2839b002489441bb801242620d6c00922f9066e004917a82ff0024751412580123e3205ec009209901f689984811ec901ee004919e806b00248914017a002002625e8007001211f42398017006900de01296f6802f002401b95f3001212f46f58017303d00de00484bd1bd6609c00bc017329e00dc0048463001200dc00b95f3096a11f409b800900a617d403a887f127e44cc4028075110a21b446592a510fa094c33794a5056255dc346853b04bd00de23991491ff6188400b84b5026e0f0403a887f127e201403a8881124a55e42fa888510da232c9528887096a0024029866f12761a34a52853b0562097a00dc4ab02fd005e00d80bd002e12f4004802300f604940cd807d003600dc25e8009024a37ac239904a833700241e0838b20650496092801b017a005c03e8009017a12f401181d7006d05fe295819a824b00dc00495f3003602f400b84731b3e452a05ec03700f602f400480250bb6073205ec00900f600dc01285db003602f409283c1058a0e6413c806b2436198c03180670dde03cc0168043128a16c436882a930e24c3a092c00908e60b141cc80250bb63aac58640bd801200942ed984e80fb51e449f8a672fd501ee0bf803780365d1c01b8017097a00246f585f500f611f403e879528f101f625e80090046443c6cf903480f700dc00b84bd001237ac23e91651b3e419a01bc47d00fa002425e8deb026217d41f980bd006e04940d6807b320611c482281e9037a2e7a03dc009035a408c03d9096835b445cc819086824b04942d281ad0a2e024a0d6c00900a61d6c8bb807b837a01ea092c0092276445c81a859d0b6a18948634037801212f46f5807d08fa04c41f980bd00a6049401b847103d208840d681bb0eb506b60de81ac844306ec89d4037a10e42e471590231c5e00da092c11d060d02f62598009004a0ca4b798985017a425cb68907a817b12cc092904521c202f42918930824b17d4004830b07d22faa03ec07d08fa12cc00480252dee4e042fa812522ee145c0bb83eb212d05de3aa9434824b002401296f707d6049408e90b2824b00249c08306823b13ac0bb812480fb11f400480252dee45bc9c091cb0f7217d41b283eb217901ee5cf862503d1006e03e84bd023a074c0048221003601ecaf984730c66411a03dc07b023a1354004401b80fa047400d80090c4209ba110c07d097a0474004802303af57cc1e0411d80fa12f40e989ed304e1b546cf407d8012075c012807d0bb609e481f807b097a04741e0822b0ee617d4239981f00c612d4016893d1916189452881710c76049444584eb0442061484d422b801200942ed8410823b075c03e8009004a002413c82c50732198c58640c989d6047203ec1310bea00240eb8025058a01ec064830703760d4c03e822b08fa0a440ce8240852300248b890b30c4a13ac08e90f884570024012807d04560674528422b89ea5e8c69441bb84561ee41c88009207e06ec0b8847d304e12d4bbe863121f108ae1158171024a11f4624422baf4655e4092892902ee4a941ef9086819300240eb80252dee08ac52880c900120094b7b83ea819317d40048ffb008a002423e963b2166041c0bb80c8845701ec183417f801257ccbb2407b80f6075c25580090f1a12ac386800880f705fc03d8009207e075c035802509560ca4b79898506f61a4422b8151071a19a41158291096a0a4caf9808f026217d45fb847d22121b4434488048527115c334847322d211cc25a816521c90a4600482c500a611f414895f3194d0a460e680088457002481f807b078257cc04785f508fa421c8a191170f620d920ebc4450011066e0c6856482ff002425e802302fe011408982c5073216ec9c0829104f25c0430c98db085e075c115935703361014174429180124e04ba3427bb29e4522136d94f2219097e4649607047a0d3446896f0839b40fcc0e417f88e600249c08ff6829714c421a40d98d7210d2018c92f2391002e30a946d2caa1432004c00902fe1b546cf80d880135d240a583b30012002c2038030801711fc7cc81cd02fe0364005847f0c663d920e6c4bd2e9a0ecc25e984d08fe002c7b2807b02fe036425a8c31302a19147d0400b81b2002c0bf84b5097a6134ba689c7005a519206cc30108fe12f40e684bd08fe0ecc004825f08e60a5409780d907463cc206cc3b32e0e036212fc03102950886008802d2a322e520e6c2c50565070e04b80050441052e23f83768063002c1d9847f025e3c841808031097a0426b74974c8063117c25e847d2e9a355c7b28dbb1e6a6054c2185af1049007e37792ec801711fc1bb8009076612c4b7b8005138e5d22004c01f076611fc239800b006212ac0048f77130a04247a18f890bea052a004c01f00620ecc0058009025e12f4205974c829703341b288cb0f4e24a4be59762821312ac0c6852b05324c340a495af07fe0a3a018c4bd00626132066c5f531b100c600483b308fe04bc1208f2100623d940b6807310fe3cd449f84b51862) (q (ReplayFast.packedGroup 6 0xd940798f9909ea17d4275811d1ef215dc2018f728aef52f414a81311a5103ce2fa96dd1ee603cc22fc6ed0b1e54f42c840f381e63e721d9c08f1e420d9610f9013043e0d947e2821f843e53021b2c3652be617d47f580f320210d96af986f52e9e128c27a85f5026240448068851286a35e4494864731ad023e09295f308be0ecc18d81d705d2005c666808f2fea03ce1338576811f1674180808f00f600dea1a811d1242249c52891f7113248cc01b8625006a03cc1c3408f804a01ac043938109560ca4ab18acf011e0d943d882b28b3b167403d9435023a249c5289233006e524401a459d804a0ca4ab18acf0b3a0e1a127c6d3049d16ce847915b221a12140b385ed291916c624f8b8f1f363e842de93b512963e722b7c5ed08ba24a4952953e89b3001c0b884a50add0f8e3a984d885c717c41f1421f804a5ad4a44821f2d8109be13782e30f720d5a2d7c4f5001235da2d5c7b10f720c1a293c6eb0fee149ca2845a98e3660da2d2c1b10889168eabb96488b3b0dd4051815d28164c0a177cb2705dd165e2bd82250dda172494a84930999164e23b9196895b171425182db2f1212b22c8c00b0e3651ba2c7c61d0c2a1bb4a7f92170cb900ee37a803a8b171bc4c0444578946115a112c6ed276a124c11245898dda4f422bdc6f5073a1334c158493252915de11c88db28c115d63d38297087515ce376861508d61afcb2a94ae81f3009c2b4948901f23542112c615044a271a29bc4a70a6e10721e3c6ed0c2a271c266804f078d15b60348ace89ef16dc03584a10a4a12acb5a94c1034613eca9e843d09ee164467f84d72a51159e37a93e68acb5ad40cf94c08ac71b5c5d0455f80de14ac21a41ef83de0b6a2aec08b10b1156e00384a50cea01ac21a8171329622cc2e7986710663082296c007094a05c42b4952d099215f429d864b0a5a12ba2abc007094a05c433a85810b0e10d45749584879f001c25281710cea15a4b8084c90c36173c3ea96190d420f3cc618e25285e180a212c027000e12940b886750ad25c0426484250c36173c18a87d51c8d152625299308823021c0f480272be615a42129803113a113c32585491a96155c0de841102da45ba2abccd70c8633522a4cc931922314c321902e8a8f19d400384a500d610d4b5a855108f91516b5d80068a8719d40b88007094a1f7c35095f30ad25c0430e84c93006186c301871b2bc2143441c958484a314ac0378435107e094229ec675000e05c4b2b84a5276a4b546cd85ce89070b145ce85c30ae6120a29dd3e9089d14de253806b2d825c042b484cd0afa14be35696ae8a5b01bc58181ab147114a616293968a4f4b84362449f855a06f425d80910897518c44543cd805e0f32042c19d0052129c04296b5015a26e45ca844b06e60ee40d8867b01ba5e14119849f005a561a285c4a72ce50e76376839c89f71bc4c3f441d89961074266439d8c2a1334a3684fb09a107be295992503de0e7428543cd84ca47b402c43838da64c6a1acc52507990b86255806b2a620b841ac81a90a620e0c64045139822131c60b4511a5c228ec0a744f78b6e14949d9972480370634b96801b24f61d4c5ad84db09ed0eee3fb82570775119e9f484930de216f43fb938d300e1d0a226c41b0f5e25521ddc6f10b7a1fdc9c68c510e861ccc652940c873b16dc99f423b8b6e195a026c00b28da01342339887047508c637a953c8453240c62c41ef894601bc2958189015a4d3ca989557089a07bc1c188a5068a320425680e12ec2170c1dd4191a0360642044d34f015a062403786ef004e3914a128503068e1584114808904624b1c1ce44e1a69e076c05681890b721384249938b0f7a3914c3c450b8b6e128c270c06f09c114062f7987489ff640c01280ad030a11c42989557029a0e2438b925931564f3213ac6f50ad230c4266971109a214242c1849304ea61e436144fb8926610227cc22d10b113c64bf923327bd13be1ba81c489db06c41da44e18d2212b6295806f19026552214c6ed2a79107637885ce85d74a7c03b42db8946020a0e5c6f504f2198c214951c829305240a7841d05d5056eb5d915e80b7072c0c2898523fa12b4b5a84df015a061401482db02b65a94452805a87530ea42b444dfa3fa06a202dc185015a052402d975289ab1c0cc3f44d3ae9641e2028c06f00a21582261d51524a91306a399174897b50a4bb644b5ab3a222cad24243a1ae090a259c197052a36da258c5f524c255e21abc5ef04d25dba044c35701110b6e0c282da811b12ec046439580a60e521adc51d06b511160b087ca85f30be403d433da4a6111215ac32f0569085e19e8216887710ecaec44af8876546a059c53301651266a968006891b10ec27c447f8876134a23ed793000d11ce8ff800682e31b9c00340d182e20342231d4e72ca103ce2758da480a303cc028444593224b64070443b894a001a217c477213510ae2408f72883f12040eb4415925e5a148ba4411837a06cc7ec416582ae0592205cf21080f120480843f38bce48421f7c5b7048a144c38743eb9eca0fa623b911c863f12ac6de9267063e2b3c1748069070d0f7e79083c188ee3fda004c0093045033e00480ce8767002431e43a380125ec21d0c00925350e2e00493ca870f0024874438180123b1a1bdc0090dc10dde00485b286a700248d8434d8012) (ReplayFast.packedGroup 6 0xdcbfa807b0702014c23b984b001660542d485cb2f160acc3d785ae809b00dc047809f009a653c017834f021e423a1a7d0b132de420a026c08f329e013205cc5f504ca3f34129404d813e00dc047804d021e02e48fa91588173171408784a301720d3cae384e5098a456a1a7c48121b502e625193b4809b027c047803701720134106c481237d0136251802f00a6021c8ac91310216059c97d985b10fa220cc0193b5111247dc46091c30b363a4c10790f7082e01340c78a508173027c01b808f005e47d466090c7017204ee24091328173128c2af866900e2021c37694a508ee0d3c1549803223a06c430a89c7009a1b14008818f24ea1bfa04fc2e9006e023cca7809f026e5fd204fc02f006a3304180408f806e014c04f8481027602e404790b3058a117c84d40b9827600dc04f8481041a4e3c8df8481226602e4c0191c6841b00dc04f813b011e0b1402980b1041a117c8c4428b8da6470a106c2c500a6117c88e80b93006463a0e6c4a3244104ee01b809f081e0c0205cc10b037a50aca89820c813f00dc047809f0172423cb6e8fc4817302e48ac8feb22924e3c043910d2856222c24088ad22b64b9486a818d009902e605c96dd201d02e6b6e84bb021e1bd425180871fee3f8408581bd2856222c24088ad09924044972859b1faa130c0a8804c813f0ba4047812f006e5fd4180802f002e0c7c25d8053013e1bbc1c0984b006a60544e3946d0566174494a84fd0b4e3a0c33494cb070d027e240802f039a50ac001888a811f11dc01bc0371f3e00dc04780b9013e29147c0409f806e023c7c0809f027602e401b93a91e8e00e47cc8f7309d605d409b8f6500f221f444188892466119cab08fa0827702e4ca780b9006e023c7c08f731e8e04dc01c8f9b19823d9205cc09f0172129c01b808f2442507a05cc0371e41027e01b8124807736f42114037811e00dc04f803b017204ec84d4149897606f42d08517142a565209dca45211d02e605c8107a16a04dc84140b9a13607ccba784a30dea569c03884b9007211d4a8490af216641dc0b7827928423484276403b813e00dc047803b0172041c01d80cd007604ec0a4828b08ea09b42c484fb2372471c275824e8517443423a823d8b12456a0a4d38f04d904ee01d8149148a455c242915902ea04ea0a4c475148a4434058915a827753eca1d851708c902e60478037013e00ec05c810784f6463205cc037011e027c01d80b9019b29148ae40b988ea02e40668a4522b503360b38429019a13acba140cd948a455a05cc039198229148ac403b817200ec23a986d231900ee1628399019a471401d9134819b5d3c2518137225e5e8c0ba9742817302e48c692fb110648cc0b386f509a2166cba784a309ea461c275854f29f61a1428940b9a5f6220c460887d1112059c37a84d10b3611d490082a9017209e48e286f509a2166c0b392fb1106230443e888924020aa405c82792e9e128c09d40b980ce0bc408397fa813f0ba401b809f0636002476f409f806e023c04f97f5148a066a04fc037011e0c6c0cd9831026e12e401c86ef04f200d466092fb02ce5424180888510fa50841c38525119622240d89201055204dc01a8167013e0334567409f8292027ca584037811e00dc11e828b017242d4451908f129642ca05cc037011e0a2c4518d0f006e023c145823d01725bf4b5a88a306ca13ac27a962d0de20d4460c87af11e2463a1b2c8a322ae252c8dc428b9f8a08f405c84f5201a3fdc7f5901310a20a2c175c94b20210a2e376828b1fc2602491084d1202a166c3698512851700e4cbb900f04b313545c79014847b08f4b6e82c507323f8401d98d2847b5b747e280b91fee634c80982c507321bd4910827909a2124424980671a4219bc083859b097240344288de509ea07cc37a9459097a403c7ea83bb076a40540ed858704b26234c0b83dc81732a6405c823d11464e048998475223908f625181819fee4884c6840b9810e07cc0c096b52dfa228cb7981a309ee07a44fa80b9229211d48ad40b983e6128c241859b15fa5cc405c4181a0263fdc7f58181085263420c0c039201e543415684751122404498c921f2b8a405201bc08f006e0c6cbfa824d033502e63258b96806f02e400b831b05d201ec2fa803681e702cc39840b985d2023c00b819b2de636f401c856d070d000e2fa88c71246000c11e80b92af1023e0c08f9f011e06040798f4716663e62079c1811f3e023c0c080f31e8e17d41458f7308be071c7ce428b8bea128c37a81372a7a13247b28f9b0b364bec0b381bd1dbe0bac44280bf32010606079808f03020a2caf98ccd22ba071c8e2428b811e03cc0c0861d2e0257cc1b2938f0516423c85990af075a1b3c3d783a70de242da145c5f5026253ec8dc915704ce1b3c5da83a729da09fc37886b306de0a2c8de4365abe617d404780f303020d9484781c721650d96af985f5011e03cc0c0813106ca16cca7d975923710d9613685f502ce128c4fc9701099613345c285510a5d0606af981312e9e128c27a836501fe06021b2c1372e9e128c37a95f3027642bc84190b32ada42c41d384fb0d9642da09dc5f5026e53ec8dc912f25f6221409d83a681e7049418d95f3011e17d40eb82e901e65d64bfa40f3826e00d497d8167110a232cc7192c0811f023c1b28f9f011e0d947a383b3011e))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc7908e89004e548a0bbc0c702ee462488e849f229105de06381770322093401c84b9221a456417c950d0cde224ca1f4191930a000a0bbd00f1fee00e47f080c71fd6112ca8640c781125b74063952d2025031e04496dd1fc2403c0de8ff7018e237a0b2c0032dba19fc162812f1fc2403c063942b1e42072c0de808703de07a40c840c7adba12ec44580c72f564032063c88b00065b7433f84bb010e07bcbdc8fd48113001c18d808902ca000c04480c7255a0e1c0cd80390972001c18d862d00521cbc03d817728ca5fd20bbc00706365bdc0fd40c78112001c18d80c702cb005c09b80233099031e1808089033600e425c80070636000c0638cc52fe9031e014800706365bdc18f8a51097e01ea044c19b0436059400b80c7006a005c003831b2a120e1c2988039097218b41c082b10532000c162847503ae5804044807b02de56d4a108885110606c4952891124664dd4c40837314a205a40bb40898dde000c0439531269e13841ff81b103b650840448c7882cb086c01a819b007212e4003831b00060594bfa82c3070e48c44458a67061a0bd403d430d80d618b41c08007063619240cf84ab0a4a19a433e835919020e0c15942c3afea000c01c8007063656e429881b12f3e0dccac341658436066c01a80390972001c18d800302ca01ec161838705eb19bc25a42c3810e13fcb004165800600a401a862d0702021c324832905c219a45288165070d086e01a819b00720c0410d996f002d086e003831b044a086cbfa4225806a127c180421b806a001c18d8003010e2614c81847100f6345c528821d070d041e083822482ef1ee4337886f0d1a0dec2f385f308b6262c2a685190a3624520b4c16d3179047608e991482931ebcbba9474823b24e4444942d0cd2052205cc16f084d02460d9808fa44a5992026c2ad06ea4d6439b8090806f0dd4ca0400388e6000a00dd18930924392001c08f009a006c001803700a60e74b40404d809a023e0018433006d013600190b500361bb4001803700a6228c026808f1dda470477780b1237650eca7d851710fa1794b4098450c2a271ca7f86692e15023e017913519824702026c0032025006e18d80038036000c0268037011e11dc1ce909a80370ba4001c0370006047400d8481026e00bc8ad8075110a2204465887b0171006e00d8037023a000c0268481005e44cc0b392fb10fa220c9d48889246646e423384eb2ac2471a08ec003009a00dc00d811d09025f34808411d800600dc0298129023a14e427584f509020f14899411d8036000c0268037090200dc80891b9226616dc0858567079a456a083c6f509a1006e001841f006d000e0268037005e000c00d8477020e50ec43e8883111248cc233839d02ea13ac8c7824f2ac261b48a4410780361bb40268037073a041a087c5bf0449041e23b81068037000c00d8137009f653cbfa401b806e000c0178053006a0e8c23b92fb309622144408883254a21ec460805904ba006c13297f48037185431683810dde605433082b30bca00260b3866f25821a3440f87f28007013401b80090dda000ca64801a800700243768003009a00dc043801b094e043c2758477023a18544e393b5018611ac008804f27d2166c2be86bf0d8a19a4288816902ee0d6cbe3913712b61b4c3d7898082ef431c5c790fc82d3443444a90d4823b13ac029911d2292042c0b5828b27d239f2087c009006e0134001801b094e014c04381290dda11dc0878615138e030c027953d27d21b148ab912f237a0b0c08586d308360fdc627410f809a041ea9e918680370e741e040098006013401b801b002e5fd423b819b020e01ec00486152fea021c4e3861d0022149c15986d30f5e1c441c3851d02be11042a64107ab5a03ae272840280375fd401a83a30799000e02680370006006c07585bf222903aeb6e84eb0a72014c27a81771fc1006e00182c5025e013401b801b002e086c1c0838708ee066c29c86ef138e605400296f7159e1f9c12d8420807714740af87af01d5006e275853900a600d427a812907462daa001c04d000610a4a5e900c800701ec162812f009a000c01d801680070b140978037005e014c00b8381006a0e8c23b984b138e605400282b306522b3c0b484170006006c08383868007166c1078003117d041e0d9899d07f9013608790b1021e00dc026808f890242ca026c4bb021e00dc017808f009a080c08382f4809b043c02690ae811f023c087804d006e42bc08e802f05eb3314847411d823a15ec217411da97a145c25d8fbd1b9a50aa087c04d006e043c08e82f5066e53ec2f691be85eb0474047804d05ea13aca7d943b110648cc0ba86ed244213442cd854f0d0a13d428942f5821e01348db411d821e00dc08e820c851716b4226411d821e023c02680370dda46dc275811d05ea13d48ac900f1cba0a2c60b42f5806e013408782f5236d04768db82f5201e12cc08e916e85eb13ac02984f5226205de09483c4821f043c01b954b005e33040268177329e455a0bbc137225d043e0478037005e043c0bb96dd198a0696240915a82ef00dc203810f811e1bb4b168037009a023c087802f198a3faa087c10f00a605dc2bd96dd07bd05deb6e81a51fc1043e01782f5198a455a047c2e9060200dc0178cc5009a00dc047848109760c3428b809f8bea05da047c12f009a) (q (ReplayFast.packedGroup 6 0x31c8ab90d51ee600bc253800107da456406180cd8856456a061c1b30dda185406193e90d8a457c15493df2a9a5992063cf73005e04bc001823b07da4562026c12f003601440468feb0006021c0a59157030a02b40148f731d024434097866f009a456429895b92f3e0a241b984e511ae55e2046c0012dba3c84017866f018e3f5474f808c818f000cb6e8087029640347f08f21000219bc026808da01e0e742034051800201447f580898aca14da028c001008a044c00180270dea09d407c974f057613440b2849300731b0c3fc85ce803704bc00b97f500720e1c00d8125005e0e040008003010e19bc74f83010322014420f87f70c2a1bbc10b843f0d560c2424d82b730f2475c0f384430ef64f3c2cc865f0ea21222028c03500f6056415985d3061e0874567819d052a31d201cc01b024a107c00d8038809b12eccb9943e80731bbc0008615010e000c1c082e100f606140568125005200d4a36965509fa65d418085312b720a24aab9259325e0b9ca9a8d888037000400180872be6075c4c285ed09fe261403d9903159e1ee401b83868003000400d84732319006e000801b148a11cc00d808d22b9000600d8001026e09ec00d8089000212e423a938f148a04dc11e804c8037000c04480012e3e006c80984a50301006e001808900025c7c7fb80390972519400d8fea809b45648ab85170b45006ec69932d07bd00060448003009a006c0288001018e463488e90e502e215140d981552c62463c442887d110621b48fb88c1019a461c28e85ad0e56034c91c91490aea45a2066c549088a45a2063c0c708e644d2063d50900ef11cc87d400180a2006c026808900ee44748729631110a21f4441886d111247dc91980c7230e4f7cc47918f0002119a063d4610462452203bc67f00ee19fc23a950921f2031c52290d4818f38fc0388003039611dc7aa40518036013423f8051231a0334046d18d1dda01c4044800308ea47140e5968080a3022400d847f009a031c04380030112052c00d8531015a11fc02680511d56461c753816f2b6a22144418911118202348b480d1231e1bc42de87f7290e1654080936103c21c6c39387e9270e215c1b5922b08921e0cc3c8836811b52ac4dc4051809a022400d80870006052c52280030a62014401c84b9048205b403c9421110a21f444181b112222224919937506e605a404687b9075607f4a8f8c5e811b119c8de405184c2620200dc04d0112014400d91352262447401c808d094a19d4001808700de052c21a85150a6a14cc89781710cea398c72f847508fa44cc2cd92d50a7a1a8488887a7268d006e026814d0036021c4fa8d26829b014402680890006021c0a5814d231a46248c38171023905360378089029a19d40b884a52cae10d423a85150a6a14cc23e859b02b60474b5e8ee10baa46fa0adc5ff236d053601c84b92382080c8dd414b80de07bc251852b0cea10d2028c04d00a2052c898911d0072023603a91fb0119052e043805113ea0134693801a80a319fc026808900a2031e88e807784da397c038800308ea44cc23b81cb1ec90146026994f009a000c044867f010e07bc028824102da01dc43e8883111248cc06381bd283a237c8c340c780e2022400191891dc2456423a91bf0396616a028c003011219fc04381ef009a0144063918922921bd408e40c782de12e406385152aee6452063d88103620fc2028d1b70bfe461a026c05102960224001814d2dba013489a911d221a431c8fe83b122210136063814d00062614028814b02b6000c04481db02ee461c8729169036605640264177894e01ac25c81770cea10d428a817b033606cc0ac81c503821cac1ba856b098211f20cdc475114643e20bdd0f50e7245b20bbd0fb237613bc8b9415b8112000cb6e915d22920be486a91fd036609040cd815a829b01440a580c701123f847fb90131faa12e40b884a50a8a06cc91890151116223c460814d201a14740ac819b0b5a1cac7f788fd052e3faa0a6c0870a8a40547f08fd5036605c4001854909423fbc12d8375082e29544ea8aca80a3052c06380890006021c23f80512025052e04481772dba052c88e824d2219052e04380030112031c0bb8051130a052c0018089130a09348c38b8f231e1bc4c4b414b81125b748a482f921aa12e401c82f480a3129c014806b030a02b4298814b03525ad4535814d0cf60ee406e9785046601420bbcfe1018e05dc7f5817b201a022412c98d282f705dc7f58ff7007212e47f0867f018e0224001808703de3f549188891055a0ff498c95c51fde40540bd81f4833715c446f41778cfe022400183df1bc2072cc6940c78112066c0bb8003010e031c0fd91352262016c8fe90c707b644420fdc1910112000c04381db08e207ec8b49189230e04f487241fb810e27d4001808903b6237c44588ad11b207ec8b7873521ed07ee001808903b6086c45181fa843746ec8b9887721f507ee2ad847c83b747f40ce96b52d01031e0638177033606440448003010e4574886914905f2016c8fe90d509de09020cdc177018e0224043900f1fc23fdc7f59013097606f433a8171094a237c44788c112c6066c80685170b425bac2bc8fef0fda095c35f847d0b9e1f54350822d0ab9066e2528de5000637841288fd5037a237c4458923118e05c433a83db1fde06843ef86a10bca) (ReplayFast.packedGroup 6 0x143491591d70e361decc0840c580024162061c4e50961023e12182268117042c06240898b9e1342043c5bd0e12134203ed86f1ee501be2fa960280d71ee491d854d09ce116c274868d28ea19b4335955906ed016e013811f1a0a019c071825d26f5014624d860a809b11ec8c6404589465c5a017c17519b1006ec2c834c801f0ef49e081a6801b09bc115400b8a3a05bc2d687af2471000e0c596b48003002c00684d90002006c01b8003001638740438f9f009a10ca006c4730002006c01b8003001638740438f9f0b2e10ca005c4730016003400d803700023e7c1ce84328017003c006800b003600dc00080872be615a4b8085050c3600bc33a8171094a54b423f854508fa28dc926859b0afa160c03984af0d86022c4418a852466011489790c7226e2654b6c4045866a19d400095f302e201c42a2924d008a044c29681ed039e1cc43ed86a115ea17940e391c6805f002c00d9135001e46ecada88851196000c0008037001a3bb4048915d2be648748e2400f801a006c9d48036801b002c00d80370002003c028800d0cea016c7b29131225e00bc17d90c700de12bc2b9813a80b7006c005800f00a200340b88001010e016c03589f5146e04e403984bb10fa2224b3282a9298e0832035c0010cea006c01b806f095e15cc1068171023a611a02dcf9b023a3e62006d1351f3e470400691ba80a3002c00d80370006021c0a58473226a4704c2490fa801f002c03880010006021c01395f30ad2003c162805100b6030c03581e913ea28dc0d58a290a0e632c257406b8c3a0114af9806f095e14cc28691d90662384202dc0510016003c162801b006e000400180870296150c02d913100ea431c625911080b7021c001801b006e052c4fa80013006003c16280510a8611f42cd8171001601c403a84110c96220c0a8935a80a3000400d80370016000c043913523826124ab690fb029646ea007c001003600dc005800f2a5a44348ac98492ada43546d69156801f000401b913523824574ab6974f094646ea005c01b006e000c0058051001e016c162808900d6129c4c28691011e137c8fe853b00fa031c240838d058a3d547bc841306ea0a040468cee818f3e7487c8cfd22e200bc0d98413055a09949ac88e4811f014400d800b001e031a044c2c520263f84808817108fe151423e8fd5202a155c0d9856280b7006c0058051001e00dc02d96dd0199016e00d800b00a2102c007c037000215a4044800f20263f84808817108fe151423e8fd5202a15f42c281b30dae297425740518016006c01b8003010e0144047840b018e016c8fe898500fa0344c238481237e43e409e917081a33e6c7aa8f79027a3e62063c4331f3d023e01b8001000602248098fe1201e11f42cd808f201a08247f780c3879e1092047d00f037a0b1400080871b5a150c7ea84871fdd014600d80370002000c043800f00a23fac8ae910d1ee64564035805b23fa26140de802f285612ec25790d504820be4445888f0a2a05641d285a126ca2304b87854a80a3000400d800f001600dcb6e840a801f00dc04490132a5a3faa005c01b006e00041ce800128da13f44e3800f000a57cc001800b09ae137414384af202644d47cf91c1033e65d48dd4037800e0c6a00dc037329e006a01bc001006e000c0288e1d003604dc0438f73034a0216087859680a3006cca7812f006e006c0438085011e01448ad866f0bda01d444292a523d2371434686c922be1e9c9f487f70b7a124c2234051806e00040018091006e1bd400d953d0cde01d4442887d11064a94444923300a200bc24084672372471c3d7868d226605bc22d956080a301d444288cb254a19bc0288f9c8123009c13a408f810a006c061808f221a4564c2490d4811f000c00080370036023c04880c7300649fa063c0750cde221443e92a511123714c548f9c811f5d3c24a808e8187021401b801b0002000c043806f0296023c048d6491112024424098a881233d947cc928f1f35023e01383a92e0102160978037003619fc0008003010e1bb4af989c7005a30c41e39815009e07bc251953d276a08a44fa859b02a20684a108073048212ec441913123862304142404f986260541ce86ed252a173c24993b4806f006c027801b006e075c03a866f110a4a944658051b1c647a201bc01b0c5a0e0400080030dde60544e382b3000a00b403a866f110a220495288cb124a17d4a5282390d1a0aa4433825d0f620bb4a9182f107922b3a00dc0010006021c01b801b2e3e38747908481202201362cb80238b7e041a00dc001003600dc1628023024a12040eb802f0006005c316804d0e5e01ec02882b32662499a028c2ad277901366628300806f006c01b804d010a0142046c26504ce3e72042c4a7000602140468985012201f4156866f0366023c2d88f9881233d5424090f8811b021c00082c5078d0216001808708e2000c253808503510146026803700023f847908481202207341ce900d28da0a0c807404d806e0004044801b000257cc17540378036005c01a8037024a120411281d70006261403d80010cde0ab45c782b326625c8c0488386806f0004af9894b03ad006e0008003003600dcb8f8e1d1fd63c842bd8406806f005cbfa80292dee499c9a18acf092201ec3dc85f5006e65041c383731f5d006e097801b00a202347f5910d009a))) (q (ReplayFast.packedGroup 6 0x120403e404181a6056c0178185009e01040de404f8a7202f42bd804e808306140208259100619bc05e870702ca056c001911504f209b4a8e8517096e10c4c7582f08083061400180bd01a21ebc23b807d265a44540d4859b02de0102017c02f01a6016c02c81a880b7000c0d480cd0bea02140e7816300e6523444284e51196016a042c00301d6474a02cc0bd00fa12040c28085047500be066816f00f22214bca80d28013000c0ce80bc80070024062810d017a00bc001809f00fa028402c84d1099a166c252819b04c2034c2f687af19c102860508184813f02840e54003805e000c0b880bd0dea1bc403e80a100460564057810b013e12040b591c5030213ac1454159800601f40508481033d02be240817a813f12040e0400382e202f4378819b014200bc057800302d21ebc0694003813e50d4495888701a600bc0118159017a1ebc6a181c5000601cc0d24159838e1ebc0d940af813e1b24011815902f6071c05785ed091609ca0acc1db02b105a60c085ed02ed056604f86c902b216b40c0817704e6122c0574159813e338202cc0bd02a205bc02c40a182b20284068802f09aa02f2050c153034a04340cd80a1013e13acaa04153914602f2086c26f005d028601780230252066c00484f5035213ac1e2807c813f02f40a8817500b35ad40d2402f805e04340cd8107037a145c25b809f02b100be08680bd0336041c01780a101a6016403e821f0bea53ec0d24059817a01640d294bd0395016627595ab00b100be086810702b603340a9802f02b311cc069402f8336002427a80bd005e01f4af9821f030a17b40f7402f8a2e13ac05e8159034a093c01780d103961e9c0fa4159817a129c9bb80d10da6305c37681ca82a704340838517033606a42d0809308e617d4069410d80120312050d52d0179016612d80d28013016400481a880b34e3c05e40098336028403e810b03e604a41248107001207a44fa81cf0a46054c9728c41115e225c99d81a503464e540c84009817a01f408584a30abe19d4069810d034a059c23b8079037a22144408883254a21ec46081cb3006271c068802d001201642f2825d29fd043605e84a30abe19d403e96dd0902061423b845f0379028612480bd0946041c23980d3021a0694ba780a0821b07cc05e856511460002050c0cd02b205a405e84a302ce01cc442887d1102220c9529319118254fc0c293b52be6487c2cd81bd01a2028425b841b0da65da4ae29577041e4cf496081bf0556148428f810d0f560fca137c023035109269d480bc843317bcad0850083e324bc57a8218808702f42e2802300860cec1a08195023e4e14113824904e207c2136c10704c316f4068425b826e06a212cc47700f908363698ff482fb025c92782bf129105b6b6f8455249d026e96181c902fa070c949407d841a01f4bf2809a82334a4cafa809902310496369975080fb3dcc2398f9f02da5c1c03e40c7a226031a03ec12500fa615a092c16d057a078409287071f3a11d40b695e71f010496c398124837306e41c740418cde01e44428883254a48cc020425780da10d204dc09b1e41093603c980d110a21f4154886d23ee16949cf409b824a026cb6e8f728137026c106c4731f3d026e09284a72eb248847ce407d824a1bd4162824d0b36083404d8f2112ba654403e424d89a2049204dc125058a0834790807d02de026c268420dac5a049204dc16d024a19bc03c888510fa4a9402087af1f4216f47cd92c92e0e3e02022c4a53269008e26c820d01360334022809b09020614011823b88ee06f2011c09b004608ea022c09b008a05b404d823b1c3a06f423a85890309011604d80d30136066c12680450476026c0c284eb1ace0344be6824f0349093602284eb0add090e0f381ce841b08ec2df84cb013608ec19384a7041a0692022c09b018a011411d42138a4a4cfc12284d7042508ee04d80bc83ab0d9c69b9684813708ec04d849105ad026e0ea85bf01350756246959b03a5026e0ea809b27a108f63a487e08477566c1644231a47a44da116d41f0203012c4da96ad2dbe04041574119886e064c08c822d0b9208ba116c437032604641889547045e03840899259249e5a5c3bb422b8cde13c4a3441e583ca590a114c4a505ee354a112c18f051d086e25381df278265141c9939e842f14c40ef884c8053129cb3980292dba4f8a106c13701a5082637a82f083cf0dd40f3420380a604a20fdc4050431072e2408184838b071406481ca81170994085957d011506760ce96b483eb172437693b50c2a1874b2a849305dd07be06281a529f6066a0f6c343319d05fe889817e83c307840924109821261320f3c66f11c221ba0f0c0bd000e37aa000c0011a81076e0009068839f000481541cb800240b20e3c001206d071600090248383000482041bd8002411a0d9c001207106a60009032834b00047dc419f8002408a0cdc001204106460009042830b000482e4181800241aa0bdc001206905de000906c82db000479a4169800238220b2c0011c15056e0008e0682b30004702414db01a549c222413da6561a3a05ec001017904e6c2c8220823b61640dd41138022001406e410f81320af437986ab2e0e36049cf93390bba0bc4a9b82770c3d041e000905a81a7000482f40d180024182066c0012079031e384804b2dbe26d415a96ad0202) (q (ReplayFast.packedGroup 6 0x6c006801f80020b1409786f52bea203cb838023056a133424980b900f6187c39298091001006e00f801b008501ee03d800080ff000402281012229010e000800d008a40fc02183de80f70af43614069800201141f3924e80ab5ab4000402db296095a00fc00d2c5a006e37a800d8002011481f800700361b2400b801f00f601a402a9903159e033c37986ef24864c2c2d581b1005a034400681e706ea01fc1684055800217d481f807d008a19bc907847712f225f491f91eb051a08e415480552bce218c11080a3037501fe20b80d280d3000403d804500d201fcaf3813880ff19bc36482a928a901a60008dbd159e01ec36480450de6490c98581b1005a03443d885f50d1e25e491f986a803f001c03f80170036013c0008069003e5c1c0d6401f8002011400f97070441007e00086c903ce2b3c00f96f680d30004034934480f7000481f8d5680370004003801700360b140978045207e01a49a296f7159e01fc03d880f001901ee00380170002006c034934500f6006c03496f7159e01fc00087b90cde4f140fb407f80020b14097903f00fa203c05e40698002007e002930a80370004b83801b000201a400f8089058a04bc022903f00fa490c9858099018e011c1a3906f052a2b3c23b82d532c60882034c01f30a25c1c000401f80020ad404482c5025e07940f18347008a0af4921930b2e0e043c0d88011000a00b40648acf019a007cb5489ad01a201fc0618291064a01a408e898501c60c5c27287b30b5a4f14c8240c380020ad404482c5025e07940f18347057a03245678045021e490c0d8930b005a033406887b1000a01fc00f89ad2d521024008866f01a60dd407583af06160a4c06180e281d719bc3d8890f12fe603a069c3ab2732242a03fc151074212ac03f40d185ba0d2c1c5825f02ae01a4b0382f311ba2614458943d060d0336000970716890326000903f06fa0a5477d40c786625482062c7f50cfa1b0a022c001008a40fc084404f809e000205ec48106a50226000985902fd006e00d8000809b08145bf4045800254b4022903f00fa0224b83804c81130004a968045207e4714057968080db44c47f08517247501160008045009f40fc12c404580020b140978089013e013c15a804500da02bc755844323ae02f2057d6e9000101b600097072315011600080450112390481f807d2e0e461c280835711961ee44428a512b6a63b47fb40458002022438498091c8254b4022806d2e0e4472036c00100da40fc03e912f226212dc28b866f06ba1402044c00100da0af49cf81c90dea2a64044409f8002011c0ec8096809f000415c81dd273d0116000903f008a44d4af89680808b0114036913300021c1c162812f207e0fac26880c70b9d011600095f1264640fc09b83de8013000417480091f8a086c9d4803a80130004011908305d201c400490b327525b5426a90af013e42d485b816f0b5a4f243d796e520ed00260008009211e40fc02740098002008c841804500fa590483b9631110a4a94004953f216900261748045001201f2022c0af216a011423d909a808b000402282e8815f000423d86cf263a5d1484d40918be234fa01dc4a727d211cc06280230122431c8419135226e5e8c01d4091894e4fa423980c50046032405796dd012102be05783b7216d032685a90fb019213343768ccc815f08ac05740c59146000425399350002461c8dc846308f601f205ec001057a082205cc001057a1bd436040af8f5e431c83b85ad02d617d467040a1a37a42dc8e497d321f9027e011805b034d02460009157211e12148ae805d02d65d0c0648feb04364352047c21b000102166238c5103fa313202dc001010a027c253805b0142085c23f806d0046023cb73844f05460742047c001010a027c253808f08fe01b401180910546003c9e440918002008c036847f010a590410b808f00b6028404f84a70121027e0008085013e016c05082c1011e590410b847f00da14c40ef802304ae1aec07e98f5029e0a3cc40818b077a02460948b6500fa042c1ca80ef0462024432d40a18002590401183ea813f00040ef939e812364fc857408f80060004298854103be128c2db972508ae63fc9c9848f0cf65afc1128212810b000423f81d300db00040ef924280d75314000405bb226000202cc00100b2008c863856b0172147403c888510fa220c95291f72466364c89a8e5f1cc244347318481226611dc0a4806b223a44dc888804b08de11b42de87030c32184c2828509093a10b499040598002008c240913308ee1c1c88e804382021342020c053058a0a84098828104ca45046724039849a0002017c023225d002600081710932008caea85572699000e036800188e6000400180bd02b6059406280d3094600240d28039004e0104017818500b2008c2e28195023e010c9bb84ad24da023c11383f9086e09fca2b4059819a1b3c2f68003017a06a40a5825323e2073c27287a7300654a40688355020d00be05e8001005d010654c80bc807301f40008481030a02f4017c1cd0189002606289850005000600081a50012054c0c24009817a00040d280d32dba03343678009043201f2004c003017a5b7406686cf094e00240c897230485000629c802f0082188402c80bd01a605940ad80030dea04dc000974f09a203e40488493057600e202cc041009f) (ReplayFast.packedGroup 6 0x5c80980bd2eb200da06cc03f01b1005e8ff801683df5b5401b412d802e128c05e812d007e03641548473244234d2096c0170946005c91080eb890200da031c03f004e025c06c806318ba0182029c053025900ae029802a811b014c075407d80a60232030c06100f9018e031807c80bf017c03e406780ce01f208dc11b00f9048e091807c823f047c03e4025804a01f2013c02700f900fe01f807c83d70f6420a41e9900607c20eac32d03a9046608c81d0838b1be40e2400f801e06ba0dec4a30379079e29c80fe81531d94054402980520742028c49300a107964178a4e802b0e5c00a41bf804606fa0f1c55307c5077e16d81d080c300fc0304063807e018a02fc03f00bd077628581d083b75c7c0e841d998623aaa0ebc3fb02d70d9c08440c181f2012c4e380c0827f03e4025813f138e0034251801b8902006a0b0c57f0b0e05ac073403982c200e201dc08f007503e623b80f883a705c421d41d1800e05b20e7cb8917de2dea092c075248a04920bec009216100060be80008137026c000400380060842080c101000106e600181b88397000c0fd41c984ae000208cc1190001071ea518000838b000c114400b80164daa0e1c0030cf107062298000829b0534000400f801e00020dfc00b0aad06f600183ee82e7000c0058172822b045400041bb84d60002032c065000106d6005864a8367000c123405d80160172060c00b018106b60058d068353000c21e41a580160f0a0cfcca300010676001850e8337000c2814199ac2a00020cbc48d0001040e0018102832b002c9bf41938016457a0c8c00b090903de07b8000830b5ca40004183adbe00020c0c1e3000105feb89800082f75b9c0004177aa7600020b6c0010016074a0b5c003091d05a6991800082cb002cb98415f800611820aec00308b1056e4da8000813302640004159a7e200020abd3c9000105560ee8000813b0274000404980920002023c0470001054e00591628297002c8ae41498016456209fc00b2fe904e60058e80826f002c83e41298016423a090c00b21a904761608000812b0254000410f80161122086c00b089d04260058450820f002c14e410580160a7a07ec00b054d03e6005914881df002c13f40eb801609f201fc03f0001039e9cf8000812f025c00040d9a49e0002069c1df0001012e025800081a3059cbea40cf8016455a066c6b72a7903265b48057175d030e87e9137237a0b9480a40bd80163faa05cc00102260374bd0809681530dc439940a78002000c0b640a580020124125924e8147000c000821103f64e7a049c345067e07aa046c00b050100b6000867b00590226392867d30cd021e317803680ff000404d9659298501ee005910c809f002c150404580b244ba01bc00b003600dc80881d7008a013cb7e8547053d013e005801b006e4044027819922662614859915b00fa0a0404692a8809f0004005801b03ae00dc80889852166011497f90f922e205748ad96b5050202345ba40458016075c01b90110036128c8ad85d90f1a4714140808d092d00de0eb801b008a44cc2e2847d000247140229133004646fc0eb801b030643e42918037032a17147758ee7252604840e1822f036210dc03d9170808b002c000803722b6006c02291bf269243e40aa8079110a013cbca91c4809f000c00d804f008b000401b8eeb1dce0414005915b011a002c01b915b03ae006c2518eeb1dce01148e2825121f2055403c88851106232c46097fd014a471a022c00b2fca456a01bc00b22b642cc01b97e5238900de001801b006e44cc02290f931f2013e25091be808b0004073801a806f075c00d85c508f9006e005801f2022456c00d9133237200dc8e297e32b6900de01b801b03ae129420e4037808a002c00d91332372007c808915b03ae64fc27d91c6803f006c89991b903ae11cc8e2801f011e00ec87c850b22e2087401b85ad238d00de8e281d7011e43e4c4b86c903cd007e0eb84a7237e007cb9190b3003644cc8dc85a10a2e11cc8e285f50125007e00d91332372168423991c503ae129c87c801f036a499401b40438dfa133200dc001004646fc00d9011264643e4021804588e6471200dd1b9009e000401191bf03ae32b48e3859f008a45c428b8eeb199e42cc04d8193067a43e40b196f50f4e0004011848d2bea05c49fd801a809f00048dc804522e2008c8df851703ae3bac77381192166333c2cf858b238d01160008eeb02f20114859809b007243e2022c023237e075cb4e888324661f148e38cad2c3a4712021c1d723725c7c859815f008645c400087632c39010e00581d72e3e42cc8dc915b032e5ad427a8281011a13ac632401f801646e477490f903ae456c89981b50b42007c808821d22e2142c01bc8b52165007e2d081b50a3a0544b1883212d7a2924995888510fa22fc3da80a7015221b410595692aee581c165841905565b142f4837880171264005400d8002000cb5697292bce26d411180d88017000481f8109003e003409b800b0e12021c26684930085002e00f803700025c1c000800d207e013c022911d231e43940059856806f0004022903f0946133426587070459007e01b8001003e40fc03e8477231a01fc219401f803e00da03dc16106ea502c09f404d970601345af406988ee447a021c001057a01a403d401b85b232d42718cb2801b)))) (q (q (ReplayFast.packedGroup 6 0x3423a918e808b002c01b96d51ace472200dc01b0032014c02c401b83b211dc02c40198136076c00b800b006243ec01c811922e5002e33f800b0032011403085f5033200fc03a8885254a012c00d801880c3006402280610362025c0ad803f00ea221495285f5003751d400d8d67241101862fa8019008a01846008079110a4a9433f94750b160282030c061003205e40b1867f0062390c08c90dc80c300640228079110a2204952892500b212042fa845d28ea01842e48037012b02bc904406189ca01c433f84d10d9204f43d3853f0c7e0a945e640458cfe04fc01f80970332048402e81b111560164094400b8016005a00cc06100320112030c0eb008b016402280d905525dfcabc4059804e047c030404581b20aa433f801f14ae2142017c017005e11f402d8044805f008c03a8883246600c42cd802f1cc6016c86380592db212940e186750f4e07140754053adaa03aa017c5b7005d011601193a9008900c609380530946133c09380532bde1ca438e833506560ce417f82fd0b6e170c4008781021200c401f809500ca14acc8e9925032e156407e81ea80630cac19a812700a657bc2e181090e3a1e042db84a3025e0ce417e83033232397c779841b03d215642aa80311886389a04ac03f004a057a029d8e9024e025460b805302a258b426684d1094a166c00b8edb1dda094c039868524690256af68095007e009c0af409588ee12040348ea680a763a409382fd012a014c78580e1000a492c04b4053b1d20cac19c82fd2bda2e0405980530162389a059c03f02be02540cc802508f10256195833906060bf4c7480310256025471395ed01632f9c05d8b6a812b0cac19c830305fa63a401895ed170100c607080e53232009a014c017003f05b4005c4a72442002a00cc0af30a9002e00c800b004a58d40d180308017002c098807d027e09941824019803200a409880310076007c09f826500fa33345da4031820a47bc01280b1027d007e01f8025012e060cb1a80492ea90066253800d00164e3c00c8023236e129c933802302920edc0be4019801619bc9c78019003e00c496481b6806312dc0b480cf006243d200fc4b7094e499c0b48191003e134c018c5230819007e2539267032219bc27592c912f254fca34801f006242da00cd38f094e499cc63801880631c0c72e40198016129c933938f09ea48842fa81311a52041468c801b0049002e00c80310016261408291ef012a0092058c26500fa2ea204ac20301da2d92018c031011311dc00d80af231900c600c84a7004a04140404019894e0774018803f004a025cb1a8d190346062c01d80f100ca00640ce4031827e099404a91bb012a00c40ee938f040603b45b1403183ba029403e808d06620ccc195803109ca03fc05784a703460914b1a81c1000a02c4032855f2bb602cc3ee4031814a02341b3836f00fa0774253808909ea487c376842927ce028c2aa803081130294046836d00fa07748dd80b1011102560ee813f094e14e40f384f504ca488403e8bb0811303b45b54087807e048c053407f86e26462034c0af006d01461b0808c80930cc407d80f502e6017a020c1af190e2dda01ec333013200fc0138123012e017c07e836103aa1a2c6804021813e02641a3401383be0744056805b0de201fc08381d3002e45cc0098469026202bc01e9581008204540aa8159000a126c010814e8083043c1c49684807b04c4234832f065a1deccad8389007a5fb4013403d865e0ccc198917303aa04c488c80ad0ac201a4272803d2d0a1d64c08403d865a0654a08402183a21bc417f840100420cec0dd811d07ea13e4362402183a21bc405683890e3e031404f819a8027041c0e981d10de2077c03f8017223245cc401813300a21c64392867b028e004c63e8c7700421cf493b835f0259004e02881df325e074437880510e4a041c0e9807f0cf6051c0ac9173015a004c01e8195021e0d7c060802701c500f638c9685131e49dca7080d5065e15842ef803d010d004e33d872d0e42074c8b9804b0026011c024803f01f2178c1a380c10c22075411b88750081014608381d303a21bc40ef807f002e44648b9805101b6035c0258047009200fc07c8b77011203cc0609685020604d469b8095198d040e17e807f03be02b4b7d96592a4a6082060c0c1021d03ce0aa81f102b102260248013000a012c378805b05fe10040a18089067e04741c283f50d8a216430f81030ef203ca044c4010092011c02586f110060e24393808925124d843bd834917b22e445e5811717a9035e0e881df0de201fc0e991190222035c5bb4111822a074c8b981d10de201fc0ef8111021e04d4b4282fd000104b663e8c71063231ba088c1d322e60ccc195832f0466158401380c12d0a0354189811081830cbc199833103a645cc0ea835f018204b41cd8ce9046a351a096ccdd046a3452060cd0b19b6099406040db83a644648b9805b1a5e31cc034811501ae344c1cb839b1a3604b468440d78286025a028c1d303be0744378807f223245cc02d84e500d2014408a810f29ae55d4b42405183a21bc40ef832f0466158406b80db00a2008492c814680d3012c01f8073110648cc03484770b2656ec8c841f189365bea096c35f021d02f61b49918802f005c809812d201a02f46f08de503e2018c1db8fc483e307c405783c083e3) (q (ReplayFast.packedGroup 6 0x744001800500621294b6a84cd0dfa39cc89f914300c600cc845400fadaa0112005c473003d001e09c8062800b000c0e8800b0006012c0e888030036001404884a7001e008c00392b702ba1f943a480aa800f000c0e8800f0076129c0118007011e0604016825500fe58b412a813f10062814008841b019100b60e8803f01b2018403b8096802304041f4400783a202444018006801f000c0e884a70122200c2e780a3000f001c02b400580960014083400780064adcaea87e6800b000c00d804b03a2001c016817b0106003c002802f002e28dc09f841b11d500160e8813f000a106c01740058d92098c0c081d100623034403881f181e30142c3809701ce004400281b306e20dbc064400f8006001c40183d507a2003c96e80e124b2078c0cb823c801f0744016800f01561a5c0274083807e025c02781bf08f901de05a892f0b02131c35881c880c300c43b28062805b001c01680031006173c11f80570e924b74a79902707aa0efc19880e10226019426d84f2805b07444018076800f0744016880300c2001c03b4061805a0744401806100ef028c252804e80c3000c0ab88a7000613d45bf8b810322106cbd1402d800613d4401802d07aa0f4403085cf0ad6055c0be88a7191a2dfc5c6837f10222e22030c003100601840c897a3083608fc5bf8c0525ba08045b44061800613d460d8c03102e3042016c003100600b42e7805780ae303c60688091809015e02b8c3f104630aa02bc80b102e30a2016c003000e055c4538b8d16fe202c5c5401b809607444018165033e0434016801b034a0f2c1b5836900ae01dc030808281230a6c00f4083800613d440185cf0282032c31f98532f4602c484240778006200c0e8804b00ae00b41b5810d079605940ab8c6b00ee00ec45340779006012c0e8801b021a0f2c016836b06d2015c030c08900c204fa02bc0570046129c007c00f009d015e001802d06d204341e5819f034a05942e78bad0146496425380e1002e18fc857912f02ce3232028c0030126018c453404b80ae2f640288bc7102a202c40b881117a62f5c5e68bd524be0dfc0254051801a200c016801b00a1015e0e8880300ae008c0514057801a200c03b8057178d01de00181d100ee2f4c2638bcd094a20a4411808280ef000c0e884a500ee2f1c413882101072f540f28bd680ef0034401805783ae00b4028c36900972d945d4805700cd008e0b084cf03521adc2c680e6801f12940b0847c801b000c00581d0800f000c011800e8007000c06080bb012a020c00180b300a201dc0d18017000e099409240078166020c20d800300a2054403b81a3002e01cc44188c1034203040e8800d000e03b40488477040e169c8c681b12382012c04e80cd2e4901de00380b300ee0304006810d010606d429440bb81d6000a059c13f0005020e0418077002d020e059800300a205440e8807100e600bc041887c81670744251855f0cd200340018051031a005c0c4818f027e001c2409135210600dc888921f041a44da050c6130309011e0088005008e646cc8c80de812342d489a80d12391020e0068003000e431c09d9135226219bcbeb80af223901460e884a3001a000c003813f00a2080c07b8985017a64641b68091014214a40418b7717520b341348bd30dda352a050c09100a2000c00681d101ee64641b68363065a02f41eb8003027e128c0dc8bc71752157c16682c717a61ac45e0409180a2000c0068203130a0242028c0a116ca014400680bb17862ddc05980c1021a2f1c1cf91108183600c0e840bb83a2128cc00800d03a2128c0038b77016604340de94f3178e028c5ea8bd9102244da028c0bb000604fc1328ba9014a014205dc00316ca04fc5bb8391178609945d480a5011a01f41b7862101d22f52059c003027e074400681ff04022f1c5e685c300362fc2050c0770123001c0274077800e007a001c003001b001c9c7816c800707840e693a700ee128c06c85b70b86072c006803f012e001c00f80030abe339c03280c7035a1e140558091009e2f3a001d3a700ee128c2db85c3007e025c06c8007003e1ae4027800717a62f440018bd50c5600da03bc5b7007e060c04b80d9094601dc358855e81372f345b28205178d0226013805e80ef5cac06397b500cd001e0b8800680c3099410a4059821605f2003c00709521332029d6d5000d011604b80252c6a01240cb814500c9000e00f800313221df43c2836b25b21d2c47a832d018e576c07e828f2d0a45cc8ba85f51a9234744058d46805b067c084401b833e05aa00cd38f0017002c00d85e500b200b4777804521f6014c01f8097036222ac00c90b480a7002c0168088808b01140cc402d80a632b401184a5014600fcb6a800d033200b202cc00b004646ec2528cad01460164b6a807680b306640259855007d011602597ed007d006e00d800b004601144018059007e025c0cc81b100c21294b6a80a300ef0034016c4a50cea05c4016986680c347048dd90b521f6167c45a40598036011427a800b027e01648dd81ef04ca18842f886d700fa05c467c405980b2014c85a4059827e008c27580590b36167c8e084a5099e1be401b807d05c5016602c8097033206c445a807680b3012c02c81ef2fd90166240803e808b006c00580450be201640a591bb216a099ca1a98d71251016602284a5195a) (ReplayFast.packedGroup 5 0x17a012c03f012e029401280ee800300c418880010066022405280ee806700fc04b8183005f13ecb95402b800600ac01f80970306002401381dd004600c400881f3081233ac09180012e565aec02783e08003009c01f856103da0002015c009004e1c5418a802b015a061c04f808701b900ae004831500461f4438b803f012e009c0ee801103e610240e383d9009e0124b5d8064804b13ec0634001807e0002011c009002a001400d8477090201a48c7401b8062018a00ac0051de9003e6138be9000a2fbc310807c8013000c005800f003600440f9840909ea080c011856b0b7a002402c801702ce00540428c4501a6069a00ac0030022008c007800908ee006c2de80150e0600c4204819109d6104c8b69187014201540c285050a12186424e40238016005c00a800b001e0044017802308ee00ac012909a8047008c09f402f802a002c007800308ee461c0158025814205fa00ac0370902003e00881f3007e009400a800f003d005600d8015005b12940214015800613d401f809701b2006c018801103e60054c3d8c5d009e2f245d486f103220b345e94015800600440f98015034e229c0278b76802b0014001802d09ea00fc04b801103e604cc0278bc916ca2f540c881ff150e104c5bb899f134206bc0a1890111de2f1400a82df17ae0f4c5e1402d807e025c06c801b006200440f9802d00060c7427a801103e610240278bc3179206442098b65013607fc05f884516ee481c849402db16a02a2012c003007e006c00881f3081200ec2de818100d6069c453804d09ea04ac5c0836d03221bc43df401b80260014008801b238601c4012803f012e01ac0d8817d000600140f980c2804b004400d802102fa00140c98023ab6a220444b887b02de13ac0454021800600148de401b8006001400884730036473c00297e50325006e00281932cb656d4860888510fa4a9400d9241259242fc05790a08037001433790c08023003400880348027002c00b401180220084075801188e644d4008981b01b100460088017094e00940488080802301ec01a80030022008c2cd9111005216f4016801700ea221443e886d23ee006c0bc913100da145c9a38ccf06461e9c84184e5002606ac8638047029900b601486f12c59008e0118029800a44da011c6f109a1008605783e88037000c8974011800610248888011005201c407e8023004205e406c82a900e6221443683e5013200fc0c1809f003655a47364023800644440088029004205e4038950e8043000c2049111002200d40148071007e060c0188e6701fa00e486380210082006e001809f007e02640138561007a4e441194011a222))) (q (ReplayFast.packedGroup 4 0x1260078182807f003c04b401780120362007c03f0013003c33f801f002e002407c806f001d008e12e8022801f003c02980ea800f001c0284005800e018a001c0050006030a023c0032f4501166b381d0808700148e1404189aa074201ec003190d00ee00181908073001c0bb4035800628da019c003034d0006000820a8063000c76e402f80022f1a016c00302a500ae26881d08053001485b402580020b4a011c001059d006600290148023074400c8028801f11dc8c68009890201a2003c03103a100060e880110012003c00084130062001a00ec01d017253a4a70401b804e046c0434001804600b401186f1001e00240008409004645cc120801b020a2f4c36780368037000c381801b2daa04d2007c001002204fc209800f00fa02bc23b9168801f008c000800f005611cc082400f8e0603aa000c00101d6003cb6a8024801f0014310801100020e440118009016e07cc052808d0ef60c441b6803317de2d9c10281ff03f2003c0e7802f172500ce00080a5011a0db4004831100220e4401180b703e62dc410281ff03f2003c5c48ba3005f16f40c380c6804b00040118703027e00240ee80248057332409f4025809e3322000c02300120004381801b2daa1da4c2f4001807e025c0c18009004e008c00881f3000200ac0c38025005e) (q (ReplayFast.packedGroup 3 0x4c0028073110623044429319003e009400086c90b3600aa00fc473001a5e5489a4005802611cc0258079110a21b40029569005900162398013001201e44408925029604e4af180050251006604f80068023016c003c003007e002400584730026004402280410126001c002801900760174a464019809200fc001804b001600240098011008a01040038073110a4c64b95802300cd00462398037026217c400980090016003401a847503b200140198b848007000c239801f0031000e0018010802b013c0174003809a00fc00a8071001a008401480032cb6034c021401580120054002404d836200fa025c2a9002d) (ReplayFast.packedGroup 2 0x13001a00040a8800302de001c7318004800f004c239800d0002000c0ba816f008e04dc2019088800700040a880070062003400b8019001611cc001803d007210e400a40078012001c00780270ac207b4002c0070032003c004800d009200440138561015a006c05380892c160072000c04b009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39606 : (runProg 6 (evenMask 217) (s39606,get4 s39606 0) p39606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h34 h36 h38 h44 h72 h82 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s39606 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3260,(R (R Z7009 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z790,(R (R Z4034 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1592 91),(R (R Z4848 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2590 u82 82) u98 98),Z6138,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩⟩,⟨⟨(R Z296 u72 72),Z3375,Z7194,(R Z296 u72 72)⟩,⟨(R Z1038 u82 82),(R Z4320 u22 22),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z5116,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨Z2755,(R (R Z6468 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u91 Z557 91),Z3589,Z7384,(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4592,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),Z5412,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2901,Z6664,Z2901,Z2901⟩⟩,⟨⟨Z700,Z3816,Z7772,Z700⟩,⟨Z1477,(R (R Z4759 u8 8) u72 72),Z1477,Z1477⟩,⟨Z2412,Z5816,Z2412,Z2412⟩,⟨(R Z3101 u108 108),(R (R Z6849 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3279,(R (R Z7046 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z819,Z4100,Z819,Z819⟩,⟨Z1629,(R (R Z4883 u8 8) u72 72),Z1629,Z1629⟩,⟨Z2647,Z6202,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z408 1),Z3433,Z7264,(R u1 Z408 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z4366 u22 22),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5174,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2800,Z6570,Z2800,Z2800⟩⟩,⟨⟨Z603,Z3632,Z7460,Z603⟩,⟨(R u27 Z1363 27),Z4648,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2290 37),(R Z5461 u22 22),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2936 121),(R (R Z6724 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z716,Z3859,(R (R Z7798 u44 44) u108 108),Z716⟩,⟨Z1513,(R (R Z4780 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2439,Z5969,Z2439,Z2439⟩,⟨(R u121 Z3149 121),(R (R Z6868 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3300,Z7114,(R u65 Z116 65)⟩,⟨Z936,Z4162,Z936,Z936⟩,⟨Z1649,Z4904,Z1649,Z1649⟩,⟨(R u36 Z2663 36),(R (R Z6267 u44 44) u108 108),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z478,Z3472,Z7291,Z478⟩,⟨(R u119 Z1194 119),Z4448,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u36 Z2017 36),Z5199,(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨(R u119 (R Z2855 u103 103) 119),(R (R Z6601 u44 44) u108 108),(R u119 (R Z2855 u103 103) 119),(R u119 (R Z2855 u103 103) 119)⟩⟩,⟨⟨(R Z643 u5 5),Z3692,Z7483,(R Z643 u5 5)⟩,⟨(R u91 Z1390 91),Z4696,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,(R Z5494 u22 22),Z2342,Z2342⟩,⟨(R u57 Z2953 57),Z6753,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z737,Z3883,(R (R Z7824 u44 44) u108 108),Z737⟩,⟨Z1536,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1536,Z1536⟩,⟨Z2471,Z6008,Z2471,Z2471⟩,⟨Z3186,Z6908,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3316,(R (R Z7157 u44 44) u108 108),(R (R Z189 u72 72) u100 100)⟩,⟨(R u18 Z992 18),Z4242,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u36 Z1773 36),(R Z5073 u22 22),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2696 u100 100),(R (R Z6323 u44 44) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z508,Z3525,Z7349,Z508⟩,⟨Z1238,Z4506,Z1238,Z1238⟩,⟨(R u121 Z2109 121),(R Z5318 u22 22),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2884 u55 55),(R (R Z6634 u44 44) u108 108),(R Z2884 u55 55),(R Z2884 u55 55)⟩⟩,⟨⟨Z679,Z3752,Z7674,Z679⟩,⟨(R u91 Z1422 91),(R (R Z4734 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2377,Z5675,Z2377,Z2377⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6782,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z766,(R (R Z3998 u8 8) u72 72),Z766,Z766⟩,⟨Z1552,(R (R Z4824 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u121 Z2532 121),(R (R Z6074 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3205,(R (R Z6939 u44 44) u108 108),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3267,Z7013,(R u65 Z21 65)⟩,⟨(R Z799 u8 8),(R (R Z4042 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,(R (R Z4855 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2594,(R (R Z6143 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨Z317,Z3382,Z7199,Z317⟩,⟨(R u21 Z1057 21),(R Z4336 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1880 37),Z5136,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6477,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z566,Z3596,Z7394,Z566⟩,⟨(R u18 Z1321 18),Z4604,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2214,(R Z5434 u22 22),Z2214,Z2214⟩,⟨Z2905,Z6675,Z2905,Z2905⟩⟩,⟨⟨Z704,Z3827,(R (R Z7777 u44 44) u108 108),Z704⟩,⟨(R Z1495 u85 85),(R (R Z4765 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2420,Z5863,Z2420,Z2420⟩,⟨(R u57 Z3106 57),Z6853,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3283,Z7060,(R u65 Z66 65)⟩,⟨Z826,Z4122,Z826,Z826⟩,⟨Z1634,(R (R Z4887 u8 8) u72 72),Z1634,Z1634⟩,⟨Z2651,Z6210,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z424 1),Z3439,Z7268,(R u1 Z424 1)⟩,⟨Z1148,Z4388,Z1148,Z1148⟩,⟨(R u101 Z1939 101),Z5179,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2804,(R (R Z6575 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R Z613 u108 108),Z3639,Z7464,(R Z613 u108 108)⟩,⟨(R u27 Z1377 27),Z4660,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),(R Z5475 u22 22),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2941 121),Z6728,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z720,Z3863,Z7804,Z720⟩,⟨(R Z1522 u22 22),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2449,Z5985,Z2449,Z2449⟩,⟨Z3168,Z6873,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3304,Z7139,(R u65 Z126 65)⟩,⟨(R u91 Z964 91),Z4178,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,(R Z4965 u22 22),Z1653,Z1653⟩,⟨(R u36 Z2667 36),Z6272,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z485 u2 2),Z3491,Z7301,(R Z485 u2 2)⟩,⟨Z1208,Z4468,Z1208,Z1208⟩,⟨(R (R Z2058 u100 100) u103 103),(R Z5214 u22 22),(R (R Z2058 u100 100) u103 103),(R (R Z2058 u100 100) u103 103)⟩,⟨Z2859,Z6605,Z2859,Z2859⟩⟩,⟨⟨Z666,Z3708,(R (R Z7653 u44 44) u108 108),Z666⟩,⟨Z1394,Z4712,Z1394,Z1394⟩,⟨(R Z2351 u38 38),(R Z5498 u22 22),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2973 121),Z6758,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z752,(R (R Z3974 u8 8) u72 72),(R (R Z7831 u44 44) u108 108),Z752⟩,⟨Z1540,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1540,Z1540⟩,⟨Z2481,Z6026,Z2481,Z2481⟩,⟨Z3193,Z6913,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3322,Z7167,(R (R Z193 u72 72) u100 100)⟩,⟨(R u18 Z1005 18),Z4252,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1811,Z5085,Z1811,Z1811⟩,⟨Z2700,Z6333,Z2700,Z2700⟩⟩,⟨⟨Z512,Z3547,(R (R Z7370 u44 44) u108 108),Z512⟩,⟨(R Z1248 u72 72),Z4526,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u34 Z2134 34),(R Z5325 u22 22),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u119 Z2889 119),(R (R Z6639 u44 44) u108 108),(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨Z683,Z3760,(R (R Z7698 u44 44) u108 108),Z683⟩,⟨(R u91 Z1426 91),(R (R Z4740 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2381,Z5723,Z2381,Z2381⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6788,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z772,(R (R Z4006 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1559 27),(R (R Z4831 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u18 Z2548 18),Z6080,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3209,Z6974,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3271,(R (R Z7018 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z804,Z4052,Z804,Z804⟩,⟨Z1618,(R (R Z4869 u8 8) u72 72),Z1618,Z1618⟩,⟨(R u119 Z2621 119),Z6150,(R u119 Z2621 119),(R u119 Z2621 119)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3388,Z7232,(R (R Z324 u5 5) u8 8)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R Z4348 u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1891 101),Z5144,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,Z6498,Z2784,Z2784⟩⟩,⟨⟨(R Z588 u44 44),Z3603,(R (R Z7437 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1345,Z4614,Z1345,Z1345⟩,⟨(R Z2221 u108 108),(R Z5443 u22 22),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2923 57),Z6690,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z708,Z3833,Z7784,Z708⟩,⟨Z1500,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1500,Z1500⟩,⟨(R Z2429 u103 103),Z5874,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u57 Z3123 57),Z6858,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3292,Z7074,(R u1 Z90 1)⟩,⟨(R u65 Z872 65),Z4134,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1641,(R (R Z4892 u8 8) u72 72),Z1641,Z1641⟩,⟨(R u36 Z2655 36),Z6230,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z443 65),Z3446,(R (R Z7273 u44 44) u108 108),(R u65 Z443 65)⟩,⟨(R u21 Z1160 21),Z4408,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1959 37),Z5184,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u119 Z2836 119),Z6581,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R Z617 u108 108),Z3661,(R (R Z7469 u44 44) u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1381 91),Z4668,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),(R Z5480 u22 22),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2945 121),Z6739,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z724,Z3873,Z7812,Z724⟩,⟨Z1527,(R (R Z4790 u8 8) u72 72),Z1527,Z1527⟩,⟨(R Z2458 u44 44),Z5996,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3173,Z6878,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z139,Z3308,Z7147,Z139⟩,⟨(R u91 Z973 91),(R Z4194 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,Z5022,Z1657,Z1657⟩,⟨Z2680,Z6282,Z2680,Z2680⟩⟩,⟨⟨Z499,Z3510,Z7334,Z499⟩,⟨(R (R Z1224 u8 8) u22 22),Z4480,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),(R Z5221 u22 22),(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,⟨Z2873,Z6610,Z2873,Z2873⟩⟩,⟨⟨Z671,Z3722,Z7661,Z671⟩,⟨(R u27 Z1398 27),Z4720,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2359,(R Z5506 u22 22),Z2359,Z2359⟩,⟨(R u121 Z2977 121),Z6770,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,(R (R Z3982 u8 8) u72 72),Z7850,Z757⟩,⟨Z1544,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1544,Z1544⟩,⟨(R Z2486 u108 108),Z6042,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3197,Z6923,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z247,Z3337,Z7177,Z247⟩,⟨Z1022,Z4280,Z1022,Z1022⟩,⟨(R Z1815 u100 100),(R Z5091 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6346,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z534,Z3566,Z7374,Z534⟩,⟨(R Z1252 u72 72),Z4538,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2162,Z5354,Z2162,Z2162⟩,⟨(R u119 Z2893 119),(R (R Z6649 u44 44) u108 108),(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨Z687,Z3784,(R (R Z7714 u44 44) u108 108),Z687⟩,⟨(R u91 Z1430 91),(R (R Z4748 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,Z5747,Z2392,Z2392⟩,⟨Z3074,Z6821,Z3074,Z3074⟩⟩,⟨⟨Z776,(R (R Z4018 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1570 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z6090,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨Z3234,Z6986,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3275,Z7023,(R u65 Z29 65)⟩,⟨Z810,Z4072,Z810,Z810⟩,⟨Z1623,(R (R Z4874 u8 8) u72 72),Z1623,Z1623⟩,⟨Z2630,Z6170,Z2630,Z2630⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3417,Z7257,(R (R Z349 u72 72) u103 103)⟩,⟨Z1137,(R Z4358 u22 22),Z1137,Z1137⟩,⟨(R u101 Z1899 101),Z5163,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2796,Z6510,Z2796,Z2796⟩⟩,⟨⟨Z592,Z3615,Z7441,Z592⟩,⟨(R Z1355 u82 82),Z4628,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2281 37),(R Z5452 u22 22),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2932 121),Z6716,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z712,Z3840,Z7791,Z712⟩,⟨Z1506,(R (R Z4775 u8 8) u72 72),Z1506,Z1506⟩,⟨(R Z2434 u103 103),Z5958,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3138 121),(R (R Z6863 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3296,Z7081,(R u1 Z101 1)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),Z4146,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨Z1645,(R (R Z4900 u8 8) u72 72),Z1645,Z1645⟩,⟨(R u36 Z2659 36),Z6262,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z469,Z3460,Z7279,Z469⟩,⟨Z1182,Z4428,Z1182,Z1182⟩,⟨(R u37 Z1971 37),Z5190,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u119 Z2845 119),Z6588,(R u119 Z2845 119),(R u119 Z2845 119)⟩⟩,⟨⟨Z630,Z3668,Z7474,Z630⟩,⟨(R u91 Z1385 91),Z4680,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R Z5488 u22 22),Z2329,Z2329⟩,⟨(R u57 Z2949 57),Z6743,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z731,Z3879,(R (R Z7819 u44 44) u108 108),Z731⟩,⟨Z1531,(R (R Z4795 u8 8) u72 72),Z1531,Z1531⟩,⟨Z2464,(R (R Z6002 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3178,(R (R Z6894 u44 44) u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3312,(R (R Z7152 u44 44) u108 108),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z982 91),Z4220,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5066,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2688,Z6313,Z2688,Z2688⟩⟩,⟨⟨Z504,Z3519,Z7338,Z504⟩,⟨Z1229,Z4498,Z1229,Z1229⟩,⟨(R u121 Z2096 121),Z5282,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2878,(R (R Z6629 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z675,Z3746,(R (R Z7668 u44 44) u108 108),Z675⟩,⟨(R u27 Z1402 27),Z4728,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,Z5623,Z2371,Z2371⟩,⟨(R u121 Z2981 121),Z6774,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z761,(R (R (R Z3990 u8 8) u22 22) u72 72),Z761,Z761⟩,⟨Z1548,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1548,Z1548⟩,⟨(R u121 Z2516 121),Z6060,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3201,Z6927,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3352,Z7182,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1034,Z4304,Z1034,Z1034⟩,⟨(R u36 Z1824 36),(R Z5098 u22 22),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u101 Z2734 101),Z6461,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3574,(R (R Z7379 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4546,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u98 98),Z5404,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2897,Z6656,Z2897,Z2897⟩⟩,⟨⟨Z691,Z3810,Z7720,Z691⟩,⟨(R u21 Z1461 21),(R (R Z4754 u8 8) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2406,Z5803,Z2406,Z2406⟩,⟨Z3089,(R (R Z6832 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z783,(R (R Z4026 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1585 91),(R (R Z4844 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2568,Z6126,Z2568,Z2568⟩,⟨(R u119 Z3246 119),Z7003,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3264,Z7010,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z793,(R (R Z4036 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1596 91),(R (R Z4850 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2591 u82 82) u98 98),Z6139,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩⟩,⟨⟨(R Z297 u72 72),Z3376,(R (R Z7195 u44 44) u108 108),(R Z297 u72 72)⟩,⟨(R Z1039 u82 82),(R Z4322 u22 22),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u36 Z1837 36),Z5131,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2758,Z6469,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z558 91),Z3591,Z7385,(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4594,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),(R Z5425 u22 22),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2902,Z6670,Z2902,Z2902⟩⟩,⟨⟨Z701,Z3817,Z7773,Z701⟩,⟨Z1483,(R (R Z4761 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2414,Z5853,Z2414,Z2414⟩,⟨(R Z3102 u108 108),Z6850,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3280,Z7049,(R u65 Z34 65)⟩,⟨Z822,Z4104,Z822,Z822⟩,⟨Z1630,(R (R Z4884 u8 8) u72 72),Z1630,Z1630⟩,⟨Z2648,Z6204,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z411 1),Z3434,(R (R Z7265 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R Z1145 u85 85),(R Z4368 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1933 101),Z5175,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2801,Z6572,Z2801,Z2801⟩⟩,⟨⟨Z605,Z3633,(R (R Z7461 u44 44) u108 108),Z605⟩,⟨(R u27 Z1365 27),Z4652,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2291 37),(R Z5462 u22 22),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2937 121),Z6725,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z717,Z3860,(R (R Z7799 u44 44) u108 108),Z717⟩,⟨Z1516,(R (R Z4781 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2443,Z5970,Z2443,Z2443⟩,⟨(R u121 Z3150 121),Z6869,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3301,(R (R Z7121 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z4164,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,Z4910,Z1650,Z1650⟩,⟨(R u36 Z2664 36),(R (R Z6268 u44 44) u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z480 u2 2),Z3475,Z7296,(R Z480 u2 2)⟩,⟨(R Z1195 u85 85),Z4452,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u36 Z2028 36),(R Z5210 u22 22),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u119 (R Z2856 u103 103) 119),(R (R Z6602 u44 44) u108 108),(R u119 (R Z2856 u103 103) 119),(R u119 (R Z2856 u103 103) 119)⟩⟩,⟨⟨Z647,Z3694,Z7485,Z647⟩,⟨(R u91 Z1391 91),Z4700,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,(R Z5495 u22 22),Z2345,Z2345⟩,⟨(R u57 Z2954 57),Z6755,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z739,Z3884,(R (R Z7826 u44 44) u108 108),Z739⟩,⟨Z1537,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1537,Z1537⟩,⟨Z2475,Z6014,Z2475,Z2475⟩,⟨Z3187,Z6909,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3317,Z7159,(R (R Z190 u72 72) u100 100)⟩,⟨(R u18 Z1000 18),Z4244,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u36 Z1774 36),Z5076,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2697 u100 100),(R (R Z6324 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z509,Z3539,Z7362,Z509⟩,⟨Z1240,Z4512,Z1240,Z1240⟩,⟨Z2112,(R Z5320 u22 22),Z2112,Z2112⟩,⟨(R u119 Z2886 119),(R (R Z6636 u44 44) u108 108),(R u119 Z2886 119),(R u119 Z2886 119)⟩⟩,⟨⟨Z680,Z3754,Z7675,Z680⟩,⟨(R u91 Z1423 91),(R (R Z4735 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2378,Z5677,Z2378,Z2378⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6785,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z768,(R (R Z4000 u8 8) u72 72),Z768,Z768⟩,⟨Z1553,(R (R Z4826 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2537,(R (R Z6075 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3206,Z6940,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3268,Z7015,(R u65 Z22 65)⟩,⟨(R Z801 u8 8),(R (R Z4044 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1608,(R (R Z4856 u8 8) u72 72),Z1608,Z1608⟩,⟨(R Z2616 u55 55),(R (R Z6144 u44 44) u108 108),(R Z2616 u55 55),(R Z2616 u55 55)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3384,Z7201,(R (R Z321 u5 5) u8 8)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R Z4338 u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z1885 37),Z5137,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6478,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z576,Z3598,Z7426,Z576⟩,⟨(R u18 Z1324 18),Z4608,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R Z2217 u108 108),(R Z5437 u22 22),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2911,Z6678,Z2911,Z2911⟩⟩,⟨⟨Z705,Z3828,(R (R Z7778 u44 44) u108 108),Z705⟩,⟨Z1496,(R (R Z4766 u8 8) u72 72),Z1496,Z1496⟩,⟨Z2421,Z5869,Z2421,Z2421⟩,⟨(R u57 Z3110 57),Z6855,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3284,(R (R Z7061 u44 44) u108 108),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z827 u72 72),Z4124,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1635,(R (R Z4888 u8 8) u72 72),Z1635,Z1635⟩,⟨Z2652,Z6217,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z434 65),Z3441,Z7269,(R u65 Z434 65)⟩,⟨(R u21 Z1149 21),Z4396,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1940 101),Z5180,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2805,(R (R Z6576 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨(R Z614 u108 108),Z3641,Z7465,(R Z614 u108 108)⟩,⟨(R u91 Z1378 91),Z4662,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),(R Z5477 u22 22),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2942 121),Z6732,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z721,Z3864,Z7805,Z721⟩,⟨(R Z1524 u22 22),(R (R Z4785 u8 8) u72 72),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2450,Z5986,Z2450,Z2450⟩,⟨Z3169,Z6874,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3305,Z7140,(R u65 Z127 65)⟩,⟨(R u91 Z967 91),Z4180,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,Z4980,Z1654,Z1654⟩,⟨Z2675,Z6276,Z2675,Z2675⟩⟩,⟨⟨Z488,Z3495,Z7303,Z488⟩,⟨Z1210,Z4470,Z1210,Z1210⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),(R Z5215 u22 22),(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨Z2870,Z6606,Z2870,Z2870⟩⟩,⟨⟨Z668,Z3716,Z7655,Z668⟩,⟨(R u27 Z1395 27),Z4714,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),(R Z5500 u22 22),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2974 121),Z6759,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z753,(R (R Z3976 u8 8) u72 72),Z7833,Z753⟩,⟨Z1541,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1541,Z1541⟩,⟨(R Z2482 u108 108),Z6030,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3194,Z6917,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3325,Z7169,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1008,(R Z4254 u22 22),Z1008,Z1008⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5088 u22 22),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u37 Z2706 37),Z6334,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3550,Z7371,(R u27 Z518 27)⟩,⟨Z1249,Z4528,Z1249,Z1249⟩,⟨(R u34 Z2135 34),Z5334,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u119 Z2890 119),(R (R Z6640 u44 44) u108 108),(R u119 Z2890 119),(R u119 Z2890 119)⟩⟩,⟨⟨Z684,Z3762,(R (R Z7705 u44 44) u108 108),Z684⟩,⟨(R u91 Z1427 91),(R (R Z4742 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,Z5724,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6789,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z773,(R (R Z4008 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1560 27),(R (R Z4832 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z6082,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨Z3210,(R (R Z6975 u44 44) u108 108),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3272,(R (R Z7019 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z806,Z4054,Z806,Z806⟩,⟨Z1620,(R (R Z4870 u8 8) u72 72),Z1620,Z1620⟩,⟨Z2623,Z6154,Z2623,Z2623⟩⟩,⟨⟨(R Z326 u5 5),Z3390,(R (R Z7241 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z4352 u22 22),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z1892 101),Z5145,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,(R (R Z6505 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨(R Z589 u44 44),Z3604,Z7438,(R Z589 u44 44)⟩,⟨Z1349,Z4616,Z1349,Z1349⟩,⟨Z2222,(R Z5445 u22 22),Z2222,Z2222⟩,⟨(R u57 Z2929 57),Z6698,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z709,Z3835,Z7786,Z709⟩,⟨Z1501,(R (R Z4771 u8 8) u72 72),Z1501,Z1501⟩,⟨(R Z2430 u103 103),Z5918,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3132 121),Z6859,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3293,(R (R Z7075 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R (R Z878 u82 82) u85 85),Z4136,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1642,(R (R Z4893 u8 8) u72 72),Z1642,Z1642⟩,⟨Z2656,Z6245,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z450 65),Z3447,(R (R Z7274 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R Z1173 u55 55),Z4412,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u37 Z1960 37),Z5187,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2837 119),Z6582,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z618,Z3663,(R (R Z7470 u44 44) u108 108),Z618⟩,⟨(R u91 Z1382 91),Z4670,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),(R Z5481 u22 22),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2946,Z6740,Z2946,Z2946⟩⟩,⟨⟨Z726,Z3874,Z7814,Z726⟩,⟨Z1528,(R (R Z4792 u8 8) u72 72),Z1528,Z1528⟩,⟨(R Z2460 u44 44),Z5998,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3174,Z6880,Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z141,Z3309,Z7148,Z141⟩,⟨(R u91 Z977 91),Z4204,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,Z5062,Z1658,Z1658⟩,⟨Z2682,Z6290,Z2682,Z2682⟩⟩,⟨⟨Z501,Z3512,Z7335,Z501⟩,⟨(R (R Z1225 u8 8) u22 22),Z4486,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u57 Z2067 57),Z5247,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2874,Z6611,Z2874,Z2874⟩⟩,⟨⟨Z672,Z3742,Z7662,Z672⟩,⟨(R u27 Z1399 27),Z4722,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,(R Z5507 u22 22),Z2361,Z2361⟩,⟨(R u121 Z2978 121),Z6771,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z758,(R (R Z3984 u8 8) u72 72),Z758,Z758⟩,⟨Z1545,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1545,Z1545⟩,⟨(R Z2487 u108 108),Z6044,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3198,Z6924,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3339,Z7179,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1025,Z4288,Z1025,Z1025⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z5093 u22 22),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6348,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3568,Z7376,(R u91 Z541 91)⟩,⟨(R Z1253 u72 72),Z4540,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5367,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u119 Z2894 119),(R (R Z6650 u44 44) u108 108),(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨Z688,Z3787,(R (R Z7715 u44 44) u108 108),Z688⟩,⟨Z1447,(R (R Z4751 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2401,Z5748,Z2401,Z2401⟩,⟨(R Z3075 u44 44),(R (R Z6822 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z777,(R (R Z4020 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1571 27),(R (R Z4840 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u34 Z2558 34),Z6098,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨(R Z3236 u55 55),Z6988,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3276,Z7031,(R u65 Z30 65)⟩,⟨Z813,Z4080,Z813,Z813⟩,⟨Z1626,(R (R Z4875 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u119 Z2632 119),Z6176,(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3420,(R (R Z7258 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1141,(R Z4360 u22 22),Z1141,Z1141⟩,⟨(R u101 Z1901 101),Z5165,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,Z6512,Z2797,Z2797⟩⟩,⟨⟨Z593,Z3616,Z7453,Z593⟩,⟨Z1356,Z4632,Z1356,Z1356⟩,⟨(R u37 Z2284 37),(R Z5455 u22 22),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2933 121),Z6720,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z713,Z3841,Z7793,Z713⟩,⟨Z1507,(R (R Z4776 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2435,Z5962,Z2435,Z2435⟩,⟨(R u121 Z3142 121),(R (R Z6864 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3297,Z7110,(R u1 Z103 1)⟩,⟨(R u18 (R (R Z907 u2 2) u17 17) 18),Z4154,(R u18 (R (R Z907 u2 2) u17 17) 18),(R u18 (R (R Z907 u2 2) u17 17) 18)⟩,⟨Z1646,(R (R Z4901 u8 8) u72 72),Z1646,Z1646⟩,⟨Z2660,Z6264,Z2660,Z2660⟩⟩,⟨⟨Z471,Z3463,Z7280,Z471⟩,⟨(R u119 Z1183 119),Z4436,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u37 Z1973 37),Z5191,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u119 Z2847 119),Z6590,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨(R Z639 u5 5),Z3670,Z7475,(R Z639 u5 5)⟩,⟨(R u91 Z1387 91),Z4684,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2335,(R Z5491 u22 22),Z2335,Z2335⟩,⟨(R u57 Z2950 57),Z6744,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z732,Z3880,(R (R Z7820 u44 44) u108 108),Z732⟩,⟨Z1533,(R (R Z4796 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2465,(R (R Z6004 u44 44) u108 108),Z2465,Z2465⟩,⟨Z3179,Z6901,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z175,Z3313,(R (R Z7153 u44 44) u108 108),Z175⟩,⟨Z985,Z4228,Z985,Z985⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5067,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2691,Z6318,Z2691,Z2691⟩⟩,⟨⟨Z505,Z3521,Z7339,Z505⟩,⟨Z1232,Z4500,Z1232,Z1232⟩,⟨(R u121 Z2100 121),(R Z5314 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2879,(R (R Z6630 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨Z676,Z3747,(R (R Z7669 u44 44) u108 108),Z676⟩,⟨(R u27 Z1403 27),Z4730,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2373,Z5641,Z2373,Z2373⟩,⟨(R u121 Z2982 121),Z6775,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z763,(R (R (R Z3992 u8 8) u22 22) u72 72),Z763,Z763⟩,⟨Z1549,(R (R Z4814 u8 8) u72 72),Z1549,Z1549⟩,⟨(R u121 Z2523 121),Z6066,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3202,Z6928,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z290,Z3353,Z7184,Z290⟩,⟨Z1035,Z4308,Z1035,Z1035⟩,⟨(R u36 Z1828 36),(R Z5099 u22 22),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z6462,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨(R u91 Z550 91),Z3575,(R (R Z7380 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4548,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5405,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2898,Z6657,Z2898,Z2898⟩⟩,⟨⟨Z694,Z3811,(R (R Z7769 u44 44) u108 108),Z694⟩,⟨(R u21 Z1467 21),(R (R Z4755 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2407,Z5804,Z2407,Z2407⟩,⟨Z3096,Z6833,Z3096,Z3096⟩⟩,⟨⟨Z784,(R (R Z4028 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1586 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,Z6134,Z2578,Z2578⟩,⟨Z3247,Z7005,Z3247,Z3247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3265,Z7011,(R u65 Z19 65)⟩,⟨Z796,(R (R Z4038 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1597 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z6141 u44 44) u108 108),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩⟩,⟨⟨Z298,Z3378,Z7196,Z298⟩,⟨Z1040,(R Z4326 u22 22),Z1040,Z1040⟩,⟨(R (R u36 Z1843 36) u44 44),Z5132,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2764,Z6470,Z2764,Z2764⟩⟩,⟨⟨Z560,Z3593,Z7387,Z560⟩,⟨Z1307,Z4596,Z1307,Z1307⟩,⟨Z2207,(R Z5431 u22 22),Z2207,Z2207⟩,⟨Z2903,Z6672,Z2903,Z2903⟩⟩,⟨⟨Z702,Z3823,Z7775,Z702⟩,⟨Z1489,(R (R Z4762 u8 8) u72 72),Z1489,Z1489⟩,⟨Z2415,Z5854,Z2415,Z2415⟩,⟨(R Z3103 u108 108),Z6851,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3281,Z7052,(R u65 Z62 65)⟩,⟨(R Z824 u72 72),Z4108,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1631,(R (R Z4885 u8 8) u72 72),Z1631,Z1631⟩,⟨Z2649,(R (R Z6205 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z415 1),Z3436,Z7266,(R u1 Z415 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4372,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1934 101),Z5176,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2802,(R (R Z6573 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z608,Z3635,Z7462,Z608⟩,⟨(R u27 Z1368 27),Z4656,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2304 101),(R Z5473 u22 22),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2939 121),Z6726,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z718,Z3861,(R (R Z7800 u44 44) u108 108),Z718⟩,⟨Z1519,(R (R Z4782 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2444,Z5981,Z2444,Z2444⟩,⟨Z3155,Z6870,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3302,Z7124,(R u65 Z118 65)⟩,⟨(R u27 Z945 27),Z4168,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,Z4912,Z1651,Z1651⟩,⟨Z2665,Z6269,Z2665,Z2665⟩⟩,⟨⟨(R Z481 u2 2),Z3488,Z7299,(R Z481 u2 2)⟩,⟨Z1201,Z4456,Z1201,Z1201⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5211 u22 22),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u119 (R Z2857 u103 103) 119),(R (R Z6603 u44 44) u108 108),(R u119 (R Z2857 u103 103) 119),(R u119 (R Z2857 u103 103) 119)⟩⟩,⟨⟨Z648,Z3696,Z7487,Z648⟩,⟨(R u91 Z1392 91),Z4704,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,(R Z5496 u22 22),Z2348,Z2348⟩,⟨(R u57 Z2955 57),Z6756,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z749,Z3886,(R (R Z7827 u44 44) u108 108),Z749⟩,⟨Z1538,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1538,Z1538⟩,⟨Z2476,Z6016,Z2476,Z2476⟩,⟨Z3188,(R (R Z6910 u44 44) u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3319,Z7162,(R Z191 u100 100)⟩,⟨(R u18 Z1001 18),Z4246,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u36 Z1775 36),Z5079,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R Z2698 u100 100),Z6325,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z510,Z3545,(R (R Z7363 u44 44) u108 108),Z510⟩,⟨Z1242,Z4520,Z1242,Z1242⟩,⟨Z2117,(R Z5321 u22 22),Z2117,Z2117⟩,⟨(R u119 Z2887 119),(R (R Z6637 u44 44) u108 108),(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨Z681,Z3756,Z7678,Z681⟩,⟨(R u91 Z1424 91),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2379,Z5696,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6786 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z770,(R (R Z4002 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1554 27),(R (R Z4827 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R (R Z6076 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3207,Z6942,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3269,(R (R Z7016 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z802 u8 8),(R (R Z4046 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1609,(R (R Z4857 u8 8) u72 72),Z1609,Z1609⟩,⟨Z2618,Z6146,Z2618,Z2618⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3385,Z7229,(R (R Z322 u5 5) u8 8)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R Z4342 u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5139,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6482,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z577,Z3599,(R (R Z7427 u44 44) u108 108),Z577⟩,⟨(R u18 Z1325 18),Z4610,(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R Z2219 u108 108),(R Z5441 u22 22),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2915 57),Z6686,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z706,Z3829,(R (R Z7779 u44 44) u108 108),Z706⟩,⟨(R Z1498 u85 85),(R (R Z4767 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2424,Z5870,Z2424,Z2424⟩,⟨(R u57 Z3112 57),(R (R Z6856 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z88,Z3289,Z7067,Z88⟩,⟨(R Z828 u72 72),(R Z4130 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1636,(R (R Z4890 u8 8) u72 72),Z1636,Z1636⟩,⟨(R u36 Z2653 36),Z6218,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u65 Z437 65),Z3443,Z7271,(R u65 Z437 65)⟩,⟨(R u21 Z1151 21),Z4400,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1941 101),Z5181,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u119 Z2833 119),Z6577,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z615 u108 108),Z3642,Z7467,(R Z615 u108 108)⟩,⟨(R u91 Z1379 91),Z4664,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),(R Z5478 u22 22),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2943 121),Z6733,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z722,Z3866,Z7807,Z722⟩,⟨(R Z1525 u22 22),(R (R Z4787 u8 8) u72 72),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2451,Z5993,Z2451,Z2451⟩,⟨Z3170,Z6875,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3306,(R (R Z7145 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u91 Z970 91),Z4182,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1655,Z5003,Z1655,Z1655⟩,⟨Z2677,Z6277,Z2677,Z2677⟩⟩,⟨⟨Z497,Z3496,Z7304,Z497⟩,⟨Z1219,Z4472,Z1219,Z1219⟩,⟨(R (R (R Z2060 u72 72) u100 100) u103 103),(R Z5216 u22 22),(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R (R Z2060 u72 72) u100 100) u103 103)⟩,⟨Z2871,Z6608,Z2871,Z2871⟩⟩,⟨⟨Z669,Z3718,Z7656,Z669⟩,⟨(R u27 Z1396 27),Z4716,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),(R Z5504 u22 22),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2975 121),Z6760,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z754,(R (R Z3978 u8 8) u72 72),Z7839,Z754⟩,⟨Z1542,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1542,Z1542⟩,⟨(R Z2483 u108 108),Z6038,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3195,Z6920,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3326,Z7171,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1014,(R Z4256 u22 22),Z1014,Z1014⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5089 u22 22),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u37 Z2708 37),Z6338,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3563,Z7372,(R u27 Z522 27)⟩,⟨(R Z1250 u72 72),Z4532,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2140 u44 44),Z5337,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u119 Z2891 119),(R (R Z6642 u44 44) u108 108),(R u119 Z2891 119),(R u119 Z2891 119)⟩⟩,⟨⟨Z685,Z3763,(R (R Z7712 u44 44) u108 108),Z685⟩,⟨(R u91 Z1428 91),(R (R Z4744 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,Z5740,Z2388,Z2388⟩,⟨Z3052,Z6790,Z3052,Z3052⟩⟩,⟨⟨Z774,(R (R Z4014 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1565 27),(R (R Z4834 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u34 Z2553 34),Z6084,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3211,Z6976,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3273,(R (R Z7021 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z807,(R Z4062 u22 22),Z807,Z807⟩,⟨Z1621,(R (R Z4871 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u119 Z2626 119),Z6158,(R u119 Z2626 119),(R u119 Z2626 119)⟩⟩,⟨⟨Z343,Z3412,Z7242,Z343⟩,⟨Z1135,(R Z4354 u22 22),Z1135,Z1135⟩,⟨(R u101 Z1893 101),Z5159,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2792,(R (R Z6506 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R Z590 u44 44),Z3613,Z7439,(R Z590 u44 44)⟩,⟨Z1352,Z4620,Z1352,Z1352⟩,⟨Z2276,(R Z5448 u22 22),Z2276,Z2276⟩,⟨(R u121 Z2930 121),Z6706,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z710,Z3837,Z7787,Z710⟩,⟨Z1503,(R (R Z4772 u8 8) u72 72),Z1503,Z1503⟩,⟨(R Z2432 u103 103),(R (R Z5926 u44 44) u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3136 121),Z6860,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3294,Z7078,(R u1 Z99 1)⟩,⟨(R u18 Z898 18),Z4140,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1643,(R (R Z4898 u8 8) u72 72),Z1643,Z1643⟩,⟨(R u36 Z2657 36),Z6252,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z455,Z3449,(R (R Z7275 u44 44) u108 108),Z455⟩,⟨Z1180,Z4416,Z1180,Z1180⟩,⟨(R u37 Z1962 37),Z5188,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 Z2839 119),Z6585,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z621,Z3665,(R (R Z7471 u44 44) u108 108),Z621⟩,⟨(R u91 Z1383 91),Z4672,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),(R Z5482 u22 22),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2947 57),(R (R Z6741 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z728,Z3875,Z7816,Z728⟩,⟨Z1529,(R (R Z4793 u8 8) u72 72),Z1529,Z1529⟩,⟨(R Z2461 u44 44),Z6000,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3175,Z6892,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3310,Z7149,(R u36 Z151 36)⟩,⟨(R u91 Z979 91),Z4206,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5064,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2684,Z6292,Z2684,Z2684⟩⟩,⟨⟨Z502,Z3515,(R (R Z7336 u44 44) u108 108),Z502⟩,⟨(R (R Z1227 u8 8) u22 22),Z4488,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2086 u33 33),Z5264,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2875,Z6614,Z2875,Z2875⟩⟩,⟨⟨Z673,Z3743,Z7663,Z673⟩,⟨(R u27 Z1400 27),Z4724,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,(R Z5508 u22 22),Z2367,Z2367⟩,⟨(R u121 Z2979 121),(R (R Z6772 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z759,(R (R Z3986 u8 8) u72 72),Z759,Z759⟩,⟨Z1546,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1546,Z1546⟩,⟨(R u57 Z2490 57),Z6054,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3199,(R (R Z6925 u44 44) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3341,Z7180,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1032,Z4292,Z1032,Z1032⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z5095 u22 22),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u119 (R u101 Z2729 101) 119),Z6457,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨(R u91 Z544 91),Z3570,(R (R Z7377 u44 44) u108 108),(R u91 Z544 91)⟩,⟨Z1254,Z4542,Z1254,Z1254⟩,⟨(R (R Z2165 u98 98) u108 108),Z5384,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u119 Z2895 119),(R (R Z6652 u44 44) u108 108),(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨Z689,Z3789,(R (R Z7717 u44 44) u108 108),Z689⟩,⟨(R u21 Z1455 21),(R (R Z4752 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2403,Z5750,Z2403,Z2403⟩,⟨(R Z3076 u44 44),Z6825,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z780,(R (R Z4022 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1580 91),(R (R Z4842 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z6110,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨(R u119 Z3239 119),Z7001,(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3277,Z7033,(R u65 Z31 65)⟩,⟨Z815,Z4088,Z815,Z815⟩,⟨Z1627,(R (R Z4876 u8 8) u72 72),Z1627,Z1627⟩,⟨(R u119 Z2639 119),Z6197,(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨(R Z352 u103 103),Z3425,Z7259,(R Z352 u103 103)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4362 u22 22),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1902 101),Z5171,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2798,Z6518,Z2798,Z2798⟩⟩,⟨⟨Z596,Z3619,(R (R Z7454 u44 44) u108 108),Z596⟩,⟨(R Z1357 u82 82),Z4636,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u37 Z2285 37),(R Z5458 u22 22),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2934 121),Z6722,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z714,Z3854,Z7795,Z714⟩,⟨Z1510,(R (R Z4777 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2437,Z5965,Z2437,Z2437⟩,⟨(R u121 Z3143 121),(R (R Z6865 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3298,(R (R Z7111 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),Z4156,(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨Z1647,(R (R Z4902 u8 8) u72 72),Z1647,Z1647⟩,⟨(R u36 Z2661 36),(R (R Z6265 u44 44) u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z472,Z3469,Z7283,Z472⟩,⟨(R u119 Z1184 119),Z4440,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2011,Z5192,Z2011,Z2011⟩,⟨(R u119 Z2850 119),Z6597,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R Z640 u5 5),Z3689,Z7476,(R Z640 u5 5)⟩,⟨(R u91 Z1388 91),Z4688,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R Z5492 u22 22),Z2339,Z2339⟩,⟨(R u57 Z2951 57),Z6745,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z733,Z3881,(R (R Z7822 u44 44) u108 108),Z733⟩,⟨Z1534,(R (R Z4797 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2469,Z6005,Z2469,Z2469⟩,⟨Z3180,Z6902,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z181,Z3314,(R (R Z7154 u44 44) u108 108),Z181⟩,⟨Z989,Z4238,Z989,Z989⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z5071,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R Z2694 u100 100),(R (R Z6321 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z506,Z3522,(R (R Z7346 u44 44) u108 108),Z506⟩,⟨Z1234,Z4502,Z1234,Z1234⟩,⟨(R u121 Z2102 121),(R Z5315 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2880 u55 55),(R (R Z6632 u44 44) u108 108),(R Z2880 u55 55),(R Z2880 u55 55)⟩⟩,⟨⟨Z677,Z3749,(R (R Z7670 u44 44) u108 108),Z677⟩,⟨(R u27 Z1404 27),Z4732,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z5672,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6776,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z764,(R (R Z3994 u8 8) u72 72),Z764,Z764⟩,⟨Z1550,(R (R Z4815 u8 8) u72 72),Z1550,Z1550⟩,⟨(R u121 Z2525 121),Z6070,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3203,Z6935,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3372,Z7190,(R Z294 u72 72)⟩,⟨(R Z1036 u82 82),(R Z4314 u22 22),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z5100 u22 22),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u119 (R u101 Z2740 101) 119),(R (R Z6465 u44 44) u108 108),(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨(R u91 Z554 91),Z3578,(R (R Z7382 u44 44) u108 108),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4550,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z5408,Z2170,Z2170⟩,⟨Z2899,Z6658,Z2899,Z2899⟩⟩,⟨⟨Z698,Z3813,Z7770,Z698⟩,⟨Z1470,(R (R Z4756 u8 8) u72 72),Z1470,Z1470⟩,⟨Z2409,Z5812,Z2409,Z2409⟩,⟨(R Z3099 u108 108),Z6835,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z787,(R (R Z4030 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1590 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u98 98),Z6136,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u119 Z3251 119),Z7006,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3266,Z7012,(R u65 Z20 65)⟩,⟨(R Z798 u8 8),(R (R Z4040 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1598 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z6142 u44 44) u108 108),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩⟩,⟨⟨Z300,Z3380,Z7198,Z300⟩,⟨(R Z1041 u82 82),(R Z4334 u22 22),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1879 37),Z5135,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2774 u38 38),Z6472,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z565,Z3595,Z7388,Z565⟩,⟨(R u18 Z1318 18),Z4600,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2211,(R Z5432 u22 22),Z2211,Z2211⟩,⟨Z2904,Z6674,Z2904,Z2904⟩⟩,⟨⟨Z703,Z3826,(R (R Z7776 u44 44) u108 108),Z703⟩,⟨(R Z1494 u85 85),(R (R Z4764 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2418,Z5857,Z2418,Z2418⟩,⟨Z3105,Z6852,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3282,Z7056,(R u65 Z63 65)⟩,⟨(R Z825 u72 72),Z4112,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1632,(R (R Z4886 u8 8) u72 72),Z1632,Z1632⟩,⟨(R u36 Z2650 36),(R (R Z6206 u44 44) u108 108),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u1 Z417 1),Z3437,Z7267,(R u1 Z417 1)⟩,⟨(R Z1147 u82 82),Z4380,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1935 101),Z5177,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2803,(R (R Z6574 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨Z612,Z3637,Z7463,Z612⟩,⟨(R u27 Z1369 27),Z4658,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2307 101),(R Z5474 u22 22),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2940 121),Z6727,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z719,Z3862,(R (R Z7802 u44 44) u108 108),Z719⟩,⟨(R Z1521 u22 22),(R (R Z4783 u8 8) u72 72),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2445,Z5982,Z2445,Z2445⟩,⟨Z3158,Z6871,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3303,(R (R Z7138 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u27 Z954 27),Z4176,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1652,Z4928,Z1652,Z1652⟩,⟨(R u36 Z2666 36),Z6270,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z484 u2 2),Z3489,(R (R Z7300 u44 44) u108 108),(R Z484 u2 2)⟩,⟨Z1206,Z4460,Z1206,Z1206⟩,⟨Z2051,(R Z5213 u22 22),Z2051,Z2051⟩,⟨(R u119 (R Z2858 u103 103) 119),(R (R Z6604 u44 44) u108 108),(R u119 (R Z2858 u103 103) 119),(R u119 (R Z2858 u103 103) 119)⟩⟩,⟨⟨Z665,Z3701,(R (R Z7636 u44 44) u108 108),Z665⟩,⟨(R u91 Z1393 91),Z4710,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),(R Z5497 u22 22),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2956 57),(R (R Z6757 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z751,Z3891,(R (R Z7829 u44 44) u108 108),Z751⟩,⟨Z1539,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1539,Z1539⟩,⟨Z2477,Z6018,Z2477,Z2477⟩,⟨Z3192,Z6911,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3321,Z7163,(R (R Z192 u72 72) u100 100)⟩,⟨(R u18 Z1002 18),Z4250,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R Z1791 u33 33),Z5083,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2699 u100 100),Z6328,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z511,Z3546,Z7366,Z511⟩,⟨Z1245,Z4524,Z1245,Z1245⟩,⟨(R u34 Z2122 34),(R Z5322 u22 22),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u119 Z2888 119),(R (R Z6638 u44 44) u108 108),(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨Z682,Z3757,Z7682,Z682⟩,⟨(R u91 Z1425 91),(R (R Z4738 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,Z5721,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6787,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z771,(R (R Z4004 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1558 27),(R (R Z4829 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2547 34),Z6078,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3208,Z6945,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3270,(R (R Z7017 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R Z803 u8 8),(R (R Z4048 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1614,(R (R Z4858 u8 8) u72 72),Z1614,Z1614⟩,⟨(R Z2619 u55 55),Z6148,(R Z2619 u55 55),(R Z2619 u55 55)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3386,(R (R Z7231 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4344 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1890 101),Z5141,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6497,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z587 u44 44),Z3602,Z7430,(R Z587 u44 44)⟩,⟨Z1330,Z4612,Z1330,Z1330⟩,⟨(R Z2220 u108 108),(R Z5442 u22 22),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2917 57),Z6688,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z707,Z3830,(R (R Z7781 u44 44) u108 108),Z707⟩,⟨(R Z1499 u85 85),(R (R Z4768 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,Z5871,Z2427,Z2427⟩,⟨(R u57 Z3118 57),Z6857,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3291,Z7071,(R u1 Z89 1)⟩,⟨(R Z829 u72 72),(R Z4132 u22 22),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1640,(R (R Z4891 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2654,Z6219,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z441 65),Z3445,(R (R Z7272 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1154,Z4404,Z1154,Z1154⟩,⟨(R Z1957 u98 98),Z5182,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u119 Z2834 119),Z6578,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R Z616 u108 108),Z3658,(R (R Z7468 u44 44) u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1380 91),Z4666,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),(R Z5479 u22 22),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2944 121),Z6737,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z723,Z3868,Z7808,Z723⟩,⟨(R Z1526 u22 22),(R (R Z4788 u8 8) u72 72),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2455,Z5994,Z2455,Z2455⟩,⟨Z3172,Z6877,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3307,Z7146,(R u65 Z130 65)⟩,⟨(R u91 Z971 91),Z4184,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,Z5008,Z1656,Z1656⟩,⟨Z2678,Z6278,Z2678,Z2678⟩⟩,⟨⟨Z498,Z3508,Z7332,Z498⟩,⟨(R (R Z1222 u8 8) u22 22),Z4478,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2061 u72 72) u103 103),(R Z5218 u22 22),(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2872,Z6609,Z2872,Z2872⟩⟩,⟨⟨Z670,Z3719,(R (R Z7660 u44 44) u108 108),Z670⟩,⟨(R u27 Z1397 27),Z4718,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2355 u38 38),(R Z5505 u22 22),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2976 121),Z6768,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z755,(R (R Z3980 u8 8) u72 72),Z7841,Z755⟩,⟨Z1543,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1543,Z1543⟩,⟨(R Z2484 u108 108),Z6040,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3196,Z6921,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3327,Z7173,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1021,Z4272,Z1021,Z1021⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5090 u22 22),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6340,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3564,Z7373,(R u27 Z531 27)⟩,⟨(R Z1251 u72 72),Z4536,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2150,Z5352,Z2150,Z2150⟩,⟨(R u119 Z2892 119),(R (R Z6644 u44 44) u108 108),(R u119 Z2892 119),(R u119 Z2892 119)⟩⟩,⟨⟨Z686,Z3773,(R (R Z7713 u44 44) u108 108),Z686⟩,⟨(R u91 Z1429 91),(R (R Z4745 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,Z5741,Z2389,Z2389⟩,⟨(R Z3073 u44 44),Z6792,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z775,(R (R Z4016 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1566 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u18 Z2554 18),Z6086,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨(R Z3233 u55 55),(R (R Z6985 u44 44) u108 108),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3274,Z7022,(R u65 Z28 65)⟩,⟨Z809,Z4068,Z809,Z809⟩,⟨Z1622,(R (R Z4872 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u119 Z2627 119),Z6166,(R u119 Z2627 119),(R u119 Z2627 119)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3415,Z7244,(R (R Z348 u72 72) u103 103)⟩,⟨Z1136,(R Z4356 u22 22),Z1136,Z1136⟩,⟨(R u101 Z1898 101),Z5162,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2794,(R (R Z6508 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R Z591 u44 44),Z3614,Z7440,(R Z591 u44 44)⟩,⟨(R Z1354 u82 82),Z4624,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u37 Z2278 37),(R Z5451 u22 22),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2931 121),Z6715,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z711,Z3839,Z7788,Z711⟩,⟨Z1504,(R (R Z4773 u8 8) u72 72),Z1504,Z1504⟩,⟨(R Z2433 u103 103),Z5954,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3137 121),Z6862,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3295,Z7079,(R u1 Z100 1)⟩,⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),Z4142,(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨Z1644,(R (R Z4899 u8 8) u72 72),Z1644,Z1644⟩,⟨Z2658,Z6257,Z2658,Z2658⟩⟩,⟨⟨Z459,Z3456,(R (R Z7277 u44 44) u108 108),Z459⟩,⟨(R u119 Z1181 119),Z4424,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u37 Z1969 37),Z5189,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u119 Z2841 119),Z6586,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z624,Z3666,(R (R Z7473 u44 44) u108 108),Z624⟩,⟨(R u91 Z1384 91),Z4676,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,(R Z5487 u22 22),Z2325,Z2325⟩,⟨(R u57 Z2948 57),Z6742,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z729,Z3876,(R (R Z7818 u44 44) u108 108),Z729⟩,⟨Z1530,(R (R Z4794 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2463,(R (R Z6001 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3177,Z6893,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3311,Z7151,(R u36 Z161 36)⟩,⟨(R u91 Z980 91),Z4210,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5065,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2686,Z6305,Z2686,Z2686⟩⟩,⟨⟨Z503,Z3517,Z7337,Z503⟩,⟨Z1228,Z4492,Z1228,Z1228⟩,⟨(R u121 Z2093 121),Z5265,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2877,Z6618,Z2877,Z2877⟩⟩,⟨⟨Z674,Z3745,(R (R Z7667 u44 44) u108 108),Z674⟩,⟨(R u27 Z1401 27),Z4726,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z5599,Z2368,Z2368⟩,⟨(R u121 Z2980 121),Z6773,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,(R (R Z3988 u8 8) u72 72),Z760,Z760⟩,⟨Z1547,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1547,Z1547⟩,⟨(R (R Z2511 u17 17) u33 33),Z6058,(R (R Z2511 u17 17) u33 33),(R (R Z2511 u17 17) u33 33)⟩,⟨Z3200,Z6926,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3351,(R (R Z7181 u44 44) u108 108),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1033,Z4300,Z1033,Z1033⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z5096 u22 22),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u101 Z2732 101),Z6458,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3572,(R (R Z7378 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4544,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5403,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2896,Z6654,Z2896,Z2896⟩⟩,⟨⟨Z690,Z3792,Z7719,Z690⟩,⟨(R u21 Z1456 21),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2404,Z5800,Z2404,Z2404⟩,⟨(R Z3077 u44 44),Z6830,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z781,(R (R Z4024 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1584 91),(R (R Z4843 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z6122,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨(R u119 Z3245 119),(R (R Z7002 u44 44) u108 108),(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3278,Z7045,(R u65 Z32 65)⟩,⟨Z816,Z4096,Z816,Z816⟩,⟨Z1628,(R (R Z4882 u8 8) u72 72),Z1628,Z1628⟩,⟨Z2644,Z6198,Z2644,Z2644⟩⟩,⟨⟨Z406,Z3432,Z7261,Z406⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4364 u22 22),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1903 101),Z5172,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2799,Z6569,Z2799,Z2799⟩⟩,⟨⟨Z602,Z3620,Z7458,Z602⟩,⟨(R Z1358 u82 82),Z4640,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u37 Z2287 37),(R Z5460 u22 22),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2935 121),Z6723,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z715,Z3858,(R (R Z7797 u44 44) u108 108),Z715⟩,⟨Z1512,(R (R Z4778 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2438,Z5966,Z2438,Z2438⟩,⟨(R u121 Z3144 121),(R (R Z6866 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3299,Z7113,(R u65 Z115 65)⟩,⟨(R (R u18 (R Z909 u2 2) 18) u22 22),Z4160,(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R u18 (R Z909 u2 2) 18) u22 22)⟩,⟨Z1648,(R (R Z4903 u8 8) u72 72),Z1648,Z1648⟩,⟨Z2662,(R (R Z6266 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z475,Z3470,Z7289,Z475⟩,⟨(R u119 Z1193 119),Z4444,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u36 Z2016 36),Z5196,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u119 (R Z2853 u103 103) 119),Z6598,(R u119 (R Z2853 u103 103) 119),(R u119 (R Z2853 u103 103) 119)⟩⟩,⟨⟨(R Z642 u5 5),Z3690,Z7478,(R Z642 u5 5)⟩,⟨(R u91 Z1389 91),Z4692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,(R Z5493 u22 22),Z2341,Z2341⟩,⟨(R u57 Z2952 57),Z6747,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z734,Z3882,(R (R Z7823 u44 44) u108 108),Z734⟩,⟨Z1535,(R (R Z4798 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2470,Z6006,Z2470,Z2470⟩,⟨Z3181,Z6906,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3315,(R (R Z7155 u44 44) u108 108),(R Z188 u72 72)⟩,⟨(R u18 Z990 18),Z4240,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1765,Z5072,Z1765,Z1765⟩,⟨Z2695,(R (R Z6322 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z507,Z3524,Z7347,Z507⟩,⟨Z1236,Z4504,Z1236,Z1236⟩,⟨(R u121 Z2106 121),(R Z5316 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2881 u55 55),(R (R Z6633 u44 44) u108 108),(R Z2881 u55 55),(R Z2881 u55 55)⟩⟩,⟨⟨Z678,Z3750,(R (R Z7672 u44 44) u108 108),Z678⟩,⟨(R u91 Z1421 91),(R (R Z4733 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,Z5674,Z2376,Z2376⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6778,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z765,(R (R Z3996 u8 8) u72 72),Z765,Z765⟩,⟨Z1551,(R (R Z4822 u8 8) u72 72),Z1551,Z1551⟩,⟨(R u121 Z2529 121),(R (R Z6073 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3204,Z6938,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3373,Z7191,(R Z295 u72 72)⟩,⟨(R Z1037 u82 82),(R Z4316 u22 22),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z5101 u22 22),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨Z2753,(R (R Z6466 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z555 91),Z3579,Z7383,(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4552,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2188,Z5409,Z2188,Z2188⟩,⟨Z2900,Z6659,Z2900,Z2900⟩⟩,⟨⟨Z699,Z3814,Z7771,Z699⟩,⟨Z1476,(R (R Z4757 u8 8) u72 72),Z1476,Z1476⟩,⟨Z2411,Z5813,Z2411,Z2411⟩,⟨Z3100,Z6848,Z3100,Z3100⟩⟩,⟨⟨Z789,(R (R Z4032 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1591 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2589 u82 82),Z6137,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R u119 Z3257 119),Z7008,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39606 ok39606)
