import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s44031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816747) (lf 122058407919676) (lf 57349)) (node (lf 2886000675) (lf 3539313) (lf 2886000675) (lf 2886000675)) (node (lf 12819325087) (lf 136348770959472) (lf 12819325087) (lf 12819325087)) (node (lf 8657838175) (lf 954873085050912832) (lf 8657838175) (lf 8657838175))) (node (node (lf 11342651529) (lf 70927023841393) (lf 9445777885523826507802) (lf 11342651529)) (node (lf 58827831877675) (lf 878304192388087836) (lf 58827831877675) (lf 58827831877675)) (node (lf 876623) (lf 8486511163792654336024) (lf 876623) (lf 876623)) (node (lf 1892455) (lf 1117018059967430756) (lf 1892455) (lf 1892455))) (node (node (lf 14429708439) (lf 3277083) (lf 1071977664975962180) (lf 14429708439)) (node (lf 134702591025317) (lf 837764098019508268) (lf 134702591025317) (lf 134702591025317)) (node (lf 8043744303020015894674) (lf 9298113862040845713436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727060930605) (lf 98416626008090) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 52229017165839) (lf 3162439) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 107215269527616) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 900825490133614636) (lf 14698569883) (lf 14698569883)) (node (lf 2007251) (lf 84671925010446) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597573) (lf 114852675792889672658419772) (lf 127556637229126) (lf 1597573)) (node (lf 125905424130211) (lf 3375485) (lf 125905424130211) (lf 125905424130211)) (node (lf 17248559295) (lf 7822131139562495524888) (lf 17248559295) (lf 17248559295)) (node (lf 141302345490653) (lf 9372062987713613070400) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 81605370723245044522893318) (lf 70926620958785) (lf 8191345248612301635616) (lf 81605370723245044522893318)) (node (lf 15906349229) (lf 1116978478823964700) (lf 15906349229) (lf 15906349229)) (node (lf 1925315) (lf 8264852999531353325596) (lf 1925315) (lf 1925315)) (node (lf 9076843046387410583718) (lf 16577151002) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 101165338640520) (lf 3260709) (lf 8191345275000580702288) (lf 101165338640520)) (node (lf 2023609) (lf 109964250431534) (lf 2023609) (lf 2023609)) (node (lf 16376365269) (lf 9372062967922403770396) (lf 16376365269) (lf 16376365269)) (node (lf 1957999) (lf 135804584968260) (lf 1957999) (lf 1957999))) (node (node (lf 122606218076311) (lf 3293521) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311901) (lf 136352864755832) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218715) (lf 1144008871808729132) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566565) (lf 10335109146) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 303109) (lf 139104664527069) (lf 129757271130206) (lf 303109)) (node (lf 3154452519) (lf 878287699444989976) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 9297933715856727310360) (lf 1630403) (lf 1630403)) (node (lf 7181492323) (lf 125357748256868) (lf 7181492323) (lf 7181492323))) (node (node (lf 188435) (lf 1157564759124410560) (lf 8781650068370359042084) (lf 188435)) (node (lf 12819226767) (lf 109964250300446) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 8412490002516081475612) (lf 5302181903) (lf 5302181903)) (node (lf 13282196226605860028456) (lf 2023492) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 102815008776339) (lf 3440943) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 1026927929504596020) (lf 4362543129) (lf 4362543129)) (node (lf 8120885333) (lf 900825489865179176) (lf 8120885333) (lf 8120885333)) (node (lf 140203773452495) (lf 1112519965414375528) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 35736342749209) (lf 3342685) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 1026938375871692886) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701911) (lf 8264979113515059462196) (lf 69825498701911) (lf 69825498701911)) (node (lf 991351) (lf 114359947362336) (lf 991351) (lf 991351)))) (node (node (node (lf 13355786375) (lf 141304358985967) (lf 1071934784022282254) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 1026927927625547800) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7896134315035445444742) (lf 1008916277895102488) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930162274341) (lf 9150593983432754987092) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10182981046451145162756) (lf 3260681) (lf 1153024867290349628) (lf 10182981046451145162756)) (node (lf 105564794618024) (lf 878307491728326696) (lf 105564794618024) (lf 105564794618024)) (node (lf 184724396580942) (lf 9297996768450533867548) (lf 184724396580942) (lf 184724396580942)) (node (lf 1925227) (lf 15570108467) (lf 1925227) (lf 1925227))) (node (node (lf 6241624093) (lf 3506491) (lf 6241624093) (lf 6241624093)) (node (lf 34638710399019) (lf 1035935129162006586) (lf 34638710399019) (lf 34638710399019)) (node (lf 6376104027) (lf 8486529186987256873000) (lf 6376104027) (lf 6376104027)) (node (lf 62129722695761) (lf 6936669400828223897608) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 123705863954585) (lf 3539303) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 1144037459983581280) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 1008905280094470196) (lf 140202833862815) (lf 140202833862815)) (node (lf 136905641238713) (lf 130852890460196) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 90119) (lf 16846119099) (lf 140750105870396) (lf 90119)) (node (lf 15235063971) (lf 3473779) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 1135043458626453624) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329633) (lf 1144024269400817728) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 7379454317793297612932) (lf 70927023808577) (lf 891800691847757856) (lf 7379454317793297612932)) (node (lf 90068884532267570048622602) (lf 109964250284060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 876635) (lf 9371954879332323426328) (lf 876635) (lf 876635)) (node (lf 61029942616103) (lf 1144050653250650224) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 18143619768329) (lf 3359007) (lf 1071984262045827140) (lf 18143619768329)) (node (lf 1098981675520925874) (lf 109964250415148) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241820741) (lf 1008892085954936860) (lf 6241820741) (lf 6241820741)) (node (lf 13429788193594314407980) (lf 98417297096740) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 86440483642843358226989070) (lf 3293511) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723839311931) (lf 1144019867797536832) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 1008916279237279788) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056419) (lf 103363622961166) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597575) (lf 141304224768237) (lf 120960238452816) (lf 1597575)) (node (lf 99517145063557) (lf 3539325) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559201) (lf 6641584554839210524696) (lf 12953559201) (lf 12953559201)) (node (lf 141302345474257) (lf 1117009269243183188) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7600842271574514024582) (lf 116061638510494949099438144) (lf 9445732852826087604256) (lf 7600842271574514024582)) (node (lf 25841409253391) (lf 1144021518205829148) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634058124478226382986) (lf 7084306414808068325404) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129454243941) (lf 16577200160) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 17044376608787) (lf 3408169) (lf 8781650092559614853200) (lf 17044376608787)) (node (lf 1564839) (lf 1035935128356700206) (lf 1564839) (lf 1564839)) (node (lf 6376054855) (lf 8264925058224903012382) (lf 6376054855) (lf 6376054855)) (node (lf 62129856897071) (lf 135805524607044) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 122606218043535) (lf 3178841) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570745373) (lf 139651400097918) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218701) (lf 8486367060699206123566) (lf 139103322218701) (lf 139103322218701)) (node (lf 7852564533) (lf 114359544709146) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11006967941) (lf 9445872513900345131228) (lf 130857453863016) (lf 11006967941)) (node (lf 15503532199) (lf 878296495538143256) (lf 15503532199) (lf 15503532199)) (node (lf 1459212463387459588) (lf 900818891721572376) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15772475619) (lf 1117019164847833190) (lf 15772475619) (lf 15772475619))) (node (node (lf 10403111059) (lf 1157563659344150720) (lf 1153024867290284074) (lf 10403111059)) (node (lf 131404458745999) (lf 1008893187278503966) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448519) (lf 6862999529118679597084) (lf 14027448519) (lf 14027448519)) (node (lf 136904835915977) (lf 16577511494) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 8043618171440365453450) (lf 3391797) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639513) (lf 1135014320561684532) (lf 8120639513) (lf 8120639513)) (node (lf 8120885273) (lf 1035937876733116456) (lf 8120885273) (lf 8120885273)) (node (lf 1144045712696983726) (lf 90169080578056) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 53330676293661) (lf 3277151) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472877) (lf 1135024766928781398) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825364418591) (lf 8265006135112823734324) (lf 69825364418591) (lf 69825364418591)) (node (lf 2040055) (lf 129753110380576) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13355901063) (lf 141304358756543) (lf 8191345238716696985614) (lf 13355901063)) (node (lf 15637749927) (lf 1116976279800709144) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035271) (lf 1135017067461705752) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307766132963) (lf 9150621006130030886998) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10182981059645553180676) (lf 3211535) (lf 990900775847247940) (lf 10182981059645553180676)) (node (lf 417811) (lf 963877533915988008) (lf 417811) (lf 417811)) (node (lf 184725470445649) (lf 8412580074508629049372) (lf 184725470445649) (lf 184725470445649)) (node (lf 8255299691) (lf 15838576691) (lf 8255299691) (lf 8255299691))) (node (node (lf 121508719730843) (lf 3375425) (lf 121508719730843) (lf 121508719730843)) (node (lf 94902964506261946789871642) (lf 1135014320964337722) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6376087635) (lf 9150620980841263448104) (lf 6376087635) (lf 6376087635)) (node (lf 13577380161132323242088) (lf 7674584199774221926408) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805813401) (lf 3244397) (lf 10805813401) (lf 10805813401)) (node (lf 8523358271) (lf 125353654616164) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 8265006138411358617658) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153058410315284664) (lf 13288128554) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 286739) (lf 70926889607261) (lf 14898937924) (lf 286739)) (node (lf 29140078370853) (lf 3375481) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779568160) (lf 5829873772398985314328) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 70925010313297) (lf 1008911877164236864) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 352267) (lf 70926889590897) (lf 1044923081460056096) (lf 352267)) (node (lf 33538124898341) (lf 963877533110681628) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794253) (lf 1143997876692451352) (lf 1794253) (lf 1794253)) (node (lf 128108608643271) (lf 12013600776) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 204809) (lf 3211553) (lf 8707800060372300988486) (lf 204809)) (node (lf 466983) (lf 1026927928967725100) (lf 466983) (lf 466983)) (node (lf 696389) (lf 1026906484464451612) (lf 696389) (lf 696389)) (node (lf 139104127590573) (lf 103366106054716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88521357615255) (lf 3244363) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064438813) (lf 123158725222496) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767837) (lf 8412724198492798189612) (lf 53332555767837) (lf 53332555767837)) (node (lf 1859763) (lf 120955809267726) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335443) (lf 139105067180221) (lf 130855843250256) (lf 1335443)) (node (lf 125906229436549) (lf 3441023) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559289) (lf 9150341748868272947224) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942032) (lf 1144031966519083094) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1319055) (lf 141304358969569) (lf 936838887815807012) (lf 1319055)) (node (lf 61026049810447) (lf 810734803673841694) (lf 61026049810447) (lf 61026049810447)) (node (lf 129757137731789) (lf 8486258964412544385052) (lf 129757137731789) (lf 129757137731789)) (node (lf 62129454243881) (lf 417834) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 85231410240267290920763402) (lf 3162411) (lf 8707863122861712195676) (lf 85231410240267290920763402)) (node (lf 2023575) (lf 1144021519413788718) (lf 2023575) (lf 2023575)) (node (lf 118211661586583) (lf 109961766895646) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438291503) (lf 936857586157355078) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191210140627843104918) (lf 3342681) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187741) (lf 1026937276360065108) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053717661) (lf 1144024268192858158) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712114389) (lf 129752707727386) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2617319431) (lf 9335178535360133824700) (lf 140753461313646) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 878307490654584856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504854511682) (lf 900825488791437336) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 59930162520133) (lf 139651399532656) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 5704458259) (lf 3260675) (lf 130849266237482) (lf 5704458259)) (node (lf 1433773) (lf 107212987826206) (lf 1433773) (lf 1433773)) (node (lf 14966972615) (lf 8264952078723155656732) (lf 14966972615) (lf 14966972615)) (node (lf 136904835899561) (lf 16577593424) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 33537319477275) (lf 3359031) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 109963646165050) (lf 16711622837) (lf 16711622837)) (node (lf 8120967193) (lf 7896161319033439420456) (lf 8120967193) (lf 8120967193)) (node (lf 9372022478413690945710) (lf 108860778528776) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10625756967207516225564) (lf 3162467) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971869) (lf 1035951072684589152) (lf 139100905971869) (lf 139100905971869)) (node (lf 105785658228184424395685918) (lf 1008916279774150708) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2039929) (lf 103365099356196) (lf 2039929) (lf 2039929)))) (node (node (node (lf 22541666164743) (lf 140203773386943) (lf 8781713106670514438158) (lf 22541666164743)) (node (lf 101716168319113) (lf 711654512359882780) (lf 101716168319113) (lf 101716168319113)) (node (lf 127557309112518) (lf 954846691403137048) (lf 127557309112518) (lf 127557309112518)) (node (lf 130307766132901) (lf 1117015860944175200) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5838725143) (lf 3178773) (lf 999913472794427460) (lf 5838725143)) (node (lf 1466515) (lf 1035935127954047016) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 1008916278163537948) (lf 5839167571) (lf 5839167571)) (node (lf 15906726115) (lf 15973376110) (lf 15906726115) (lf 15906726115))) (node (node (lf 990895282853224602) (lf 3522881) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 138001528627387) (lf 954870336271843392) (lf 138001528627387) (lf 138001528627387)) (node (lf 104576584825608357357961242) (lf 900818893063749676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974965) (lf 990866690986770440) (lf 974965) (lf 974965))) (node (node (lf 123708011454621) (lf 3285391) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 1135032459752079460) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 1035937877941076026) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8523849851) (lf 15570108458) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1106053) (lf 70926889492541) (lf 17180917828) (lf 1106053)) (node (lf 55528894341157) (lf 3473785) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664705568800) (lf 8264843990133075312664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6510223393) (lf 1116998268758130752) (lf 6510223393) (lf 6510223393))) (node (node (lf 9961448981879698046982) (lf 70926889525313) (lf 8117504229121800667168) (lf 9961448981879698046982)) (node (lf 11068532865973856059428) (lf 1026927927893983260) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1794255) (lf 7084261378811794538524) (lf 1794255) (lf 1794255)) (node (lf 131407143526599) (lf 1152996279988445192) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 101715631349897) (lf 3391779) (lf 8781650087062056714310) (lf 101715631349897)) (node (lf 1515699) (lf 1135014320024813612) (lf 1515699) (lf 1515699)) (node (lf 14765695186) (lf 1116978477548830748) (lf 14765695186) (lf 14765695186)) (node (lf 1067481769849749676) (lf 135802974158916) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 122606352326807) (lf 3178833) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977629) (lf 126457260105830) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839366271999406669852) (lf 9298167914032467279916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389599349) (lf 130851414065166) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1089541) (lf 141304224719037) (lf 129757136912476) (lf 1089541)) (node (lf 8412526037914533249156) (lf 107213926793227) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 7822194189957278826520) (lf 565315) (lf 565315)) (node (lf 1153045214564843680) (lf 1117015866312949856) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1712265) (lf 141304224751809) (lf 1071946878650187812) (lf 1712265)) (node (lf 11142328850567594852390) (lf 878304192522305566) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449747535) (lf 6862963500321660567580) (lf 7449747535) (lf 7449747535)) (node (lf 66527500738601) (lf 16577429564) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 85232590957989897410068490) (lf 3326251) (lf 8781713150650979549278) (lf 85232590957989897410068490)) (node (lf 3825639465) (lf 954870335466537012) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 900814494748737576) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 110621361578709332299202606) (lf 1062970465587003443) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1318945) (lf 3195229) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 1135023667417153620) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811278492) (lf 9150620984139798331438) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980549813) (lf 10737762336) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4764852231) (lf 70927023726655) (lf 9445579720543152078862) (lf 4764852231)) (node (lf 57728185999397) (lf 963877532842246168) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 864774698855563288) (lf 118210990497927) (lf 118210990497927)) (node (lf 59930430971941) (lf 9150548947436481200212) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5704687641) (lf 3383707) (lf 990895278289092668) (lf 5704687641)) (node (lf 12953428137) (lf 878296496611885096) (lf 12953428137) (lf 12953428137)) (node (lf 14966972559) (lf 7084387479601361141788) (lf 14966972559) (lf 14966972559)) (node (lf 1117020816129425576) (lf 16577691740) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 51131384569883) (lf 3359035) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622825) (lf 1008908580441292858) (lf 16711622825) (lf 16711622825)) (node (lf 1549304248285167640) (lf 9150548923247225389096) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 70926084202601) (lf 127552476479496) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 106113677910173) (lf 3457381) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697948) (lf 123158389456992) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862871) (lf 1144024268595511348) (lf 140202833862871) (lf 140202833862871)) (node (lf 8121032761) (lf 120957285662756) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 9740061028098481635332) (lf 9445881518900173848766) (lf 1062934181703090202) (lf 9740061028098481635332)) (node (lf 15637749897) (lf 878296495806578716) (lf 15637749897) (lf 15637749897)) (node (lf 1044949476249747592) (lf 8265105198911463276568) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1062977070778040484) (lf 9372063005305799114848) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14429659287) (lf 3326229) (lf 1153035862406725700) (lf 14429659287)) (node (lf 7852236853) (lf 1144021519011135528) (lf 7852236853) (lf 7852236853)) (node (lf 14698586323) (lf 1117002669220626460) (lf 14698586323) (lf 14698586323)) (node (lf 1941613) (lf 17181335680) (lf 1941613) (lf 1941613))) (node (node (lf 18144022454287) (lf 3227973) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126004373065261234) (lf 1026926277485690944) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853147) (lf 900822191598682156) (lf 14832853147) (lf 14832853147)) (node (lf 1007667) (lf 8707800026287440527368) (lf 1007667) (lf 1007667))) (node (node (lf 15101075617) (lf 3408241) (lf 15101075617) (lf 15101075617)) (node (lf 12953575599) (lf 126456924340326) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 8265096210403906191418) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114833147) (lf 12617023548) (lf 17114833147) (lf 17114833147)))))) (node (node (node (node (node (lf 155653) (lf 17114816731) (lf 127555966140476) (lf 155653)) (node (lf 6644129827) (lf 3359091) (lf 6644129827) (lf 6644129827)) (node (lf 17114325179) (lf 136352529055856) (lf 17114325179) (lf 17114325179)) (node (lf 6510338081) (lf 1008916280579457088) (lf 6510338081) (lf 6510338081))) (node (node (lf 13490135177) (lf 70927023841345) (lf 738678304382681120) (lf 13490135177)) (node (lf 32438747488291) (lf 864776899690758172) (lf 32438747488291) (lf 32438747488291)) (node (lf 647179) (lf 1008889886931681304) (lf 647179) (lf 647179)) (node (lf 61029942616163) (lf 1117019159479058534) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 14429642887) (lf 3293467) (lf 1062971565098647620) (lf 14429642887)) (node (lf 134702859460773) (lf 878304193461829676) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 8265105201110486532124) (lf 1744981) (lf 1744981)) (node (lf 68726792429613) (lf 1112497970349654048) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 52228882915351) (lf 3211591) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738222026805) (lf 1116998270033264704) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 8265006130714777223212) (lf 16846119067) (lf 16846119067)) (node (lf 2007219) (lf 87970459942926) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1138823) (lf 114852675792889672658288700) (lf 129755660517446) (lf 1138823)) (node (lf 125906229436579) (lf 3391869) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953559225) (lf 8264852997332330070040) (lf 12953559225) (lf 12953559225)) (node (lf 123710025212065) (lf 9372081002112122585152) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10671480967) (lf 70926084087873) (lf 9445723845626832846880) (lf 10671480967)) (node (lf 130304812884133) (lf 1116999920441557020) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 9150296715071022415900) (lf 1925339) (lf 1925339)) (node (lf 9076870068535266164902) (lf 10737836064) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 828750302635278472) (lf 3309861) (lf 8707854109065387671632) (lf 828750302635278472)) (node (lf 1564851) (lf 1008913530592428078) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 9372080982320913285148) (lf 1761367) (lf 1761367)) (node (lf 69826572574827) (lf 127555362160708) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 105014032031887) (lf 3342673) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661785629) (lf 136352865214584) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053766869) (lf 9372062976718496792620) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389566549) (lf 103364428267546) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 565253) (lf 139104664527037) (lf 130856782774366) (lf 565253)) (node (lf 6912548903) (lf 711652313336627224) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 900815593186639896) (lf 1728707) (lf 1728707)) (node (lf 6913024035) (lf 1117018065336205412) (lf 6913024035) (lf 6913024035))) (node (node (lf 221203) (lf 9482770506747171569856) (lf 8707908128071660404772) (lf 221203)) (node (lf 16040583343) (lf 954849991749959710) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 774704905331245084) (lf 7449862223) (lf 7449862223)) (node (lf 136904835916005) (lf 13288128563) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6862900449933387776138) (lf 3457327) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120705081) (lf 1035935128759353396) (lf 8120705081) (lf 8120705081)) (node (lf 5839167513) (lf 954873083440300072) (lf 5839167513) (lf 5839167513)) (node (lf 140203773452463) (lf 78074452492296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 53328528793625) (lf 3162463) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138589) (lf 1035945575126450262) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690001951) (lf 837768494254080052) (lf 53332690001951) (lf 53332690001951)) (node (lf 1040503) (lf 120957017227296) (lf 1040503) (lf 1040503)))) (node (node (node (lf 10134610055) (lf 141304358985951) (lf 8707754993589701623822) (lf 10134610055)) (node (lf 11342766245) (lf 1035935126880305176) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 1026930676404617240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 64328208785445) (lf 9371954912317672259668) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10182981059645553180690) (lf 3293449) (lf 8707755018878469062716) (lf 10182981059645553180690)) (node (lf 434227) (lf 109962438205480) (lf 434227) (lf 434227)) (node (lf 184725470322766) (lf 900825489059872796) (lf 184725470322766) (lf 184725470322766)) (node (lf 7449976939) (lf 15570722920) (lf 7449976939) (lf 7449976939))) (node (node (lf 10478164998020239958042) (lf 3178813) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33539064422427) (lf 102263910432826) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869907) (lf 1026913081534218280) (lf 6241869907) (lf 6241869907)) (node (lf 70926084186193) (lf 8191047997842755108872) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12953329823) (lf 3309929) (lf 12953329823) (lf 12953329823)) (node (lf 4362592315) (lf 1144037463741677664) (lf 4362592315) (lf 4362592315)) (node (lf 140202699612375) (lf 9150593965840568942644) (lf 140202699612375) (lf 140202699612375)) (node (lf 141303956185273) (lf 140748495257636) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 155655) (lf 9372081034554964132026) (lf 13288128580) (lf 155655)) (node (lf 1017911383462019235) (lf 3506547) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 1144050654123114616) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 8265096213702441074752) (lf 6510321745) (lf 6510321745))) (node (node (lf 1138699) (lf 70927023743073) (lf 936836688792551456) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 954848892238331932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175328519692063621130) (lf 1026904285441196056) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 57731273252903) (lf 1144052852273938544) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1677910025) (lf 3440927) (lf 1071986461069115460) (lf 1677910025)) (node (lf 1098979476296319140) (lf 954870334929666092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7852499029) (lf 9150593952646429409308) (lf 7852499029) (lf 7852499029)) (node (lf 13429788191944845590572) (lf 135800692441124) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86441664369572614550798358) (lf 3342663) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 1144021520621748288) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605909) (lf 1117002670294368300) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056403) (lf 9530015758) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1204363) (lf 141304224768221) (lf 122059750096976) (lf 1204363)) (node (lf 125906229469349) (lf 3359103) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559293) (lf 900812294651707416) (lf 17248559293) (lf 17248559293)) (node (lf 123709890896033) (lf 1144030867007455316) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10805698697) (lf 141304359002361) (lf 90164517224484) (lf 10805698697)) (node (lf 61026049810471) (lf 878294296917508126) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832771277) (lf 900812294920142876) (lf 14832771277) (lf 14832771277)) (node (lf 66527500755045) (lf 11006271524) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 32437673631771) (lf 3424553) (lf 9445732879214366670928) (lf 32437673631771)) (node (lf 1564823) (lf 107214061568046) (lf 1564823) (lf 1564823)) (node (lf 6376054807) (lf 900822190659158046) (lf 6376054807) (lf 6376054807)) (node (lf 69826572574767) (lf 130849266237491) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122608365592719) (lf 3211609) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899516968988) (lf 963886881576763476) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709890863261) (lf 1008916279371497518) (lf 123709890863261) (lf 123709890863261)) (node (lf 7852433461) (lf 120956614574106) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1105927) (lf 9445872513900345131196) (lf 140753058660456) (lf 1105927)) (node (lf 15503515811) (lf 878300893584719896) (lf 15503515811) (lf 15503515811)) (node (lf 1459221259480481796) (lf 8264952076524132401176) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15504007331) (lf 1144040762612105318) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161207443) (lf 3162371) (lf 114354578554922) (lf 14161207443)) (node (lf 1071961176664227982) (lf 1008913529518686238) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966989007) (lf 7084360458003596869660) (lf 14966989007) (lf 14966989007)) (node (lf 136904835915945) (lf 13959299123) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 8043618172539877081226) (lf 3424565) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 1144021519816441908) (lf 12953526453) (lf 12953526453)) (node (lf 8120967253) (lf 109962437984296) (lf 8120967253) (lf 8120967253)) (node (lf 1076488969238724782) (lf 9127149576) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 53330676293657) (lf 3318163) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 1144031966183538774) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424664186958) (lf 864790092018352180) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089207) (lf 130852622024736) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13356032135) (lf 140204578824415) (lf 8707854072781503954958) (lf 13356032135)) (node (lf 12416524453) (lf 1116999920173121560) (lf 12416524453) (lf 12416524453)) (node (lf 114912455614601) (lf 1144024266716463128) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474425509) (lf 9150612004428334268512) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1237015) (lf 3244303) (lf 1062958370958917700) (lf 1237015)) (node (lf 1482931) (lf 1008913530189774888) (lf 1482931) (lf 1482931)) (node (lf 14027448521) (lf 864776897878818844) (lf 14027448521) (lf 14027448521)) (node (lf 7449960491) (lf 15839158380) (lf 7449960491) (lf 7449960491))) (node (node (lf 121508719763613) (lf 3408193) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550665770) (lf 1144021520219095098) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8255168603) (lf 1116985074618597416) (lf 8255168603) (lf 8255168603)) (node (lf 13577380161132323242064) (lf 846751501300236296) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 123705863938201) (lf 3309933) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341807) (lf 125357412712548) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 864793390553235514) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1121531563521933496) (lf 13959299114) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548883) (lf 68727732019293) (lf 15570108484) (lf 548883)) (node (lf 24741763391493) (lf 3408249) (lf 24741763391493) (lf 24741763391493)) (node (lf 11806492703664705601592) (lf 6641530511643681980440) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 53332555735073) (lf 9150593972437638709312) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1171595) (lf 70926889590881) (lf 1062937480237973536) (lf 1171595)) (node (lf 59926403964965) (lf 1008892087766876188) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925325) (lf 9298275989428408090648) (lf 1925325) (lf 1925325)) (node (lf 131407277777095) (lf 9127780360) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 31338296188937) (lf 3244321) (lf 8781587036667273412678) (lf 31338296188937)) (node (lf 417831) (lf 1035935128222482476) (lf 417831) (lf 417831)) (node (lf 64327672045637) (lf 9150611967044938924060) (lf 64327672045637) (lf 64327672045637)) (node (lf 130307497500845) (lf 135802303053884) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88521357615247) (lf 3260747) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860077) (lf 123158725681248) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 8486511174787770613804) (lf 68725987057693) (lf 68725987057693)) (node (lf 1728691) (lf 122055320911886) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597587) (lf 139105067049149) (lf 140751448047696) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3473791) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559265) (lf 6862963498122637312024) (lf 17248559265) (lf 17248559265)) (node (lf 1013431976714698912) (lf 1026943873765376096) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1712271) (lf 141304358969537) (lf 990882084149559332) (lf 1712271)) (node (lf 61026049777679) (lf 878300893987373086) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 756690506821730332) (lf 1695823) (lf 1695823)) (node (lf 66527500754985) (lf 1466410) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 85232590831888008332066826) (lf 3195179) (lf 8781650099156684619868) (lf 85232590831888008332066826)) (node (lf 9076653869361316282518) (lf 878304193998700596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122609976533143) (lf 1144024267119116318) (lf 122609976533143) (lf 122609976533143)) (node (lf 110621361578709332567834702) (lf 1112503470458011718) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8191210140627843104910) (lf 3490139) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472891) (lf 1035944475614822484) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344076) (lf 1008901981559586862) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16712114357) (lf 130852219371546) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 4764803079) (lf 9445872510601273245884) (lf 693632412504244238) (lf 4764803079)) (node (lf 1384489) (lf 109961364463640) (lf 1384489) (lf 1384489)) (node (lf 12027664488512300269574) (lf 7822284261949826400280) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 59930162520101) (lf 1144050658216755320) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 5704687635) (lf 3293443) (lf 1062963868517138474) (lf 5704687635)) (node (lf 12953444521) (lf 1135014319085289502) (lf 12953444521) (lf 12953444521)) (node (lf 16040714439) (lf 8412526031313100505116) (lf 16040714439) (lf 16040714439)) (node (lf 128108474212521) (lf 14764703795) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 51129505521691) (lf 3408183) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 109964250529850) (lf 12953526425) (lf 12953526425)) (node (lf 1549304248956272724) (lf 8265096200508301541416) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 62129856946281) (lf 114358336749576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10625756967207516225560) (lf 3309923) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100905906333) (lf 123152819290123) (lf 139100905906333) (lf 139100905906333)) (node (lf 105785658223678075989245982) (lf 1035937877538422836) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 8121131113) (lf 11006410788) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 9740061028098481635332) (lf 9445881521099734106334) (lf 846761396904886298) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 878288799225069596) (lf 128105521160357) (lf 128105521160357)) (node (lf 114362699792520) (lf 9150539907251877609496) (lf 114362699792520) (lf 114362699792520)) (node (lf 134705812644005) (lf 1135030259722092640) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10268893331) (lf 3195157) (lf 1044949469739221060) (lf 10268893331)) (node (lf 1482805) (lf 107213658914856) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1026930676673052700) (lf 6107619411) (lf 6107619411)) (node (lf 16846266603) (lf 15972884590) (lf 16846266603) (lf 16846266603))) (node (node (lf 120958896808090) (lf 3547567) (lf 120958896808090) (lf 120958896808090)) (node (lf 138001394393243) (lf 963877535526600768) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967087323) (lf 8264952087519248678956) (lf 14967087323) (lf 14967087323)) (node (lf 1007733) (lf 1062924286098440200) (lf 1007733) (lf 1007733))) (node (node (lf 12953329817) (lf 3309935) (lf 12953329817) (lf 12953329817)) (node (lf 8523341871) (lf 1135032463510175844) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 109963645943866) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8389615675) (lf 15838576682) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1138821) (lf 70926889361469) (lf 114362497499206) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 3539321) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806492703664571351072) (lf 8412417942723020161048) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 8657838113) (lf 1135012667536048192) (lf 8657838113) (lf 8657838113))) (node (node (lf 9961593097067773902854) (lf 70926889394241) (lf 8191291205416773091360) (lf 9961593097067773902854)) (node (lf 1351139265865949220) (lf 1035935127148740636) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1925327) (lf 900806797361922076) (lf 1925327) (lf 1925327)) (node (lf 131407143297191) (lf 12013649934) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 828750302635278472) (lf 3178789) (lf 8781695123058330501190) (lf 828750302635278472)) (node (lf 1564857) (lf 1144021519279570988) (lf 1564857) (lf 1564857)) (node (lf 134155184283858) (lf 1134992876326748188) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135037413930401964) (lf 114361222430788) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 122606352326799) (lf 3211601) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311925) (lf 126457260564582) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861148) (lf 9371954890327439704108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131109) (lf 140747018862606) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 73733) (lf 141304224653533) (lf 130856648556636) (lf 73733)) (node (lf 8412526040113556504708) (lf 125353654517827) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 8264916047727113371672) (lf 581699) (lf 581699)) (node (lf 1153045214430625952) (lf 1135030264822464608) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1712289) (lf 141304224555201) (lf 8707755005684329529380) (lf 1712289)) (node (lf 11142328850567594819598) (lf 864777999202385950) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465167) (lf 7084324429206577840156) (lf 5436465167) (lf 5436465167)) (node (lf 66528037642281) (lf 557107) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87421711769747) (lf 3457325) (lf 8781713156148537688168) (lf 87421711769747)) (node (lf 3825639449) (lf 963877534721294388) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553853078) (lf 8264916056523206393896) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140203773485287) (lf 1062970470351863900) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18144022470681) (lf 3244381) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399599773) (lf 1144030866671910996) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298154428528259072156) (lf 9371981913024715604014) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16443547861) (lf 103364830920736) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4765048839) (lf 115457138711704186634747966) (lf 999877188910612494) (lf 4765048839)) (node (lf 57727112224777) (lf 1008889888743620632) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023109831) (lf 9298023787849274884120) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 8412724220483030745172) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5704687645) (lf 3178761) (lf 1044938474622844988) (lf 5704687645)) (node (lf 1417385) (lf 878297596123529256) (lf 1417385) (lf 1417385)) (node (lf 16040714383) (lf 900822190524940316) (lf 16040714383) (lf 16040714383)) (node (lf 1049465172316979368) (lf 14898937907) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 4093911069) (lf 3391803) (lf 4093911069) (lf 4093911069)) (node (lf 16711622809) (lf 1008913531397734458) (lf 16711622809) (lf 16711622809)) (node (lf 1549304248956272664) (lf 1008898683024703528) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 62129856913489) (lf 129751499767816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123705863954589) (lf 3359079) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401632412) (lf 1117015862219309152) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025162911) (lf 8265096207105371308084) (lf 123710025162911) (lf 123710025162911)) (node (lf 113643749955258445950943288) (lf 122056797306916) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1188972293469052932) (lf 9408965512754617893054) (lf 8191345245313766752282) (lf 1188972293469052932)) (node (lf 8560118005452542083208) (lf 810733704162213916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127557309112456) (lf 9150548914451132366872) (lf 127557309112456) (lf 127557309112456)) (node (lf 1099005867797004452) (lf 9372081019704308629600) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10671546515) (lf 3162395) (lf 999920069864292420) (lf 10671546515)) (node (lf 7852171301) (lf 878297596391964716) (lf 7852171301) (lf 7852171301)) (node (lf 14295916691) (lf 1135017067730141212) (lf 14295916691) (lf 14295916691)) (node (lf 68727060930667) (lf 17180917879) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 52229017165851) (lf 3260741) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 1026927930309902400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070931) (lf 8264979109117012951084) (lf 14967070931) (lf 14967070931)) (node (lf 111830139851395718072385586) (lf 8191345235418162102280) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8265006124671624773784) (lf 3441009) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 1117019164512288870) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 1008908578629353530) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980599019) (lf 108864268189756) (lf 16980599019) (lf 16980599019)))))) (node (node (node (node (node (lf 286725) (lf 17114816699) (lf 129754989428796) (lf 286725)) (node (lf 87650737709102135901454371) (lf 3391859) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819226783) (lf 138551552344176) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329681) (lf 109964048597056) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 13490266249) (lf 70927023808625) (lf 7674584212968361459744) (lf 13490266249)) (node (lf 90067113590792198824411146) (lf 878307490923020316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 745539) (lf 9150593950447406153752) (lf 745539) (lf 745539)) (node (lf 57731273482311) (lf 1144040757645934694) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7895918115861830975622) (lf 3326235) (lf 1071978764487606340) (lf 7895918115861830975622)) (node (lf 846777897163571364) (lf 878307491996762156) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5704933445) (lf 9371909845535072895004) (lf 5704933445) (lf 5704933445)) (node (lf 13429788193594314408036) (lf 936836688792412192) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 52228882915343) (lf 3227975) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 1116999922857476160) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 9298023798844391161900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 90169483231246) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204359) (lf 114852675792889672121417788) (lf 130855172161606) (lf 1204359)) (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557171361) (lf 711652311524687896) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490641) (lf 1008922878186094676) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745353871) (lf 116061638510497148659695712) (lf 8707863089876363362336) (lf 11745353871)) (node (lf 129754989961380) (lf 1134992877333479452) (lf 129754989961380) (lf 129754989961380)) (node (lf 1794187) (lf 9371657643955939688476) (lf 1794187) (lf 1794187)) (node (lf 9076870067985174806694) (lf 12013797408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 101165808427144) (lf 3326245) (lf 9445723872015111913552) (lf 101165808427144)) (node (lf 1466535) (lf 1026916381881040942) (lf 1466535) (lf 1466535)) (node (lf 6376054867) (lf 6862963501421172195358) (lf 6376054867) (lf 6376054867)) (node (lf 62129856929839) (lf 135805256138820) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 122606218076303) (lf 3408215) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810925) (lf 138551888470140) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218709) (lf 900825490267832366) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389566517) (lf 10335322138) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630814725) (lf 139104664395965) (lf 140752387571806) (lf 4630814725)) (node (lf 6912532515) (lf 878288798956634136) (lf 6912532515) (lf 6912532515)) (node (lf 1859779) (lf 8264925054926368129048) (lf 1859779) (lf 1859779)) (node (lf 106993846205060452603936802) (lf 1144039663100477540) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 679955) (lf 1157564759124213952) (lf 9445795905419894161444) (lf 679955)) (node (lf 16040452239) (lf 954870333990141982) (lf 16040452239) (lf 16040452239)) (node (lf 6375989263) (lf 9297933718055750565916) (lf 6375989263) (lf 6375989263)) (node (lf 128108608659657) (lf 13289021510) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 8043492070650799079562) (lf 3506479) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825541145) (lf 107214464221236) (lf 3825541145) (lf 3825541145)) (node (lf 8120967255) (lf 1008916278968844328) (lf 8120967255) (lf 8120967255)) (node (lf 140203773255855) (lf 84671522357256) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 53330676293663) (lf 3211615) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472885) (lf 117660831318102) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701855) (lf 9297996781644673400884) (lf 69825498701855) (lf 69825498701855)) (node (lf 974951) (lf 122056528871456) (lf 974951) (lf 974951)))) (node (node (node (lf 11208351879) (lf 141304358887647) (lf 8560226076996030562318) (lf 11208351879)) (node (lf 92919941079177) (lf 83572212760600) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 109961364242456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 1008923971792142422) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10182981059645284696068) (lf 3326217) (lf 8781541995173441486908) (lf 10182981059645284696068)) (node (lf 483379) (lf 109964250382376) (lf 483379) (lf 483379)) (node (lf 1513271053890756686) (lf 7822284264148849655836) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7315742763) (lf 15570231400) (lf 7315742763) (lf 7315742763))) (node (node (lf 103914654638235) (lf 3195197) (lf 103914654638235) (lf 103914654638235)) (node (lf 67624059232299) (lf 107214866874426) (lf 67624059232299) (lf 67624059232299)) (node (lf 8255152219) (lf 9150611973642008690728) (lf 8255152219) (lf 8255152219)) (node (lf 70926084153425) (lf 7674566185375712411656) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 15100813471) (lf 3178861) (lf 15100813471) (lf 15100813471)) (node (lf 4362592303) (lf 1035953267949748324) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612319) (lf 9298167918430513791028) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153058410315284712) (lf 12616957994) (lf 1153058410315284712) (lf 1153058410315284712))))) (node (node (node (node (lf 286727) (lf 2072701) (lf 13959299140) (lf 286727)) (node (lf 1351717) (lf 3539315) (lf 1351717) (lf 1351717)) (node (lf 70922862567457) (lf 1144050657881211000) (lf 70922862567457) (lf 70922862567457)) (node (lf 8657838173) (lf 8265105220901695832128) (lf 8657838173) (lf 8657838173))) (node (node (lf 122891) (lf 70927023743041) (lf 990879885126303776) (lf 122891)) (node (lf 90068884532267569981440010) (lf 954870333855924252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695949) (lf 9150611964845915668504) (lf 1695949) (lf 1695949)) (node (lf 108203214782563847118798886) (lf 9372081032898448162936) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214797321) (lf 3490079) (lf 8117504250012521594950) (lf 2214797321)) (node (lf 1098981675319574692) (lf 1008913530458210348) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761941) (lf 9298167905236374257692) (lf 761941) (lf 761941)) (node (lf 139104127639781) (lf 936847139790258212) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 86441664369572614550765582) (lf 3162443) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064504349) (lf 116561655914580) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 1144024268058640428) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056371) (lf 108861181181966) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335435) (lf 141304224768189) (lf 127557308317776) (lf 1335435)) (node (lf 125905424130181) (lf 3383707) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197728417) (lf 8264898033328603856920) (lf 141300197728417) (lf 141300197728417)) (node (lf 141302345474209) (lf 1008923977697722454) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1171593) (lf 141304359002337) (lf 846766894463025188) (lf 1171593)) (node (lf 34637770743823) (lf 774706006654812190) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906513101) (lf 8264898035527627112476) (lf 15906513101) (lf 15906513101)) (node (lf 57731273498665) (lf 12013830180) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 32437673615379) (lf 3457321) (lf 9445777915210640457808) (lf 32437673615379)) (node (lf 2023615) (lf 1116999921649516590) (lf 2023615) (lf 2023615)) (node (lf 103367511432038389123694614) (lf 9297996769550045495326) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 61030076833839) (lf 130853897093188) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7010483411371519295630) (lf 3227993) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187765) (lf 1008922877850550356) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218653) (lf 1026930677881012270) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980582645) (lf 122056126218266) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1006706695) (lf 9445872513900345000124) (lf 130857722298476) (lf 1006706695)) (node (lf 15503581351) (lf 878304192119652376) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 810731503327019032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8634112179769926238370) (lf 136352864600176) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14161240211) (lf 3195139) (lf 127550328700970) (lf 14161240211)) (node (lf 11745468585) (lf 1026907585788018718) (lf 11745468585) (lf 11745468585)) (node (lf 16040730831) (lf 900818891990007836) (lf 16040730831) (lf 16040730831)) (node (lf 128108608430249) (lf 13960110160) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1286173) (lf 3473717) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 864793392365174842) (lf 12416622761) (lf 12416622761)) (node (lf 6510256153) (lf 1117002670025932840) (lf 6510256153) (lf 6510256153)) (node (lf 1144045712696787118) (lf 103363220307976) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10625756950164884652056) (lf 3342687) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103915996946589) (lf 1026943869671735392) (lf 103915996946589) (lf 103915996946589)) (node (lf 105784551419033653416149022) (lf 9298023803242437673012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2023655) (lf 140748226822176) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7305658333200028598407) (lf 140204578824383) (lf 8707863079980758712334) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 1135014318682636312) (lf 11342749833) (lf 11342749833)) (node (lf 128106595147913) (lf 7896161310237346398232) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497681061) (lf 1035951067114553440) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 2080579607) (lf 3260687) (lf 1071965570347876420) (lf 2080579607)) (node (lf 1532083) (lf 1026913083346157608) (lf 1532083) (lf 1532083)) (node (lf 15101206729) (lf 9150449837458353291292) (lf 15101206729) (lf 15101206729)) (node (lf 8255266859) (lf 15838666860) (lf 8255266859) (lf 8255266859))) (node (node (lf 103364831715482) (lf 3440961) (lf 103364831715482) (lf 103364831715482)) (node (lf 94905178124558541550665754) (lf 109964048818240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087579) (lf 6862999537914772619308) (lf 6376087579) (lf 6376087579)) (node (lf 13577380161132323209296) (lf 8117414143935113560072) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12953329821) (lf 3342701) (lf 12953329821) (lf 12953329821)) (node (lf 4228341791) (lf 1117018061242564708) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 9298023806540972556346) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1153058410315186360) (lf 14764703786) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 548899) (lf 70926889558109) (lf 15838576708) (lf 548899)) (node (lf 55528357437477) (lf 3424633) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241696) (lf 7084252369413516525592) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010313249) (lf 9298167925027583557696) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 1269899) (lf 70926889590849) (lf 1071944679626932256) (lf 1269899)) (node (lf 59927477723179) (lf 1008913529384468508) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679499) (lf 9372062965723380514840) (lf 1679499) (lf 1679499)) (node (lf 131407277777063) (lf 16577003528) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214797321) (lf 3277089) (lf 8707854103567829532742) (lf 2214797321)) (node (lf 516135) (lf 107213927350316) (lf 516135) (lf 516135)) (node (lf 6241820741) (lf 1035913683719208988) (lf 6241820741) (lf 6241820741)) (node (lf 1135037413930598604) (lf 990895284127760444) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 105014166282395) (lf 3293515) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860061) (lf 125357748478052) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 1008900882047959084) (lf 68725718556701) (lf 68725718556701)) (node (lf 9224480056518695862450) (lf 127552879132686) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597603) (lf 141304224719085) (lf 122060555403356) (lf 1597603)) (node (lf 8412526040113757855906) (lf 3539327) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595545760) (lf 7084324427007554584600) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564941984) (lf 1035951073020133472) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1319049) (lf 141304358772929) (lf 999889283538518052) (lf 1319049)) (node (lf 61027123585039) (lf 837756401438113822) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465223) (lf 9150341751067296202780) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642341) (lf 2023466) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 85232590957989897477251082) (lf 3244331) (lf 9445732885811436437596) (lf 85232590957989897477251082)) (node (lf 1515577) (lf 878307492533633076) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 1008893185466564638) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 110620845065368920025317422) (lf 1062963873282097232) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8191210140627843072142) (lf 3539291) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 116561319690324) (lf 103916399665325) (lf 103916399665325)) (node (lf 8265136760400524181660) (lf 9150593962542034059310) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980549861) (lf 140747824168986) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1543626759) (lf 2089087) (lf 720654010268516366) (lf 1543626759)) (node (lf 22542605918217) (lf 109964250251288) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 8265006119719660945432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 55531981545509) (lf 1144052857240010876) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 3557007385) (lf 3318163) (lf 1153049056546455594) (lf 3557007385)) (node (lf 1433769) (lf 1144001176099864606) (lf 1433769) (lf 1433769)) (node (lf 13893165199) (lf 810733702350274588) (lf 13893165199) (lf 13893165199)) (node (lf 136904835670185) (lf 14765416540) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 4093878299) (lf 3424567) (lf 4093878299) (lf 4093878299)) (node (lf 16711688377) (lf 954870335869190202) (lf 16711688377) (lf 16711688377)) (node (lf 1549291054145634328) (lf 9150539916047970631720) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 70926084202605) (lf 120955406614536) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10625756967207516209176) (lf 3391845) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7084401006900703232156) (lf 123154631360608) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025195735) (lf 109963243290676) (lf 123710025195735) (lf 123710025195735)) (node (lf 8658034793) (lf 108862657576996) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 1188963496369373188) (lf 9445881521099734106302) (lf 999883785980379162) (lf 1188963496369373188)) (node (lf 128104447385737) (lf 756690508633669660) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747592) (lf 9298113859841822457880) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 134706081079461) (lf 1144037459111051360) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10671562903) (lf 3227925) (lf 1062963868517138500) (lf 10671562903)) (node (lf 3825639461) (lf 1116999921246863400) (lf 3825639461) (lf 3825639461)) (node (lf 6107586579) (lf 1035937875927810076) (lf 6107586579) (lf 6107586579)) (node (lf 16040943843) (lf 16577839214) (lf 16040943843) (lf 16040943843))) (node (node (lf 120958896832669) (lf 3178821) (lf 120958896832669) (lf 120958896832669)) (node (lf 138001528610971) (lf 1008911878976176192) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853203) (lf 9297969755648862617644) (lf 14832853203) (lf 14832853203)) (node (lf 958563) (lf 8117504215927661133832) (lf 958563) (lf 958563))) (node (node (lf 15100813465) (lf 3342703) (lf 15100813465) (lf 15100813465)) (node (lf 8523341855) (lf 1144039659006836836) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1135017069743407162) (lf 1843297) (lf 1843297)) (node (lf 8523833435) (lf 15972810794) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 1204357) (lf 68726792364093) (lf 120959567364166) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 3187075) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575613) (lf 702645112269930520) (lf 12953575613) (lf 12953575613)) (node (lf 70925010214945) (lf 1144019866925006912) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 9961593105863866925062) (lf 70926621089889) (lf 8707800039481580060704) (lf 9961593105863866925062)) (node (lf 12684992677) (lf 85771236016156) (lf 12684992677) (lf 12684992677)) (node (lf 1695883) (lf 7822131141761518780444) (lf 1695883) (lf 1695883)) (node (lf 9076870068535266394310) (lf 16577052686) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 87971199107208) (lf 3195173) (lf 9445777909713082318918) (lf 87971199107208)) (node (lf 1515687) (lf 878300895061114926) (lf 1515687) (lf 1515687)) (node (lf 16376307922) (lf 1144000075715706908) (lf 16376307922) (lf 16376307922)) (node (lf 9298226494919463764140) (lf 135803645329476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 122608365609119) (lf 3244369) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221912093) (lf 13422911600) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492372788973043740) (lf 1116987273641852972) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8121131093) (lf 87971265249306) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 2483101701) (lf 141304224653501) (lf 140752253354076) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 13087145995) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 680003) (lf 8412490000317058220056) (lf 680003) (lf 680003)) (node (lf 6913040483) (lf 1144037464077221984) (lf 6913040483) (lf 6913040483))) (node (node (lf 114359947870344) (lf 141303956119745) (lf 8117504231320823922724) (lf 114359947870344)) (node (lf 11745419407) (lf 878307491057238046) (lf 11745419407) (lf 11745419407)) (node (lf 6375989319) (lf 900814493943431196) (lf 6375989319) (lf 6375989319)) (node (lf 13282196226605860044900) (lf 1466436) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 102815008792731) (lf 3522861) (lf 9445804952201567518828) (lf 102815008792731)) (node (lf 8120639541) (lf 1008913530995081268) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 900818892795314216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 131407411994799) (lf 1112516666208354398) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 35736342749213) (lf 3277149) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 1008923977362178134) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976408625308) (lf 7084387492795500675124) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16443547829) (lf 10737975328) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10134560903) (lf 115457138711704186634616894) (lf 1044913185855406094) (lf 10134560903)) (node (lf 10920940896786378440740) (lf 1008913529116033048) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 127008023044231) (lf 954873082366558232) (lf 127008023044231) (lf 127008023044231)) (node (lf 64328745918533) (lf 8486511196778003169364) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 5704687621) (lf 3211529) (lf 1062952873400762428) (lf 5704687621)) (node (lf 1581229) (lf 878300894658461736) (lf 1581229) (lf 1581229)) (node (lf 1712209) (lf 8264979100320919928860) (lf 1712209) (lf 1712209)) (node (lf 1117020816129196200) (lf 14899634270) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 6241394717) (lf 3440955) (lf 6241394717) (lf 6241394717)) (node (lf 9150449853405299277976) (lf 1026922978950807610) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1549304248956256280) (lf 9150593959243499175976) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 70926084202577) (lf 130851011411976) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10805829785) (lf 3408231) (lf 10805829785) (lf 10805829785)) (node (lf 9298010295745849426076) (lf 1117015865977405536) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862863) (lf 8412670159695316156468) (lf 140202833862863) (lf 140202833862863)) (node (lf 141303956283625) (lf 127554355527716) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13490004103) (lf 2105473) (lf 8707854079378573721626) (lf 13490004103)) (node (lf 32438747504683) (lf 878300893853155356) (lf 32438747504683) (lf 32438747504683)) (node (lf 647235) (lf 9298122867041077215256) (lf 647235) (lf 647235)) (node (lf 1099008066820260004) (lf 1035953266137808996) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14429642899) (lf 3195163) (lf 1044956066809086020) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 810742500255236140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 1144024266984898588) (lf 14698602707) (lf 14698602707)) (node (lf 68727060930661) (lf 17181892736) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18144022421519) (lf 3293509) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126003273486450842) (lf 1035935129564659776) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846151899) (lf 837764096207568940) (lf 16846151899) (lf 16846151899)) (node (lf 2056437) (lf 9445723832432693313544) (lf 2056437) (lf 2056437))) (node (node (lf 1335331) (lf 3457393) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 1135033563021803622) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 9298167921729048674362) (lf 53332690051105) (lf 53332690051105)) (node (lf 16980599003) (lf 114361826410556) (lf 16980599003) (lf 16980599003)))))) (node (node (node (node (node (lf 548869) (lf 16846250171) (lf 130854501072956) (lf 548869)) (node (lf 11208532131) (lf 3424627) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 139651063988336) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 1117002671636545600) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 110512261243017) (lf 70927023808609) (lf 936836688792338464) (lf 110512261243017)) (node (lf 90068884478223274941366282) (lf 109961632899100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876611) (lf 9298167903037351002136) (lf 876611) (lf 876611)) (node (lf 61029942616135) (lf 1135043453861691504) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1253401) (lf 3490077) (lf 1062977062656868420) (lf 1253401)) (node (lf 9002857885867424759972) (lf 109962706640940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995625029) (lf 8412724189696705167388) (lf 51132995625029) (lf 51132995625029)) (node (lf 13429734148749317144620) (lf 936836691409895456) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 52231030431771) (lf 3260743) (lf 52231030431771) (lf 52231030431771)) (node (lf 35738222026781) (lf 1135014321366990912) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 954873083708735532) (lf 1810525) (lf 1810525)) (node (lf 2023603) (lf 9529802766) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335431) (lf 114852675792886373586534460) (lf 140750776959046) (lf 1335431)) (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 9297870665461944008728) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345490593) (lf 116561655234644) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 13892837519) (lf 116061638510497148122693696) (lf 8781650066171335786528) (lf 13892837519)) (node (lf 1433647) (lf 1135014318951071772) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 6862945485923151052828) (lf 1925259) (lf 1925259)) (node (lf 1908841) (lf 10738393120) (lf 1908841) (lf 1908841))) (node (node (lf 1269787) (lf 3375401) (lf 8707863116264642429008) (lf 1269787)) (node (lf 1466519) (lf 1026927929101942830) (lf 1466519) (lf 1466519)) (node (lf 5839151175) (lf 900814494077648926) (lf 5839151175) (lf 5839151175)) (node (lf 69826572574823) (lf 129754385449028) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 122608365592731) (lf 3539287) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810909) (lf 139651399639166) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928797) (lf 8265006131814288850990) (lf 123709890928797) (lf 123709890928797)) (node (lf 7852564565) (lf 108861986488346) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 11074084997) (lf 139104127525053) (lf 129757942218856) (lf 11074084997)) (node (lf 6912598055) (lf 878294296514854936) (lf 6912598055) (lf 6912598055)) (node (lf 1459221260487139394) (lf 7084360455804573614104) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15504023779) (lf 126457259884646) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812127763) (lf 1157564758855778496) (lf 1062952873400696874) (lf 1812127763)) (node (lf 131403384938639) (lf 963877533244899358) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 900815593455075356) (lf 7449731087) (lf 7449731087)) (node (lf 128108608659625) (lf 13288529990) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 8043618172539944263818) (lf 3375413) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639529) (lf 1116999922052169780) (lf 8120639529) (lf 8120639529)) (node (lf 6510272537) (lf 1026930677478359080) (lf 6510272537) (lf 6510272537)) (node (lf 1144045712696983758) (lf 87970057289736) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 35736342732825) (lf 3244383) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 1117010368419266646) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825364451415) (lf 7822284277342989189172) (lf 69825364451415) (lf 69825364451415)) (node (lf 974935) (lf 127554087092256) (lf 974935) (lf 974935)))) (node (node (node (lf 13355835527) (lf 141304358887615) (lf 8707800029585975410702) (lf 13355835527)) (node (lf 128104447402149) (lf 107212585173016) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466157489704943750) (lf 1117002668952191000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 9150593984532266614870) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182981059645553131524) (lf 3162383) (lf 936857579513495620) (lf 10182981059645553131524)) (node (lf 417827) (lf 954870334661230632) (lf 417827) (lf 417827)) (node (lf 1513271053890756686) (lf 8265006121918684200988) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449960547) (lf 16577790056) (lf 7449960547) (lf 7449960547))) (node (node (lf 121506840682651) (lf 3350935) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576050203) (lf 1116999922454822970) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869851) (lf 1035920280788975656) (lf 6241869851) (lf 6241869851)) (node (lf 111225898279995991999184976) (lf 8707583853505326350344) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 123708011454623) (lf 3195245) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592287) (lf 1035953271707844708) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 1116991671688364084) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445854497302812360888) (lf 557098) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 548871) (lf 70926889607277) (lf 14764703812) (lf 548871)) (node (lf 55528088969251) (lf 3252619) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862534689) (lf 1144052856904466556) (lf 70922862534689) (lf 70922862534689)) (node (lf 6510321697) (lf 8412724209487914467392) (lf 6510321697) (lf 6510321697))) (node (node (lf 221195) (lf 70927023611969) (lf 999887084515262496) (lf 221195)) (node (lf 1417261) (lf 963856091493089308) (lf 1417261) (lf 1417261)) (node (lf 1679555) (lf 1134990677303492632) (lf 1679555) (lf 1679555)) (node (lf 131407277777123) (lf 9127223304) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 270361) (lf 3178785) (lf 8191291226307494019142) (lf 270361)) (node (lf 516153) (lf 1026915282369413164) (lf 516153) (lf 516153)) (node (lf 7852433477) (lf 9371954881531346681884) (lf 7852433477) (lf 7852433477)) (node (lf 139104127590605) (lf 12013043754) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86441664369572064459407374) (lf 3195211) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860085) (lf 117661167542358) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 7896161321232462676012) (lf 68725987057749) (lf 68725987057749)) (node (lf 1859795) (lf 114358739402766) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597579) (lf 139105067180253) (lf 129756331606096) (lf 1597579)) (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526433) (lf 8412471985918548705304) (lf 12953526433) (lf 12953526433)) (node (lf 141302345375905) (lf 1117010368754810966) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14026924169) (lf 141304359002305) (lf 891802890871013412) (lf 14026924169)) (node (lf 61027123585067) (lf 878296495940796446) (lf 61027123585067) (lf 61027123585067)) (node (lf 15906611405) (lf 8412471988117571960860) (lf 15906611405) (lf 15906611405)) (node (lf 66528037642343) (lf 11006828580) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 50031738740763) (lf 3522857) (lf 8560289170271767347292) (lf 50031738740763)) (node (lf 1368215) (lf 1135014320159031342) (lf 1368215) (lf 1368215)) (node (lf 122609976631495) (lf 8265006123018195828766) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438324271) (lf 135805658841156) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8191075032088930599054) (lf 3277145) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187757) (lf 1026937272601968724) (lf 106115557187757) (lf 106115557187757)) (node (lf 121510330736797) (lf 1117002670428586030) (lf 121510330736797) (lf 121510330736797)) (node (lf 16712114405) (lf 127553684439066) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1543577607) (lf 9445872513899808129212) (lf 140753327095916) (lf 1543577607)) (node (lf 15503515783) (lf 864774700667502616) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 900822190256504856) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 138551887888496) (lf 1876069) (lf 1876069))) (node (node (lf 945853788618670227) (lf 3227907) (lf 129749620391978) (lf 945853788618670227)) (node (lf 12953444525) (lf 1026927928028200990) (lf 12953444525) (lf 12953444525)) (node (lf 14027448463) (lf 7822230220953321111580) (lf 14027448463) (lf 14027448463)) (node (lf 136904835899593) (lf 13959618640) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214830107) (lf 3522869) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 878307492936286266) (lf 12416622745) (lf 12416622745)) (node (lf 8120868889) (lf 1144024267790204968) (lf 8120868889) (lf 8120868889)) (node (lf 1144045712428351662) (lf 9127362568) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 87046201075363972919820312) (lf 3514795) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139100905971885) (lf 1026943873429831776) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424664121374) (lf 954873084245606452) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2023639) (lf 11006197796) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1122313) (lf 140204578693311) (lf 9445777878926756741134) (lf 1122313)) (node (lf 15637749925) (lf 1144021517937393688) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035209) (lf 8265096191712208519192) (lf 128107132035209) (lf 128107132035209)) (node (lf 134706081112293) (lf 9298194964217533874272) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5838675991) (lf 3326223) (lf 990906273405468740) (lf 5838675991)) (node (lf 1466531) (lf 1026927928699289640) (lf 1466531) (lf 1466531)) (node (lf 1008921229322191048) (lf 9298023790048298139676) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040960235) (lf 15972810803) (lf 16040960235) (lf 16040960235))) (node (node (lf 120957017759898) (lf 3473729) (lf 120957017759898) (lf 120957017759898)) (node (lf 105016045559963) (lf 109964250579008) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255135771) (lf 7084360466799689891884) (lf 8255135771) (lf 8255135771)) (node (lf 13577380161132188991568) (lf 936823494653018120) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 15100813469) (lf 3211631) (lf 15100813469) (lf 15100813469)) (node (lf 8523341883) (lf 1117018065000661092) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 1008916280176803898) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2056315) (lf 14898937898) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889492573) (lf 15972810820) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705601568) (lf 7822122132363240767512) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8657838161) (lf 9371954901322555981888) (lf 8657838161) (lf 8657838161))) (node (node (lf 1171471) (lf 70926889525345) (lf 8707755003485306273824) (lf 1171471)) (node (lf 59927477723173) (lf 1026906486276390940) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695939) (lf 6862900449926877265948) (lf 1695939) (lf 1695939)) (node (lf 128108608413863) (lf 936823497270362120) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3825410057) (lf 3326241) (lf 8707863110767084290118) (lf 3825410057)) (node (lf 93696104730989123072213014) (lf 1116999921515298860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134155184283858) (lf 9150620974244193681436) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135037413930598572) (lf 108863664209988) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 122606352326811) (lf 3342667) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977645) (lf 125357748936804) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441861204) (lf 9150593961442522431532) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 141304224719069) (lf 127558113624156) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 3309953) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 900814493674995736) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 123158725001312) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 14027071625) (lf 141304224751841) (lf 1062939679261229092) (lf 14027071625)) (node (lf 11142112669538808283150) (lf 837756396606275614) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6376005711) (lf 6641602571436743295004) (lf 6376005711) (lf 6376005711)) (node (lf 62129454227497) (lf 12617932860) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 85232590957988797898440714) (lf 3309867) (lf 9445777922907221852254) (lf 85232590957988797898440714)) (node (lf 4362543157) (lf 109964250480692) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 9371954882630858309662) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 110621361578709332567638062) (lf 1112519963803762768) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8191210140077751713934) (lf 3178845) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 1117009268907638868) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811344028) (lf 9298167915131978907694) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549845) (lf 90170691190816) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2617368583) (lf 70927023726687) (lf 8560136005003482988558) (lf 2617368583)) (node (lf 31338833158153) (lf 954870333587488792) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 8412580072309605793816) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930430971973) (lf 8265105231896812109908) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 5704491033) (lf 3547567) (lf 891816085010546748) (lf 5704491033)) (node (lf 1581231) (lf 1144021518340046878) (lf 1581231) (lf 1581231)) (node (lf 16040845519) (lf 9297969746852769595420) (lf 16040845519) (lf 16040845519)) (node (lf 1117020816129425608) (lf 14764925020) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 6241361947) (lf 3522871) (lf 6241361947) (lf 6241361947)) (node (lf 12416524441) (lf 963877535123947578) (lf 12416524441) (lf 12416524441)) (node (lf 12691900407449786155032) (lf 8265105207707556298792) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 62129856946257) (lf 122054918258696) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805829789) (lf 3424613) (lf 10805829789) (lf 10805829789)) (node (lf 9298023808194401697964) (lf 123152819290179) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862875) (lf 1135017069340753972) (lf 140202833862875) (lf 140202833862875)) (node (lf 8658034745) (lf 114360215797796) (lf 8658034745) (lf 8658034745)))) (node (node (node (lf 1188972292462395396) (lf 9445881521099733975230) (lf 1044919782925172762) (lf 1188972292462395396)) (node (lf 15637881001) (lf 878294296783290396) (lf 15637881001) (lf 15637881001)) (node (lf 127556839325832) (lf 9371900836136794882072) (lf 127556839325832) (lf 127556839325832)) (node (lf 1099008067021611234) (lf 9298276029010826690656) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10268893319) (lf 3277077) (lf 1071971067906097220) (lf 10268893319)) (node (lf 4094074917) (lf 1135014319756378152) (lf 4094074917) (lf 4094074917)) (node (lf 14430150867) (lf 109961632677916) (lf 14430150867) (lf 14430150867)) (node (lf 16846282987) (lf 17180917811) (lf 16846282987) (lf 16846282987))) (node (node (lf 1302559) (lf 3195205) (lf 1302559) (lf 1302559)) (node (lf 855787295844221082) (lf 1008913531800387648) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846135515) (lf 7084387488397454164012) (lf 16846135515) (lf 16846135515)) (node (lf 1007715) (lf 8560226073697495678984) (lf 1007715) (lf 1007715))) (node (node (lf 123708011454617) (lf 3375473) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 1144039662764933220) (lf 12953575611) (lf 12953575611)) (node (lf 6510338141) (lf 1144024268998164538) (lf 6510338141) (lf 6510338141)) (node (lf 8523833403) (lf 17180917802) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335429) (lf 114852675792889672658419804) (lf 122059079008326) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 3219847) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575585) (lf 6346391613663047041048) (lf 12953575585) (lf 12953575585)) (node (lf 123710025212113) (lf 9298276011418640646208) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 9961593105864873598986) (lf 70926621089857) (lf 9445669802431304302624) (lf 9961593105864873598986)) (node (lf 15906218149) (lf 107212853608476) (lf 15906218149) (lf 15906218149)) (node (lf 1794243) (lf 7895918118056491204636) (lf 1794243) (lf 1794243)) (node (lf 9076870068535266394278) (lf 12013748250) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 101165808427158) (lf 3227941) (lf 8781713137456840015942) (lf 101165808427158)) (node (lf 1515671) (lf 878304193596047406) (lf 1515671) (lf 1515671)) (node (lf 134155184283858) (lf 9298275991627431346204) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135037413527748780) (lf 122057803939908) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87421577519247) (lf 3260753) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311917) (lf 13423370352) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492374438441811996) (lf 1135001672419770412) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8121131061) (lf 90170288537626) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 4630585349) (lf 141304224522429) (lf 127558247841886) (lf 4630585349)) (node (lf 1368103) (lf 702645114081869848) (lf 1368103) (lf 1368103)) (node (lf 811075) (lf 9150359763266782461976) (lf 811075) (lf 811075)) (node (lf 7181475939) (lf 1035953272043389028) (lf 7181475939) (lf 7181475939))) (node (node (lf 1204243) (lf 1157564759124410592) (lf 8191345250811324891172) (lf 1204243)) (node (lf 16040452263) (lf 109961767116830) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 8264916049926136627228) (lf 7449731143) (lf 7449731143)) (node (lf 13282160193960349040680) (lf 974916) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 102814874558611) (lf 3359023) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543145) (lf 1026919680415924276) (lf 4362543145) (lf 4362543145)) (node (lf 6510272597) (lf 8264952085320225423400) (lf 6510272597) (lf 6510272597)) (node (lf 140203773485231) (lf 1062971565098647603) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 53328528793629) (lf 3293533) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021021) (lf 1026938372113596502) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 900822192135553076) (lf 1826911) (lf 1826911)) (node (lf 16443416757) (lf 108862389141536) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208302727) (lf 115457138711701987074490430) (lf 1062927584633323534) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 1026904287253135384) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8486466157489772093634) (lf 963880281621315608) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 64328745918501) (lf 1008922872280514644) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 10182836931263069306884) (lf 3227913) (lf 1071960072789721148) (lf 10182836931263069306884)) (node (lf 1581225) (lf 878304193193394216) (lf 1581225) (lf 1581225)) (node (lf 1513271053890756686) (lf 837755300114546716) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1117020815994978472) (lf 14899142750) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 51131384602653) (lf 3473723) (lf 51131384602653) (lf 51131384602653)) (node (lf 1531963) (lf 1026927929907249210) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9298167911833444024360) (lf 1794139) (lf 1794139)) (node (lf 70926084186217) (lf 140746616209416) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 106113677910169) (lf 3424615) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808193998979228) (lf 1135030264486920288) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025097375) (lf 8486511179185817124916) (lf 123710025097375) (lf 123710025097375)) (node (lf 141303956283577) (lf 129753378816036) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 13490004101) (lf 70927023841401) (lf 8560289133987883630618) (lf 13490004101)) (node (lf 58827026571307) (lf 837755301926486044) (lf 58827026571307) (lf 58827026571307)) (node (lf 745551) (lf 8412724187497681911832) (lf 745551) (lf 745551)) (node (lf 1099008067021611172) (lf 9150621013826612281444) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10671546503) (lf 3244315) (lf 1062970465587003460) (lf 10671546503)) (node (lf 103916265447589) (lf 878300894926897196) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 8265096193911231774748) (lf 14430134419) (lf 14430134419)) (node (lf 62129722662957) (lf 1112477078420455438) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 34636831121423) (lf 3342661) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126004372998078618) (lf 105562445316160) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070875) (lf 9297996777246626889772) (lf 14967070875) (lf 14967070875)) (node (lf 2007267) (lf 9445732839631948070920) (lf 2007267) (lf 2007267))) (node (node (lf 2885984291) (lf 3482023) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 1144040762276560998) (lf 12819325103) (lf 12819325103)) (node (lf 6510338129) (lf 1135009369001164858) (lf 6510338129) (lf 6510338129)) (node (lf 16980598971) (lf 120958896275516) (lf 16980598971) (lf 16980598971)))))))
set_option maxRecDepth 524288 in
private def p44031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ae3058619214149a63059034a4cf219445f419b833617aa932c9a31382138423f8598a4c3498493185ff0c1644d2931d261224a17dc89552618c02185c3069120a4bf090c89f49eb8c2613a22f8c9cb13d50d5e1ab81228bdb17c424c85eca4bb126c25185eaa4b703f429b51fd8f96100c8fe48778f9621da92cc3bd0ffe212a92bc7f10f862204395885aa4ab0bac1a7830886ef02541768376a4a705ac28d524d80ea239e4738a1d11b506de18f831b036d48de31185b8932f265c245523592ee266a1bbc40106ed1fa63e487e8a3531f248d448df941e237a8bcca1f13cd2aee4468aba98171f248bc4b7581ea493408f4abb913e302a52dc35b22f1293e5278b75246a296a527cabb246e293a55dc1cb15753566017802d0036008c24e80f91ab1494607a811e86db0b94095836ca49f0b941b6524d812a024c925c31f063606b256ac3e307d22ad44a78ad4a49325a4515ca2d1455491e3e483590fcd49162b681850265490e061813292ef287c4bb524193d2112a8d4c6d5235148fe080923d89ee14e291dc985141e23aa91cc9c3143a26624b8c97112e628a24a5ca17129525665168958a46f071452152358382072c564523384560f52918c09501263f147ce81851f0548be04a83b9239948b612486a0882325ac20852178656046a8fcc6690f2930063e4835923f12f563e486d10fcd2e263e491f89707101c3a54b7f97062f5460088a116fd2e0e5c18b89113a2dd25c4c89f11422f52290cb890a4145c612e831722e2249a5c4d217171148760b08faa929f100c90e48d791ae253a915c7cb0ff221ca913ca83113e2a72907c095241e025491352298b4e05ba913c14f02ba3eaa912c2eb078a0d2c3dc8308a4471aec5ce5221a426097a496c9ff1259487e04a80930bc206ba8f4c5e123d1487604a82ed100a0dfa5f0cfb91fda054c7d04b89971222845f0521b92da285650b8a14a4331ed44264abb83862aea186c2eb0619485e443888916e9481604a82ed240948563fc884aa42724b44ff8a18a4230bac1a583088367252450941af835e0cac0d9520f9f8648360ab8f9ca3cb10248f2520b8f722132904c8d712e1481e3238676a40b0fdc1bb51e5812a024c08091e4a4071f243d79201063a1f9a501c7c90f660d443f348d991b2280c3bd52018c8e1a828ffc96b129328944a451fd900a21da4a8c8d912a20c5a8fdc96d1257285c49549db945a276a8fcc7ad0fcd27f64ff89fca3ef1e3419951f58ff21e528f9c695066547c63de830aa3df25a420851ed8f96101c43b88790f1a0afc19951eb8ff22124150884c97072e0c4518bdaa3d3041419951e782ae3e928f2c5e7036d455e1769156a3c70bb43e588050f292bf657e821504222cfa57ecb0f042e2bf2183c2eb060d0c2e175830aa3c30fac13e87f306d70b941b55157900a455a8efc9db145a249a8eec7f910e9476e1ab91d981f204828ebcc3b19061bfc63f51d5840e09428e9c00f0016000428882f7089203948e8c97b11ef27c447b51cf89ee1472429c57902890c161758304909f214c3be884ea39b0bb43ff837ca3971f3c07c84f70a6d47263e487af1ab9471e176837698b3316462b86fd18b547163db8850a3870f948e0c4191aab0c5c8b889688cff1f246aa46798f9a092c325869e824b19e43bf867e823b049418f811ca37f20ec46485b306b21ec43f551bd9c2e39d444f8e7884f70d5c091832f04f546ee18d832904f546e670c8e8711063a228dbc7bb0ced46d645a83fd10ed077e1a981df024546ce21884210665278e4be86bf11ab23544f151b1a32e46644f4c9e912f3283c4bc47ed86aa1fb28d7c977143e26aa8d6c2bb062e250450b895488c7110423151ab8f9246a61ac87ec8a43302c5ed888f1705146628c87810a41469e3be878b0a2d46963e183f310be0aec8d1ca33128727fc4a14d5d86b21faa6acc0f501e617ac252803698f7468c6398c7b0a7e32126abc35b0fd935561ad87ea9aa335446ac8d5d0a7e35526a8cd511aae15046a94d518a8a152c6a851a398da31e42a08c6e98db15142a58c6ca3430934323869ea33f1ebc3f2519d8202179c20485370f1621da143c091050d466e50e8930a33310e432b803f0895465e32b8706a32b0d2c21a519393e226f28c8c4390cc2112a8c7c4390cc20114225518d807a096c03b493791aa24da8c5c6ef0951462602284390896087c8c3c97d1247272c49151858af61e528c1c8410f29460637787189267287c499517f813a45968b28932a2fb15fc254517b80a601da8bcc7ad0fd10276046809ca2ef28945024981943a26028bac91d143e23728b9c317128e45c65168950a2df016404e515d88121fe48ae516d812202742408286a2d728744735169943a23ea8b3c8fd22cb287c474491f941e247a8b1c6590e0d45862c787a31045457e1f182e504fa0e141b5515d8f9617844568876a2b7135c3a751598f9a0924199436985ca09f41c28368a2af100c1bf5155880620141bd515389b602a28a8c221045a00da8a7c3e7038a10628a6c35303e6048a741c7cb0e8635ae12686a49ad335ac74186b71ad135ae35486ad1ad5452e3548e4ca293092434f514784921b3422b86a0a28b1aa431e8666a2870cdc1718219072e0bf213bc27704d20cca734c7c50f8e39a28a0c3370706104a89fc63d0d19) (q (ReplayFast.packedGroup 6 0x1adc03b531785620a1a98ac2c106f14c4e26a8067054e02a2988c50908914c3e1038036a61b15fc506530b8a2a1132984c86511894c1e8b485670266004c48c52d18ace4a8e0618136a53b1a1c22a498988aa1cd44f98988a52b013403a528d8a22112293fc529145949f60cc8332a4ef134c93e525f809a026a922c4d308c119ae335868f0c9946fe4b88822a297135403380a8a283020c230513f8bde4466402840306f1444e0c28a0918db002c04d4a378d26118a516c05908a528968b5809c9447148c2294a1f895e46fa50ec4b509c5285e26d92d0941f1bdc94a4a0d89ae49da505c4d7254528260479244940f1f1492f4a058f7e14724ffc55118d90a1604882848517024414547db8f8a44fa346c7c50d19112621c8448851b0244146428981220a22226c4390899111e21c8446889710e4225452d8f8e14b23e0c7c10fb521763e1885c90bf1f0c42f485b8f86216a09cc08f027104c60478130826f023c09b4135811e04d2228c43b08a1115621d845493e31aac8a54133811e04ca04fc08d013d0bf617182fc8133023404c40a1811a028204dc08d0135114e21d845293b30f8c8a0436987d60da24ebc2ed2539273e88984b5223125ce26b928c927b25cc49e492f92e624ba4caca1713290c5e50b831692cf285c4eb493992ce24e2492c967124924164b3890491f3259c47c48ef92ce23ba4aaca1f12a9233650f88cc923b287c48e498f939e263a483c9cf120d27564ff89d8927727fc49d49d3944a2812102ca25040927465128a22939728944ea495b944a256a49fca2d127d242651689088c8b272c32249c3939628da4d7c9f1135d233e50788ce935b283c4d64985941e26124c8ca1d1321246650e89189197287446549b5943a270a3bdca0d0ef526ce505877a932b281c3bd499394121dea322c9d30c8926464e886448ae326d42b8498f936615c2245c993091526364c8848a92ab263c2454953932a122a48cc98d09150c5e4aa831691a3254c18b42059232081200bc8d1002d2336466801691a7234c00b48cf919e005a465c8cb002d496e04a8093035d45be260808d22dd296e3e48a5aa4af0fcc92b522d8f9a48b2901c4ff24b547763e591dc97ab0d645ea52018d86480a8dac7cd240146863e591b490a70254429519d8f9646726abc7c91aad467e3e4919e8fdb1f243f64d5d8f9235728a9c7cd2341051e04a8146828702540a14149812a05220a5c0950295119e220846688bf110422f51438126454a054c093015121ce3e5887286ff0bb41bf437d85da0df243dc7cb10f521d63e58874828b02540a24501888614023f5c7c90fd51f9e3e487e68fcb1f243f248798f9621e2067c2f1019d0c2617583088d431f343504d6b8f9a35aa352c7cd0d491a763e6869c8f531ea48a151498f9a452234fc7cd0d3d1a8e3e686a288cb1104232446188821182326c4450c99082e177820aa28f1f3c8a345358f9e14d229ec7cf0a7914de3e785368a771f3c29d47878f0e49fa56ac3e715a9472636891c89cd31f0473449c993e22722982c4390222144403a8449260725dc46e53018d221e5297fc26f046d4bf626984a8a5c3215c74445778aee4b8297dc2bd23a927ce4e589f2a5f3215c39b419b89b215cc311819a80bf136c162874a80bb017402f52f78d021b6a02fc05f06654bd605a8472a5e70d148b852f18d0e1af2977c4d70ae6188c2f552e980764ba28efd1df04b94bb64f48706a5d704444d1807511cb259c47252e9822201d2973c81d0b3545de02992ce847b0c5c3bd917712a508d61398332803f08f400f8234a5cb1ed442852e3833e0cca970c5750f29444e88984bd097e44a2960d2c11f81255e18b897312ad4a7e462929f118d23f650f88fca5bf1f7446452dd88e61b6a96dcfbb1f46054c7ff52d9888612a296bc05325ab00ec96750e1a1b2205c870515585da455223ec04308fe11f428a859d089226f64de89f112f54b4e2b985b4a567200c43b4931a56624c2968c86705921d321bdc2ed08020dea967c11500e94b36966815102be3eaa966cfc302b23e72965c6150b35277e50b89dea593058481452c789ee1e52962c7e306652816502877aa587009c11b490d939e2432960c1511f514afe2868598a57b183c2cc52bb8b324ae64dc899a93cf279c50f899aa56f2374479ca1f11e549068cb86572481077e07a81dea47f1f3c91f52b5821e038247aca0f11e923ee47d92b3943a25d2958c11100f700ec03d437985da0de2957c8fb143a243a956c35b066548de2b99236a557268c48bc967122d4aa695384a8a47b1f3c91e52a78dee1bd43ca5113a232444c261910ea23312e425b9118a54b00cc25452778c4e49da951c8710bdd4a86432874ca53f1eb4428529d8ffe0de294dc4450f29259650f8964a53317ec2cd5297a3362792921c14f0907120c23f9242a52b21843a6491593e224524dcca1f137114e63e78538a527186427452918ae617ba946c57310ca4a32947c573251b18842f7528b8c3a13a2944c7b710954a1e0af859aa50b185c27452838f9e1f2c2f952818f9e1f2c2f4527f864a1e4434f527d8d261d2a4f1c03f0cb6096c4f1844a8fc31f843ca527b85e608e2480c9f1120149e630c8fbca4ef21942f752758c163e42939c82d10721e52938cc6b0aa2394a937c48f092a49b617882ef006d) (ReplayFast.packedGroup 6 0x53662b08952a9af11b40308a36a9ab231c46287ad1ab9534e3fc88ad109153463fb924ea99f07c41e18434a99b1fc442d54cb87ce1052a64c3d124a9531e3dc925486f704f41bd54c5a472172aa61d199236225e4240899d09c5530625d84e328fe0272a5fc6ef0e3552f63fc8876a97712b427752998ac24a62a5cc573296f135c25454b589721d6c27154b3a8fe45ba8adc86522b552c602994afa53a1d6ca56d46b143952ae204887aa95314049d554a78dc2203438d53578bf24d5aa52c49b24ba17a42048874a94724b44a6492984ba24a433354a18ae651a2a4fc4a30e315276153916e9253272c494549b8f82486c20954998c424d0aa4bd47f09c1525630c948f259d524e25a8619292345dca47d47309c152362bc8148a687135c9a1533fa67e236aa45c48b2326165aa44c7c90db14eae38f87190ff64eaaa43d225003d5216229940d0a8e0382a0bd3290ac2505aa41c4a30e2949ee93d80e4a5d700ec9755481a67e2662a3dc4bb28f61382a3fc8ef134551f648c8998a8f726648b5925ea677030c99d547982f2026a4f6c61309c1249649289eca8eb1d84a3a54779332137aa3ac03d277e2874a39c8e513455196a328454a8e320ec2d9546f93ae052aa36c1ff043951ae4c2899ca5734ae42cf546989b217aaa33c56712a94ee601d93b8a8cb1ab48bd54638c4216e2954c441255124c60228931232151862bf81b4a8bf00fc988545d92ee1122a2dc6ef0e99516601f9304932f23bc4cb528d807e4a32a21c7bd288545d612d9174a8af112c4be897f1246239410e800d00ed50ee284943aa2eb00f432c93bf22ea08728c3d1870439515628492bd137a1122a29c3eb235951469a8844aa89f191c3ca544d808a1984226544b8dca2462a24c0590982026aa23d2bd136e26ec8b489790266000c224544591de4f2aa21c22f060d502e08a940aa8831b944aa543f90ca1d1a954c4d3255150f63728286a78305249e08144a87750dc22454398a2a4c74a1bc9bd27f150d640b86150b3d50ce19e87c0a8630ac48b7542f9262112aa16c0c3280150ae46588db11e201e410880dea85325ec4bf88f711ca5096a1280e0a843010c0299420a84f16e42da87b70ff61e52a12c00b00e950060219400a7d7030c9f55423809a010ca10d2cf26064c728bfd17f262d507e4e88820a66b0ac499a541da412104a9ebc1810bfa4f5aa0dc8650be55066029803b253a4d1c9675417a326122aa0ac2b128274c5c8b2916ea82305dc04f4483809a120aa07c03b009a4b3c46e88db11fa45ac241540d8a7e114aa05c04d27b14cee047843b00b205e4466933aa57b142495e5409820214ea8d7c449235e1552a03c675275950162618918a807464c2cc54018a224f4c8e88448a7ff23e44e053fd87fe0de20d4c1a903560cca9fdc4ff0a714fe62fe9356a7ef002c07053f58f160de298fd17700a612f4294931ea7e712a40a4880706f14fc62b985b2a7df14bc28053ed844600da9f5c17b0ada04ca9f4c6eb050d4f9e031806506654a7625f929ca5c7068c97151df8486477c50353e5829644642f952afa55e073299ec56702f24cf409953e3804e08e29f0c951124e097a8bed2a722f94f7e432863aa56b143495a53dda2ca027a9edc5310a014ede22093b6a7b3060430193d7a796073448a88eca7ab236c8b593caa7a7144495a53d1808e09b404453cf80d60cca9e5c4c52795120e0bc848301354f3606180e0a797060404d53c988020de29e3c6e30e521c1a9e2c2b1013d4f0e377917d812a45f29e0c40113ad4efe12d917aa77b0d3c09153bb822a4a529dcc8df259d28de2698a36a2db07fc8b653b78dde4bf29c4c7b327114ed629493aea76713140c2809ea76318b42dc53af897e1a1c22853ad8de64eae3788794a5c31f5497053a98f7e0c1a9d3c71b095220342af859ca74b1ef418653a3846608dc33a8308a74320ec38d539f806202fc11982f301c94e7622a82a70d021d2a9cdc98513754e662948452a62f1bac0ff9316a30712bc25485b90de6460a9cbc5770f2a1bcc25453958c9e112a9c9c95513894e468da874aa71f094c03b538d8dde49da9bac4c526e94e2e33884af053e09bc38f86df003e210441d938986a21fa29c3c031046d4e161a88308a707115491d916ea70325dc946537f8b021e529bec4af0e2a4dee42092d9905e15dc96c8794a6f30ffc4eb53778dde0a7c38c5375830a026a9b9c8350f294dc6257936f90761c529b6c00d01394dae46488c726d31fe443d53678806201443d51f98cde47e29b2c6470d3d264e33389d513254d8e455884ca6c3123424d8718a6bf13dc29b535d9202122a9adc64f0e314d663df9254a6af15842cc53558a660412994c56126514d4e2249351930225d29a7c65b08954d3610a844aa69719c438c53498b9a27244c353479302236a9a0c97926394cc69989340a68b13ec067534390ca17a29a0c0c302ae04ca07fc0fb01fe00da99fd16b01354cf648088ed01354cee474809aa67306540a4837913ae1e2c3be93378a3a16ea99ac0a122ca0a1a999c7bb0a3d4cc647d930aa65f07fc143532d8d26117a995c9750ace246235fc6590d7d4ca62fb8598a2fb135c8be5327854e0272992c061006d4c8e474809ca6434c0c225531f91b62604229531d80864c4298dc975089119ae104866aa633))) (q (ReplayFast.packedGroup 6 0x1b8c3748992ab571bbc25794b9256612a2ad4d5332aad4e7602c916b13024e7404e55a7846e007c10483030f29569604786e5052a0d8c2458953120224dc09b801129ed4646022919112fa24dc2f8866103fe0a4c372918929ee1c2c179835f101a0f72a22d27f00b251144c555a380a614a49a48452ab43159c0a98132a5cf057c2fe856125cd567e27289e70e0d567601f8448ab37185c2704a2d930245ac02c8a2d013656662919512ab2f014c22a5595823a3192ac8c25b2aff25fc472807aaaf71124a38c9bd0b2d514e3388716a79f15fc29780cd0a014c16256862509dd4bf64dd90e392f2111a86ec83d0e2d430e2b9862128e142eea29828a9cc701a49e74e0b834a052a6edc76509d1037606e88412029371e04181e90239139e30b84e681bb1df43d68845106e1ed43db88410f7255ec06e80430a22371c6ed82df200a382c7e480bb205d376e3be87ad108a20dc3da87b710821ee4abd80dd008614446e38ddb205e02ec80285111f92382e206861b1c15396e08e89fe9bbb1f547144ddb908a1ed43db88410f720b7400f8ddd0f6a1ee416e801f0efa1eb442288370f6e2104abd80dd008614446e386df0db21a047318e5b1bb5425e0f98f6781060472731c46d08ae27fc0f992169cc315cc26885e89bb7444487190bb01760bdc84b861b1bb5396e2888e610086396c02c935308a9398681184c11cb740bc0598f969b8f185c2248ddb1cb639844bc87d5133a13a4270889f110a12d47058e6307fa21d416f8d53042e0b7400f90bb2b22430a672c05112a1333e01f93ba9983084485b4c5387fa56524b2c99f09c10376abd87b910821edc3da88450b5a259406e8c532029311e6728c4701ae3302629cccf18a63394802840d1f91333e16e82df003e4014667815b1f91333e66782f71fbd333e2888cce81bb02d43db87b912ca55ec42087b5108a0374058901500863d6c7cb804d2609330606a8dc6988f311c60a4c1388824bf206ec5ad18a603747b39093022255fa06ec5f5021e304c60b80d301ba330428890dc9983304c20682f7182a075416e82df1222007c47993d3216d314e6608fc8988f311c06d8c52ab27019c26a8460a65b134c9964965908a1ed442087b92af616b440689652b2556561a9843499d303e429c4cd386560c6c091496583ea3f244b28cc182b640124b2c0830102041c2fa9005081a075448889651956565c6698ce905ba33041089594ab2f0eacaca82dd19c5565600f8fde8757085410b83aaa54b4a940a4559383ea0472ac8c6930db1563e02684bb291f523c03a53e380324f8a90bc353242e10d2ac6d19b0509562e22a946b09c54f260a493c90289562625a95878c321382ac2c0310471560e30384e0ab0313045164ce5982a332c06c8ce4aaff144460b557d89761382abdc841106e413aabcc18524bd55de42388450ced55d62d287b7109155ce2f0840910f155c629b89feaadf0e741d183911b7935b66b69525196e0e0c65d556d80763d32a92cd6d070e0e346b74d49aa4a35343578d48aad70a7ca5f5569809a4cfc03b5567830a0d8c6955565896e35de2ff84e09adb32e46b683991aed4b7e41b92de9aff55946c28d75070635faab2d5651aee0e3c6b7556587120e6c6b640f7807e4c84ab040f381ee03cc01b5563a46a1382ab0c03f00e9557e25d809ca49b12ec026924d013955764cc84e2aab7198432c90129bbb3f7c80282f71bb9444e8b4916b098a444aaacc901133d555e32b844a9bbb3f7c82390150a22196c6ee55558cd215daaa9c04d00b23d4263dcf97208231ec7d8555181863e02aa7c0592981553607e8036aa971a6423349e38872278aaa4c7bf0615551e7ee8661208d551641b87bb0b6d550e02680988ef328ac3e183f329ba1de44a8554190462744517553f87ca0904a714e2f9c5e54fc630854518cd54fe2a485471c7138be7168c5f0aa238ba8e1c241238554f625d809eaa77016426080a09beb0e9c1c68df4aa7317fca9bc4b709cd54d625d84e2aa6748d42715531a46a111aa97c043089150ce3cf9432aa5b235c514552b942a27eaa94c7a5104134563598d14aa4f256451055258d761ac4724552389461264a90c7cd0f961d1aa8fc04d00ed547603484629ccf127c252832700da49b272cc6c90fd531ee0618c7a9caf45ac8b74c7ba76628268b38a0893ff31ec4ff8e570a8e150c7304e579cb2153473349ff8a9e27fc2a48e56aa371a3c2bb4d479a8e546c72086b91c99546e35b86bb1c85351e6a58d4d0d6a351aa8cc4cd09dd545e37184b9123154560bb85230ba1544e0bb85eaaa23542c4f653418b324d044dd550f8ac212dc4aa544181225102a86d5092a17266c4bb931c8b7b016422a45b78b6e12442de55098c161382a07c14f281d541e8c9859eaa0b215c2e7550382ce214a2ced2d101ce0e3c2ce55018a1a4ca2a7fc9bd0b3953f626285cca9f711244de8598a6734ce40a254f993321382a7bc6e5051553d60298452a9e7182c28484e129e348d42244483821a053c06180e111e245ac8b48482a9c70cfca7154ef90f221cc18d94ed8efa1fa238fc6d51ab91c5e38b84930e3d53ae126869ea9d30cbc35054e78ff217648d054e58afe051aa71c25f23f747ec20c47fb8ff61ff425454e186b6048aa6fc1dd014a06d2a6ec3f310b5536e00c80270475) (q (ReplayFast.packedGroup 6 0xdae5e6838507c6102c20a8771152e07a41b58a5f2c3a15445f6477182ee2f340a6812b03f65344927834f17ea1fccaa48bf1175e22acb2d4415979a07141c280951f760dac54b812b1f390dae5e68385081621f41e88bf10fe645845d787bf06160d444644283870a0f8c43e809505060da4566812b152e07bcb188bf10fe62fa4b31858702dd0da60f2921f24b658e45fa4283a9a20dac927408781162c3c1c283e310fa024c0438bcd172a13b404280bd05aa06e40f781e5164a105c54b8acd12d204ac4ac8368818f022c00d802d046e031c587838507c621f45f4841312d22564515828305aa2c94b2a915f06d72fd43f988ad17e10a0e5e68087972a021cb2786d517d9031e1a1834117da297c3d9826f0cfd022e5f4967b082a531c4ad896d1256022c152820d2c860b6c1688aed164a0cfc120967d04ba2fb43539628811759ec20a94c712b625a44ac83e312da2854495968117e21fcc1b5924f12d6274420582e506be21f404a82db05a22bb4592833f04820a0cb418bed11622f348b08baf0f62022c3539621167e0f643d2882110465a143b0858702de02ec05a8e971ab9022e495828f1476022c12e825f007a5a143b887a5062e339410f80c71246234ab42c0951046161c2c98a9702de07a40888a5ead071e6435d87c0ad0321f44558bed068659f41e78b3f28661aec16d8aecacfb0a9410682db05a22bb459286bb2cf3090412e54c787020e241c18bf1167e22b445594c7179a59e45f6495b87c621f4b3f441587c621f45fa9681146a482420a895b152e0e1cb3f495b87c621f44ad8bcd2cfa2fc41c4967f85b6104c19f8aecacfb0f4c2d6967e92b7102cb3d85f5118a0f4c152967f2c8616c4a638baf0a9a297a20ac87d17ea5a0451a9209145e256c2058415152e07bc5e688c507a659f220ac1b907c60e1c20a567b90fa129c24a809517d21c5438c883d239a20ec5ae967b17da59bc45588b716f22fd45e683e32cfe06e4b3e8a97070e5a045178a3512b6482420ad4d1082a04ac1a08acd03ba297ab40d65505a22c92b3ec1b9012a47345ae87f707c607a40eb8a5f159a0d042e2885d146a482420c567b812a129c24a8715107a47345ae883b2cfa2de4b3f9681152e07bc0f4967aad0359fc04a83871f4604ac56681e503ba59eab3fc09502e22a5c1c392daacfb129c24a82dd0e3159ee5e696798aa2297a8e1c97110413576172835f16f206e43f596211aba19fc19a83d915da297c0eb91c301da2b32b3bc095238e0df418d877d0fd559d63cf82fcace70d2cb38c7b9060d59be45c8355181559b61c18b3f0f720e0c1868b3eacd7297c2a78baeacd316b431d5667805a006c11d8fb6accb2cfc587827d07163f92863cbf10e020e4c86356638e022264412561f96ba0e0459f809517e20f643d287f32c3d59867c281791f3d597e7dc965d85263f22b2dc54b17d958d60b59634acb309b411b56578f5a1f92b2ac72b111a1fdca6e5653812a3d147a583631e99581e04a9606aca3101c43c564f810e2fb43d98d5c810f15142a88bbf14be021c8ed564d9132106ab25c3ff0e995926016801b2c8f4e248d58238ac8b1eb48f55643805a006c11d82db0471590604a83bd239958fe515885aac7b0b44580563ba33645a414482850912004409b541da83a28d2b1cc5bf2c654f7626393dd262d58de3278503089958d641f85b8ac671fdc42e5631812a0f442d68170ac5f1efc8e7562d869a1ef4115830aac5711a451b56298f665882b13c3fb086958960dc925b149d47ee19f91fb04b9588e2d891a7238958861a887eaac3f05bc2c38822ac3b0d443d98306ac3713049ce5619894e1254b0bc29f0e35489e9138aa0ac2b21dc3a35613862e250415c56118f7e4842b07c83d0e355836495825cac17279c38456099456249ab03c3ff238d5816423871aac0702d4090560183fe4622affc441088633a2afec8ab181557ee434819d0bdd4d1e9a385ccabf323bc4e655f7945a2662afac04705fe09c411955f3abae1552af8c69723a957be4228794abd315cc26595e8abdb15ec2f455eb818e03b40994ce5809e3392af4c61f0bdd579e8b5955caaf31314abc55e58f2a4a9c22294b8abc7184c2725293933a4a4aae2c0532b8a2872af0c34f0609577e08781cc8417082c01b473980ce268439c89f309121ccaaeec0592539576e2508036abb3182c2868e24abaf26b44ce405580aa05f404d55d58f66495299fd33f00e9288e51185f2aba7013496a55d1931623bca1890cea587006496155cf804e19e423153bf807a4efaae6c4bf2b2d27d639a893913e9572e0308462ab93191c34e5347939a23bc04d4079a68e01e2ae3c4bb009a138cae2d47300ed570e50e93b9a77226728bdc56702f204d2481c3e52359121e029917b268e4a72242c4850026121cadf83631206570649b828aab7f0d8c0ac8136813305e40e88911121e23f48b5809f013211fc0058132ab7b03240c88144ab7709941038232ab7319d433687948e7313544d0899913e626d42e785cb02ee148c0548467054e1a0439c55b78bf254daadac2b12499527e25c84b7220924ee248949e853309f41b482991276257aad9c47b099211daa32c03f133626644ce89771302237ca32844aab6312e43ab84e4a54b02542c18373254928b62608a2cab5f186408a958eab5b) (ReplayFast.packedGroup 6 0x5940a253cd8016244447980e0a7330d6c3f4534789765422994c6192bbd4c3e2648460a5b74904aac915ea59b1344254529baa2e51da48fc91f1269496e2849328a4a716842545249896e17e42705241896e560a917c5230ab548a602693ca944315842cd482391b22884411521f88864a6a907c97f11ca45da902c04d27aa4b3a8c3c14f285945862708be597ca266a8afc14f27d544f601f94f2a19311fc27050c78c2600fc28a810d02ba431693288e511f2509282cc14f27993a663d887e49d2f12e43ab84e29abb10ec2b084bd123135663a5874908121bdc5fac5e110ed2fc625a88df133a54225f6c05315d925962cc84b7232625925f4c25b007a571a5f2c97725192f364bf88e5259d2efe8c3844a975f060426285fd0ac24d1a5cac4bb13d92de6026945896eb1584a024b5d8872490259fc6e30ea61c1a592c76114392c3e1de93788e9f134426b869c8e931d3c24d8748836759d40d9943295fb1104035930e95db12f49cc4ad58cee12bc28f4acd81f2047a54bc87923fa0ff41ed4a5f8e7e1d142544a3b8fe6208a51ac7a10fe61bf4410496fa59a4b6a4adc0952451217e12387290fb51dc61cf870310410dae3cd86b905070d1c3e0408ba492217a043c4a7092a00b400d849d010e022c587828317da0dac57682df05aa2de45f48719164a227c3b8827d12b62d747f1894f04762fd43a6922f0e562fc4380913c8ee30a0c5f6836b15da0b7c5bc8be9113e021c7fb436b81162c3c04384a7092a0dac3b887191fee256e149904e8ee30dac045801b005a094c11b80871fc50dae04584a7092a1c645f4828317da021c44f8891113a22145bc8bf1179a2fd4a7387f9177e55d42a08bae8507022c04384a7092a00b400d938904762fa438c828317e259bc3d68c0b16f20d645768afd1fc622344518bf5179a253c3fc94d3109616b41ea4283892a129c045871917d22c3c043849d0e020a0c1b58aed05be0b543658b79164a2f943a588990e5244f21b5c2830d4e022c5878be90e02021c9c48b3f0f4a0e9424a84a70e3200b400d823b06722bf417e90c5129a22644968b7904ba0b5c1208b248507022c5878be90e0212542538719005a006c0439389047646ac3f68aed16f22bf444c90c48117021c16e8b7901162fc4b208b5d05060e041c183872cda2cfc54b829f27121ee4a6496232cd62fb2141c2dd16f20b4459283e505b62bb419f8be9010e0dac1418bed0d76227c209877112da1be4495967c85070dac0458bf105ba2de416d8aed067e2fa41688b25010e00b400d87ad27121f9411c86a7054a1be43b8888d05062fd23b8c3e50126104c864905912de0ac41bbc9fd0ed10dae0458bf105ba2de41688b2507ca2fa416d8aed010e0f3c1e98b3f152e0da45f68a5b01aa297a1b4c33f0d761e7c44f949a8507021c253849d0f5a302c3f2831b23ba1d2c3648b9481170b745bc82d1164a0f9416d8aed04820cfc5f48087094e125440688990e2a022c209896d12d225ac50a8a2b13a25a0c92b8bed17ea4e244a78b3f2c862d7417187a5054a1fcc1ec961f03de02d40f481d7179a297c56680ed062e5a1474c408b894e1254406871505ba2de416d8aed067e2fa41688b25010e0e041c4839b16ba2cfc4a7938917ea2fb492b96092cf9021e43e967b010e2d744a78bf5011659045f882db05ba0b445768b79164a2fa4460833f04820fa492b8a31146a24ac904967f07020a94b3b820d0d4e0972045c08716ba022c9028b79161e581c5928095239a2fc41cf837715aa253c5fa887d05062cfc19b841317d225a451592568507021c5ae809501160df43be91c706362c3c016801b050608dc183408b961e021c5ae894f17ea21f4049838108562de41f4808b245e2fc41418aed067e104c4b48a2b299a1c841b483ff17d20b2c393824d17c90da6045842b161e0b84141c08716ba48bc5f8894f17ea59ec253849d05aa2fa43a68b250e02031e395904c8117021c5ae894f17ea10ac5bc83e9070221f404a8b3f066e104c4b48a2b01160b545f48b2524ae2fc43ff83bf107e0dfc54b832b06360354907960314bd022e5bc894f17ea0fa443e8b3f066e104c4b6894b012a2bb457e82fd0f4a2fc43ff837f07fe0b82043c08716f210acb3d808716f2022c16e8b0f005a006c16f82d7046e2fa4592967304fa431a045c08716f20b740438b790856599416b8b24810f59ec0458087167e0a0c3b88a5f018e07bc1b540c7967e0cdc587838507c621f406381c1159a50741b44771850600b400d808b010e08ecb3d809303ea2dd40638acd082a2bf45768081017a13b45ca4415812a024cb304283810e022c587838508160d7c04a8bcd05061054566877103d22a5c1ea812b1f451dc61af840b01162c3c1c28087179a0a0c20a8a5f03f62cfc06c8baf0ee22bf4576855117da2e544acc7b10e3d1dc6016801b04763f441eb883924a6151c27b8bbe882b2cfc0ee81d714be0dae06a8a968507021c045967b018e07140e58acd16ea297a063cb0f2cbe599a043c08b161e0e141f1840b06be21f404a8093018e021c576833f082625a44b58959145627441418bcd06d62b3420a925b0b7e58cc5fa91e508122efc0d685471ab2297a20ac2eb094e00b40ee81d714be15442a6854717da2e545d78bbf0f920d443d9961d1cb213dc1ed864d24e5)))) (q (q (ReplayFast.packedGroup 6 0x5e8698e89bd2f3f159c28a81570b315e76a9c979ba8d62bb2bccc7cf0f9617b2a25c09128955c0630b9700af2f51047f85795adf2260abc9c99b2f2351047a5578f8dca3d2abc6c99d2a715e2e41f88c8af134104bc3d6fb2ac95e1614b803f021a0bdc0ad9785231127a622589e90e155e1600880deaf07056c07057818d8a119abbfc5230bea17aabbec68f0e8d5dee37184bf12315de62889058aeef00fc086931d0a2a0574a1457758a522e3abb9c10f2dd55dc61fe88789367148ca7a498f931e26cabb7c4b92edb1d5cb89576b807e534abb4c7610d02278abb3c2a70e91579641588372bc95d960299458a9871d84a615507a63a14540ae950712f55d8e403837ca2c318648b057618a465ca2a48c619007e12d4a48575f8d36119ab55c15106c65aaabaec5090c165a82badc99b12ee56744ce88df1332260425a94f50a8650e2bacc03f096a53ca5f2cbe509c55d5e01f9176aeab4fbc3ca540581225012b9ac1152e695d4e0ad9751a8b2002ca0054638ae6518aba7c69308cd5d363718708ae9721ac4055313a6260742ba4c74308cd034606888caae8f274c4ee8a06ae8b148c30c973cae8725dcace493192625c32ba0c6032e7f14a4b9ec10f2e515cee8c38fa8ae730f3411c57378a922f125dfc661177d5cd628491aeae67219431088c6ae630e6c0d9572fa4261f02b96c2eb05de08e2b95c225069a0f341825729808614448d75727808a53cab92c2eb05de1e0c3c8867704715c8e50e92352ccd5c8625a971cae3f09c41328332ae3b1864b7d84e0ae3714a42e65719896a5c4ab8bc0f506655c562aa85291fdd5c4eb7d84e2ae2312d4b7e570f8086112ab86c6e505264cbab85d235231d5c2637192eca88f14242b38153288d5c1e2b381592b495c16b7d9538aaaf04040d852938ec2010caab897925255c0e0219556ae031444b50531382ee4c4ab7fc031046506ae0d582c922955bf602194d2adf7266cb7cc9772a5d5b3626a96ccadef206438456f58ace054c2cc56f381ea032442956f1859206ac8a152e7936e4b9ab77d2e3014a475211ac26704695bb6064814aadd7056c0ea56e98d2a47522e6c17b0ada17329aec08f0ada4d748af56e790f21034b7353f982ba4fe2b73c8571c394fe628a93f8adcb15e40a356e385fe5a02b59c08f2d655b860b485b6acfb1bbcb3e56df881a07429f6c23127d94e1e00e9386adbb0bac177823aadb735ac234869eadb3052c17880cd27595b5e0d296d5a2865b4e012814aada310a41ef56cf8922128c38d56cd8f9a1f3c0338466ad97064c0a353418a2a4d02b64c4f70a2d139e25c875d09cd44ce25c84b722653dfe2fc86111efd5b1e15096c5908e1c5a854c5f90c2242a2b61c7cd08cd5b061509604a7d307fc9f45397895e4e5ab5fc4af0e2a128c2d95661891a5982b5ec4bf29e95aee25a946580a65192b5cc4d9058a5ade37792a0ad6b590c92056b38ada2462a02c5610dd65012b58c10d25aa002c06f56af80a64a72b56c26b2d215aae2b6817b02695aa617882ed029144d6303861d22695a9e8e38cdead4b13640d282d101515a8e3dd851ca6ff160c9bf55378c0e54dab50c4492d3f48d4274569d896e53cab4dc4910e3b128c38e55b7933656dab4cc7d50ab95a5e3dc8308ad2b11ec2315693804200d4119569185fe007ab47c48d09361c72b46c7bd060d5a2e1eb968982ca0dfab43c77d0f1219eab42c46708ed5a0e3e7810106655a061eb813d07bd59fe41e94bca9131f34a44567d8d26017ab3dc65b2c3d59de8d982e0aceb12bc423816b246d4be626192f89d0b1a1c3ac88571d0959ce3da867aaa5f1444a974d5d9aba2662ad1c44b246a4922397c4810e5d2efe0228bbea677130499d533d82a64cf2998c04326614c1e0479306952f48ac54b47718f421dc29eec2b127b955be25e95a2a88b1304a224299870a0a62a92d56f2a4959b625a89eca9b312dca6c53d380864f4ab35c03f259d58ce14f963283670cf40d955bf8ace56fab11c3d12c4545ee0a9917aac93467cb2455fb8c4e57ea242c8912d05005600a8484a4ff130493f44838076120a733c3251ccd533e1a594cea9bf1014a6f5667808a4d3a9aac03d269d4d2e03493548c8b0a7c9a5443f887e19124c8c43f132108161738204a617010c985485f8d52217ab32c33d2ce956ee02395ba8b7b13042de530589964c12aa5c4d32a9539663d88e58a61b065c98652d182ae4b42503c6ad140d4bb6976844aac230f0cb085663878a59ca52dc8b714b555261a79548a9931ee4a64523d81f248f2335c6f50cd5480e3e7920297ab1ebc5ea566189361c6ab2fc6eb0515596e25d9658a2cf459c09c5659ac86138ab02c4af2c095956184801eac9f11042545643a46a112ab20c2b103024f72b19c4af04f2011c338801f26ee08dc10382090e2e20ecb2080272c65590623686a527121b62b19d633011158e641d84af0b7158ce52d86de9bbb14446ee56318c3255f2b10c8472839587e22592352969582639585ce8e5f15842fc87250e5e56dc91c85ceac070ac414655a98f7a19da5c1cb830e8d560e0239658aab3191c3639148a9cf12eca7954d38ec256a2a68c76109c5005e47b8016a98f184c2cc549b821a037aa3bc62909dd50e60299560a85b12d4acb541d8af205a42dd53eb82ba50e29eac1970afe) (q (ReplayFast.packedGroup 6 0x3ea42bc8079205a0bdc7668ecf1d960a448c486630caa5eac17b829130ea4fa41af836106ca0aac0624017802e037a062c0ad017e0314060814b13a6067c0d188d104ee0cd412b8305023630a2c57c0ad1ea5121e01e8486affb0d8cc3a448784b6121ab57d3512d5d4f1e40b97fca4f70a4c7a5407980a6096c03c929ca10b62c4c5780b32109421e1a3825ca10b1be40568f65210a49ec8c7897d12ea4f1c84358b1b16662c2bc2d18f12f623dc3309784b16702cc05680432a5e25fc47291771ea54f1e49882930be226049e395ccb16302cc8064a21a80a26dc510556f8ac255bac57c0b3211562b61c7965eae4b60f414f9724ab3f0a4c37286590ec2567ac55c99b2481174625f88570c0214a42e8578d8faa39c29dad78d276927d637589f527d162a624d848d27415e364c2978cb14f62947e94d9195fe085c58840df8082056c06f4d3b9ae634ec10b8d9081bf0bdc06f5239a4721742c52c2931fcd61d60ff965eae130bdc10f49e7b0ea037a4e3c0411fa517364f397e48b17162c22341338a5205ec2e6856d02a227144e388fd130a61d40995533808a59ea411d533231d080e8c7897d126e17c44ba86e30cc2130c0228439012207fc49882930dd22464a7b93c723125c244f48569071e080c17d88229d6b3a8474f83329d673ad47598332ace7111424784a10e3659cc38c58a3808e60f2c50c8fd138a173ac4fceb305223adaa17c045285e4fa2b8ac97d12f624dc4d7965f2e2a3fa2c4ec6130bf23f12c4dc8571fc526c647c89b0b133603c8255897b01e3f32c4ac4b9096e410ac49d1871f8d624680181511f8d623e1ef968102dd60363b2980cb11b0bdc8c4588b9c4e31942a78e4cb113052c0a2816506f157be423843e906720ccaf756f382d25bca89ac613226947de30a91208f0b1e148fb4cbb9976471c6b64cbb996e052465d89d707363312c43cd491c9a391c3598d4ab10b23a4475916b12ee237c4cc844b2632138ac41c78f0cf504d60988135002212241455881881a186c0e8587fa36e1e3c28e587d8c2e5a62c3dc60d2d315fde00f93872fed56861358263066531b60bc8c6d2b41614ec299666b0f305dc99f530f80c211ac9875877896a1382c3ac00b15d9617ec2f952eb0e704442888c5cad7f20ec31696beb0df0b84bebc31d30dd1b9e3d385070dcd593e026897512fe25e48b588e5133a5f5aad9d5b32c9e11dac38cd6b0db15fce265861f2fe561be18d82ca9eff07e41704f7d9efe3dec3028f7cb0db11fc2408137826e0044145586b86be597ac34c81b2531619eb63837913ae1bcc38a586585424372c31c4a30b754bde32792f6b0c338dc44c8e02b0bf4d4493f585d9036167ac2dc4c5267d4b4e30f92d2b0b319ec8c054a9927652a2c2bc64f2d6961562368460b0a748d4abe569fad3e112abebd295097655f404d81070bea5f5ac28d16b309f2664acd5505898e15b40c29504b09b0604a24584b86b6047aba6d74d13ce139abb3c6812ecd61269c487e90f5e08e2c23c3fd0e99611641588c4b08714fcac0539d8982135c9ce5839857e60e2c20c7cd0f921b72c1fc37f07ad60f617582ef046560ee2258979133a58c2c1cc2c3066560de314843eb06b131c04f58338a064fc2c18d16f0e5216f2c17d4770fd21b7ac16c25b28d960ae60587e90f6216eabdbc2eb2f6d60a60d492fb80ce098c34d92fab04f12eca695825853a05a49c38852a5bb1a0496e582382d20512c10c29d003e0b842159388add31f8c0d4406580ca5ba2c0fd75b1439607645b9388b03710ac170581992ee4e52c0bc7632515605637186570ea64bb2bd9d4052f65604e40683d6ad775aec50e574d90325d32b56c29d2d596046bd389f313423a5ac07d6fb09cd603630284de92935d6c74b441192921042c05c693265a54743a38b830a6e1e2c43b5809902e5d32c03c29d05c160164bd88f701d1600e3de925488cb018423258018f162122995d32b26395ffe731853308cd5ff637187550e095fee37187530e094cfe026933eaff31f2c3a45381a702266abfbc3b902915fd617582ed07a95fce2b98a2cafe352f43a657ef8c2e1d8c26f574d8eaa5d32bf6d6fb2a695c263aa9708afd7115c4ff57e98f921f2c4634a3789a61a4c51b951d2fb209dabf3c6e30eae1c22bf2c6e30eae1c1abf1d37f029553c6a7884e2afc323ac4c2927eafbf275c88c88c4afbb0c7416557db8ce61ee400f4a3789a61a4c51b86dd2a3a01ac3f183332fb30b0c4338748afaf05dc0fd57d58a9a55f2be9c7d10ab95f4618e8120af9f12ac3149518af9b019c23052cb902e4b2a21fc57902d216e2101c203087d51de2559476a7e312ac30f93f0a73f00749cf57cb8ec64a12a99c757097254cabe4c6d308f55c6e301971aa4f74274330908483fb00440fe927a944317f451056e1907e5b82b1dc3632c755f1e0b396e4af8b0fdc1d989d6af870fac11e40d181a201d2be0d2e322951ba6374856b12315efe35c8d10af7b15e40a557bb8f6a19f2bd3c4b92f4d263e06280c3131d5ee64c0942cab5b1d0c2f446e78dce56b2bdbc34b06655ed64bb918e96bb1d845ae53318ace4cc2bd9c97528bd5ec6006943cad67130cb5957af92ea54babd6c6230ae6282abd5c93512f24a3289fd13f02955ea63a186d8af4f1b8c39a57a5897253cabd1c04b28b1) (ReplayFast.packedGroup 6 0x27c92f944905623a447628ef12dae535cc2c546186460c9c17682f102865184b544eb5a18e3a94191832705da0bc475a986b0af205340a58177036a62dc74d8323064a0c6419384bb1d663bc4158809f317323b448a9328b16f15e404a950109ae3af47628e9b0dde586cbd74eb5864a0c8c18c83271d6962d614f96d6b16745ac4cc9508ad6f135cb5b58b1807e539ac57c54709c1628e26e80bcadaf09b4c5150c7a18e3a928e9c11123a65162992d6a502d9431e99280ad218e3af476294911d21431eb6b80ad1d7a3b548638e90adaf3b7475e8573064e0c6426e832506460bb4c578eeb018a3bc416296d7230e3ad2c57c5730126540477898ab89725c72a80c4af276d278e3b289e2a64b4c94c55832506460c6419388fd22be3ad2992d3251daa49244cd89b902ba5402c56c2c509b61bbc3a558a1a9e63af2992c0ad05da0bc42bc986b029605340bb86071d2204340e68915133e4902177c2ef05e21104992589b896a014c9dc89ecab5f00ecad74cef99de0e3c66c407f82d261aa03ec07d00fe49b2c35c5792d5161168b495beafcb0a84137867128a60f4400f57cd895e4eac42087168417019c26a844101265f3423192030d2e082abe1c29d108e514abc2c66f272d5be6170831d065210d2b73c7eb13fd545e12d807a801300240079516ad7b0e84bf356b1b1363f6ab2fc5330a5e1a4434b92de98bf019c26a96cd04c609ac0d48c5eabe30b448a5557f919223143f18869066550a621187e8a5bf46cc31092df0f2a218cc22522f8d021acc9178466a6d710ac460528da6be16ea672c6490d3d21663de8794855f0b5cbef40c5815a031415788591e9e010c25c80ad29a63d6242cc10d018a0abc3ab80ad023a11ec63242af818a02b4157976f1e9d0abe0628017055e5dbc80542afaede1d5c25c86e3021a00ec271899b134226644ce89a322f223cc49989f311be26b448b92d500f60034004800f00a2013c4aa82af1fa6095c67296b1029a053c42c8fa4a2e3057480748598abe1d5c25c8859202206940a398a530d63f9a672c21704225f9242ccebb1d7e1b8c3748569314a3f9c38387092cbe50f43d086532f850abe02780511d763afc08686a7041a0abc807815d0c2645c2157c20d009e014475e8ebb1d7e0434b6686a7097218648b8815b029e3fe47d295f11fce148c2ad85550f3a0d1c12e8927125e339450d82af0f82216439b5191a70e05128b8c1d5039a0cfc1f39170818b005c062901a840755fc8cc40c5815a3d4c06280ad201a40b40868657201a135408e847b18c661ccbe687bb239d031600b901b015a3d4c062900d1fae043401d8661040640a40ae851528524c2a101cfd7201a3b3c76580670b0e4a347fe91871f5205a47f5820323225a94815528da01a5e147eb40c5815a3d4c9b58017201a406c062810d1d9a3b4494691870a2225ec7d489af2be2148cb9e85590bea186c3e895ef206557c603384d5053a5f3423386c52d794dae0568f531ffa4dac14a8feaa6d74dacb9d900ca6d73fac00b901b1ffa1b8c806803f315a4bb4086815b0c9e62840ad8ecd00ce5b3413787212d4a0b4416e902b229657c40bb81a325c65b9c81987e326d617d40e696f9122162b6371803f021a056cc5798a10c9e112c4f4897d12f625fc49b88f711ca4b54b58800d3159628613798a1003d62be76680672d9a09bc05682d1229657c40cf98af25c55b9e39096e6b15f3b343aa903323661f8c08e835d314314441799714adcf21f4b735451a8a253d2aaac66f2aa95ff624c85baab6f543cadb55c380a6570a7b0d1871ec15eae148942eae7f00f49675715b00a112200bc017015a3d4cbb2900ca27f1364b5281a5004a44fab5ec57904de4e1c00f81692d7a052415e83ad05c15b1691282e0a8d306940544017802e02b4a3497151e8d5af6b5692e3304951a6bb28016a10b15fc0d29468802f113c0568fbd002e42147ac875b023a11e40878c64a10b50648094017860a3ef400b96c5015a0474029810d25aa236c46f8981133a50b4b5e852321095b1602984bf053e514c96a88df133a27b432a900f107640621b2c99d1439005e1b280171fae02b47a494911f6d005eb628ed1002d5b16b628365089e02b408e847329221864087973f301e14446308f571ebe3174bc5c6210a315c5625f971cada70a447a556c586ca02b4bb28f46abdf10acbc5542b895e57ba8c4c83b0e2d421674b8655097e27b481c904f0c322bb427490410e521884a5080a51889317e16a80a8985305ec8af856d3141198e0ff970d29ee0a9c1af96d301510d967e989c7097e02b4182805306ca3ef4086807511be26744f6900f0caa40647de810d089e04742398619263e318431090108cab18743ae84e886cb3c7400b4305815a3d3a155c2912ff9005e8068017315e046e7e080c5aeee40a203cc57f034a051200bd00d210a62bc81780171f82211c15084af00a6011421d80ad01263fac04881ff1d9a043403c902d2d8a5b04b6796610c9e19a433784a1272e031408d8fa90186053ca15411b889e05a4a0e80cd10a6473c0d2811d08e6317c294902a818b04340ff809100a6011421d844f018a3ea406188cb11b64b52062c847095e05a4a0e95ef019a214c0a485030bea06941af97150899005e7e08feb087601140298ffd012207fc08680170186))) (q (q (ReplayFast.packedGroup 6 0x4ababd3c7572f4d5dee21d977ab177010ca734c6d933631b44cc58b98cb65a7abc2c6692f0962de22589bd0b3562ce10498a18d3219329d8c83b2d9e4ec2c4fc90b03156236271947325294d3601f88df12f24d34a8f548f896a523a862c03b0c160444862586b8e8e2e0c959585988d254629afc45f2a3a4d7ac22c5db26bd162e32b86e3087245e44bb89550b165fea63bc88518ed606691d9580ae1f25dcb87559989221234a9d95992b01604e3a986870dc612fc39a5739ae7208dabe8c40710e95e6e28897478a1a403ab98ce8b23723a367458e8cae135cc48dc8e8b2e115cc6442888d1102387a746c8991d193a2e44f88891d155c26442887f1c353a2e44a8e8aadaf402c02c8f8aaa8f551c32b865b1fbd577e30195deacf700ec98f53d782ba4f5ab27c8ff2a4b23d49e9551180a62fb44c5899391ca4ba239ec73d049a339231fc63f132553eebcd84e0a99717fc27094ada8d649fa9d8c83b27615186c2289b6a89f02c400b53498002057400592b4a68b05d4a7252cd8afe025422092cca18b14348624c6d91fa45ac6365309832e540a983c1a50bdd4a863139308a4bf15ec2be84a309ae2194a5f87190e8e20d4a27523f92ea4c725e6c03f009a2f328bfc83d297d45ee2f19748a18712bc861464b8496192c35050c782f25122778c4c50a524d24ac04eeb8d7650ca76ec8952e613b160e094ca9d6f1f1431e97468f271e4c3c185169adb347468c88871a1133666b6952519b233241c28cca99b30e5c1c58cd89d5b3ab46684eb59d6a3adc709888d1cf13ade44588a31c413ad644f889d110a385a759cfff02ae3e8a756c38b07463372326c6f10c993a9619797d0827703ec09d93449d3f4c0cb334d318ae64d0c91f89728bbb3f1c0ae90368baf17742eb84a89a5712bc41d94be927338dc69885c51ca1033e27f80fd019d24163d887e8826f241449c81369a4f01f478d4d25a95a50b2564c3fd07ee202a557c9e5000a466ca7b4aad80ce135423141299d7a3bac557864f1a4a2ab47568e9f15920c8c18c8327064a3acc0ff8091008a10e403e82ed016a02c47488e9b0976013422589752c9e45ac465842905ba026c096989f025232e2564cd250c9e3ab41918319064e0c9475981ff00fa2b2476a816b1d6e627cc464ac99a4a3ab4022807d0162539c74d4aad9a4a01f45568ac91d5a3b5476e80452d392abe5578d26955b15fc17682f115592abe1918319064e0c947598d251d5a0a3c03e80b501620b4416e8e911d3612ec0268d2b1de22abc8bf4d2b9d3612ec75680450f1a0c8c3778d2b095e4dc477c8ea510ee3b743a4874d0c0a1a04269957d1d8a26644c085bc9d4b3be403e8783063215cc31187e92b362dfcbad8c131d8934ae6958e9a9a77135c9504d279a4a01f419283231a4e3ab449d871726c202d40588e911d3612ec0268d3b05c20a9c165809d230223a425789771d4934ee03e878d0f060c8c1758433085207e40f18ef9313e213469d84af0c0a460476e88750bdd349e6938d2500fa3ab477880450162460474d84af1a57539c76a4d279a4a349c7488ead04f20114b3d8ee29a4f094c01f8d2500fa0c941918319064e3ab47598d2b0eba3be4c32989f1a4e24d44bc807d2b3a140cb5f8ea5a8be3b52693d3171a4d34ae03e95c71a4f02c474d4d2580fa0bac64d8ee3316a3a4401f829f01623a6c25d8d251df21d94ae384e304a6266cc0c801e9a4b01f414f80b11d3612ecc5a8e91009a00fc1758c9b1dc6621404e82a708660b84129807711ba25dcace844b0a06193cb5f931d1da9326e14f826f0ce2007a64bc51d0b653056a3f94309593059cc354ac38dde12bca5c4ab98a9a138255bd8b301392ac601d811124992abe192832306320c9c1588eb2955b065c0a54a7390f622fa521c47f2579256e30980432a2214540dfc47f29f506ee25a9510813302640e181bb19cd026662a81bf182901f68638ea5013201f474d490183fe23b6020970880fb01f425d8e9f30b251840a688ed22d6026c00594011d7923b648793288f23497c4cc8b948df726e425d808d0c26054c2b395e312aa1bec2cd448b933258c20e8c14f265101f61918327024e06b40bc84dd064a0c64775807d1d66122c05e407d86460c9c19283191d66053c0e88323064e049c0d6817909ba29c453980bd00fa326a0e8c323064e049c0d6817909ba1e440e880bc8f230c6419382eb15621864564895b1586047c06c8a4283a307440bc84bb051e0a7475681ff00824f7499d8ef11d8a535c77194d31d7907460bc96d71d5a0a4c55740999d4a431c192832306320c9c17682eb1d6a049c0d68e9b1d6612ec0bc98a3013212bc24582a1108e0f741eb814d081610ac77c861d03a2243c8b5879089173adc1b18ab8813362d4756817909760c8c18c8327064a3acc09382ed1daa184c0a9809909160d8c75b82a1155a2aba245cd25192e0a840b840998ace05e41918319064e0c94759808f05da627c04c917b156e2404476848b04fe027a04cc28f0ace054c0bc82ed05d60a0413e9307013226dc20598130b352ae61768ab51a562ae403e4aaf955e01f4693525fa2d645a46364eb59d4a431c75a925f30b305dc17682f11d363a7c0c0814b0afe3b7292fce9b1daa12ec92f809b0002628292fc15d31711e461918319064e0c9475987910f06) (ReplayFast.packedGroup 6 0x266c94a98af08a5422e02197009c8f184430a908a9a0733fc68185411a1532ae67c8cab0d7633da68fc443091e16e428f4d1b9a36342c7238d089a37346c68f88971a31597611882230f7a0bac9f695db3266597268dc89d1a355976405921e97c32f84b2e81531f3e0a4c7d85945891e1c6c33e59439b3e5812ca0c3fd10ed6016021930b0a2a60128b8d1711f7948369068fab029e3f0ac9fc803230964f67d28157201d09960238264b27745ac4785939a072403c3308fd8a41b0574906593789765bf2c9ac4d108e9623625d988cabb7129caed5933894a127c01b565dacba3edac31c495094a16ea132c26530c55a3e7d7903702a63f1a38ec15720790fb6b4799290e3a17ba1b6c3ed06d964c654c8087006d64be5438a89006d64b667f879d1a1564ae39594dcb1df1bf4c778768b24b1aec1414cdd99ba64946864cf599ea33e271fc5790b6527c64f88e3eaffb1234bfe526b8bfe49aac94c48d092217bac93d009200218147fe4a9395262a82c92c393197d5d7e03584d32ebd348e26884669a3b348c448887f1a39346e4498d1a9c8f22447234a939516152c54958d7b1223f1c816903f31ae4082c48c0ad1f29618e10382369d67123c24f85b49c8339047594dff9f96005c7df4d9f8926618a6becd9f07520e546be4d9f9b3e0e446ff57bd869e07cc08f446588ca11842698678a43b62447d74e818ce21b7a724ce4921c24012724c81b103243fa691cd1b1a3e22146914e479a3e22746864d1799ee336c67c8cfd110a420268ad213210d32c668b8d1519621abc6594d158d76345268bccb51a321ac468b4cf599561acc67a49f193e2392435a8e469ad3020c8a64d658c9e35a46b24e7f82ea5ef40b64e439ff20a547f34e4182aa487271fce431c7e1abc7204d698d721ad45794d6595ea300c35b8bee9ac335846b48e811aca39fa682c5950b262eb2652c3f706f1327e64f8ca51a0617246874ca58b8a170c6824c9f9942327c2e08ca4b247115c29c539ba4b64e6c5765921945a236ac8fd3030899647650e8ef1a8d656022fec1810bfa1584778591b894617cc92e873f080e189443a5919808a06fac8bc04529cd58260c085610976184c474899b138a027cb0495e2b22b539c00098d2abe71424af99508b227043c60b591180a64baac87d2eb29a151ee0c2947aa79b06049ec93cd2bbd544e046916b1232026c2af9512b0b70604c2d553580b24a743ad9534b21b59acbf988daa70701642609382a67b1f948cf87ad0e291bee25d8179267a026c00988e922d6266437d590b897625d44bc916b13022674b88d4492b02170c27048259ff23ff480197111ff5089611288248117022c20c59098b4a14623cdc79b0d6a1f02c83c80110e506fe28481bf29e5501621c9404b20b12b438d518b8126136c8c559038c764212c80c7812f994ae630992b913d963fe1aa982ab1fb16b41e5884eb1f71e7ca1998f7a83e284ac16c6610cb243f29a8d27f26a2463aa04d16505094cd63759334826712f40995077a19a0d8c83b52fd9bca0e0c70a507f8bb650223c4c78f0f12161273ec03d3059324e28492fd0b3d31f63be87890cf931d66498c750a8231f26b2c6b11ac9359e22098f69ac706040bc907e9ac3358473e8d630d56359a73ec6b90d6639f29b4d3690f81358635d86af0d6a3582c38c2cd30e163e635498f0b1ef132425458f58d9648b2c78c72731e163ce901803708ba040c29d58f190b61db4c77c9fd1465435639489fb8eda27ec4ef8a150d1a1dd43e05081a01242041b190d4aad3085c7ee49c1830a55a209bc13713811e4625d8790b1db5124a3f9876aef71d343a3824d0d4151ee2ff947aa5cf1584bbd92e6aa6b51aca9a45cd8b9a56c2a47c053291d63ae51698e98946586ac73c293262d639630f98df899613baa95c7b7239d0b261649142aa4f13ec27c81489b0b237c47a94249aeb0f9cc6f4d6faa3e23744bb9354874735d46b783a9074637326b7cd751b0a0e9c6b74d75873a0e841cc8d74a6d354ac3b6497191320e2420989711469493e3f988212a4e493a76ec6b9042e3b72412c34d2ce11dce4128773104d47063e2833f0486470220dc40726d1105e455922a861f106c1878416b1c7638c1c583a507463382c71d8e319920ea46e258e387260e4466b4dbd874a0e4c6de58e1899e13babc1c10d2f05637e209921b286563761c2839f072e37128dcceb51d175c248dc8e8b1c39636e8028fd105263f92c6cc31d065e048ac6bc05931a563564cc9240b1a74904a3f93caaa6f4f2ca3f9536b1a319847ee52af82f64abab84c8552e113b161a08ec484cf06e400b406584ce0192854c61321515b6e12696dab16719b4c5957ad833a5eb2c67c29f28a512161a38484a9bf03d4a6f5845820261129fdc0fd27f53cd60948f34a7e702549f94a1fafd2287a39cc4c30e71509601d9424ab4f5cb4ad354278946509ac30c80109514fdec308e3a80e74fdc03958cd821e157295fc60b257d632e4308746b19300ec30598c78222563ac62c4b71aef26646bb584391b64ba2107c981308503464cd8999133a25dc46f959d089601dc10780d0b1875becb1858c182ee540ac5fc05910ca135c9c1c74d0e8e0a9c3409382a99712eca6558bd897a014ca7dc5ff29f5003e262808d22d6246400793caa55f457c303814f021a)) (q (ReplayFast.packedGroup 6 0x1e6e1a1879b1bef486ccf94dd9866e1ea48ff99f29b6334cc0b08fc29b1b1ffc4284d4f8f7661fa699cfbb02ba3ffa130d72f04c12e9e059944e947715fc26c9306931b438c4c649a781da0f9c4a8494b8f4a084417e94a32cf1235e3b9952d05f9230e17e99672289164e46b89a68a37163c3b943cf9132104a1dbd3930b9d04f61e9813c873b50cc50d920913b1077638892e4827b16b4cb640819ca638241a1813d1bb2020450c892d03ba0d3c1ce8d8d076e0e04a218e45079e39541d0838919fa37dc92a972b2bc21df46a7820d0d7259e49fe8db0879f0d3c1c094431c8a0d0ca6482252ce233f46a7820d070e1ae491e43b7873a363409e8dd903ba394c71e83b7079e4d648ed43b7873a3634729813d1bb2020450989d11c1238f44508e5511861e6480483b5079a37dc67e859314750e760ee8e53027a37640408a1b2412382471e88a106860e7428d88c3201234cc67e83b71bee0f8c209451b873a5324cfc439d873e0e7472a94c919f907769388e3c810338f4cfb8e091c7a22842a58e2b0f7e2ea45d3834f2a924d641c080811a9e0dac722822304621514cc38e3103ba07a427b91cb129664a491b851a810315140408e30a3b7152c715413d9ca638f470488a1027a1514718855118d667d46a780818102476acface531dd6394209ece531c1238f4cfa88a11436482409e99f999fa34ce0e4830e827b286c9048e530aa231accfa88a1068667cc8a7830f082627646d88d3303720f846fb80f5027a02940d659f587320e6c67e8e550a9638ac2a285b10f6e67d294dc4b9253508961e78224b3ef154463559f58a3613dc71859f387ca104acf8c6bb33df08440d959ed8686106490d879aa47b59e46fb8b0f1b61392e121825e92971edc67e840b0bea06e469981fb07ce48f471885c301e21514729996f0cfe21f4187896d12d2252c484818b025637dc1de83b91b1a376417187a91c8a47243618d4f2382392a91ec7b7247a472c27b84d12522146acf5cbd50e2d67a62b985b8b3cf398c23353e7a7ce02a2cf2c78b0efa1472cf1c0db01ae292acf0cfbd029e3e92cefc04529e167763a3824d0e99676e71b8d450d6238d2727ce051c9e0e246f956098c961a8422280368e4b05dca40902c8e47158425d808d0c265824a8787250e46027cafc85ceb3b312ec63684e4a7c30f94120833f27c1675e3778746b3ab1854c2e582da1fe60b485959d390521c52a36c04528d9634632b98d0996f0e3c65b59d18dde12bc26d9521243e15dc8c559bbb376462ace7c5092af567363279864b39739c473988951c216726201837eb38f07e42dc52a1885a4a82ce2c1211c5d670e3e787cd08bd67060dc80bcb37f0c7c18d81b4b37b1c3438784a8b287211cca159bb8aea129424c9784b37315cc3108d310b6566de2c095b8b36b669c38d59b38dca0a4c38359b187362d12cd7c03f2cb1632e25084450886125c33986c531961e52cd6c7b70a2d66ae4148835243d66a68d48b6eb34f20c4421921ea8af00fca2b459d8186159c28a931d12ea25ec8b488f723261672944c7fb251162de38d8719101a193cc5b59a58cb651b2cd1c241210d668612387310fb50fee1fd81b4b33f0a7c17056358dde12b499e54a78ae658d2864c4bb013651fc5ca459792f625e48c9899d2192165a9adc515087216644db89bb123225e4370935b2615166e4dc8955294e166aa40c4bb29ce54240009480a92700f4a49599d8afe05124b2c5f90ac22592a09c2b10526504ac74c4d712ea63a4968599b80c211b4044599990ca4002ccbd44928fe2c92ccac8b310e955e61e38434983b335406c8c1ca2cf0614abc856d22cd28265049578a5a325d44bc8a2d133a17d4c3b48fba5a223ec985548d82d25232cc9cafd19c93c0e29784669dff3bfcb668f02b323132c2bd84a8b31f13f4adc598db31a34844478d0ab31b22244508d0eb23f01349a688eb2abd4ac6288991f2561662e2569180a64300fc990951e80d701ac34d8462a5774aec26f59898d264d7acc3c0f3023d66163b08be8a47f586c91f4d6f84b635bacc1c6ef2d8101ce2888111007a54bcb8a897b12fe084447b88e500e55ece21c97b29bb718446ed598188f6564acbfc8310f29494e37786331a7618ea8b9c2e307ce45cccb845a98b52494acbec4070ff252f48ee884d1586212acbdc8ab297965e61aa87e6b2ef0d5445e8904b2eb0ff49595973886a589c1fb8146ae2f1014b8b59718f4a0e6c17e596f8f624e62cb6c1ef02e906260e080ed03114e163d99384aa9b04f405281ae86171ecc1a8830a8207040caa6596b81e65ef2cb4cd570cfe1eb4462596793aa2532cb2d90724561c6abf3c81d2fcd61d6148987488d7132423584eeb2c712ec25c8f98b2c33a4475e595f88664a829cdc059273565762d38516b2b7169428b595985ba2322748d95b01666564ca98e90a41f483c8c7595b9d9a01f4ca98e91016265665bc8e9ab2af04a476659558a222ec2ca9c0b9016a01f47665951933a5fbaca7d7e12795382e17682f10afe382ab98c6af17315a568b5899924914c8e4aa93229c475c24b988e229b7712acc724db980ce1354b4a4da99b5236ec4448db8b29b24bc50d8282a2cb4594aaf594ba2d6557aca4c2a72abd651e2f38409020221dc3c5853cb2670fc40768950ae03013425d88dd1306) (ReplayFast.packedGroup 6 0x1c44116808b1b361be409488bb116e621c170866d0ce253ac1268d9d2369373e26e86309b471584ce74d9b811617d422d80390ce220343278dcf1b36368c87e912f089612dcab14d9b8df2373c094845b007219c46cd4dcf8042006c338870d0e1e373c7718ee7205a3806cc884cb0ff656e26e7c08b0bea116c338880d0c9e373a2efc01b00321c343878d670992177a6e7d037202640fc2b0851528e24c2a045c45b0ce21c3c406864f0116373c7009037202640fc81685150ac230dc05d85dc9c03637c8164dcf8116116c01c86710c9e1be40948dcf1b37366c81b90132f4a41226e7c80d206e368e809903f0a2a4c2c2fc85969b431f343e498869b3b006c386870f1826548c6ce4d9b882e1c3468b8d9a9b3b006c386870f21c6304c3fe95b89b37135c3a34d87ad5e112a6a1d01f208657747c94c37a9fe4c2a23ec8b932f1022e22d84170462011c338870d0e1e1c443da851908fa1f243f5933d2cde65a418f8319107a20a4adc808b186e3ff46c38d430a1a43ba6a1c5091a85361e6c38dcf072e38026a1d8731ee930de010801b003a13bccc88499099214ec280408b8e221c3c38680470462105c22d851908fa59bc3da86710fd60cd499e887d32d220f461b808b0a22116c28c82310e22361c6e78e01072e3ffa045c5151c4e38947158e010eb6184c2fc83e9011530de61b85192bb130de7b890d9022230dc624839718a111f622d8519045a5e6c23e4d178f9a008400d866d0ce21c34387874f09521fec2bd95b88bbf1a8c23044b38afa56e223ecd431c4e1aec714445b845a368423e845b310e1f3433687b50e1e19c42ef8d171caa15dc00d870d004212a43a78da30965345e27784c9099a5722259c22d1b4211f422d98870f9a177c023801b0cda19c4386870f0f6a39542bb84b318263f92259cea50d41116e2598da1008e008401c801b0ce21c34387864f08b615ccc7284a909a2345c809844b1f2a3d6481089772e01116e6cd87cd0bbe3684010801b0cda1c3438787b508b612a42778e550aed116e6ce8d9b08fa177c6d080470ce2116c2698fe5a6ca3a967528e2e9b3b011c3388d9c9b3719c46cd80471b3b3d6481f95112041366e2598da11076011c01c80190ce2193c23184c91a2e404c2258979133a3e5481f904b0c0255f268bd0651eee2de487947418e8236746cd88851b2d177e41d86710e1a1c3c99e86710cda08b441d8da10042006c38685a90bbe345c7f285a50b4220bcc4387cd003a19b43388da30a023954adc4da388b653a429d4d178e9e467cc4345df8b5a008400d870d0b52368441d8847082e00743388da30bbe188c8cf88531a2d368e2d684b31b4220ec4238417046219c438887b51b4647348018cd9239665e468b51cba00607947ca903f1f5e559c7f84da3803a368a7f2c5ad0042006c38685a91b4220ec4238417045a007433884c90c561334ae4919f310e368c68bd1cd243a345a6d1c5ad0b42211c9e044b39b42008400d870d0e1e12ccc7084cf0b5112ce41d8671233e3684023822d0072193c7f284b309b6136426a95c9310e408481f85291b453f9641d8671233e36841168021003619b4386870f0f6a12a472a85770f9a621c7734e558df2655a6d1d0211eb251448094da18f6a1c3c38686710036011ccb080190cda56cc24c86a30aee1f34b424d9d911622746d147419b3a36844438d948d3f133c26a847488fb20ec338870d0e1e4cf220bd961082e1fe43e58231008e08b40108039003619b4338870d0e1e1c443da864f2b721d0434f87870abe1a8c2c084f908fa4acccba857723fa0c6c4268b8907aa39540b74fa38a2a4e9a72ac1ef1b1f07a44ff447d901a20f441d88af02e64554140ccd920023fe472084391ffe3e8c7f2847d316e023c47d932b2662145414085c31b1d1e1e2548c13099a11d234fc7f90f9600748ed922b295621ec9b3883d107622bcbf1869f02e6390466c8cb120051d063e5993f332264d42544417845a1c443a08787115e105c20d82e0882f1e1c456870f0df25464cab870f0e821fe43e58231045a19b4338870d0e221ed420b47878e821fe43e58231045a19b4338870d0e1e1c443da88770646105e20b95b88e831fe4010801b0cda1c3438787b50df2175c3a084d710e22194a5d99571ca91d06386870f045a19b433887110f6a1e1c8ed98870e8247741fe91caa3b722ac5c4831b23b91e1e3e5802100361e1c3a7993f09511d0643488af107620f4386870f0042006c2eb87f90ce2400cbef8231003a1c4466c817302ea15fc0cb9888882f1fe43e5801d041a1d0420b922b295621ec9b3887d107a20ec45797e30d3e05cc720988723fd1d06010801b041a476c43e883d1076219c45788ab24361d044eb84a90b0205cc7208cf919b2333465581b2a4370834c4382e114be16040b991551c8247fe67c8cd9036633328edc7f91caa65048e5c40705c146fe19486a11705438e00d801909a6118427e93b69cab52f4010801b0f9621d4c9f94b68d471f3c3fe998e8c931a84351864910e2135c3a64e538cf60a7c33b469f8652219c34f4e4580c2093c35049df896a1554aeb84e09313492cb1347db897e2622189c63d13be265418987da9c630cfc8df83ce9c131fe43d688ab1095146e44b851a8ee3085438187a10d720dac50c8a1313aa274433387770ee1))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8c3368675017640b41ff97e3032e4d5c81f43ff8ce2400c0cd9037202614540b0864f261625ec8c984cf017640b46b3904b1fe20de488c832907fe0fdc6ce90490dde1d343a484d32369367632786712026066c81b930b12ea133ca02903f0c4e5354ccf4d9b8dde13343a6470d8e1a23ea6b3c61130b9327e985897b2326058428a85610b3230dc2fc880d320a40b20cdc4cf0ce23b9c771866d0cea15dc0cd81671412325e257878b105e4cda504c281279113aeac090208337066c417878b0ce2400c7d7870d02aa3b9c33686751dc615dc25784cf202654bc4ba9169254615b481f8623192d066e33890031f5e1c340aa866d0cea133c1be80bb1dc63b9c0618577202640b4275897512f645a44c088f7254604c423f856d02ee40fc3118c9f0a223e5450491cf0335327e81690130a22010c50491cf0bd61344810847100b252146f74a09a18637e430b904a8e1b0d8c7f844ebaa5e404a267c6712006404c3278fc702b613ac406870f099e282481b883b105e412c3868787a30e3eba386c6711dce3b8c33a921f205a404c38693c3301e4122386d02d20265e1c81f44cf8ce2133c7ca84eb0e1a1c3c8018fc702b619b433a8c9f206e20ec825840d1ace132c81f86090f0d359e41790031f8e056c7738ee325b202547f88faf02da0df41b18a7e993f2034338815b1dce404c771864f0a2a4c2c61b897b0abe15842b39193207e3ebccea84cb012a412ccd599bc899f13ac386870f101a19c48018fc702b63b9c8098ee30cda19d43278093193e133c96c903702ea145461b855f0ace66f47d780332781327e406901300863b8c8168a09206e20ec417904b33a21874824875d2d3d282680985150e9e11fc61b44eb8ce2400c7e3815b202619b433a864f09d640b464f8a09206e145498586130e9e25ec23f9402941340b48098fc72006010c7738ee308965ad44bd903f122a28242fa86212096350e2069772941313642bb84af0b6628242dc4c9f8ce240b47e390130086193cc1d8f948e9f40b4a86901289d719c48018fc702b6404c021864f095a1d3c81b8515261625d44bd919327f2675481f904b099618942ce97771f5e3d642bf80af08d613aa3a7c67120063f1c80980430c9e1d3c2fa862920961444206844d12f62454bb947878ce2043c8098181039e244447993d300164f623a7c6711dce19b433a8ee30aee12b47e390130086193c2d985b902da02543a784cb14123e543c39021088254049cb904909ee131c23585eb1eb2043cc3c4a0982da02548428a3b034a13dc8f19397006639fa3c3c4cb1dce3b8c2bb84ad0b7205b42d985032026010c8e7851d0bd6110c2268177278625d47f8904922d60ac4a9d474f8ce23b9c33686751dc615dc25685b320063f1c0ad903f0a0619d48e7810f0c0619c480980430c9e11344bd897f11ee26bc47285550a52408498794251eb104ce30181328d4712b4b0b469f82be61a2275cf95145a408222dc03f2b45105eafb957c85e321b4a2d428185e20334adc4191863a0c24add408b83225bb201cc537259a14e200cc45b082e20f401c801903da05d200cc417007222e434f883d08b608b400c87cd1db23ae40b08cb08033105c01c88b90e1a0064cb0801b00421c3c04584eb09521a8c27688292b7213e484b89fe8073193c388870d08b60064cb0801b00421c3c04584eb09521a8c2af84ed082e20a441e823100722034bf495b91b3a366c27c8173239a0a0234fc417105220f422d8021003619c4386870f101a193c77190371dce404c80195b90a2a058461b8561207e6644045441788b600e4338880d082e3b8c81b8ee72026412c28a8da3207e3674045441781161d3c22d802100361c34387864f32c2105c2658d9d09525e6476c8ec10afe05dc9988ea0882f116c20b8ed90f0e3b0220bc70d0ce2116ccb08da10116105c010801b0e1e1a7c808900f193e12a45048d9b23cd327e26684c92b92405c742900a9413011c7a7870d32c2022c010801b0e1e12a46cd8fa5018602cc5048f8a8d3f116ccb0808b0e9e105c700869f0d461e1c81a80bb016648340b781af193d1e1e34f8499004200e400d870d0e1e1c44327844b12f6464c6d88fa28d3f3684045801908b6105c02380210072006c338870d0e1e203432784a90f0e359c34f95c91c5636c46a14e01b2c2366c7004e2ba06a40ec742901c9a87112c4ba897b1302464c94c8d429c03022c00c801b0e1a008438784eb095136c66d0808b0072203428a815d1b4602ec7e24da38ac217ecabd4da18116116c01c880d1df2406477e903d0a2a367482285610bee55ea6cec02100361c343878e009b371ff4cdb4d17896e60323a7c019008e19c423d84ed003118be714869c8bbf3b64a838ea881170064023867108f5006622d822d0042006c00c866d0ce21c34387808b1b36177c3178d1706320c945c498870e9e46d425485d508c1345e116845b0116366c2ef862f0ce21c343878d171c5518be41e8627116e36722efc22d1b363684045845b003a177c41e8829116e36743178e552b72368c0f78caa9b4705347208581278136760ba8cab1a6736c40ad8d328bbf367404585f508b600e440699610bbe40348148da32055177e1168d9b082e19b4338870d0e1e177c714869d1c574cf4c434e29899a373ecee91b50e8d3676045845b1b9e) (q (ReplayFast.packedGroup 6 0x2d241c98b329bf337e458183a516d137e61c5838f163136c65c28a511b4715245b94da1808659626b3c61333b1258eb0d89988833586c24543aba03202ec250848f088202d40589033204e3d7c7cd805919de00fc225864f1b42412c1d58419209e191438c8fe3051e50547fb44198eae53041588ff68757123c80c80bb2066110481380b51ebe02c47cd803f19de112c6d0864f1dee3bec25080350042125c828961b11b650e4a8f834504a60eac827918f1fc608dc168874b0d0250b44c588ef22de51241209933124e09721d5d019016a3d7c01f8441017602c47cd848f2066409c677844b1b42412c82884970942586c46d951f28720d144cc9877143a258c9c1864f2b3a140c77e996103721be432291811ace367438a87691fc640f48049119101a47ac50082170b220eac3dc920916660f8c20c4da18c9e00fc02c8657295e35bc827905126ee3f8a6cec4a1091e0a84cda4d678882409c77e84a1093e123c222802f092e4df4327866f08964b644ba85b31302188cac085292089352e1a3826099df1104813849f092e642c968904499c34b44a974c97888211c261bcb8716920e0c5b44c29972614fc2a68a43971e57fc52a4a238a5213b45c748fb8dc66344976459d82aa1672437cbad0e9e2eda2cec0430b391d3e22184410aa2151452b8ce917551c963da86768e1b14a42fb8bbc8bbb17445e3854314d517462a0854f14b113de5428b4f072a2e1a275d0330c323f32267c06130a90ffe05685f50c4e403c8148f9109763f0c1ff9035099e40eca6b84d710ca407402c98ed30ee05dc9c189990946260451144cf897656c44cd89a1133225dc4f9916b00aa463c7ec8047099e0efc80e44cf8eae09e4353806f1daa3b5c7698ed909a20184236999b2b96118407c86810d2e46cc6a597a727c238121ffcf9107fe40ec7e181812052181cad8899922d60d9ca9e43ff9f223f0ca6b944520390efea188fec86770cec81d436785623fb219dd4131fd90bf6a56953882af3ea40ab9028840333bc1c1839b19c1048619383190241066e04a85792a01064e2b38157257d039e4bc899d30ed038601981450776052a02bc64f0ce219d43368ee320263b9c0cd83ff2b72015c81f80e1206e4c2c2b0897512f626d48c993f91f8e146492d85f7029a055c7d782810b02051428081770326148ca7e8f9481c319c4336819b054612bcabb80e1297e4122070c19b0cda19c4abb8ee70cea3b8c2bb84af00ae40fc0708faf0186404c07385b9029a05ac2678fc681cf130c80985f501ce412c42b8c291f8e18acc07902c81cf18b4c4940e1833619b43389577095e015c81f8ee71dc6193c33a83ff2b72404c140942b02d250747f888530a0613dc0bb80e1209618a4bc3902c81c3404c021844d301e25d4816916b136a13ac2e8902109da564a02bc6711dce3b8c32786750cda066c1ff921f202603847d7809500ae40dca158ac30c3e188482498992059015e33880e11f5e066c773864f0cea19b41ff828127aa3f1c771921f2b72015c0738ff120264c2c0ae897b2326290c809930b12ea45ac10084eb20924f0c256874e8403404c98589751302161c04a857b034a0802073cff106de02541af857b202605dcc44999d1f8e05340b483bf206e4c2c4ba897b1302464c95e847f0912039c7ca82018e9e12b405799911eb21c94810805308a6148c0c6c5190a01039e809930b12ea45ac4be893701ce0ac4824874f0dde1a8a073d36d0519038602b835f033619c4809864f0e1a23ec7e39675206d015e2df819b070219c4809804308723b94770820d0c9e3fc404885dd1f5e030c3868fc72cea40dc28a930b11f64cc42b3815712ea25ec1b38c3722d223dc07080e72bd60cec3d282fd128e24244a8818d00ae0804465472589b214bcc8d914a8e1b19c48c390128bbb19c47f88ee71dc6193c33a866d03360ffcadc857b243e404c14081492fc605a40bb81a5206e3e54985897522d613ac82493c3095a1c92275cf95056260d21ffc2a32026010c7738ee30de620c47f883ff09d640dc28a930b12ea25ec8b588f723261c3481f857d1016218c435886f2096325c7d78c9f1f8e177430a859908fe359cbf196ed003a00c405f80e101ce04341798f592e3e08ca6b3d04902ee06949e28f94993f05940cb94e4992f1834bcf470d936a1bcca0290490e1a202c24894be8e1b4fe47e385610a2a21544018861209617ecbcf85991f5e0534b6581471f2a05dc26285ce89d71bcc151960487ff404c1af880906e63ebc47d903707fe624a267d64f22bd0ffe0b58c96833719c477390131dc619d43279003099e066c81b8515261605844ba897b1302464c3868faf012a0ffc3c586f30b06359c88c8ff109d640fc2b09405193e166482487130bf24aa4714902c89d7065c27585f50c4e167c40d904a89d728ec2f699291f2a148c96684ea9acf19c432790132006066c81b870d1f5e0ffc2c186f3012a4c2c4bd919302c214542678ee71dc619b433a8d9d207e065cbf180331b42202c431904b1ace40b425684cb0951368640699bd1052167c265904b0c2240b26cec6711fe2193c8099003033640dc3868faf07fe160c379930b12f6464c4ba8161280a61a464f904920961c44430880a87ff19c4773864f2026400c0cd90370e1a3ebc140930b12f6464c0b08515099e) (ReplayFast.packedGroup 6 0x33bc5c0961d336144ae25084970eba405c16e8cef1b531b0c168874a963f02bc8468ff90942123c3228fd31d7a1114017849726f61c446d482dd1ff23f4c89582f7163d44ae057920b2c3a43be3fc8d86963f02bc58f8b349b530a3c0578beb21de2e048958c031112301c3fc9119241636a45a2512bac3a1eb45a2921f0ffe36a2877c2d92cc642e657982171689423675e84a1091e191422187190e3647e43ff8ff9211a2c545b2838507162e04b318b44a11b1284247871b08861c648fc87f9092e1d74846874d33ae1b0c16b8d86a11b1284247871b0e32191485c90d1052242343678b08a11b128424784430e320eac3fc91f89c8f391c877861d21192b26250849f06aa2b2421a512585ba33be6778c05180622545c050e3a1c62f745ef889117b143f65538a9f11222a8a871d0e3180a227460450e3912e224c6014efd97262e9444b8b9e9b5302bc1c18b0316ca223444f8b6b2c8a2d9a58fc88d113e2d2cb228b468c571fe46c38c071112300a30acb3d111e2d2a0edcec132c2076a1d5cb1b162a221458b41db817212842478645015e11048058fd31e9e3fe401e8b1f0e363bf488c81db201e0eac05d8fbd05ba103430d8b76875718ac30f8fbd263e40420edc4a1091e1c6c7f380af1dfa1c5424f84970066206c30a8c0516d20d8c7d281490296076c1d584090bc233bcabc80b3337d2c7e7fc84a1091e19147e980af093e1114017849700664dec8078da91fce0a448718b1f162a2d9430a83631f4a4f040a581db1f7a10345c082cf0166366c5958f8b0562405a871c0af1b523f9c24b848f088a1284017937b201e3fe424f844300661fe48fc87190c2a45740a58fa502b20d8c0b98a808c2b02ec7de82dd081a18545bb4b1f9ff2128424786451fa602bc24f80331fce0a4458f8b0316360d8c446888b110a3e945828b0d162e4f040a5835503e2589a58fc4a1091e19147e981ff1ff20a4405c8f4f0882402c029849f006643f480b84bf21c602cc7c582b1266a2c7c0bb836302963e92871c0af0e22438c87e90170f5a02e47a784a1091e19147e984412016110c15393e9126a145c4c295cd0e4e5d1c5dd50fd85a2366a871d0e31b360b3c6c3cd87111a227c60650e3888a110480b987101663e2c1588b2d110a2cc26d4c4a1091e111422184410ffe487c8fc87ad0e322c3c7f3911913ae02cc6cd832907ee3e2c80b86a5056236a459587271661421616d86d89dfb3be477e82dd17013bf677c8efd11020b745c54efd9df20b745c34ef99df2223444c8c0e9df3301c4418c049dc71b3c5cf4d87971622145c24cef95122e1c4488b849513227c44c8c0889d7227c5ee43ab8d9e1b0ca5d82d11ab255ca057c0af203103863588b12815f2a2435384eb1dc602bc07083ab0942123c2228443005e125c7e68ef91dfa3d7c827803f0e321c6c327867123f2669c9bd8fe30fde1ffc3fc9009207a3fdc225829112f22c2458a8b031636267436283612cda63c45894a89815e3d7c01f904b09d6413c77e8ef908823b8c07084a1091e110c24b87190e3659cc32795b90ff2373c6c3905089d7038401a8021203213ac32786570cc2412c97f8fe289d740640578f5f007e112c4bf88e520323b8c0578f5f007e0eac8bb8fcc815f11040579026882f2e8c2a28b8e815f02bc7cd841720320eac7e69445208a13ac30f903319de54ba275c3ab1f9a02bc7cd9445208a127c24b8a2d1332562405c9032815f40641d58fcd015e5c848194417a10a0eac7e6903d0c1e127c24b9445208a02e4819863b082d038627580e1207a0eac7e6860f2032142454490d9975a13b45c64a8981c21462511ca9509da2a22275c0e1207a0eac80c8441204e3f340dd903281c313ac07081691f6a0eac7e69187203103860708fb509d611142218efd1df220cc247849f0b72110481390190756436430f8535144543667e690332b1252444cc8f5f22d6431c842c0ad1f350386275844508863bf477c8833093e123c2dc85f50b76110481383ab01c205dcc228a230c7240cc84298ed1f35288e22090270c3e288c8225085834a0382832c0ad08e5038624f80e08387070c56581cb15793dd68b5898130613b9e35384451dce2bc435b86bb17ce3dd45fd4ee7888a1abc35886a915ea3dd457744eb89d602e47734fe58d5e1ac457a4fa38942125c3a58bfb059a1aec5784ee789d63d7c77380b31f353b9e7718ee71fca236c7d14fe58942125c8b589812c3660c48284fa387563f3466790189eeb1ebc7294ee79dc613ac1d580b305ba02e45c090191f9a3e6c7af84c1007e2e7c2768bd9038a072c99f4ee38882409a76ac2490d4913ae22090271daa40cc771849f092e00cc25a84eb09c63e6c4cc805931a645ac4c09045218e5124ac08fb502ee148c9f244eba0663b5480c83ab1dc6128424b8f9b1dce413c3ab90512c362664275957c9ee31ee411c4ee799de3bf41d5807d051e1284222802f092e0a7c7fb8fe3008a112c327937d207a59b44cd89991266586c98b90509dc70eac7e64ed5875640cc22090191f9a409c05694911ebd3ae689293eb22553a964ba916b28613a8659a838f169d3a165f58aef0d762fba72ac50d14ad38ae46f95d29c5338a41c28389163138a65828393170d38067008b0507162cd2700c38507062bfa0e1c1c303822dda6fccdf915fe))) (q (ReplayFast.packedGroup 6 0x46541fe861f29790f2659180e103b6127c01983c907660f2c1e2933502924e4c87e4d27acde2c8a5f0cb2303b602bc25084971a4e4cdca908be10f5a487c3fc8e5497c32c8c05781db266e432c74284970942548469380e1093e1114221803322560f241d983cb10664cd40a48e470c76465454a8be1201d44ae16e80af03b62c8c89598fd1c864656586889d162d44ae24f80332782390c87ed9e114f13a161e2919496472c8c9c48b2303b602bc16e912b1c860f0c87e4b2381c2076c0578e8516464f2416e8e4322554f261e3912b274f4cd49c9d8a720294cd61379692a197128424b90b187f2611a591ce8503b602bc1aa8b23266e432c85881db202942c605781db266e1d8c85850cb8942125cabc82cf308d42c625080350042125c22090cb05ae0b7c3a58233240242c46c8829315b12c8e59183550fd224143be93f13282076c057803500420b7416f8233202a629c58c88811635395616b874c96473a140708b231caa128424b93350d924db616b874aa66b128424f848f092e00cc277863505ae05d40b7874d076217840a54e55a66a0d540ed80af120a4db484990ff021e39529b6c7552202425440b810f14d94d5e1aa83fd29da21d2591c355015e391c31d8b22a66f4cdc3b1875521ed4cde87a875d22152c8e0ed80af17be22045f183fd086a55e41d88b0d16b61c04867827d05ae2c8a99ac3551d0a03840ed80af006a00849cc984b0f5e047419580b904f255e411990150ec6629c8588d9115b14cc610c90b6a6571bf45884e85a6563a1487e532ba65602bc24f848f21fa6784cb78aa70b76225c54a811d017218ea995c0af21fa3a14cf08aa714fa290444b8a9532ee4c1e06c8a8c9d0b0d543e481db0942127c2478035004200a424b80332d520524cb992a5075e487c3d798ff22e22a9c53c8e85326143f60ed80af093e123c2228443006643f4cf09171202a05242dd82dd22561bfc3808bf318121eec44291e3181d4aa653380d5168944ae58c90f3962e224458a4fa38bc247f2742c7032029038616e82df1d0a076c057844508820b5c98390f3016602ec7218ad915f644ac34e80e11f4544ae2508445092e1104895874b255210d2879d32b0ebe1d8c879532ba20e1d9487a5307962a390e72190149d0b076c05790131d0a0f1c1e583b107860b7c16b92ff2d264c1c86790b71b222b6456f827d15b54c1e3af8b1525cb2fac3818c049d0b10a480981db093e123c16e92e508460b7c97f8d6532f22e243d885bb22e135966b28e84a5ff111401a8021024a19dc1818232a5cb404c0ed82df153e29dc35886b70d762a6c54c8aa30f5e481a96cc7b70a394aa618e86a0a533299c2a78bb4a4e301bc239525b825641ca6c8cd91042208545a0523d96de1b3c67752378d9e2e92771cee319dd486e5d680d914b9482e2a08bbca3ff1edccad51dd881247728f5c35918153c6e0948f1aa3cf152452351db83de0f7a8e5c44508822df49168ae0a37f176429a519397f61ad45f3512b8942111424b8441237d41760fc90e29fcb3f9482e8c02a2131aa43568af2a1af1f2c3fc921ea19b0cdccb8508d8b1e2a5278cc441010a11d2773c4411e321a1c7974b1f98120e7c5c243918882435c34390de859b1ebc33d41db83b60b34cb08441088a1a74250848f07221c6438a8b1f20263b9c5f586ab0d5a300c6008af29dcf1aa477386af18022fba58fc4a1091e076c166996107221c6438a844508821a745fc8be720263b9c35a8c0117f50e46250848f015e076c16690cd0e3659cc8468b1f088656e48958390a11b1104222869d1e323c948468f2e8723076c05790cd2ce60e4486dc0350042280c83bcbd504650e46250848f015e076c16690cd0e361ffc22084450d3a2c7c24f80330756464c6c391db239630345b5889d0d5e2f8c86d910907220e2c83b872915522d2c0a58b31080a533a8e5c88523962d9c16991251659476e5fd888517fd472e442872715ea1ac48845193815e076c16690cd07561284247871b0ffe59cc22084450d3a300c5fc8c0716ca22245c0912516560b4c9129692a24b09f439890d0a19b111472987110f5e449282ec6b315e53e8e88490cd05624172597cb2b165a224459742cd83b63e8c16690129f471284247933c859b125c2509521163e123c7d186810e961d1c88c91cb0d621abc3548bef15ea2d9c16682d3297e2c5c8c98b84a397125c7d18681163e12843a391190e9654842478c0316ca1aac3598beb15e60b3416994bf162a2e048c9d12b070a3c427d1c4970942548458f81db015e111422091931f462fe491686a11aca0c94cee8beb22562e7c27690e29f47464c58f81db32c2125c2509521015e11142208fa3245a1a846b299dd23b62fbc89590e309da472a7d1c4970942548424787471f4652fc8959180a3b702bc44886bb15de44ac57b51cb97461aec5725193815e076c8c987652019464e2208471173d44ae250848f088a00bc24b937b0ff2486258fc1db015e128424b8b1f1e4a44ac8afd5211e5d44ae2208f190f9a4236343875917f1076e0ed8ec1163f3af46ce41e79b0e301c60188891701076e05784a1093e125c0ed8b1f06420cb43e487cb1e3a5484797875d180e300c42b888711123c845ec8b812506079c21a4b1f83b64034250848f0c8a02bc8468ff9163e1c5489582dd180a) (q (ReplayFast.packedGroup 6 0x1ee4315c0db168d185630a887f0c562a5407080af21b633bc44f88a10b5a2f6286dc61510fe18ac54a80af21b616b487ed1cb17b9436e30a93e49dc733bc0574a89888a56a230aca8910fe18ac54a81db015e18542d68e0915d743f4451888d17c51856575861510fe03840ed80af088a00d40109389047248dc3d788991dc52bae057887f04a62bac86d4a89a37e21fc0578a951512185491b889901c2076c222803500425ce43d78ee39dc619da8dfc87f015e2a2486dc615246e22648df5077806a008483b823a8c2b1854185861510fe18ac54a80e103b602bc67780af0b5a0f443dc921521b5185607080af0c2a33bc30a887f0c562a5405785ad09d7472c2758bd8a397228c4508c02a2572eb45ee854f0a822974aff8bbca1b7436c5f1888917b9436e450888f1819185686d861515d72a5431585ad10fe02bc8f58aeaa1fb301c4478bd895d72bcc4518aea95131f24315844508861e3641983191815185686d87ad152a18ac2d68a890c9e21fc0ed80af0c2a1e34784884b07a6364230ac7ad0f9211142218833243e38243ff8615042e42b41c18b5b111e2daa86dca8921b62d245d290fd23522bda87ec87f066e076c0578217216e43f47ee86c9180a2ff43aa91dea1fb02bc3af8c04a1b72a2443f80af21b622645a282171fa5436e43f80af11324cda544c87f0c562a540ed80af151211142d690db2f762f3c4508beea1b74c1c5e788a317d52a2643f80af15122fcc44c8bea951302bc0ed812501c221fc9838a891dc521fe07081db015e111443f90db0cfa04943da923ca1b703845bd887f0c562a5407081db015e2e0486d8b8719de1bf485b90fd15c2085c10a8b35274e2c1287ec0e13351436e22284430b5a2ddc445889d17162e143e58e091d7a20ca43fca95006a008443f90db21fa0f441e9823aa1b7436c87ec0e110fe02bc67790fd271244aa87ec0350042591a86dc62b152a03840ed80af0b5a2ddc5c0888b113a2e2c7048b8490ff18ac54a80e103b602bc43f90db0b5a1ed44258b770ff243be5c5888b1701436e07081db015e111467787af21dd21fe14e8a950c5605a407081db015e111486d887f060643be91e867690ff2e1c057803500420f5c1198bd5170a21fc8ab8b8aa1b71114abb83d1266918ae54a80e103b602bc01a80210c56436c5c3884f07a20f4c87e823304761ed45ea884921de2e0287ec0e121b62e1c0ed884f07a64e4c58250db81c2076c05790db21fa04945bd982d102e441c5c086a90d6e472a87ec0af03b6436c97f8e4901c243f49838b7b27fa2b8410b821527f14ff636a8b6ea7f32c141e68b34a1b702bc40680e119de02bc0ed8e49101a4e240708035004244ac14e90db047544ae0578035004248f45b786d5047118ae54a81db015e18ac724912b079a43f414e80af03b64bfc44c930717d62d1410b9337a37e2bca97fd0b7102e42ca8dfd1a9173d46562218441237d44ae057889903b6465487e9307162a2fac185870322562d128cac0af03b6392444c880d01c200d401091952e723b8c97f5195806a008487e8bd5266e08ea87ec0af101a4652315ca9501c2076c0578035004243f49fc884f07a20f4c9fe823b0f6a18ac42453fd83b6213c1e980af27262c5c44f8b14a7f343f49f2d195015d4f862228211042a2d245f993318f7a19f28cac0e119dd43f654a90fd232a48dc99893a7879a5872998d23726622d240ed930717e62bdc10b90b3274e65bc2868bb8a7b3276c3aa8a06a74f110c9d393c98f62145a9d3ca6d01b22ee2983c445260d48de0ed8445274e1ebc91b8676a74f00d4010938904724cc68d48ba4a32b00d40109195266208ec11b933784de280a998c03500422f549c48232a60f1ebc33e5195a1fa2c640ed9392a1fb2a540ed80af109e43f444683d107a600d401087ad224a08ec9c98b14a25742dc10c8b14a1fb2a540ed884f07a20f4c01a80210f5a449411d88490ff22c6c5a590fd17ee1bfc9985125888a19dc33e86d12d2543f63d681db10921fe46034a9581c2076c0578a8521fa44945518a951136223c5538aa90f5a1fe44244a95a24a2a8c54a938914f92a5654a9125154643f4221912b1482465455387ad0a3e4c1a8cac2f3224a2a8c87e80e1150a076c0578445088620344418e4915520f648f187b1260d44ae8928aa301c22a140578a5b154e226454f512581c22a1489280aea1fb038454280af21fa2a8c892c89f153d43f60708a85015e43f454a88a3153d43f60708a851ee2296c52085a5151a127c2478443088260ac18f85390a862a427b8c0af093e123c2218aa70b76225455183ab8f621472070c0e103f20eaa693c54317892f866018c0710fe30121d5c0e103da0eaa591c88718050eae5f081db093e123c22183ab109e4b642da43ab815e438c59180e103e60eac5ec8d1f976a153453343ab8066127c07081e3028a0eac0574be188520382591c49f0f62347a1d5c49f091e16e4c9e8aa7112e2a52070c0e103b60eac59182dd162a4e9c24f8033075a0f0c0a499e1153d2c8e1d580e103b6111422082dd162a0b5c59582df15e62c8c1a5843506520ff41fb90cb180e2d94352912517f12c8e58a9335168a084485b90ad052a42aa1e4c03500420d54c2443ab96462f8469383c905ba0eaa723c03500421ed47b843ab83b6213c72180af0756) (ReplayFast.packedGroup 6 0xe3c5d491a9067107de0f581f106aa25342508497070207dc30a91a90d921b3c9c487e90f2e1df419c83fd26da66521dccd9115de2b7410c8ad88673301c57c8bff17ee2d2c37e8339042e230a0fbc94d175207c416f87c901c23a446ce83810942125c22082d705ba1fb435393571ee24e240108035046e07dc5cf8b0915ca1bf410a8fde83ef2c9c5778b1116820ce44a541eb815e3bf407081f106aa02bc4a681eb1d220ff43e484a1093e110c24b844103ee1fb467487e90d921df4ca088750bd61d2c07a983883ef07c41aa890502c602bc4a681eb07fa10d401a802103ee0ee450183c10daa1b3c11b830a87732cf444b8b4483ef02bc90d88971a3d07c60ed80af03e23b8c0ed81f7166a1e945c08b6f0c2a46a436786a70d922b845bd8b7d0672085c12186fd15a10db60c28f9c83ef4e2477141d98886169c315416383b60764057816303e32ddc44b8b8082c707640ed81630cce25345c5919516e607d45b8854314a107660b181d903e2199c0fb938901af0db45258a7d01ae2ce21b6c3b9151a036452041e188864f220ecc0af129a07ac20f816306aa0764a76999483b3058c250848f092e11040ec82cf0e96480438a816303b20b6421483c9054907660f081d883d7301c44b8be283c3058c9c4907683b31284247871b0852058c1aa894d093e00ccb0e81eb223207840ec814b120a127c247836c83c310a44a684a1091e1c6c0b1961d03d6446424f85b903c10db62d9817283d72c6c5a583a531b5078624f803302920784c6d8e4114f1058e057905d02c507860f08a79072a2c0a0f0c3a907262a020b1c0af152a224c0ed8b7703ca076c54a80af11262ddc0b18a5106da25340ed8b8b23fa17646d14163815e2a5444981db16ee25345c581b903c207ac6c3915702c50db60dc81ef02c7076c55e8b4f0fe62a1427b836d0256258448381630b0e165428c8b7097c3089c0924a9583b62e1482e80ae934f153c536494d929a02bc42a89a717c127562218a04934f22144408c08929b02bc333894d177222045da494d8a2203824a3c6671719076e20580af03b633ba46cd1e316d1076e0ed80af11b2472c5d286cf0c2923660ed80af17e6472c602866717721e9c5d2861523521a9c3648af727122ff419f8243169218f410b825d12524f64493466788860eaa0edc0af2396269c0ed8a951c92349c0578899088a110477c8bb517d6465474187a3173e2f145fc91a90f8e13c4884863d15e64e245a282e3042e43344a3894d11b2275440786669a4f02bc44c87af27323be45da8a67232a349a4d3ca95015e269c7808ef9015e2264ab98d59173d3dc6900874a9ab3125c30a86c91ab13c068e580ae934f02bc4d391ca9c93110c3d88bf51ee2145a568c63d1251269e54a80af113211142218ef916562b448ca83e5178a1f1c0788e4917d62f543d78af32732478c19f824114ce2d940e082e50712269c8f74e49815e22645cf91a915e64e2419f8241168a085c8b94bf58886169c9e44a95815e102c677488388122fd230ac44109da11c20edc1db271202bc44a80e10c2a21fc2888bb690ff110c315c7bf0a3d18560a6849f091e110c31541db829a02bc20581db21c233ba0edc0af113214640ed43b9b3c62ce406a8a5683b72ed406d8b4481c318540a683b91c92436c0ed90e101c2146443f40e1815e076c070861521b6220c5a48a9501aa29b254ac3b903b6436c5a4861532de47aa070c6150772436c0708b3501aa036c528996f16e11e3657590ee83b72a541dc87c9088a110c3c683b90f5a18540a681db093e00cc42587ff02923fe40aa8fa4952b0ee43d68615029a076c250848f092e213c54a88489c93436c07092151e022cd45c383b90c2a05340ed80af088a110c8708e4907b2478c3d890fca42b0ee430a814d03b6127c24787ad0ff2435c42491df863260aa780c3b90c2a05340ed80af093e123c8ef996f0b76485444c8f0121fe16545da52158c2a436c1dc91df32de2d248f5c0db1771477e86d861523be185486d80af11324aa2870c49f091e110c1d585ba9e0318541d08f0121c1477e53680d51691472e8e58c0511462f7a8e5c89911362f6286dd38907713e8e221851c877302bc07083b919dd361e24f803302923e8c0a24ac5829a127c2478443327a18ae50285ba87730384057862b158a0bac3dc90d71b0e0ee44448c068773038405782eb0f72435c5c5888716ee00cc30a814d093e076c1dc814908861104c9e99e121b616943118a5116e214d42a18b72a37f1edc2218516958b03845628b35237e14645b8854f0a822944aff8b72a37f02bc070861532c246fc5c5888716ee169487e51bf8ff21f2c90f87b721fb036c5b84ac5815e110c444889f25b218540ed8ac5109e21fc780d1710c2a053424f8033327a05249ea91fc958b18540a6849f091e16d4780814d093e00cc43f915d028a455456290fd1666036c5aa50fd870e496a562cab301b62b12780c49f091e05342da8445088600cc422887f0f9645748f18833028a3c04568812b16c921fe5dd80db169518ae30a80e1015e2e1487e887f0b4a2edc31580af0c2a03845c290fd0b4a2edc86d80d714d5436e3dc82eb088a110c92a8ec110650ee63dc87ff0772212a43fc443335a076c4278615029a1284247849710fe2a56952993c90ff2edc0ed86151092)))) (q (q (ReplayFast.packedGroup 6 0x2ea43f883e90fba0ed459b87e30942125c1c0839f2c3a4b4c584822f172e1b6c37e8f710e9a031c59043b582c621f422187a5073638c42c385170a2a2e321b5c3691746296c52a8947303a036459b436995ca2e7c01a80210fa21aec1b486df172e0ed45d2836b015e227c4428b6f175207e41fe8e85140f2cdc3b8c2392ad10dae5cf887d115a0dac5d493311422281c5cd43b5972e2e7c35d84a1091e20340b18891090a1bf438a8a1b24123d0445a8b6f1dba1dc482e8b3716122d4c1da91189e832e7c5d4933124b62e6c393913a86d30da45cf80af02c622145d28ba90f6a363674890d686d32e7c572836916de22ec45a8ba5175212145088a2b24ae0b5c5904ac18e021dba1b4c87d15ca0d1c5cf86bb088a110c7488369174a1ed44568ba907d20dec50d920908263d04cd5879510560e043da8ac1166e4b946c68b09070a2d4a7a0cb9f0942125c3e6952130823d043938b9a95830e043da8383072e2d4c58487111b190dee3e0879d23fe2e321b4c40b10fa1f445cf8445006a008422180290066203424291931182286c904905d16a620148f192150f762cdc5c6839b06d267c406d83e7161264bc56083bb06f547d622187bb32b9290e2a0854f14851aae353844508821e0c3da86ab23e9500e3d693fda1ae4fe618c95fc8d9b111422086cca7cb0bac3dc8794a7b30e5c581520ba41621ba9b1c7f90f5a4d8a9e4d1ef237e2eaa6b5cb730a7e2dc25a0c445088264ac42d8b1d0e421c9c6b58b4293b30e0c4ec8ffd200a25a43ab963e95d71bfc5a044eb89d62ddc5c2889d17011e363c68aeb16ed152e3a7886f2bfe152a905cbdd0a7e2f1a2a5c54b24154e9e222844324e64e9c3ca53b19c822a329d3c49f00661ffc415814912dd2c8e591888b110a2f72591cb2317b147fe22191fe98a722bc62953578f6e4d5a9ccc7b721ad4db61c59000a6af110c2d8851ea66f2d141088b14a3eb11142218ea11aca1f3499887b523e94cd6442889d17c54cc6222844124b61a72870c73121c2301a398c72b0e622fe212fc34704861accca6825e95a716fc2e285c115a614f45e44a0793b61c9c503532b980615045e252ff97721bf45da52e5845e486a910d221154d4b4e250848f0e2a510c38d52b58486421a1d7c4a1093e123c2228443092e00cc0a492a5075e464c3ca4efd9dfa2bda750cfe515e22fe435d8bfa986f3a8461b52a9a4be085c5a286fd1691497e57b86fd15e5496e2508021005e00a424b803308826774b048746859b1b3c16646aba45a1aaa91ecb15074a2d1291bc6af162d488601a8021005200ccc9886fd153d486e2229330a42b111422182eb10b1484e1f1924ea0ef2c141cd8afe9d4341dc75051938f921f2c460515798060f261e48bc4a27f44fc3558c0297df2fbc530854917811aae89f8bf90d562faa89fd1930d521abc5f746d18da244fa76ac44508823b52366c2490d9a1a823a7c86f0e9e153c2a68bdc8e9f29743a78a6a97572eac52c915714ad2eae5d591570a8e2eb25d5cbbd0a9a2eaa900d1ef22e748048b98bbd0aa22f1a900ca5d14d6151452c51ef893e110c24b84410a6a14e408085ee8a7b110c22081010a7947ae22184410a6947861a483411709472e3d28799168d45ce2a4854717b9455e2a1853f14b9076e0ed8163170d25360b1894d181d44fe250848f088a0b343d782270e3619da892d12516324cac58a5125a5ca1c0437f8bf2a1fb1ca489d50f387c625c2877c0f507f5438e2e18bcaa1b70d1c86d50e18e522ffa594c727165141de1cd838916650c5619f907712da417418a8b6721b7097c9098484a0bb0cfc82e4315867e0c5412183cf07122d82869cb8516fa432e1a384850486488283bca151256121412f824317f541761f18389079d3dc6353816310fa11142208d6b0d861c845cb98ef10b53c061f1838908253bf656e839b15c13be6203887a9dc73fe440e900e9d1b2fac3588be6859b11141664e4980765e0a6dec4a32949257e193895e8f1b17d43c64da38f5e44923a7c54b0e9d364637999d29ab3075caa64d318d76668a693c2a12c1d347e31094a683130f9c0c4446580c21192677c39f1b7922364468e8c897b12f4b8d4595821e165265dc39323c12dae26694ba967b12ac96942c7917663f2032c2c700c911f63d6847c80d7134c0354163901a058a597c38119752c46bf4957e95ab028cb774ad1898262fa331c2930cc52b26269980a931f0ba44c74abd8922497a54ac57f227d2586021971492bf0c7cbff495b8926509a4a5c4af2761250e0ae92b4920f188469848c382ba256a374c03b293503160dc80c48c5712bcc33461589861ba22cac0432ef113de25196d886731eec56a41f1888a1104c7a4163815e058c0f890e283ef020c23941f1867211040f884ed08e507c605781f1112207dc5338083067107de0f880af129a058c0fb919511225cda1e4c54914cd07c605781630b2a2cbc601894d03ee0ce40f884a1091e13b416e82df21e61c6c57a8701079209041c084f716ce0fac8f0827d12be434c4a1875d0571165616b81f08673058c19c8ba281ab035455144f787fa20141bf83b11b0d0f2688c900507262d9a19cc0af11222e7a0fbcc0d1122301a0b1c1f106aa1f240b1894d088a11040fb8ac9086a0c8c19483fd07ee432c90f938916962dac35287970f5e) (q (ReplayFast.packedGroup 6 0x1114221883f24e60e642ef4b238c1a16b41e8996c8c1b031c220860d08e52b1e170937915ad098652b8bb715ce4784130460d818e021430685ad03de1104238863b32da111422183d3107a5a4c4199489077249cc03e8f0c8c1b031c52d990901ad0f56220847108e6021436c439988824bd2163c7c90f5a487a0f8c035004200a424b84410f961fe41da8ac7073218342fa88ad22ba07c40fc82c71d22361c0f0823b05be0b5c1dc80a91fae3f547c28f9f1f6e05e4c7641f18c1a45744568399158e1f2c3fc83b5006607c41c08ad7109e45542d6885283e3183445687f907321f2c1da8b2303e2361c1ea41f18c1a22b40f84b238c1a22b40578ac70ff255d48ca90051ffa1d8c5da8e090ec64caa306c0c70c1a02145444ad79c022d3c9ec8b328c1b500c56b8b23015e0e643e587f9076a2b1cb498833077211142218e9127321832591c7cb161f11142218e9124e52b5e6c687b7158e382424f848f15ae02bc42784eb0b6a2c160f68c530e9d2b5e1cc8441088a2b1c70489d90f961fe41da969310661b64565ce83115e0b82419c4452f751836419912b0c2e183485e43d5b3920f521cccac70f961fe456582db1d22487c72382a4870f0e6453e838716650e661cc838315012b2e56588ab115a1f2c063844508861104939883f08e6020c3c9851114ae2edc2a88bac95972b1c3fc849f091e2b2c3d68e0921ae21241e991de959702bc56380c705ba3a4427582db0ff21f2c90f8e47088a110c2208473016a18ec41982a4958f1f2c06384a1091e1114017849708823a446ce81e133564dec9b18719015e0b742758473016a18ea544c44108e5296e22081f6945f2c2c57f80d91491285685c8bea940f1f2c24f803307a665b40b9817503ae07b49b1814b09d60bb4cd580ae93b3325c06349cb893e125c43185e892db1e94866952d10410dae4b68b8706d62cd24b6c96d16920e5c58c496d873e41da4b5c4a1091e125c90692a51a6525760928a892d25251e5c38b8515c22cd4582821106d606ca1bdc37b1811217e1dc8fdc8fef2c8c6069335180d1ea641591be8ecf13ac46380ae8b8b17145f190e315ad17162e28acb0b822b1a2e2c5c50b922ef2368c2d30e991aae24f8497082f47bc2f444118dbe3b5436b43cfa4be2bba1dac44508864f921d0c4a1091e0b7438c884e873b110c999437b98061c0458b436b85e60e9483b43699672153c52543598f320d0cc7b87c086931e641a18df70f81085620887a883e307bcb3441e18f6a435a063c0c717260d245b78b9f114602bc0f088c5118e1eb45d483e92fd2125c24784ef088a110c74899ab24e61e543f787ff10562d4c4ec8b372baa4f220f0c349018e2e4c5b78b9f114602bc250848f088a110c1ac8ba5119207c437c87150da21ebc57291e3067e2d4c1c48f0112d6274428d8773171a161c0f041f18692031c5c98b6f173e228c057835911922e94222844303e21b443d78677260e2b948f186a70d86083419f8b5317363c04121960d12d907c61ac8349018e2e4c5b78b9f114602bc4648ba5088a00d4010844308822e5c37e87a103e22b9419f86b7042a2e6c7418b2107ca25c45a991e30f661f745034215972e2e7c57286b70942125c340863d04861b6c494821516120b44590874b21f907c61ac8ba5173e1bf41a480c717262dbc45180af119207c45cd86a905aa2c8442f872913b627dc3b443599d220d245b780c717262e7c45180af11562e8cbf484450886435c93987b90d562cdc1ce835886930d240638b9305ae0b7c16e8e91173e2c845728b0904825f145a9827d07d60da45d4888b0e561fdca6e91a305710da645790d7015e1eb444e8ba286932e940b1834911662e7c5d182d705be0da4572895d142a12121b4cb2102c60b742158b0919760d6688c8b528693031c24f849723de17a45c7834917362ea45c985c10942123c24b84ef173e1d1c39391290a8e186452a81f3214d0d265d48b9323de2e3c2e0849f092e17a45d284a1091e0d242778b9f26621b0c5cb87150dfa449c2a3861914aa07cc8524349882e2e4a063c0c706b22e8c1b5836906860d2419e8b6f14aa2cdc4ea97bd171a03e42a08b8e86d30da45d18b9f1752221405783a1088a110c20588c106f6284450d89db24120ed41c083cf16a60bb43ff8767166e1ee43ca832d13ad1d9e1e78b530ffe0e045d484a1006a0084014849700660e641cb992f161216b458781dd0e9a2c845cb8ed533422e6a1e7c383070a2cdc1128b08876b0fa4442841286d72e7c063835917460e841b5887d115a22d45d28b6f0f320d0c3e08a1b24120b6c16a8b0916420e7ccf943a1888a110435386af245a2e6a1b5c0af113e0da616f8b6e86b30d645d488b102c6500c5d24359818e0d641b48ba5116e302a1b4c0c703e22e7c5cd87270bea20340b188810fe21b4445e8b9716de1bf43d086a907d253345178a33139627444fe91451042207c3b38045074206fa063cb9f0bea1104572836917460dac5d2816310fa22f44588b6f17520cfc3f883e9018e4cc492d8b9b0e4e1ac412198f1299a446cc3b8a311466266c49589fd12ee09748c78768818f0da45d1836b174a058c45e8b6f11622ea41f487f115ca2e7c19f887d018e0f3c4b48a2b24ae216c59087271ee22e6a063cb9f15ca0dac5d283691746058c45e8b6f1162) (ReplayFast.packedGroup 6 0x5c3c4cd49d581aa02bc61b4959815e128424780d51a4e076a333c2111685154635d8d4a8a8b4924a02899883d7031c4ec81eb015e03540ed84a1093e123c221802f088213b4ad988c901061ebc3f5831f0a722eaa0f5c4432d45058e3dd84a1091e111401a80210e3665148db86d30465035624784a1015e07ac33387bb0e2a035443f854502c6154445f82dd224a0b7c16b981b200a44646fc46679f4607aa2a8c66703d5151606a81eb015e128424f80350042125c5ef854518121ec41aa8c05018e241472c895911661fac43f8bfd15ee47bc60785e90e8e1b3c5a4823915a61c9c5f982172181151605780d517be110c2208545179233a42a8454581aa02bc2a28bde8aa31544536494d888611042f3853490ff127c24796110b7221fa3dfd1e715d103560f589d5015e07accbb80c7088213b423980850f661efc0b191cb10fa22d406a8b4b168a292c56e8b470fe264942a48a11167628acc228b4107ea2aca06ac0af03d665dc063844109da11c4239806f010a1efc35380d5074a0b5c16e8afb247a2c5c56c824121b503563d9894d01aa29aa4a6c16310fa110427684710d4e11cc04287b3088650cc0d98a1313a2147428c87bb0b0e18848f58bef142a1bf43b947bf88821ecccbb8443181229b42a48bc9232a14d4bc5894c81ab110c28e85190f7e169c06a8b46940f2f24604854914d925ae43191f890bf2c649f08af6878f0f1c0ba474fa5fe2ec20f8ca670dfa29820f5c1eb03e202bc4b5885f0e9e058a4b5c1eb018e0cc43d9c4ed14b507ae05781f10f9622cc0b18e9103d61ecc84b80c68f6710a45dc849f091e29b406c8b490f660f0c90f85bb12d62a9a0f5c1eb0fed21be057885f90de30223fbc3fd06aa22cc21a474f916a1d3a2c8d693024a217a275c4eb17722a9c2c88bde89d734148468a8c83d707b40fc88b3270a07ac5dc8aa701b62d220f8c7f703e202bc4a688bd018e13b452d844105ae0b7450384eb0c4211cc0568f97205e408c511d4cb2081281e1bd886f25321c044d3cb0b0a9e2922437c9a7177113ae06384a1092e1d3482684ed088213ac0568f97207240bc7f99023182a4d1a3fbc0af0f53128424782dd0e351c9606384eb89da2a220f8c0c703e2296c0f8874f015e2a2404284eb0e491e3636787148e4b02bc250848f006a008416e871b1b4608ec89283b91fbd13ae3e484a1093e0bac3d9921f10160eb49c241f39d1a2bba0f8c0af093e123c2d981f11ece47bc5d541f1929a127c01981f3085a07b40f181451c824ec4520854d1445079e2228441227e48b46b240af83ce07c406384ed015e1edc198c4430882152c437874f17ba14fc6748bc6815f079c0f880c709da110c22080af0ece435c1938539066211bc09091728663110c22083270a72128424f848f005e56cc0419172815f079c0f880c709da02bc45791ef06624d5c2a5920a8663079c0f880c709d613b405788af23de1c948b98d69064e0cc49d34725a3de288c5518545152113ae0f381f1018e13b405788af23de07cc8b940af83ce07c406384ed015e1fdc6c6872503ce07c406384ed015e13ac3fb87b7108a2c14759472583ce07c406384ed015e13ac8df90970e9d1836222872483e359bc3d693fd03e202bc0f381f70f1907c60f887c9161d14f66b58b7687432aa45408a9f15322a6a1c3c6cf018d07c61c38c0b03ce07c474882c7070e0e843f780b3017602e47048aeb0f5a137424f848f092e21f445b882b09de19dc3f591ef0d4e1b242f4853d029a183450387a917b22d6c5e88a9987de63c2503c4411f063f147df939b1f851ea63018f571f26508c81a460da3de2f8c5dd853f179514f643e82c70fde2bac3d687c9274e2aa45408a9f15322a6c1f798f887431ea4605438783ce02e41c384a1093e123c0178497116e1f8cad984ee870f07c470480af166607dc0f341f183ce07c40fbc4ed018d07c60f887f903ee4fe416341f783ee02bc0f887cb0942123c222802f092e13ac74881e126f6669c1d041f783e21fe43e583b5088a110c457883b106a478c8df81f715ae1444503838716e107de41d81f10f9622ac41e99ab237e3c54284886e83e307c441481f71d220b1a0fbc1e7091e125c0f884ef1076127c221876703ee11bc8f791bf0bd23a44cd58331229a55c20fbc1e703e207dc74899aa83ef4cc43b38497093e1f3c198928105be3a8479e85c503c602cc1fd41f1815e1fdc59980ae83cf07c40f381f70a7a1e34057453d83ce07c40638a89010614f441d93c88a7b031c0f881e703ee1d9c54480850a7a00843d686772e5a0b1c415860c8cef111436786768a7b079c0f881f70ece2bac0638a89010a14f4419961d054a0ee47e882a515ad2bae17687ff058d14f60fb81e72fd22c3a0fbc1e703e207dc057966f0fed07de74881f6882f2d145758afe83ef125c0f881e7093e105c22080c720ca22e4be281f703da079c063849f006602f40418b23029614f48b94b23810622e41e581ed02e220ac41b8b23243d2cceb37878c83ef079c22181f725b23aca591c7cf22e507de063844103ee079c0f893c88c1b020c9e445df9bfe40c4133901a83cf1834c0e80c703e21834591803314b647fc91287b9093e079c05785df06120c841da87ff105605249d88e411482153c55145df8c1a031c91281f103ce02bc17585f5101a))) (q (q (ReplayFast.packedGroup 6 0x5dc29185f30bea0e1c186848f094203bc38a8441018e2a2405686c90f6601bc3a383e30b92445c89c912720da1cc4a59987687c70c3435380af01aa076c43e8b8b15f22ffc53783e70627090c0e094e283070f8c0c18187815e03540ed8261116217d41c3848f094203bc38a8443088214240c385350c4a18840638a89015a4454891906b1de261da0c3c50f0a0a14241c38261061a1a9c07780af01aa076c43e8bc517922f045e587c30fe2031c40f86c9144e2f0c393831283070f8c2818177070e0c3405780d503b609843ee848f094203bc38a919310fa127c22284430066110406388c50b661b248f1814b0a123cec79c907d243e218c29a913116e62ba45e1818302f6061c8e043e38a1213c42818177070e0c3405780d503b609843ee848f094203bc38a9193092e0f8c45880c70d921ecc27687471e6a487c3f785430a1e299c5238a6314de29842e6c7271dde3ada1f1c523070e02bc24784a101de1c5424f8497088216cc2f591150a5244c21cec53f17b10e1e1c383cf0882110c674839d079203bc5d88bc10a7e2f3a1e7c30d015e03540ed82610fba3e8a1e4c7b3018d0e76057851125fd0e1e1e780ef015e449418680d503b609843ee86a72326110c24b8441070e14d429c83270202487c43188c5251e189428b80c7151201bc16883ff073a142497f439d81de02bc06a81db10fa2dec5308b27159e0704a9f4387879e098418680ef0b9a0e741c3824307c61bf41e48be687c7098418683c917f10e7607780d517021bf45bd43878b9a0f3c05780d503b60c3413087dd01de1114221838707d20f8c1ce86fd17ee478c5af43cf81de02bc1e7438781de17340f8830d015e03540ed82610fba1a9c8c980ef10fa1284221849708823a4490f87ef070e2fac5e085470a86031c5e78bb1088e1b2427688b10a2e25e45f3874717ee18844ce98f1139e13821c3c261061a1a9c05780d503b621f433086fd23f62f140e581c70a862f641c38bf525fd173607780af01aa076c18682610fba1a9c43e8b8715ee29b45f98bc90b9a1efc33085470a8647ec5ef8bb9038e2fd455347bf888a110c1f483e311b2303a2e6c0af15ee0984186824317fa0f2636480c6873b111422183e907c6301c8f18b6484c303bc05780d503b6031c46488c10f6646545f780af01aa076c46080ef018e23248ca87b3073a09840f886fd178a15246014261861a03bc36c8681018e02bc06a81db119223048ca87b30bea0f242e6804304c261dc4cd89770bba1122130c0c7015e03540ed88c9118246543d98261091e128407787151ef202b483385dd26a616f22f0c4b530ee51ac22a45cd815e123c25080ef0e2a110481143c98882031c1309270873b02bc06a81db1182031c46491950f66281a1c3c0ef015e48820f9c1f322122fe435b8af0861b03bc01a802108862764130962904720eac250848f01de02bc38a954701de65520f5d09d224e4444a22906681df07ac077830d070e02bc06a81db018e232460187b3232a0f22077c0ef03d602bc06a81db092e0e742e682610d9e51da2e6c44501de1eec221830d23c607ac35380af01aa076c22080c714b611cc36986cf0d8a01bc46491950b9a178418a87bf15e9178606a8db08b9b02bc503430d83d602bc06a81db070e2302077c1eb01de0e1c130c0af01aa076c06384ed119103be05780d503b6464c0f584450886031c36986cf0d8a232446087b3232a39a42e687bd242a478c3f7826110de0c345c28af5180629ac5e38b6717f60cfc07782e520ba0f8c1218d54861b4b9437c81eb015e031c36986a701aa076c43e830d15c22b7c1c48358861b1e6497286f9045e1ef405781eb0d4e03540ed887d0506284c4e8882107020c32130c0af01aa076c0f580c70d9e23048c985cd242a218c22284430f7a478c46486d30d4e1284ca2820d0bc20f6c0a681ef04c121ee57992b517f117465dc8bb50e022c2a130c0af0942123c38d80c701aa076c46488c1232a1ecc43e844108e618cc03780ad283a606c1538c7b06f617445dc879904c1178622280af01aa076c0f580c70d9e230422185cd0f7a478c2f084a1091e1c6c8c9921510c6110443089cf119246543d985f50c9e3ff480284e106f6266c4bb85d1088d178606a80af1c522d3c5b4839f1605173605780c701aa076c0f586cf119223043d986c50da60d742e685e110f644622f0c0af01aa076c8c981eb018e1b4c36788c911821ecc8ca835d0b9a100c17680330d4e00a422085e108e60414037833322ae08fc2888bb9176e436c573495988060bb425080350052125c019874b04a247a49b3487b88062014057919501aa076c8c984a1092e21ec3a589591ab20b441ef495985da031c3d9802900660414c1c45cd815e031c06a81db03d61b3c46486c50942125c22089d512b217347fe83d707b207bc817901b053a0b447eb874b1fd640c42ef94131f1d17364ea80af01aa076c0f580c70d9e23242fa86c50c9e128424b8441142a0f5c147829d05a21d2c2e6904d1fbe408c7f98ba7285e0ac47cb45cd888217347f0902501ce463a50ac0af01aa076c0f586cf119217d4460864f200a285405780d503b6110474b84e130ee12dcccc90e492b3275405780c701aa076c0f586cf119217d446091930c9e110c22086f912b23ff409491f910c621844e784e1142b) (ReplayFast.packedGroup 6 0x58c3399693041a0e4c1e78243015e038443e834704ba249c49789db14361f043ba879d0f321a3410981e105062ed43938bba85074d648ff92008427110c28e8bb882c70a3c1e780ef018e11144198c7d0cfa486c0b1879704260e041b58ca51bf1084e141821307390a0e14780af06f633045a3421384a60a3c05780e110fa1104cf883470506097c5a48b391432284c50d870113fa274490490eb216e401456087690a361dcc029821308562e9c4a3905f291e3b14864964c873b02bc070887d180667bc5a24393888a00843c1983d0cf903be14780c7015e1284222802107c603bc28283930f063c8cca286d330790e4e0778505018e02bc07083930da63c6427682df11910e4e077850507c6031c05780e110fa11145798af715ea1c041c99005073a19f490d87bb15ba2b9cc7d80d901b61fcc5238a7715be1ecc1d888c8873b2bcc2828af70e020e4c0578f29051e257406380e110fa5a4cc65921522161fbc394835915b60b5c5704393815e2bcc2828af70e023ca4147895d018e03842228443074a0e4c56e8adf0f7a486c8f198cb073a2be2282c28f0d02031c05780e1094211140108443092e183441986d3307a2bcc0f0874715f21c9c797910b24e6437c208c29521a103be1f1828f018e02bc07084a1091e1c6c07786d31e463c94cd540ef8942123c147871b07d20084077983d07e903be5798681015e0384250849703c266ac3a380ef15f10fd60578f0905223c3a1f4c0af01c220f47888f1333550f8e14783cf07231a9c05780e10942123c2228443092e3f9438d96730f6a20f411583912a42496ccd588af23c62b5c7884391815e038441e8ee7072266ac17682df15ad0f3e353828f018e128424f848f005e25741e4c0852b65070e2218441129a33a40e18a4514ba07145284387896a28b4aae437783d216e2186c49f091e16e41308eb2830f438459590e116522cc2063c0c7171a0c340638b8d18522e7c05780e110fa128424b88bd116222dc5b78ba9174a0fa41c391c915ca0f245cd87470e4e1ac4a668a33030e0dda1e4c6c326610e1e05780e1116e2e944588ba90fe222f45b783e9173e128424784970e2a2e5c37e8387220e0f247b88b210e9a1cac88543c997522e7c05784a1092e2e6c3a3839d8e4e442a1c3cb9f0d4e1aa49988b9a861b290c5d14261815e038422187b70a3e20ac90f41f7aa6e07c60c08722818f110c063851c83d707c453640c78f761ec406341dba1d614a48814187815e1be4380930716120b7414e822f16de437c1cd8b3681df1c9c79740d5815e3af2063c519015e031c07781e71e4a0352077c0c70a321b5c3e680d5815e03845cb8b9f0dfa2e943db882b1d7a487a063c519015e03842509371088611048758ba3172e2e7c35a91070822241c29a9775220502be07780af010a031a057c72501de02bc06a81db0882031c4648183810a1b5423b40ef81de02bc06a81db088a110c220830d04c21f740fb8183118a478c0c38ce9079e14f419f81eb178a2f245e090f316ad07ae05780d503b60c3413087dd23260e1c0fb8183018e061c0418e91243e1fbc220844319d20f3c544853d09ba111446291e30d4e21f40f5876f13f228044e89209073a14fc284850f103e2f7a1cecbb920ba2d520f5c39d1769061e06a80af03b6060c462830d04c21f748c9844308823a4490f88630a6a0f3c5d5418383060e1c18680af01aa076c13087dd0fa2123c25080ef0e2a110c24b84410bea22c40c385030a2e18a4310862d018e2a2405686c90e8e273c0f584e1133626644ce897722d626b422485530002026c831852920d907ae22081ea830f0f2405780d503b6098445881f7061a12840778497030e299c52a8a6d14de298452b86c90fe21e8c28287470b9a298a0c3c0af01aa076c13088b10bea060c1c3830d0d4e123c25080ef0e2a21f424b8441030e2ee45da8b7117761fc41f480c721b21b2454480ad0e8e2ecc39398f120e263b488f41878a86061a0fbc18308822aac0fb907f15d20f3c57380c70f66150c52341f7815e2bdc0778aef0f42060c55580d515c22bcc18681db04c21f7443e84450886031c46286c923c625345788adf15d21f1431e82e50fe60e2451a8a27132a13c41fa4183861a02bc06a81db04c21f74221818307c607dc1fac51d15cd0f8e0c180d5079e2dc20fbc33f07ea03c41f18445015e03540ed830d04c21f7422181f7118a478c06386c9070e464c43e8e91243e1fbc39882e50f860e243df8f010f42470a3dfc3e701de02bc06a81db10fa2f3c3df8be68f870f9c05780d503b621f45fe8bdf0f7f07148e0473187ce03c424784a101de02bc38a80d503b621f45ad8b61038a170c79f91c087eb0c3405780d503b60984221844107c614d422287dd03ee23148f180ef178a2dcc5e48ae917822d5c1f3833f12e10f8e06a80af03b607dc4628177061a09843ee9193093e110c24b84410bd60c4e4318539064e487a0fbc183070e0c3405780d503b609843ee86a7091e12840778715232621f422184411162031c36487b309da2a2479a806f243e0f8c3f783f503ee14d42df862110ba145c5188ae716e22ecc495833f1c9507de05780d503b60984458830d03ee031c36487b309da2a2403783e307ea1a9c43e8b7315d22f0c1898a5883ef07dc05780d503b60984458849f092e)) (q (ReplayFast.packedGroup 6 0x2b2a075ce8305c1035e06a83c912ba035a06dc58f21fd035e0f381d881ab031c06a80af01c213b422182dd11924b6419840d5818e110423980d5015e110480584b501ae26144ce84e1016a49e206bc441015e402c03a85bd015a3e2a06ac0af2019034e17580af01c20f3c4644075815e1a0406a807501a6035c88380db01d64b9484240db815e036c03a80c701c213b4464887f066103ae07780db16322c5c3cc80d301ae035403a8681018e0f540578b15220e031c070887d24361b4c1068ad904863454c9240d381b61284247871b00ea123c25080db0e2a08bc9d28075091e128406d8715045e03ac90a87ef0f7a034c17580af01c20e041e083cd075e2b1406d80d5015e038443e8aa3150a0d6455340eb891e128438a832123e1036e03a82eb0d0202bc07080db01a620f4cd583211e4a59c433880eb02c5036e03a82eb0f72435c06a80ef0d0202bc250849701ae1d1c883910b01b64b94075c2250db1036e58a8727163501d606d80d300ea035405780e10942127c247844301d61c5438d8121119207b41e396a30b6504868fa80c70f6604841b48b46824307bc05780e110fa04845db8bb90f3e50cc50989d1027a05d41e3816f07020eec5b8812724262d5209ec0af01c221f42c390c3104e207c1cd87ef0fe22dc48d08bba8243031c3d980af01c2110c22087ab01b229b409090c30a6a1772090c1ef018e1ecc05780e110fa05d41e3816f07020eec528812724262932075c07501de031c9ab80eb0f6604f451740eb80ea036c05780e1107a20d441d849f088a110c019817502e607b40eb876723c6052a06dc0d506f5035e07786a704223f940928227246e2c52069c21107220b6c7f2407581aa031c05780e1093e111422180330882036c7938f2921d6035c08387b301060c347b990ff0076014c03a88dd11fa14642759273200a058453e8a8d01a6433c9e095bf20f1035e06a80af01b63ca4793868101ae14640638443061a13b428e87bb07a9036e22180db01ae1474250848f0f6e1eec38a40db815e038406387b30106036c41488350242425cbf4921e81b7031c3d980af01c21ea446440d586d61be407780c7088a035458a92e5168a03ac33e87bb176a036406d8a671b8e2a7a075c6810df20dac06a8c0301de2c5497280eb1fca2d1405780e110fa50cc50c892d03c109463bb868c83c3083443d40eb818e1b4c5f040d586d6031c22080d50da6021423b40d586d61be406a80ef018e03ac16b82d1162e0e4c0f0876723fe1ecc4d340eb86d61be406a8833041a1ed47f28681015e128424b874b01d64b9416e829d04be094456d8729202d097e2508681092e1d2c0578b85168e2cb439483e321be3cb490f83830ffe2d9a128c243015e038443e9087124e24bc4ed8a1b1dd6649458e87750e521a32075c03500521a04128836b0df20354419820d01de02bc070887d162e2b641c98afb05c20d1c12181e10e5234c4210843116360f8c493833301d61de206acfe501de031c05780e110fa035426e84ed11920b5c16e8b1715b22bec1a3824321a9035607787c50d0202bc07084a1006a00a424b80d504be22fc46487cb08560b5c16e874b04a22c5c58c8ad915f646cc242834704861ca488c80eb14223cac58183eb12a1097e063844124e2031c3d98fe506d61be434080af01c221f41cc92e505a20b74460919306ba46544ac825f15ea2bdc77e8ae106922b6a12fc681015e038443e831518122d243cf825e862b0c54869439981de2c5c58c90cb15b10dae1cc8681224a02bc070836b32b10e6610880af0732104479180ef0d02300c58a836b05ba1d9c9cc854a882303bc340908516290f3e3dc90d70ecd0e6637c83cf0eae1c9c39482110d0200d4010841105a20b7416d8b2716620e6436c8adb0ff20ed43b88b1c88230844077868116362bec3e587f905aa0ed436c85908793031c250849f091e00bc1e443cf8d0208441e780c707aa031c1f184ed04c20cc21fac79306610f8e05784a1092e457a1e7c0af0942125c7918f2d0db20e7616a874a8733031c05780e11e3a13b4bf4436b818e13b41ea4283815e441c36c826f272503be0778211051e058c34081d90db209bc12ec0af2725084e05780e1088a110c78490ad1e1649ca108c681227d0766057901282c71284247871881df0a3c250848f02c61c6c0b180ef04a60a3c05780e10042110c41481d91fca60f43388f252b7107661f480af01c220f4414828f0942110c24b967307ea47e40f083212a423cbc785967104224cdc3938b4a82c703bc129828f12ba0e4c0b196930ce60974109828306d607641bdc0af20290dae05780e1088a110c8f183ad11810766129828f2d260e4c141836b005e00a4019965d051e031c05780e1085623241ed87b3232a07642ee85d086d702bc070842b23250a0e05780e1088a110c760927284bb097414780ef04a625740b1867307260f3c34080af01c212842228443092e300c14181e10e8e30343938f2f24e6437a141cc03018e02bc070844508860dec6049005085623244608b850f6613b41cc91e314d6424c086831484bb058c14780ef04a60e4c4ae80c7015e03841c082131806097458f837b1e52632c16b910b0e522cb212ec28f0702084c60180ef04a60e4c34080af0942125c0f08747181a1c9c208910a84270a3c077825312ba) (ReplayFast.packedGroup 6 0x1f2406380af01c2123c2218441005e13b478d8471243e1b3c6c891030c42145c87f850b177200d63d08bb0805f00a401980210f2e01d406380af01c2128424788c50d560d54881878d0fd500a6019802f006a12842478715088202bc87585bf0042110c29a852900522f2201ac0c700421e5c03a84a1059a19dc3518075015e038445c80d4805f00843cb80750f9202bc78d921f0b7e031c070848f088200bc294847121d61b3c6c8402f804201d40638443088200cc29a847117921b3c014c7a11781008603a80c7015e0384250848f0886125c2208033004213b445884710d9e1b2438a8747005e16fc29a802921d6442c2948bc517861c9c5e54029805e02bc0708075004212844588497018e110427684710d921d1c2fa8437005214a487690e70eae28f460385c7253500be05780e100ea008425088b1092e031c22084ed08e21b243a387dd0d9e22f43d98033088600d40f5802f17ea145c310862d220a43c484787571702071c54f402f805e01d401080c7088213b423886cf00661ecc01a81eb0a861d3a01ac02f0a4602bc0708075004212844588497018e110427684710d921d1c24780330d9e1c542fa849f21d6440c88590f5097e17cc0c390e109c202944cc8e5720bd00be057807500421284063844109da11c424780330d9e1c5480a8029815e038403a8021094222c424b80c7088213b423886c90e8e1b3c019844300524494017907f0a6a4a3c31382d1030e02a4876909520c243dc8808ef1172900be03a80c70882008427684710d9e00cc090402181d600cc03a80c7015e0384250848f005e1b3c3ee8715016e035c010803501de440c090803301a6110c29f8a0525fe036a077c48f094201d4063802f00661b3c38a80af093e1104077852921d6034c2a385f70c0607ac8748377211103be05780e100ea00bc3ee87c9018e1b3c05b80d70042487c3f786c90d4e00cc43e8bc517922ef45e08bc30bee1bf431e881f0cca259c513402181d602bc010844105d63c5cb968f1f1e1214a407740d7816e01d43e480af01c2272ccb0921e816f01d43e480af01c2110c2208535062647ba017c0eb00ea031c05780e10942127c2478445088600bc22084712b6602dc06b853523de14e443288b3063e1a740e187eb21221ebc0f940d780ea035c22183ab175503ae03a80c70882060a01ac03300ea1f2406380af01c2128424780350042110436787dd0e2a08e490f89cb01d642dc85790b50a5204865e28bc90dfa2f02075c0af01c201d43e487dd243e272c06386cf088603bc28e80ea81df2cec5e0821715d103ae24784a100661c54057844101b64aa40ed40db979e14fc5d8403380ea031c05780e10942008424b88ab11721eb406a871f01b61b243a3803305d63cb4b9681871e120b441dc403380ea031c06d86c90d4e02bc07088b7115647bc3558aeb0f9221f424f8445088600cc22082c724e609843f7882b1756020c23984dd01d6061ca6f85c5029643ec83a900102b20e840f4817481d702bc0708075094222ac24b80c701b61b243a388b723de1aac220910121da1c3488240db815e038403a88b7115647bc3d687c901ae1fac5d5831904c1035e06384a1093e123c01780832b65035603a87ad15d61f2406380af01c219dc41483e90e220ed456b40d397b22f7c37e8bce80eb031c250848f0882034c06b807501aa13b438a86c508e1035606b80d5015e2324070407581ae035405780e1119201d406387b314c62fec06a80d7015e038446091950a922f0a06bc0d501a601d41f480d716fa036c17582ed16860e0c5b040db80ea035c06d8bd101a602bc0708835093e125ccd590d70f9e4a045ff8bc30b823c8206dc07501ae2fec06980af01c21be406384ed23fe3c6c5d999ab0f9e15045e140d781a602bc070883b0df2031c3e699ab1e3613b41fa40d581a602bc07080d5117620ec06d87cd01ad036e05780e101aa22bc069883b11760b5c0c383f507c666aa06bc3f5335503563d480d380ea031c06a80d70d4e034c36986cd17f22c4c5f386ff0505034e06b80d500ea031c01a802101b61b141c98bf915e22c4c075870117fa20cc119922501aa036c1c9807501ae031c3628b1317f22bc4075870117fa00d4010883304662fec06987b323fe298c2a78bb281d7031c3628b13015e03842208f2921d603acc65910b174e417cae885bc81d702bc90d8667216d036e06b80d5015e00d401086d9046e03bc89290b7077203ac06d80af01c2128424b82d708561d3480290cf22160a4458a8b1b0e562bea06dc34b015e42dc42f80e1093e123c22284411d0622d4867981b200a4ea414885b31616036c58640eb81aa03bc06b86d9015e0384222844101d62302077c0d5004200d411b80d70db2522405780e1094211142218497088203bc0908f2721d642dc93983b92ce20c74352874d27060b1482f412181aa035ca448021006a08dc05780e1088a110c09082eb0f72598c939830701a60d3c8ff825d14922c2c2a78b168243035406b94890db203bc0108035046e1a9c05780e110fa11041dc8417215e084c7848121243e1fbc3ff882b15ae42cc12e90ab162e28e458d8b0328660e341b08a1114f228ac0f6885d10b64b9c841412181aa008401a82370772084c1c087b7158e035405780e1117609742a58b1681df02bc07084450882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63ca222c0212785110e01085d688830084561443d80425e1221bc02127d910860109396882f008452f4411804256aa1fac02124d90fae01087fa87d30084a5c43e380424fca1eac02123050f3e010917c879b00848a843c7804212a201bc021006d0e66372970d252e0e621d0c8650c6506a63b1908a81d703ac7de81a91e8e0f1c0d48f47015a0e847c143c79f9602b47c183911f710ee685490a281d703ac0d48f471f7a3f241dc82a1095e211ca5f8fcb015a3e0c02c84b5295e3f1cb1996c71f6e193c02283c72cb10ee67e181a91e8e02b47c18fbd096a010c28a931d29e2642c1dc83c79eea1d744ba8fcd339a112a1d7c0cb2b7103ae0758fbc864345aca4e40eb864212d40d48f471f92010c14f83c71f960ebc25796331a564ddc7e380eb1f990ebe0d48f47078e3f2c0568f831a663f0c28a8965075e3f121e0c29f0ce20f021e3c0ad1f0601641e396331f8e1a1c3ad8fb907930ac437587da878f02b47c1826d053e3eec0ba8fc3263a16744ba8f9d130257747e380570783633c9c383bb92764f02190cfbd03523d1c7e483211f6d0cc61489316864302b47c180591f760eec19883211f960e86a97978707410eee25a8d331f86145498e99df12ca25d47ba83b99f8a0ebc7e543b58dde4e72198c059008a12bc7dc829103d63f2c1989180875f1bbc1a484d71f9a0eaeb0d8611133261da1d0d8e91f890e663b091628727466c4c0932f2ece16f21c8d43128fe3a5a1c6d8e9231d0dee02c84bb09c653044cc82a722d62604a2485bd02ee1a040a281470e9203348f14377933626e40c9436b8a2a16621b4c999268d0d36889899886931bbc5684347802a5c1a1a2c9bb049723d400141d984be54220d4cfbf0352076402984b51f7a463c330824a8137014c2b989730c42026c9a1425f807a014c21d89990386266418389810f8a50b204dc1770a46026c91d94f483b71f34bfc41d99f9207640d48fbf03b612d47e38f83277e121c46d8fcb13021bbca7a961b09ae14a47e241db83b206a47df81db1f8e3f2c9df98ad11b61a04bdc41d99f921374037807d04be076410980bc8663193c22598e932163f12109c6ef09b662b4a90868f04250c8614781eb1f71097e1988fc900de137405e825f06423efa198cfc90d4e06a47df81d90e421bbc1908f8306620d14c4e8fc2868b55f47538ea3060e3f0a198c4b509ae2b44b0d899909c23f0c3088fcc864312d4c568681285a26144ce84e11f86627430896b91f99034601e80d0862b112c990897504a608bcb0d874532820b82189c29103d50ace2e194f484c3023401e84b50876266c4cc916b13023dd48b79449285a53d4ae282b30e5a0ad4078825712aa2dd4130430daa120c1e046803d00a612d421d899b133226748b5898111be45bca24942d29ea01dc12383f101e2095c18b895712162784346864112aa543c2b3818a85d30a444804261862e159cc4f425f9f7e014c7e394af1f95076603784dd03b202f2117c05322d62604aaf9767285906a67de81a9045e3efc25a825f1f92534c7e3425f835208bc7df86f904ba098412f82c78eb63f1a12fc29f00de01f426e825f095e3f2c9bb94bf0cea19b441799d10179097e7e586ef096a3f0c7e3876528ca3f34270989d2d722b447c141a99f7a3efc12f81a912923f220d4c26104be0ba4137822f1f7e12d47e48fcb303e1d8c7e682c709c206a47c18307096a25ccc7481770892153499f41a99d5201f403282c509b606a418389732dd25cca0d4cea900fa108421893e703520c1e2ff8fc485db06a49f342e9845e0ba47df425f84c208bc7df82e900de137412f42e9896a0b9ea798fc2859b0a7c64d98cf04de0b14b62426184c23efa163c03f00de13744cd899912ee2604225942d08e64bda15cc54d11b65582141c03b03c1098602994592105097e239938a84bb12d4b2c94f1143a5aec69295c50c7a1e9c4ce824311be24a41a29438849f15cca4c424b81ee25d44bc8981133a62bca7a423983fe0a4c37290bb2e19089e3058226845f00fc7de42278222523a112c44b1eea25d210bd4732491084e01086ef09b6024c25799bb26f9084608885ff2b1d07ce02684bb011a00f4ae3988d09c6530412a8257133626648bc893322d6026c07683f111a20c5c4a082b903fe0a4c37294f70e121c1c3f987a10ca6274c21e88cd09ea51020f5c2b122ca4c5a0f3c7810b09078602684bb133226748b588df013a026ca8f9295055a0aa407692f283b71c840ecc4dd1bfd070e17382e91195061e1c0837d19b1060e12486c72369058ea5f871b05c21bcc77c413d856254f209cc765251504862b681850ba627144e688fd11de04e40059374813302640e281c1037a3062077c7bb258d03a6981918e81c744342fb910e800703a400180e281d7193c3b2965881c3148c98740db869a08acb4640d7b3ca16da06ac89f0f35034e010824b049e00da063d88722a6351a05bc0212566618443b40af896a562a03acd47236a621a01ac6ad0b7900ce3b09997323a553c07883f12c2500be3b089ea80530e6c4b64021806600843cb80c700ea00a437c867708861474010802f17e61e9c5dc402f80421e8c01a4029815e038403a802f116200a401980210f2e031c250848f088a02dc88187150e361b3c72940b780421e5c06b402f805200cc010879700ea) (q (ReplayFast.packedGroup 6 0x4162104c0eb0b52082419083bf0cca184cad8899922d650c40dd8fe6877f40ec1c88fec8643197c7c842098b5203ac1908209206e41247ca85cd2cd90c8682690391f2e198cb36420983ee16a425a80eb00ae0efc32f98a304ea0a7cc678c9b2b06099410486a50db24e2445c89ed05c20c844cc46658376405a32fc1bb1f150efe075903b077e3e42329d89b01d50c4e01f96b483fb014c1894005800a07f2014c565005116a626e867d01d606ec26e801720750cee0d9855c86274ee427441f781d607dc189833b2e4216a432986cc8cab18643328f928ca703ac30c84b509c226644cd84d70ae645ac25a843b1fa65b5c7c5808d218e28b47d28621012a40644e387630ca6124cb0d46539d7e16fc8bc858707d21b84c528fe712aa1c1c38481ff0ca6197c407898f119916a607597211fa6524c182433b8b52411c25786551f2a511481f844506763eba32ac4af0126123c2208579207e4b6c7d745a9ae4201f432a85a90d991b5e7c286d5a88a3f6a366d011288a3e2a2d4d0151f1612bc3778349088a16a480c8fa5121e05e4b608ff902a2620232ac2132029174e7ad8f43012611022a3c2931f0d0c4e075831307265c842a38f8b07223f9a2a3c4dd01890e4eb909016862707dc07585470726405480b8fd300b2511480885d30caa40643108fe703fe0c4c7fc942b138e4cec7d246c786263f9a1c9c3930a8d1aa6b638f4d06263d2a2a3c5470d511ab6ba08f928d57187430390448d533e2c26e867d802e405a33bc0171f091996294810f13bd190647e89330269174626b857319c114e6377936e86770cecb184393b18603aa19dd47f218d08960228225096a0114b2c42f5808a590cac442438ae613641e341f781d6090c29c833b03ee0bd41c985d1288a40421c9c2f50ba212d47f398a70dca19f41c98865203112f626e9445268e3eb44cc84d722d62604b0d916f0b7a128c1538681145a4f7c3a442f580b21bec26e8f9f288a4d1c7ed89990517135c2bf916b130228b48b785bd0c760a9c340915a83ef090c07585390676199430981f72b62266c8bc864105e907de02c86fb0cee07dc2bf8ff5268e07fc14986e52192266c0bb88f312660a2c1af84bc8ccb3f841c88fce83ef016421d81f728261b94332904283ef3fd40fb8fee8cfb1d8c40b960b2bc519de7d994131f410cee12180eb09ba0ceca229631206a266426b916b1302431ca2495811f5605dc291857f09eb13d42f9433b9fb214e419d82428a73090c29c90391fbe645c80a4663933245aca188ff285eb12d44f689a3122e26744d6899b1372184c0ae810f0a1a193499481d50aba50d417a44bd8cee052a121c6a90cfa03ac1218f850ba23e2a121c0ad01d6090c7a194931f09090e07586a90cfa12d421d8243058a1aac7a489ed1336266449989b5097a198c7a244bd937210ec0a985670a1e12f496586e11eae34ec7af46638cc63d5c2b097908cc7136c0d2857f0cc63d2a355c2c5096a10ecb36899b13322604a1694f50d02148c02f87490dc2143ca4984dd1f9e3e7c048950f1fb62194c8142438c26137400b8f5d1dde3f8477980532cda00f44cd8999133a523c499898111be044c084942d00ee090c11c8ff48d5303ac7c886a9015a3d52354d4931fb119f629c80eb0cfa3e5a34ec0c9020919f67ef9493015a3d6a33bc0bf0082250a2e8c6610ba1199e04881c304710e4e9a383931331199604684b5087615844cb984c8c9b184c286810f24ca23e40014641852e5f9a31fc2c503b518f640e928688a31f143e384508c1b219456884a3268617bc291817729ea48eca2445dd89ae548c94045d780b24ee22e2c6ed12a914e62e285d70a7117364cc916b0b99175e05680eb0bae3e2c2ee86ef268e16a44cc45dd815a3e2c80b93470ba726648b585d28baf02b425a966d1332175c37797270a79175e05684b52e4e59b44cc916b0bae3f8229cc0eb0b8a14e47ac80532cda26644c0942d0d02177482486ef315a3e54c69961b09ae40fa2eed66d133245ac26e80171f2a1736a188ff08a73171407585cd0bba3d3c37780532cda26644c0942d0d0262b4a4989811f0a2bb429c45dd896a13742ee8f5d002e3d2c4f68c151e85177626e966d133245aca498fe1002e175e7c294311f9d174ea188fe68b9b171425a80eb09ba59b423985cd2e4e3d222e6c99d11be014c01f938f0b991746b3680452c85171607585c5015a3e4402c85c320760efeac4899922d60efa2e6c99b133225dc4c0844b25ee11522e2c0eb09ba3f647aa803d0c324c7c8bb903511b6237c4c0899d285a13a434085c520761bbc26b98ad2c363e422e2c0171eea3e4217ac2f51ae9170e37785c31f22152cc698999206a61dc1a4861d2079170ec5686810bc21874303903d2d7240d22e0c053277116a6a22961b09ae40422cec99909d1164617b850d0b21166617b80028b23043c00145538d1e19322a5c05931a6586c26b90348a8f5c840754543a9223d5229fc4d72a4246141e3453d9f0a0164c698539ac36135c7ed4517889611243d385070c7d143e047946681d703ac7df43c980b20f22285c29d303514161508831297d13d6432863b1459008601099bc89d7008494444a9804216a207fc02101fd1286010996a82070084081449f804265f224bc021330d03ce01080f2891f00848c544858042) (ReplayFast.packedGroup 6 0xcc04d844f015a3e4425782970eb61d9415b8f9b0dde20ec69585391a4e3e1ccdc828f0c9e3e240ff8f93016a03ac02082f711da043c0ad891b1242260447b89e6852f02b404d97231f1500ce04d84b5052e00cc7ad80ad1f2e0164a57904d268e532c4cc904122d62604a24916f2b0216f40bb80f1054e0fc429185270d021a14345837710aa219482787d50eca02b47cb93471342270c3058eed1dd2229445488151022274c468840f06190dde26b85f309461d42186c60b1dda3ba44528811132a242c1bb818a84b3189c3cd405b928603aa019c29701361d845928659133626844cc917911aa2604cd9825900b600ca15bcf5d015a3e6202dcb25133226044d089f3133645e43b084b50d0e577437194af061a5fec9e398130e66016c40983f310ba468c15b429781360a5c7ad9039015a3e5c27a875b0eca41348278a230b0325cc12781770a466064a2444f5813628744cd89772cce40521d5c059295e026a14bc09b052e026c3b08659164a266c8bc99b31342235412c8999130200ce1d5991d0b7a1f1c3458eb100650eae04d87610cb22c944cd917933663d2c04d87610cb22c944cd9179336602b47c3425984b21f643604297964a268446a89f3133645e44cc86590ec212d434393b50dc652bc59f97fb30264bc43998009052e1f543e987f507e6550442e430d964a26644c089a113e61d8425a86870dc652bc9d787330b8e0022183c9812b02148c8b5944902ee135c27a425f896a23a44c1899b2e210896316942a83ef1bbc69596c12011026e04d8225060e1604183809b04be0894029844f03ee188c186879f1fc10c3604d8307044a2ac41588fce860f026c22781f701623e1212fc09b0d523f6a0ecd4cb1f09026e11297650135070ec27904e81370764112844f03ee06e41d587930386026c25a8ebf1d76403c80b8307069213843089018813712bc04d41c38f260eac04681d9044a113c0fb81b9096a1dcc0e1879d061a566c3b1825e861b12d477b8efb061a40f23cec44f03ee06e411283ab0f2607643b980530c4e1e743cfc79b30851e7625a8eef1de60c3481d479b89ae63aa04dc6230ae600f404d87990c2e631a3ccc05320a2135cc9092e8813700f4b8088f300a612d404d8d1f200e044497482f7267e563c46d81771302503400180e5029a055405f999d1f651dce25a8ebf1d76405480b81f301361dca3c9c3ab044a014c974836591b6237c7ba83648ee322846e54227844e3e421d5c44f03ee09860588f8a83b30eac0468225089e07dc0dc84b50ee2532c81a81d91dbe3b6c130425f84be40e20e1c08d007a014c21d8d25143a1f144cc825f038607cc81c477187560234112803d00a6113c0fb84b508761dc47f7811125d207fc99f88dd119a05dc05f80c32a063eb23bac05322d608bca24937523fa05dcbe38fa4856745ac4c082b328911dc6a6583aa8a8b40f42a28ff68d5362f411243ab889e07dc058822500a6197c7c94225844a113c0fb80b51e9108963ba844f03ee1dc4112438d8692135c1d58f5e844b12d40228793071a3d6c0588f43044a53cc7aa422589ba113cb3a82251eba1bbc26b84412706594c4a7847316a1089602c82250c9e1aa21c6c79310463d741c6878c8f273d5c05894cb1e851e360588f428f07614481e47798ae6430c9b8850309364b44224472d896a1444a78844912ea1cb47ba904c8eef02d47ac47758ee23d3a3b9c76320311dc622780b503ed1dbe05a80ea8ed3113c3b3c0b101d51d3ea658f568e8b53cc81a4731af0e3e4a396d90b31d24102394c85528b51c9ea79903a8e4b53cc7c847239052230238fcf8701563d2a386c90721851bfe5f680ab1e911ba62b9868d89ae188c1c3464395da41022c0d8c91fb115be2bc933881bf002c06f44f1918603aa17cc4d7283509162c08148843744640a3403585ee01044cd8999123a260410d803511d9082617b8291043508160a88053011e12d421d80c32b864b54104803b0ec21d5c46e88db0386233447989810dd253d4a1682f90f8e13c412286430d1a277410289d30ade569237dc65b2d691bb601f8d6e8dbb266409c46cd80b2199434ec8d30912570233ec0410cc90dde1bb9508869b0d34924466582aa030c04781ff06c6233c47f92a28cc74604c7493948cbf12d4a7d45d782f20d8c0a881348b9b3a9498e42b98cae4c2a107c20f0571152e248848d10e206742f944bd9aba49221dfc4d7077d122e2be83c684c309849a343ffa922405a190c4d928d10826029803b021a0c8496a41bb85ae231a0a1c48b01d60ffc0fb8209028606ec80941438a964d1c2a5899922d651240bb916f054e12d4c268981133623cc63682750cd601f4ac085bd0a461a043a487cb097a050c33985d7053a601cc0d841d08461fa42e686dd23aa425c34e83328baf1f2c88c81751a665f8ca7280bf27a640420a1c275008e1b64c10911902ea4e14ac281428b9b1f2c012805d10e2100cbf18fac8b531024a2d454b815a197a245c0eb07fe12d44f680eb07fe267446f92d703763d3a1ffc20901d616a47c885cd1eaa122c7c8854b207245acc26903509ae403c8b5984d206a431c7d5857f206e137451683ff207a1d8cb8c454b8dde1864c3b854b133117362d48f9101d658c47c885d701d516a605680eb0a87150c80743bf8afa1bdc1e34321a56e))) (q (ReplayFast.packedGroup 6 0x404414b84d70c22586ca7c422f9d821bbc02c808d006612d421d825f0bf21584924899922d608bcb0d944926ea123424c966126c205dc7d2859b0ff20a040a6814485eb113c07580b51e9d09860fe844f01d600cc106848b0dde0a7c13080b1016a3d0c01f825d05ea12bc69586451f361d947ca42f5889e03ac13080b1016a0bd47a14077896a519403b448b889e03ac0588f96890f12bc29c440faf0e3d5a1e4d04125d2135c2b98623324102ae0558f9286cb1424a98434981563e6a073c0ab1f0d01de048803f00a600cc10684b50876266c4ce89770756039c46f959d0896178403b85130a0e3ada107cf9101563d520fec44f01d607f41a48059016a3d7480b975b007e61dcb808977041e56721a4c0b11f310bf605a8f5c83fb07f45d382fd1d2e266c4bb8349072254bc7f34349aa5e3e2a17ecf97202a010c39642b3a63a3d52113d52f1e9d07f622780eb0066083425a876903fa3bbc7798f99044e1a9c33882b320760a7cb1991891eba41447fa9017007e0784acd42b3889e03ac0fe87691f3202d4c648f5c844f016477a86f9025200cc25a9049044e12bc14f9017016a3d74b5d9465317a00fc3b298772086621482885f50ae6512441d98a90ef2430c0bb9619013617ac33680ee844f412425a903b202e02d47ae94652a1107f63b486f9025200cc10684b503fa19c411384af056601bc14f98cf04de4624420938729120bf41a4803f04ba1d747ba8ff712ea50c4ace88eb0a0626144d994a8869300cc33884dd089e3f9c80c875d25ba0f2217ec033041a3e2c7cd803f0eba0972159c0330ce212d414f963323123d0c7a58f5f28621d74af34227806607f433887690df2113c075820d05660a7c9b0893b044e0d9417e803f287209747ba897513325f54ace42fd811a12d421d900f1fce50c437588e911d645ac25e850f130a26648088fa529ea55f40cb977e844f113c0758769044e0aca17ad7591f210ace05a8f4f1eaa3d0c2e68f4a844f00ec11341fd8ed2113c07581fd29623e548098365007e5d6ca1c97012afa1534a2e41fd8eee02d4a9a8f4283b30074ac240e7812200fc4bb83ab2b3a145c2c4895481371bcc24540358dd63d2a019c09b006600d47ef84b52dfa3f4a01ac0330136113c01a8fd901ce03ac0ec82f51fc21bbc1598fdb03fa1d947f193710c9e0c4c7e941fd889e039c075803305ea3f841598fdb0c0e07f40ec42f583b2113c07380eb2832026a0ecc44f01ce03ac0198f4903b20acc05686d68567113c07380eb006600d47ec84af0136110422280931f3e3e14863858122d61b747f141d98066039c04d84dd1fc252bc02c867681cf00cc04d80e71fc202c47c280b51e9207643b28fe3069254447ed41d9806602c47c280e71fc200d47ec81d90dd23f6a0ecc03301620bf47c240e78066026c07395351f09039e04d8033015652c47a44035889e0acc01a80b10ca500d60738033006a3f6c26b86ef03b2026a159c0e700661bbc25a844f1e920acc07589ed133214f401980ad1e910ace0738033006a3f6c26b86ef013602ac0eccf8506923f8c4b18dda806b00cc9248999130200d45f68f48806b00cc924899922d6113c0ec80eb309a00d2069c0d32c11076601981d9006649244cc89810dfd039e019809b1fc252c4a578f4900b200d60568f848067026c25a844f006651d424393bf11b6237c8b58981133a53d429182f5289205dc159840f006a413482090390b024bbc0734035881e0acc04d8033277e236c8b582f522de0a9c46e84b51302565c340891d007a096c01a86ef0e96135c81a96c104133fbc80081ff0411103e04d803317e24efa159c09b00664efc46d82f5096a237c4ce82b309c10bd6019809b096a4efc46d898129ea148cacb868111be2674a3a8053006a2fb4a84813905ea62b43219039049e413a17acf931f22093c7cd41398eca4a12073c0eb0272413a02dd045088240f201ac09b00664efc46e897726aa121c80b4033813612d42278033006a182c2708999133a45ac4c089ad05ea016c37780e7289245bc2de961b054e123420786af016a0fcc075440f8d021d2404d86ef0c16161c35384dd089e02d407592531c6e02140418d5b19061acc0e08e711c2222cc99e40e785ea02b404d80350c16039c7c543f38a1a633202dc09b006a12d430584e11332260402d95dd01ce405a11ec7d90fa608f21d5c5650b89016e17a80ad013600d425a860b09c2266c479844f1f3252bc000800b016a016a186d349295d0bd604d80350c160bd214bd0110692406201ac0351e9e00d414b830d1eba016404d966701ce197c4ba85f50f363d5a186c09b0d0e1d6c1e48f4a852f00d404d80331eaa1be414b85d31eae17fc17acf4f01cf039cb334297806a026c7ae95331e9d00d60198297006a026c1d5903b05ea1d9481e8349299640d217ac6ef00b25e7481a834909ae40f4b0d86170b3900d604d844f006a196c17a876e806b12bc04d844f061a1bbcb6083f30eca02d40758619006a1104222834909ae3ed48048ff7270605e41b1911910d62d644418ab4806b113c05a80eb061a1bbcb60809b288a3fbc0ff90010522186425a803509c10fce18686ef2d82113c04d80592f3a02d4075861909d22664b0d84d720023fbc14881ff00690c3604d830d0eb6405a186c09b202e1a1c1e48fe6852f) (q (ReplayFast.packedGroup 6 0x138c4cd899922f245ac86380e72c361b8414b90191f4a081472196f71ff10816019826f0cd612d4271899922d651240bb982502d219cc1bd40e784b201da03ec077031601f4073802900ee00cc10680ad041e1d8c14b8ff91e9e40641028973034a3e92107c0ad00ee0a5c107407d80ee01f40c54297ae4201da03ec0af00ee06e403e803303860966b90901283870b1426b806504de601c211841d03b60bb20c5d7211f15039e0a1802900ee3e5c80a80ad031502be0e18059028601dc25a80af01ce634cb7e901081cf634c82040af83861a9c0a1802900ee12d426e844f0ae6160426b80e705162c941c389a30bea245c05788252dfa06f66a19018815f01dc0a181c300521604073857309ae0a2c1c38059015e1a04ccb817729820a9cc8e852306ee21542fa81790d4e13742278471164a26844e1802900ee00cc25a81bd04da09620dec1770d4e5bf480c8fa50faa05a4c1288a9233e06f467a428b80ee0986b9090148387070c25a81431f2e5bf47c541c38386050c0568261015a0962130c077096a40548208f5b28ca490212fc29529ed070e05681c304b31d8403b84b52dfa083eae18f4e8387050c0148077202a062ea4885d282fb21f431c4143805200cc257817d0286016437780290b0e01dc019818b0eca0a7c69598d300b6127420c418b8d4e050c02c8029095e01dc01984b509ba113ca9b9377031611042388b9c8317193c6d09010828700a42578033028605f602b9376828700a42578077037201f4019829f26ee55ac695864f0cea19b441799d11f163e6c30e876500865a7a014c44f00ee06e40a181c300b200a410794af209a1d84057868b0d0a12d481d89ed133a26b4864817f02fa266c3098eef1de6023421d825f1fe900a610781c300b2113c03b81b90286062c2278077037200a40a1420f8386016422780770372050c26e820f31a6096481c9035164a665c4cc817905163eaa12cc44f00ee06e40a181c3096a27b44cc89810b7a1a2c3428451133a26b44cd8059219205fc0be8613041e634c046843b04b2410476d8fef04bf0eaca208563047a0fca12cc0770372070c25a89ed133226042de86812b02148c8b5916f054e01643c8820f09ba10ec26b915b060e18ec2bf95131f621b947d0420f841e070c02c85c300ed083e03b84b513da26640e1805931a61bbcb0d84d7118640420e1c44f00ee06e40a184b503863e444f6899b11e6083c1868f98841f070c7c8820f1f2e01dc25a89ed1346245c4ce89ad133626e430c815d021e143499492bf286a155432a81770abe3e6c29182f8841f01dc22781b90286070c7c880298df212d44f689a3122e26744d6899b13721864019820d02ba043c286864d257e075495c987d0051070e03b81c3015a150a0e1c1c3313601da0fec017056d070e03b88c30609062ea57903a81cf1d843b2904e81570a8c86e4077896a07f439080770156070c073820f143a13843b185f5031615cc2c08798831702ac029818b132625fa0c5c0ab00a6610c05584b5041e13840c5805313025034ace901081cf070c0c580ab00ee07f425a820f143a138407387630bea09649a3903c84b3135c30641c3831602ac029807732c207f422780eb096a070c1078b25143a13843b185f504b202c47ca8f9b04bb5eb421997e9049e25ccb9981990fc660e4b41869522b509660588f92841f644405541c3a5d602c4a848f90831762f4055c44f01d602d422780eb0156062c7ab8623089e03ac0fe80ab031601dc7ab878d09ae15cc2c0822f070d062ea65844f01d602c405a8f428157113c07580b50155039e9a39034815702ac04681c300ee07f422780eb096a10ec7498e8f1e963d543a786e509ae182c9a3899b134226644aa850f138645ac4c082590abe3d148b794492b023d7c0cb82a9055a148c0788763102e17cc0c58855121622944538343062d02ae0e18077006607f422780eb096a10ec107878d015a09b407380ab0dca182c270899b137245e4a20850f0abe3e040cb930d069214343b188170b3e1c14384814d0c9e0a3c8c8422f8ec63d7a0e1c077089e03ac25a843b2996083c2b092491336510438f407783fa113c07584b504c208bc14b807704ba097c82084d70ae6188c2c08a2d0385097601f80330dde0a7c2578d2b26ee55ac331864f105e0c5203bc297045e07f4390825d1dd23bb47f9903900ee4924c3b90410c220acc827425d852e08bc01f826103fa12d4377825d0e8a135cc74961b2b3a236c4cc94390a9a61da12ec033053e07f43778297045e083401f825d04c2016422780eb3216112c32793610e2e586c9c188db1332547c98c924930ee094c81b8605207a10cc45597a905c10a5e117826103fa0a5c17a825f0ba2410217ac44f01d602d4019844f01d607f414b84af26ee015c3368675053e34ac13099611d2a3d7c3a785770eca1a3214bc22f052e40e412f90410566413c308950b30ed0ace13081fd089e03ac12c8368852f09840fe844f01d61bbc05a8f55052e0e347ab429784c208bcc8582b2845f098402c81fd089e03ac11782f5052e0f24a8882f4852f01bccb081fd089e03ac01984dd0dde0a7c2578d2b0c8a4ddcab59019202611d433a866d105e1d945ce853f20221dd44cc8d1684bf532c130422f84c20bd411798c9207108be0fe8033096a1bbc14f900f045e) (ReplayFast.packedGroup 6 0x183c9e9973d07e6030429687d50fa6507c4d24285a87640aa09ac087201904c605a8fc1010f04c404384f50a72066ca6b80b51f2a3e0c7c28f812cce25f44ba8979126e45a44ce8f870c32660c7c4815105220d8cc3684e082633e2c043c50709ea14e40cd94d7016a04d422080870f0e660c25d848b1f3e3f4420a8fcf02a20d8cb18899b133223f48b58131001651e2043c4411f3a3edc7e38fb90cb6599c0ff808712fa5a1ccc1893706fa3eec1488363050a2d8c15387652d6e3f3209ac50709ea14e40cd94d7016a06bc09a83a7207e660c0cd8faf243a444cc6a43a7816a13d4a6b85390336141c0d7813533060e9c7ed8f9f097a3f421d3c4bb008a196cb3396b52cb225f44ba8fad20021d9449b9169208a34ac14785d71fdd04d67ce8fb71f8e3f14022865b062e4d3c4be897512f2660c491893722d226747dd8d171f9a34ac243883b051e5a1c7dc837d03fe0d8c696821f074e04d2283c4f50a7214f4283819b1fa63e947f3859b33063fe22cdc17902a20a441b1864111d22444a9e9881054e5adc80c453d89ea14e4283853d330614e229ec19b1f4a404425e8ff88a73166c29e853911863e422cdc5390b1302d47c1453d9f1614e627a94d70a7214f44618fd9091640da2a1cfd9206e40d402286fa8a7b403c29c861309ea02d42a184d30a7a4d1c3c8899d13463e944d689170b1205dc8b893288b1315fc2f585232f3615be08785548a87403c808934731a6266c000800b11e6250a29fc9990002652a29ec539268e26648b5899b11e602d492982a72692557a29cc0b51f6e02d428399171f85141e05a8fbc89eb13d4283451782b6577a289d9bf2c4d141e03b901a89eb01dc7ea80770dde13d4b608f8d203a645c80544f580ee02d47c6807701d63fec27a850702b612bc28b8445204e3e9cb1881790a25145e80f9027030258c4289d2ab3101141e25784871076193ccdc900b008a5ad480f44f581d601dc7fd901d02be184cc8c900a897b054488998c489171864c29436ba61626f41b544519f2a3e147c58f931f36011432d96431a2d0efe1df8fda885b1ebc3f54419aebe0cca1ffc4d30dde54844af81990a661a643a1934b0be600ac24896cf10860be21e4d95f1f350efe7ee8fe30eca5c121dad787203d064e8da874881873fa47d38ffb0186064a1d5c28106ed0e4e214829f30ca20f4115966105461bbc055883d1b9e0f7c1eb88612d1102864c588ef01410e462fd856126810e36b4596d086db3d347a58f5906da3d3a1bdc4d705860dea1c3d687006621dc6e740ff8dde1d2ca2d864b10ce03fc8ac437b8c922e0a02ec05d019600da0c9d46103250dde25781670add0db632d82f705225802186c42d0c610ace41e92a0855b0a8cb4842a98e2e24eca37427d8122010413e42978c462e4213ec1ff06c60a4433280c30d39023e1b180c322cd01de014844f0dde023c14f827d1f1e024c16284db28b60b3403b84af1a561044019937684fb00a40478ed1053e658422786ef04fa01dc8168471095e5b0469593772ad640cc3368675105e1f542bb830d07d240ac15994451f523f040b38a0884fb00a4047900d053e1bbc338864526c212bc91f902884370aa40a5408f80521bbc04796c10435023e014808f04373f5c0149029201a086c7e0827d1f1e02b4a108f5284fb00a4814900d04363f0402286ef0a120ab498d421b8052403402280b11f1e1424224897513020ed414b411b89ae15fc10d945a811f00a4257808f0af2123c7c780590dde02541f4902b1fae046cca78fc083cf1824b6f411b805212bc2bc848f1f1e1bbc04a83e920563fac0ff900d00b2023421d804524fe260c4c588cd11de02fcc609448811f00a47d4811b00523ff421d8fd71fd6023c8148041015a159c0f38f5282371bbc257811b07d2024c0148ffd011f023c21d8fd71fd63e3c02080c306c607fc14886cc823700a47fe83772582113c0b6837b06da0b1426d80ad28b6455423a8cc719b63fac13e811a86f76584109836c86ef00a40588fa906db00a47c780291ffa10ec02c836c856700a4159902a86db3f5c8158feb0ada19f21b4c1591f510d2644e8cec86871eecc41851c862f06041b642b380b20aca18ac49932ea1d32186d64917410c1e18d94bc860b26d417a42f9877e14fa17ac4db02ee029439485ce85675f849ba407780ee00a4814421b82ea086a156c059005245acb0d93cb09ae40aa154d11928b501de03b86ef0052403498e923f12ea135c4c08297a4fe40aa145cdab1b5e22846d24261ad0e1e242c287810cf509668bf93a2841f020c4ff42058ff222b442641fd915a52f20f3c0530cc9062e1f581e71099046e05980ad00523d4c8168feb00763f5c9df825b11ba2474cd2900c81cf32cc65786b5196902be73e8fea80fb511c7d8407780ee00a47c58f8f01725d947a14077815a00a405880b3201a046c7a94033865246d45c1402989ba01dc0dc80af012e02f403e80af00520e4414b8fe6805300a403b803301ce58cc13040e780fa02bc02c94af01cd01f603e839300ed050e2579620815f01dc0c5807d00ee06e426e801707fe07f203ec07d00ee02bc02c98d3052e4042057c07d00ee0a5c7c59011015a49042e08f4e80fb050c03e80290b020a2c0578763052e4062057c14309ae01f40148581051615cc0578077096a)))) (q (q (ReplayFast.packedGroup 6 0x134c162945b2232452c20492fb053e02c4377952132c20694971826b05c210c43fb8637297a0dac6998175060a33741b6d13507710dae162914b09a6516c20481a5297a02c480483059a6605d468d429787ba0f6c1a591f0843b196c1b542139a7235041cb8d3c8413239c04e419d90120de209cd1192c960de2096c19d10e217b2057c6332dcd023e65980e7194e32a465a889f2101021e20494bc80b7021c02d8fd6810f01dc02d901b00b61bbc269808f0d26675c5c18ecd015e3e3c043819b08223ea4011802d129e3fac23391e533060c147fe902b06c604e2043c05b2052021c7a980af1f1e0134046808f201a10e401e938d054e3fac0ff945f12fa25d449b916b11960824a118fc1009a550c04e8481098a0a34815835f025a327c7d4420980b640a402d808f1fd63ff414880871ea602bc7c7804d201a4e34153945f12fa25d449b916b22d90616025846682434dfc9db40afacfa023e047805b2019023e02d8087011e3d4c81699831ffa3fac14880ae811f016c0438f53205a40a4022808f1ade3e3a057d35512fa248c32d80ae811f02c4bbb8fc080b701dc0478fd5011e016c37c8129010e3d24090938d04260a9c7e98f85007e12ec026924d013a23a48b5897713322ae4ace4121810e023c7a48fdd00b6085c7c284bb009a04847e9803f31090486043808f1e921be4094805b042e3e14026819b1f3e4dd4aaf8fdb054e14f2047c08700ee023c7a8808f00b61be409480870242084c7a184d30dde1a4c3a38b830822008c23391e5005a253c0cd8f4533060c14b298f570273061455a4121811e016c043998306d9023e02d86f90252021c0478121042601dc09c83b5201504e603b84410e1a409c2398617052e02f2090c08f00ee016c810900b04b64d5432d8979264226747c680930882407c68b90271a560a3ca2b408f80b61be409486ef09a6066c04782130d26675c5c188550822008c01684670a46660c18281391ff240447c58fa51fce12dc1b1812082731a4c26986f90252675c3778b830822008c2338523005a21549c682a70336660c1828209096e04e40268414827312dc7c0856d0bfe04e2104cf931fde40047d6804d323e07fc1b194092abd023e2a1821d0412016ccc184b7033600f4047825b1f1627047d2408f9f5e3e54801808f1fe10876104805b0a86066c01e99830aa63ebca3d8f948413150c02d8087007a1be409499830b36096c10e84bb009a00f4a8f88dd11b624748b5809d054e14f4104421d83363e4c7c48f811f0e14e429e81ff05220d8c32782a7074e08722cdd98303361be4094903f1f5e400c7f884410a7a0a441b196072c79154e12d93550cb625f499089231f123e1c14899a48a87016c043821688231bbca9084af078e1044aaa84868a7b14e422080230ae6134c3779521095e516c3a5886b0d32141c42087bb08f616cc2ec92448a731104016802309a61bbca9084af0e2a210441798a10a0f1e54297848f88f64912182c4d30dde54849c686930586675c4af846710d609dcc1c852f23f21b642a987e0842f134c0cd84af058a59f410b80b12296516c20482f583620404cc0405b810e016c7a4805b1fb2016c17a98c91f090bd603b805b1faa0bd402d80771faa3f6cb3e80b12d723f747db8fe30c261d947e9803f0a125a8210bc4d3058a123c8a585e528b504e6a6284e0826b179c233405b842e021c09a8f5500b63e4425d804d027240d41829037271a0a9c20ad55f22d635da182c04d231a23744bb9355201d04e602684bb09a604e481b938d0d260a9cceb955f10ca1e0a09cc04d0976463446d88df22d6267404e82a72d6e04e481e405b826a085c18281350d4e016c2df80b11f86150c807405b826a085c02d8305acfa40da02dc135010e3d5481a8093315a5ae4340805b13c6403a09ac415042e04d4182808709a61bbc162967d0e9a452c81f84f58bce660225ec5230b950c1609a8217010e12f401e84d30dde0b14058830522961d34353847b2b26148c2f38fc5313a5cd480844bd826a085c04384bd2cfa3d6225ec135010e10547ab80b12d723d1c7af86130eca3d3c245c0453171105610b813505eb15842fc84b7058a452c17a89c9133e559209ac21709a61be409486ef2a42105401e8135097a122c27a8f931f2a49dc34987251f0e0a9c15f82c333ae257c240945f0c1614240df81ff10ca0ccc4be8597029a3e6c49b880d10360a1c1468f89051e0d7c21183da89eb00f4a73448b807a096c6b793550cb63e4c4be897f12f2248c472899d2a2e376c7cd848b05663e1c7c4829128d912f620a8217026a00f4b4e41358dde3e2c25d804d026a404425e901324ee0a9c55b44bd809a2fa48c6876511b640648b599492d6d04d602684bb0dde04d48099277054e5a5404e448b822a3e0a20ac0871e86645c7a74217842e01dc80e80b101d6230c80543058ac217e425b82c5026a012c9249143060a266210bc08700ee085c7a842858872013404680d12491085e7c698c9203904d610b918c810f02b40434131a05a1f548194087826a04c427a82850336021cb9d43a7ab1a246a142c0872052021c27a94d7205a04c4043815d1fae04d414285bf026201dc37c966712f626bc47b804528aa158c2b2860f0cb6324c08783a705ee6012142c0871fae04c40ae8135008a04c40438284874f) (q (ReplayFast.packedGroup 6 0x1a402d829f0e2e47349bb8495127603d437785490f7239049c292112d2e09ac07382e10a9e412c24f853d0a720794047454f90ca189c4634549840a01a402d829f0e2e473407a80b509a61bbca90996129b6007c1358e4106722e2419e841f07df56841c8c533015d0cf666c900908f614f219cc2d52d6d0816034805b053e1c5c8e680f5016a06e417a84d302e63904102833907c20b0c20f945b19b2219c9b19009067a1d94801433d9986346466a8d1119d60cf410a42059c8205cc8e693850f72484492a969704d606dc07381fb040a0fbc825903f206e0e44809453d99ee338c44f8cf887df06e443e847b19b633dc6718cf319fa33e41f799ec867301a402d829f0e2e473449d84d30dde5484cb098b3003e0ce4ad04501b2c220d441484158f2a14c405743399c8205cc26986ef2a420b5416f945b19b21fe4a5e9001106a1e5406585310a02140c4b28ffe82c33ad48de8e7111123842073c16101cd05c668588851a1d023e04781612096663475a8cea82c3058435d97be82c3346435b8d1281eb01a417a996100b60a7cc5984d30dde25bc0b88237238e03d433a8161082a011c030826d0a3214f49d1823324964e14c01921127a20b8419c82f9086e124406797490a7114f626986ef2a4200c401682f909221c3cba59754882b0bd405e416180b603d433a806909a60bd411b829f017a10541368160882b4e14c01926b08290ce651f8aa1153a29c453a8a830d7607047e34161835e471c0b8896f02c2020c93586330cfe32ac65f8ead19423f1c6b1905682c349ac28c863319fe306406c8cd081eb0bd4034805b01ea0ce40b0805b26ee125414f893b0e2e1bbc961801f244a1ee492a82e1017a4f4429c8865093d14e6269874708ae17ca1dccc11193a153c651433980b60a7c38b84d3046e658492581ad2d2e0cbc00f83b904da11ea07ac05b053e1c5c0b0817112de007c9c287b924aa49ac07a42a995422a3c2a48a3e846f016c14f841102c309b405e40af88f61182034c4d30dde5484cb0805b053e62cc03484450afe02bc9868197023619d4387814104760a049c2921110d616743a3880b0be6402409f84570b86058481e4141832e15fc2699521028a5f8c88c81ef3251046e3779521053e1c5c10d83a305520bc49c340af80d215fc22284d30dde5484cb0805b02ea06d433a870f141221ac40580af047605049c292113252230431d40af80b6134ccb08175036a025417a80af086e018405e40af80b601a405784d30dde54840ba857f32c206d4504886b028a1d3422298b30f160ce438782f5053e05dc05e82d702ea34cc08d85c3165e020c29e82370a723ef229ecfc30a735e6cc8942378a2a311c1cf8d00836b0a7c0da83bb0475065629c8d7f19de37341c58dec82373ffc7fc94811f1102be16181a7023501a604a84d30dde5484cb0805b053e62cc05780b5032a4e141d18069003a00c406495a1046e4e8c3278675085e4dfc010853d03de23242a9845b0b96672a2e2cf890a8655f229ec05b09a602bc05a819507466584377952100d20324ad0829f003a00c49d1842f05c20a9c04a98b3046e19d49bf80213006193c9c282f50b8a23240fd8177028214f422d8d1b1afa172e3b280568b8b016c14f9961015e065426983a300d2007401886ef2a420324ad08237012a62cc33a937f00424e8c217938503ca051c88c88c10c61116e8229019207a116c7af45c399f632f41cf8ce28b3b5c247118e8b111a224471043a3853e0c6c208969704561c5a034d385012a134c377952131660aa433a9803086e4dfc034859d03ae07bcc44878b0745167626980690dde548450481450f1607941d1d3332ae10aa614f81b503ae0aa20cac0af09a61bbca90996100b662cc11d821b0cea4dfc0ca805b09a66584057821b0476025437795210746166e1358e6307990e8e377805b316665842699521015e086c33a937f04760e8c05a82f5053e166c02d84d332c202bc10d809531661bbca90867526fe008411d83a3016a0a7c0eb81ef03da052cbef859c8b8317042e18de5072e38522cec55308f616722e1c3a5073e37222e0cd731b320e6c6c1459d9ba236241d28e3a8b37400425b81d703de07b47c4814b2fbe0b8480482a70c0a13842a1c99922d6557c0268f4c843708ec3779521053e1c5c49d801f05e20656161819504350bc6ad089d7011508ee3779521053e007401880c9019a08cc11d95b904d65684c1c82f0874702bc02d809505ea134c377952132c20a7cc5981b50cea4dfc0108a092b7a05240a2911906ea05dccee874d0f0a0a9c21781e52fbe14f41d18b2f0a86154e2a986050bf240f22a9d0350c2241122a1cd0d074a334229ed001201212dc3028f89292e54f2057c4d30dde5484cb0805b316605d40579385077619d4c01937f0612282418f878b0a3218ccab843bb853e1c5c0da969704d64e1a0dac3bb0e2d02be0ba82f509a61bbca90996100b60a7cc5980bd008e09b4add82330822007c018867526fe0514cdf9683036a146405744118586104229cc40b31ba35fa27ac47b077110560ba8d3301eb14643198cff1a16153c60c40af81ea02ba208d45b07fa0b821dcc4d30dde54841da82c30b510ed6b41836b9cc6491217ac4d3015a02c4162914b28b610241b582f5074f134c162945b229602b427a436b80b6) (ReplayFast.packedGroup 6 0x384c6f18341042903568a3828b1c7238dc70180d51c650bae5019247003d03f6377803709a61d34cee952100421c3c418884300b662ccb5682c332c2398c20a833280d7055c2d486110c0a40d201bc491092a016c01082a309a61bbca90871700d60bac17f822304620e341d690b11cc600dc1d784d32a4242c4731842b32821e2c05780fd0a6d0ebe377952133ba202c1d783328b87218443395b91cc600dc06584ff08311706b1488c0871b016c01082a30e2e01ac118822304560bfc17584d30dde548424a838d300d16a638e8fb48b07380c71d8dd127ee25b2035c05b00420a8c38b84d30dde548424a996100d6160c0fd859b2b4208ec065816f2b720f741ef88050da1160e02d806b04d600841518717044208b4cb084d30dde548424a84030e9a0e3623d838c880710a41eb8403100a05921c6c4d3058660e4731810308c10596214838c80d711ec02d802105460074269841132c21c5c33a86ef2a4262cc0b281910c66108c215806b24c20ec4182920d19e10ec60b783b12fc5059602d82a30e2e193c21496d107ae05940f7837f100a2314930919f07de0ed20c8c191300d153e0a08e048a9336046b883831af10db61b6909f1d7243e22a1c54f1a36402228ac51915251406269806106d2011c04492450442040cb8f43a191920e8446042ef89a601841b4809505de048222dc53102090ed622d9032803b0074b7f4121812a0482035c06b07690e9e46288c910ce4ab21cac3a71bea36fc1ca8dd689eb22744518e1e893f4464b2591c6814b1bbc319925310ca029429c43efb3960fbc73b889f1c2910166f387711bc10fbe44c88971122384a1ddc881112e385a1d3ccfb19b60e3c66642018402332466b838919950e8e6cc8d73071e35ea1c8c57d2e950b260d182c886d31f3cb61433d8e464dcc4604339927237549b68df285eb0bd497e8dfc85eb0bd41cd838f1bd10bd66e083891b9108161c58dea82830e5c1c28dc282372324430937281eb05047fe408f89a601a4438853880d31024202874c8043023c02d80f5016a01a426986ef2a42658414f98b3270a08140b98095023619d4115921126fe07bc1708021205a232481991b90e86086e23d988682370a7c49d811a840b01a47fe92c9011e4e1402d80f5016a086c11582052059086e9c2829f0e2e0eecb4b8e4104d60bd20a0c3692051023e07a80691ffa134c377952132c2016c14f98b3011e0b0c20f945b0812446466c81730476086c33a97e2811f016c07a829f00d2134c377952132c262cc19c8675011e05cc04a823b26fe4edc010814102e63ff40f681d703de5f8c2e097df24c5023e02d8ffd32c20a7c269833d0722275c04783a687230a7cb6783a3072239021d3c29f13ae170c2198cd887470a7cb67854f238e0e4611d8144867b3ff40f181e519b2275c8e397df0b82065c931433980b603d405a829f00d23ff426986ef2a42658438b893b0236536c00f89d702e6568466c843305a6516c1c894bc81eb05d407a41b7a01a111c814902b286e3f0207ac1fb036e03d20fdc4d3058608dc2d4914a836f34cc03481fb300606da0fdc05b03f609b49c282f581ce40b20fdc05b053e07ec38b8675045648440da41fbad2e489413581b585c2064616280bc81eb34cc0348ffd09a61bbca90996100b60a7c07a8675036a011c1368191046607ec17a8333036e03e4184c08308c90c169bf8144836f14640db900c85eb016c1368ffd1a6603d414f84d306a610c41aa85c305ae146492981b7060a43e20fdc05b036a09b414f8047046600c40348ffd1a6603d433a819109a61bbca90996119b20b8488c813913ae471c3c58583028a4ccc80681fb2e2e06da0fdc1b701060d6c655859d118244b20dbcfc10a22644a0dac0691ffa658402d829f09a602f416292fb074e452ca2d911919b213d418f843103624acc11d814881eb658402d829f09a61c5c0da801f239a023e16f8cd880d301a40b980f500b6134c04782c3083e0e8ca2d911903f5023e0348e4100b6023c07a80b5036e08ac9c28057040b11ec65541b780d2016c8e381b71c82023c33a80f5016a134c377952132c207ec219842f32f2398c1f7854883f706dc0348e4100b6023c33a80f5016a0bd414f8cd9200607ec13583390fce0cf20fdc05b016a134c377952132c20a7c17082a71f12150c2e284bb0bea138c3b2900932be2af49a188290a5e56e20dbc0691c82016c047867501ea02d417a829f040a08ac908925506120b840db82a703f617d423d85c519b632f41c28ce2840b016c07a806905ea0a7c2698e41040a0b0c20f945b223233648008f891ffe0d344b2851520e5081603480f5011e390402d8675016a0bd426986ef2a42658414f91c70a02081421799791cc61524110822d2b420b4ca2d94bd2c32127a2a4c29f0a92170e387801924320fac2a9c02d046515262a4854fb1c6331465b8cb88a9340248018d1b0eca32c47bf8d190e863472102ce4132c233648009009040a088411695a117aa489c07990031ffe1d9460e89648a0301a402d91c701ea02d417a84d30dde5484cb0829f316610cc66c90010a92153c13595a11cc614022a7c29f0409152607a8433011e016c05a82f509a61bbca909961053e5864102826b044208b4ad08e63093f040c057420585c20a9c2e285f91ffd023e0348173040a))) (q (q (ReplayFast.packedGroup 6 0xa8c018917f006e011c930867500ae65e406c863731660bbc037820d0a0a55acca083cb0a3248346568d09325a343c68588850aa1015e02d803704da016c01082a3006245fc06c803709a6467c208805b316619d402382ef00ae0a8cc1e84d300c20da4377808f106259fcadc99dd066614c423080cb00c202b40d7808308b5023eab5805a80af018402382a309a60c6cafa82ff005a0d7402b93b71062161427e914081130a8c8bf86ef307a03ec609802d0466146438d8b7f07a216a45494057854608cc1eb802d06fe20249db403180b619d401b8061008e008424a84910e1e49bc0188057011218ec04787eb014b10ac1d0408f806200dc02b805b00421254248870f008e018493780890c76219415186ef063e0c6c17f842707420d6c2808539014a033a044c675054662cc37782b3233e04640fc80890456476a044c4d300c20da402381ef03ea07941ef83db011214e421b91e3011e17640658418823309c417f842502320d7202bc6ef09a6008401b803100b602d402b812b2162011c030926f09220da416b874b28b61a6c43583332b7204b629980cb031904ae02d804700c249bc24882a301db134c030836900b609b417081fb307214ccad6895e80af016c0108037006202d43878675054662cc17f842307be0f5c28c988f02de64a49e791e28063008402b8031061a18ca018c05b004200dc07680570856498405680d90cea1fac023806124de124424a84d306d262cc28c812b21de125c08f803101f20ec40a2920d1a0504ae02d803701da146402b826d0cea1fac37784d3008e018404482d72fd61d2a076c0570846008202bc05b006e011c030926f0e1e124424a867509a60da402b87eb01da18c446085c310c2219c28c8031040e56e49ed833281db016c010803700c21c3c24a82a301b203b411583cd07ae0f7c09f816e81db036402d8021006e015c33a87eb008e0184937849509a60da415182e1307203b407c830901e503b603084d306d2011c030926f0e1e125428c80ed0446040c4ff40ed854600741eb83df311e05bc22d83732b71036605a803680af00dc05a86330042016c01b80b5015a66fc13882a305c21c3c17f83df029a0cd418e831f008e018493786750c9e134c1b48381041a1be4390812b10fa23141d3874308ce5b2402b80d901da49ac0db854d191e31343d2858f11ad03b67088d351bc2356c6418e6d07ce03b40e082e32381036606c926b0ed606dc4fc8a0113a2482428d812d229e0c3c0e58c26825b153462d40d9825a1ac469f8c2d01b2354a096cc811cba03646ef412b8042016c01b82a30e1e0bfc1eb95f504e20e0426986ef0df247f43a3812b08ca020c8cf835c82570184106845727a2355c930858301021fc471d40fd8dde548438b884332fd03ee2bd84b2819f5a040d640af940646ac00f406b912e13d201bc0370042016cc5984d30dde6584a90806b0a0a4ddcadc86750a5e0be401180ae80d7016c01b996100d6134c377952100420a8cc5980cf01561c5cb56884310621e54297863b0a9611ec1b540cf892a00dc03580210e1e033c07d842b0c7503ee269996100b60a8c0c8815704560f7c11d816e819f658402d82a309a6033ca2d8f7f0456100a067c42909a61bbca9082a3058607bc0fa83df07fe0bfcc1c406b804200dc26986ef2a42658402d98b300d614149bb95b90cea14bc17c8023091d01ae02d8021006e658403581fb09a61bbca9082a33166033c38b96ad108620c47318506819f016c010803732c201ac26986ef2a42033c211996105ae02f4c14914a819f016ccb0806b03f6124424a84d30dde54840c88157045a0884ad080fb020617aa035c49109a61bbca9082a3316601ac38b96ad108620c43ca852f2ebe17ac096927c80d7134c3779521054662cc33a870f00d6327c9ea8373050101ae214849109a65484035842909a621c4435837f0f2a0f6c29781d70bd501ae248849509a664a42f4874703ae033c22e80fc806f01ac02d8021054600dc8bf84d30dde1414ca08e54824318242fd909881fb10dc1ef406b80b60084151803722fe18c403540d58c3a42a430290a080d7016cc5984d30dde5484cb0803726ee19d40908021054645fc06a80fd0b521bbc269805b054645fc9bb956b029a04acc59952132c219d4090806b02c104ae15194bd23fa48cc20840fd80b600dc9bb864f00420a8c8bf83b501aa04ac07e834082af134c377952132c2016c0fd859b032104ae02d996109a61bbca90803726ee008428295b901aa2dfc9db98b30cea04840b784f909fa363a06ac05b006e4ddc33a8021054645fc3f2403780b6008415184d30dde00dc418870f107a03541e299410da2007a06ac021006e20f43188021006e20f493080d481fb03f468c88a119d503f6451834881ab134c02d8021054600dc41e80fd297a07ec20386ef00d20f848fe88430e1e0bac24880d50256051c2d48d0b1a12341c35a904a825706e41c083d103d20ed410a904b0d6a38446ca8de11bb236ca06ac4d300b600841518037107a03f4a5e840710861bbcc598069170647f438782eb0922083437c80d507a2051c1a0993d071a055c7088dfb1a6a36546d9812b0531055e3b28156871b3ebcbd090368683342c684889f19cd0356c03838129b603540574215842a365a145c89f0d6a383a10acc851cd6) (ReplayFast.packedGroup 6 0x5cc45ce40f98df201dc00d805d00421c4417082bf08e203e2076c01b00ee0b8405a82bf08ea03b206ac6f900ee006c02e802100b61c4406a826d05c20afc238826d01f1035602d801b0df201dc02e80210e22035411580fd023618c441785ad0b4204641968a09030e3fea08dc05b01aa006c13586f900ee01740108c0108ea0464195853b3389046600d8183297a036207ec01b01aa060c37c807700ba0084600902108ea660c31892611c7238d43578e3681b30b543a440d580ee006c23a86f900ba008438880fc81571524109854f0d6237c41c58dd280bb04a479840218036016c377802109ae046402d956b00b6036402d84950042006c05588710f96046c43595b900ba0354389866d008e135c37782d70e96192c7228233094211c49e8411b80b655ac02d80d90236006c01084d701aa02ac43887cb095e1fb403b80b1058a62b431d91b5063a4f9c0d2816f204e483468d411b80b6006c01084d701aa046c055886b0f9612bc24884790fda01dc81080bd085207b45048e411955046e377829f05a6098c9c8871681ab008426b801b00b61bbc06a811990ca373c06c40d580b6036400d847101a903f617082bf01f3467c076c0752041038e00d80b1315a060c0da40d58042135c37780d50036060c1ce40d580b6035406cc29f0e2d035602d829f233e006c03b902105c20afc03a402180b60a7c01040a586520ff41fc819280bb011c138822100ba5c7a018d01f203640747c6834d1f4d008602d80210dde598400d8031008e09b405280d508620b5c3a5864b2745035602d801b00421c5ca5f80ab014a446401880b504da34ac03b82e10e863fec0ca93851a6605d46589020814b016c0108031016a09b438b801b297e02ac695807730361d0c05288b131ae11c4ced926b01c500c602d80210dde5984a908717003652fc055886100665b3c695803101b203540da8431017a0b14c5693e7236a0cbc0d881751411035600d80d481b31c5c02d801b0856064406ac183315a02f2018c05b0036008438b94bf0156035488c8077204210cc23a80311ff658a401540d580ee006c377805b004252fc810843308ea598438b80ab00660e4c2019807057e58a403a40ab8dde12346e7408f83de38ba018c3d7032a3fea010c01b00b601dc377829f2ad6598438b84af0cda19d46e791fd011e011c13680b50c6e033c010803105ae1d2c32586a11c8a08cc19784712f7a4f42018c3ef204d00865019979004200c2047c05b053e598400d86ef0e2e373c01988770f1655ac25784750c62467c8d392610a6a389471c85411c5900c61eb8ffa80570654727822b1a920b8412680748043280ccbc81948037016c00d802132c2134c34999d70ff21bbc5c195210ce262cc015895f10ca08d436c93890f5a4f8c78187948057134c37786931706675ca908671271a62cca5e81fd32f622bcbd4811b04e608d429899e68043006cc67805a803700c4ca9802100361104018805b011e20ecb24884709a6066c8e6882f108200ac049857300c20da4c5987950a5e4fbc2d885a50bd602ac92589892d2e2dfc804829f19b102ae05a8030811f0084257808e811307b4ce34057ac5e16ca016c6ab1f8a18047e6401b89a600c4030836900b6011c01084af31661bbc14f9983015a09b4c5a80b52ad6006c11b8d2b26f652f431c933d005a14849d18047005a08cc1a796251f9900c62698021006211040118369095e016cc5993772ad6658433a882f0a0d006e25784d30dde0a7ccc193772a4242c46958675086a09ac00d40318062008410b80bc806300c402d8021006f12bc9bb403180b600dc14f80211a5600c200dd8b306320d2c2bb95010036154a018c03100b6008425784d30dde107c217956b32c2398c41794bd08f656e4cee92450a620cca018c05b053e00c402d86750042066cc5984d300ae0cac19683230aee5404011847b248a14dc3c5837d00b611ec2578d2b0cea0c6c3f384112ad608ac04485ad19b23ff40fb90030eca2e72044c47b16fe07dc5a88b07070a2db202bc05b0042066c018803708f634ac8cf84af3166134c377956b32c2127c417937b297a56e401192450a6256845ce8b5117422db45718abb0d76420201bc4d30dde5482018d9830043016c2698021006e011c030836900620364044805704da0a8c377801f270e48941d685192d360e449f795a680af016c055863b008e0a8cb6e84d300c20da4c5980d510e2015c07687950a5e57b2076c2a30606210c1eb840107d9035602d80ab0c760354138804705465b7413284d300c20da4c5983330e2e210c41887950af604b206ac05b05460ab402d80472dba24ec0764089806e0354010808900b60a8c2698410811300dc04480d584da016a044c05b00420a8c01b803104ca134c0308369008e5b741568333011203e48a0408980b600dc0188021008e0a8cb6e851904ca134c0308369055a0ccc04480ab01b218dc4ff803100b600841518037008e5b7426998b30a6203f2044c05b00420a8c01880ab015d015e377883106e20e42018c4d3006e01841b4805b008e008415198b30cea00c48bf82ef01b2015c8cf863b04da0a8c377983d01f6304c0168233241a02241e1851480af016c01b826d00ad033e1b680d5024247dc84d40cb8196416c847817920e9032e18b905502f6414a02bc05b0042)) (q (ReplayFast.packedGroup 6 0x11ec07f82e1018e412a07fd55901b6117ca8e8195251a059cbb140fd85aa031a02dc01b00b603f414f87170cea5724cbc82df016a11d4c439021005240b207ec0b5053e598407e847b338503f638b96610036008402d87ed2c3210bc20f8e6308f6118c23095cf090a480c118841f0e2e19d433681e303f207b41828e41238e150a07cc19d238e02541e3405b853e1c5c33a8021003602d402d924701b603e42ce9367032a649c31883ee81f31c5c32783b480b702d438b86750cda006c170965129d6016c18d87e70b3a086c825405b80361c5c1709651016a19d432780ff00b5008601082a3003603e4257960502d6367ccb28e9908520a8c38b8471003657241ef859d0456621c88e9137225a532c83740f980420a8c38b801b2b9219d43278429016a11d407c887901fa491c02d40fd90f210a407e8429300e03febee87e680430a8cb30802133860da4030847a80430a8c38b8675004258140b58d9f275a13ec151816b2c0a129c6cf87172cc2006c05a96d108f608c4cc9935e804303fc37982a30e2e19d49d684a70cda598400d8429016a03e40108165300e08c417f94eb0596398c23384ff15f903fe151871b092a1c5c33a866d2cc2006c21480b501f221e401098070fca11eca7580fd8b3a621c82540f988521c5c327831b0fce03e4170962d0806016a07cc31b065610a48f6805b8b3a0ed2010c22104d64524ad0822d0206679a00dc02100360b3402d40f3ad9a5f02077d763093d03b624c986a81c7128c18a40d98c1e0fca063c6a7018d035644a8358815f467c05740d391320eea061c4af274102ae3e780ee814b0a4c1cc408fac6a0082045c4d112bd01de2bd93ee80eb1abc4fd405d8c8e18ba018c60b037d006e00d805b0042633c9128c9a8037016c01080312c66016c0108077003600c4c67805d107a02d480d827502ea0f04061901c80bb01dc00d803100b600843388275053e0b8405a98cf006e18ecbd4901b01d618640b09026806f4e246058273003d00c602d80210ce21be403b801b00ba1bbc14f8645319e326c1379361127612bc0da82e12912104415f84731d024e241a8883d0666275c045803103322832018d01d00623fec0ac8fa68043016c14f86f900ee006c02e8021006e20d441e8075115e10c4047936128b60b4cb2a408f80ea00dc37c80770036017401088af01aa1c3c02d801908620a7c16b87490c96096203ac05b053e1be403b801b00ba008401b8829107a20ec377807526ee4d8424a81392a42023c50b80ad01620b14c5681b5049209ac9f380ff25c602aa047c0370dde016c14f807526c21be403b801b00ba008441e80a52d6e21943a3864b2b0611d481082d5011d029601b805b053e01d49b086f900ee006c02e8021107a20ec052826d2b06192cceb936301f9029601b86ef00b60a7c03a93612a421be403b801b00ba008441e882902724ddc24a893b107611d4810808f014a27c432582d5017a1d3443381fd2b420bc405580f3020638ba055c22902e633647fd40a58df201dc00d805d004200dc45582d528b5023e00f93851a8d01d602d829f00ea02b4071407580b61be403b801b00ba008414f8037107a023c13682e105860afc4eb8ffb204211c48da8075270a02aa047c05b0df201dc00d805d0042006414f8037107a11d405282210456060cbec89d701a6036424e8ec91ff6568466c80f30206023c05e40d9803602940c186ef0739034e01b801b014a060c37c807700ba008445580d8814b01dc00d805b204211d414f86f900ba008401b883d05c206d416182bf1ff603b44eb91b52c5202aa01bc0370df201dc00d805d0042016c05284db01261bbc14f80b1058a42c4742874d05be52f400f86ef0cda19d438782f8814b029426b80370df201dc00d805d0042016c377829f2162034c023826d016a0b5c742874b0c9608ca069c0a50df201dc00d805d004200dc23e805b08ea408406982df1a8d034e377866d0cea1c3c17c8ba1173a488c3578ae303062e62052c0370df201dc00d805d0042016c377829f01a609b405a80a526c2007c8588e84814b016c1368047053e00dc37c80770036017401080a5297a3a14119864b05ae1d22069c05b053e00dc37c80770036017401086ef08ea4084069936101f242c416997f081a700dc37c80770036017401080a5297a034c06ac18305a61d22069c01b0df201dc02e8021006e016c00c902108ea0a7c23e80bd00ea10a42178207274500de06a805b006e035403b801b00b60a7c069826d2b06007c3258a0301fb358481040d381a6135c377952100b60a7c37c80770036017407e80b1058a62b40da82490c9209ac17640fd803601dc813801b00b6035414f847500ee408407c86f900ba008460089f1245a1dfc3c7851f01a6135c377952104c60decad0893b01fa02f40f7853d2b7a3774c9e40fd84d6135c05e81990bd6476407e988b1146227470340fd9c6e0a2c71c40f9803e280c6a340d381aa016c01b80d2810338e470188890101034e00d80d300b609b423a80d50df201dc02e80211802408431892611c6e38e435a8e3281a7035437c807700360174010805b0dde0a7c9bb82e126c2007c9c392c3092a0b0c50194bd01da1d1c0da804701a5035637c807700360174010805b0dde19b433a870f01aa0be407c8c01030609b423a8ba12042) (ReplayFast.packedGroup 6 0x34402d802101b600ac7fe840d095e182443e801b2062215c0698093015a177c7a984d5017e043431c8e17242e3222069c05b01a2036c010817d003640c4069828f053e3e3c7eb96411fd5034e00d802b1ffa40c442b840d095e182443e99651c2e03f47c7402b90fa006c304810310ae18e4257887d0542659442396cf2d8e00ac2d98e7b0f76224406994291cf103f60c085131a6d00ae43e802b1cea102c915965107de67ac17040db81b6034402d801b01fa040c08d80ad20523d4cbd98fea823718247f584c30872024437590291f1e15840c083b68207006c81840fd90ae40c206dc05b20190346010805b1f8102fec83887310060f1a02dc02101b6046c09080d1017e03f443e801b00b502fe00d80bf1f950346090811b01b6008443e801b01a2016e42b86390c0a21f402d40d1896e18147e58f9909ca54dc0c0899b134600044bb891701a2401c0ad81e681a310e415096c101a21b840b481028243006c010811b10fa18e4095411b80361d74bc3901681fb025c25b860500360adc01f84e101fa268c8038917081a0434b754103a6ba3eca06dc02110fa006c31b80db020604ac302887d0242046a095c60510fa048480b41038c0a21f4081812190ae016a081cfcb096e1814272899922d6266c4dc8bd717a640ec7cc81212b6e0604a9e82a11b2a09fc7fa40db8042006c08180db0eba046a090d03b0d3e401a08dc097056e12dc01f872682071d7480b875d1f961d7481d99151f3102fe42b84b70c0a03ac03384d509ca266405f8739136a0a9c340914b2a2a119a07ed8572d8d0346b639637328502fe26a80670eba181426188571342266439c89f3136a1a0497c8467091212f202dc02b1cea102c91594ef07dd00860588020805739d4bb88e10804302d443e9961004200ac00d805b01a23e3c7a9804d1fae40340228439011a006c8188ffd1fd607fc148827d262e3ea449a8377017e233a068c01b005603f408180d10233603c82140d1803603443ae970481a31814c4a8f9905fa023421c84e1009a0342081c0b5202e016c7fc8f8b1e9e013436340fd8036625443e996100423f4c7ed860501fa1a9c05a8eab1d5e3e147a4803f0206138207ecfd310fa0efa02dc87d108e5b040b582a108525b44c8393890b3900ae05a805b087200ac00d8f5320523e3c818902b0ac20234263804d1fd61bac158932281eb57e4a82405ba01a00ae01586a710fa6584010801b00b6046c02280f501fa3d0ca738f5481fb03f4273828f133626644ce8119126604847c893171fd90486a0282851f0d046e21c8fe10eba12e47c28f491fb63f647578eab011a00fcadb94f10dce596207ec04509721d7443e801b2cb2193c38b922b0e8a1d7443e860501f904667c98fef009a4d340f5410383c23f3a07acf991eba40ec142904280b7006ca4f805b01ea13944cc916b1e9e3e2c80b804d2abe03fe1588fe681fb215c3188e7481eb006c06dc75d202d00aecb0887d004200ac816900d01fa3d4a015c87d32c2008406d801b005603fc0818045312a13944cd8977269e03d47ac410389d226647e78fe11fb650147ec40ff90fa3f4c228901317d23d3a07ecfd70dda3e3a07acfdd08a240fc142903681b73df402d86050c2241a485f86ed225d031e0c583c681133ad40b080891142223c744408982c23ad470e88871c310086010801b018e326c0449225053e19c4423826f2fb6046a044c021018e0a7c1378c9b0036489417097d72d2e008414f80c70ce2326c912808904de4e1ca4497db127620c406d9027006e1b64740869108ae06343ca40db805240ca044c0c7053e19c400d8021245600dc04440c7853e008407a884701fa031c090829f095e1c64378884105d6211c00d80b52096046c8a48138818f008400c80f501fa211c00d80c708fa02d4825847b05be10bc14f98870cf24e8a063c02101ea046442380fd20120a7c00d922b016a03fc819904b018e036c66c85ad03ae11ec804854902060ce2063c29f016a006c170847b018d048616f842f025503f601080fd08fa006c91580b5025a40b423d801b02421d64818412d88fa006c015847b0243393472881f9110e38da07ec02101ea12bc14f801b245602d407f80fd0e321bc40968121229240b409cc47b13e10486090902c825b02d400d812c82370b84beb965481fb006c14f80ff016a211c915811902723ff407e82e101b633642d687411d6a046a07ec01b01fe11ec07e902c825b00ac0964119908e20bc8e6811913ad04e600d829f016a00ac07f922b025b11ec7028e4d1112394208dc4050282081207ac0f5023504ae00f87b92ca9046e00d903320a240642a2904482071d6c82840f58042046c07a829f05be521a07ac021023611f421497c5003648ac32792190ffa040c0fc81e303da051c07a8d6d02e222744458d2082075f14318842903c607b405a81470056040c7208d0882430b84a758d608237008400d922b053e03fc04441038c2244cc7be99af00b503fe600986f17110226930863102c1016e308860521f500ae3b2875d20910086c67802100b612bc14f96cf0111008602d84af0042006c14f80b50e2e659438d867501fe11d408190090fca046c015904a82371bcc1bc976302330cb41d54103815e167207fc05b095e0a7c38d871700366594b679661016a0084057859d2012))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c4e812102fa5a74820417d807e05f40abc76102ad05f621c903f096e15849249797133504860be80b1024105f601484dd0036407c25b85612492266c81180d38872034a090d89d09b600fc033869308ce148c090803f2e690486b4e8fc480fb00a416284dd003600fc0588ed920723f0c80e903500ce452c25b96b529a6193cc9c903704de1a4c0908ad524ee1b643a482c90dee1f8c43b402f80520b1426e801b016205f401790231f92452c0bb81a500f900be0be8185016200a40ce80eb005e40820cec17d030a02c4162914b034a137401f847b2b26176c305803102565a3a0c2c135016213c209ac4db058a019c09a914a82fb02c401484db058a137400d803f20723f0c80e8067229604d481b8db92ed646643b086570d0212044be969f0be223542fa861d0e0a1af481e880d0fa2499a0a9c0df02a613740ce80df03ca006c01f817d030a07cc06f803f03c35d74a7387611f29061626e801b007e07cc3538029007e06147c680eb1d8e3b0c5ca899b12ee3fa48c781e0830b135c01f869331623e0c39286130a125d7408a847f2af646bc37e8523030a03da0cec0df033a054e0a981652279054e0b284dd03ca006c06f803f1dae3b4c7c8903929a63fb40a9957d13365ed40f0419d82fa079406f84dd003600fc0ce81f3a9ce3e5a0cec03f0c161424a73945f033a165a0bec4dd03ca006c39080df007e3b5c7698f9102fa40e425d94d3206e1a4c7f6820b054e456c81e87632f9607cc0f04205a70213820f2c21101be0814114821703c908a60588210840b40ec10298ab1f85086e03381a52d4a4d148a593790e2d08160dc82048423084406f803f32c61c9a108c0df0422085e25c913c84233e4425c83670417013404e9497009a00fc926809d0a9a5d0c47441e591863f2a017d199246a00ba0e8c029204a208c7ea40df81be3d3a055cdb908f619e40559592837b058cb63412f82f20742004c2b10eae1b8c25d8e972982266c4cc800d126645ac004828d025e027a0cccf4303ca3d720c6c15b0b31060e634838f189d037e06f818301620b147de80292016452c03384db09ba006c80a9279022a0634809847b0ec22ab4ac984e90d02148c4cd89a1133a45e446a88df135a066403d855b1fa6094c35c87d520323f9c28586e51c861c1a0c6c1770052402c349874908ce215429185e7202212dc91c924083073e2c0c195af1f79060e0c180df1f16013425d84dd00364054807818d321e404a0c6c18d1fce083475d8ebf0d4e06f480885ff050655f20dec18d0d4e137400d90151fce083475d8ebf32c2188c12e90190ec60a0c942418d89ba006c80a8ebb1d7e1c84cb08fd3007a66140f990130ec64064316825d0422404209dc4dd003600a4811914312e6012c81392cf28e6605a06fc18332c2037c10d40ab895e135403380930ae614bc04d83c70de21cf49d69149229621040d285db042e015c1ea813b015605b4aed80490542007a0b1c4d500ce024c21e852f2f02564a06fd00f0162037c8098fbd202e1d6c26e818c81bf137480b80b11f7a031480a81bd0042406441d98cf002e402c25780df05425b1c21586690092082cbe486cf02c6230206fc0b11f7a137480b80c5202a06f401090191076633c7e984b92b0e3fe408a803d1336267447988df01be4b3a0dec4dd1f7a031480a84af24f204540de875d203220ec3109463319e3f4c08e8c6104525b1c36795ee84533f9c7fc829102da2a5461d41bd89ba005c80592791f7a031480a8fe709aa019c760809309d2266c4d18933122e06f47fc96c7087a0474297978118c906f60de84af10761884c6799e91ce63f4c0a6818684470a7c41d84332312232450f82e10cea5f5c3f54221a4f213a210dcf8b202e044401d95b51fcd085e2b9852f0bb6108442085b2842b31ac621872b18c9084e31091b31621081ecf48503029a5092102c0b11f8507f612b823883f761d4155835f1f0207e60cb97c683ef3e543ad8f9883eb3f1c7d792af207d07be9b38a97107a0f6a0f6d48926021b6a0f5c5bb2ffa0da42bb41538bfe49a209bc48102a6159c14a813683173d347a2818b1eb5003e8b5800e83d300a47a841e79eba13740f2cf5b018a3d1a0f1c7d10741075e7ad87611eb106fe158800b0139003e0c081bf001d0706150883d0b820f7a0c5c18b1e9506fe397953c836f0b6c16e835c81f30de440380f8836b108cb7141b180f6409c129981a835b092c49a419d901a205c1e4419984b61afa09bc1370c79064eb7a93ff20b100562b386eb01220aac1488937002a254a007c561001d04de1b1813683236674a7280cd003a4e1c1b98858831b11ec08a959483170a541a34187852261d49f48389262504d634981350e91060e2c38183037245c48628f4e83073d3c7de80b131923e2a0bec029203905eecb1971282e75c1481f40f581ea4eca0b8c0291fa9059625d84b71f25058625d8f8c82b35becbf741578cae5a7a0a3c0292fda3e320a0d63b2f5d03f607e8a728273542c270412d807e4812095c7611c6d048626d80670d26452c23387490812555a08dc0291f19046613a999a80db0c9c192806d07e9040e269974e81fb23241fe88be81b700a480540d3a8823fa2068c1150c061552034c3450b3d016e3a5806923e500ae49188e300f50086010902b0042006c08c90108043) (q (ReplayFast.packedGroup 6 0x42626e80970332019c19082c1034a5a94b6684d1095e02ac96680f902c6640427b400980123d2a072c02d01be039407bd1871e89039601680d31e8d0376a92893480ef1d84245403582ee04f2018c02d1eaa00d4069802d01be00c403b8f4d1e8e137400d815f1e863d6c25d881d01b901de16284dd003600a47a386131ea2019c1908f57096e01da018c0d3005a03947a680df005a3d1c0af86131e963d747a182b10061039607284dd005a025c069819881cb00b47a68097005200d4069802d01be10e47a3861302be03947a582b7312a3d447ab80910dd628842b0940529b2203407b890f126e3d640c398cf1e9103967a3809700520adc7a884b9043627b43278364806355f44cc916b2abe00040184035805a3d5406f802d01a600d47a384dd00363d143098f4d03163d2c09b8f5a806b3d547a38f450c263d7421c84b909c2266c01a850e81bb142495c40d3805a037c207807d0ae6188c06e80d302ce065c0fc93092b7a033488c99290bde17b424d803881bb00b47a640d381be034c03e802d32c207a47a582951e8a0d8c31180b11e8612ec08480e5029a0374a97825d12f265447af41098dca1be40eb8f5916ba2abc8cb40e589a23d147a583630c4615cc07281091eba5eb48e3825d1ebe1d8c30b8dfa821302c47a184d11e961b9414a8f4506c61d5c158974d05123d7c8cd84332bf627948e396bd1bd503967a28f4b06c6188c2b980e51eba5eb48e3825d045e337a072cf4b052a3d141b187572e9a3d7cafd96a681a701f401680df1eb6034c058829f09ba006c31185731eba603c7af883b28a6088a069cf492da6137400d80b101a63d0c06ecf451e963d74158814081a705547a2407d805a037c028c0511ea901de2b080719eb610e4bc984e080a302c4c5d8f42809f00847af402f895e0f1c2ba851d0efe1eec9be402d81ba00bc06f9961005a013c02884dd00366254b8e405181ca013e027802909ba006c02898ab2049014602781b909ba006cb6680ab02c65b1c26e801b00ce06e402897532012603c8034051895e20ec8c4932528c5013e3b384dd00365b3405880ab02c65b1c0278fbb23a63eda027d6cd02c612bc04984d90ae60f1c04d829f18be633c8c497cd270e14bc03b85a51b7900b606e80df32c201c40728029005a408c014803f09ba031480f8ec91d8e3b0c81284b70626490416284db2ed6193c330865d0ca2266c8108fd51266034c03285690ada15ac7f4877b1f4e5254006804b00a2013c05492e3066a5ab44ab8ffb06c2097a016c0df01ba01c40729789037200fc26e9961018a042401684b706264904303976b0236193cc6889a303ea0b1497d8917021a452c07981772d5a07340ad9002805b137406296cd037240fc821810d23325daca61807d058a25d44bf828f005a452c8b488e502ee490ca8b807b1f5a3f6c129819f25f659da084c4dd018a019cbc390432e8a040a07bc439296a1baca3e40e581620206bc38fc480e3037401780df32c2055c01480710102408c014803f09ba031481282c51fd2043407290212332530c03e897f051e0a5430e88e503623fea072c02909ba031481282c501ca069409d40e59f4e137406290251fd213640e18ffb01de0d8c26e84731be618643b18def0c42409a040c0e501ba65840388c5f2d9a055c26c80df3156020482640e581ba1374cb0807118be5b34106815709b2037c06280e501030b1497d813501010396072818520910396086803f0d4e516430c952f0a225d44005897b2d42056c47b89af0ec60cec072408183560bb48a585bf012e137430c811508f6564c2ed85e718c235146d58e3d06b6077c1208081234901c60ab802901ba037c07b8071204503de06f815701ba03dc01f8fdf021a62ac82681352a8e411cac8844a80e300a404b803f087213740628fd51d8e3b0c0388fe881ef1374cb080df01ba055c03396cd09b2025c06280f7058a04d4b78914b1b72551c09281770d360bb419a80df007e112c4bf88e512f6245426e8619022a59ac23d807d03a601440278dad1dca3b8448140f7807e10e47fa8ef31fc23bbc038c29303fe463c07b8bbf12fa25d4084811300e2095449b866682af037401780df32c2055c058817d053a07920bec0b101d600a404b8eff09ba07940fb817d1f9107de03384d9058a4bec09a96f122960bb46dc81a52d5a0bfc21192070c8e55dc3be983e83cb3f240758fbb1f720a54a618fc7026a05f6bb78fca82af037406f80b11f9203ac26e81571f6e04d46dc97691f8d055e0588fb710463f2a06ec0dd01be05f4398411ba09a534c82440dd82ae00bc06f996102fa3e5c06e8f8309ba006ccb1916081bb3e5c06e84dd003607dc26e801b32c62f9206ec11b1f2e59d47c484dd00363e6401f8f8701ba3e140fd8935126e25e44d084490896139c281864f2d7e3e6a06ecf970c4612bc74e8671319e191414f80dd231207949d541f385623ee20f2c82f033b14bc6de41858c3201f207bc661231e0a4c49880f712fa515c120804f126e07f20abc4dd017a00bc0ab80df32c205f47cc8f870dca06747ca87610cae46644be89790be22674382880d32be06120cecf990c4609740d48f9a830b5f2c7cd417d96f2037a0abd76f01bd054e288811112c1048674f951680fb00fc0ab402f81be0794cb0815309ba006c01f802f00fa) (ReplayFast.packedGroup 6 0x5e6c28c8e27021e020c63840eb837208840148fe705621bac25d899b1342266449989f322d64c5c39b813d051e21540bb818131524a3c80840d3801209e4236806100521be409484d1099e118c299852f0d2246cc19987e30dbe25ac19e408181a6037c0408fbc81a7034c06f812f097603ac268800900c211b423186970d22133c297853306d200a437c812909ba006c7db8fbd1f9601143ae8fcd25be0b9a097c0d301be046e26e802900360b1c7e5410d89ba00a400d90170eb6404a07bc4dd0052006c7e98fe713ea405a069c0df2fda3ef2037c65b01ed00a600480ad00523e5c06998c300dd034e0048029016a3f22037c029202900d626884632cbe1182014c0d32f0e01bc004803501a602b40b280090052407ca6b976d2085034e03780352022037c7de8607001202b47c580db0302535c80b95b1133245ac03bc13d1fcd01be037803500ee5e1c086407780de0024056803502ca01dc2ff84df133625dc0b9970300dd01de0b296fd207d01c60b492db1f4901be01a901120261d84a9c89a3122e26648b58009015a3e2c2ff806f04da037c7de81812a7a0a9c038810f03a6102cc034071801202b47c58761006a40447de81812a72268c48b85171ff101be01a9011202617fc25b806e806b01dc08d80df006a034c09780710012011c05684f109a2535c267811932c6148c08395f2825f00a400480ad1f22407426894d708da40ecae587570d020d9cc0840d3801204bc08d40778236037c01a807700e204d400480ad01a6535ccb1813881a700a406941358052002480e8fd929ae208c81d40778236037c01a954700e201dc09a83652af904d600480ad3122142409a4077a06e01dc7ec411b805200240568035201e3e2c80584bb09a2182c08d94d708da405cae586e30eae56c434089a113e603fc39a411b801200a480580df006a403c30580ad1f1612ec7de84dd096216fc8098761268e359c4cd8999133a3e948bc88f322d626b496680550dc204dc106813b0702403c3058fbd2f3645c408780d90236000c95d966509e6164c296413b9dc6390c3844137a02601be0378fd281a7034cb938fd4825f02b401a812f0086078209ac7610cae111c4bc899d29a213a425d9274825f00240568f91326e40da095c8172a0d034e25a8160806b002401a80df01a604aca6b812f026a4a4cc48413581be00d406980090256535cc61812f801202b47c184bb028104ae06f80eb01a60024056802931863e32069c00901a600d405684d701be15cc7de80db1f163f9c03094d709761b9493c901329a21d844cd89a1133a45e446a89ad025640643ea8135025e1c2440c8ff9053a02bc6c5810f010630fa097c64f202640643ea8009015a3e2c25d94d11346245c4ce89ad24f23ef4136828f1c861c0c05796ad021e04bc2ad987d1f4a148c2818169304a5fdc9288c74826b404c36086bd021e48ba095c4bb29a226648b589730c4205dc095809f02130a9c02840d3801202b401a80df026a04dca6b95470276051c3b0810901a662420a3c009015a051c7c298910c32122a0a3c4bb1b4104ee7e38fb71f061d84022965a826f04d40b880eb001202b48c78979133a00a4b188f8c826b00240568fd301b63e2ca6b84bb24f2404c037d59f1fcd00d606f800900de00d40aa40a584da02b421197d7300d00d609b80a5001202b4cb181352eda134406f81570012037c05692792b62268c48b899d135a26648b589a111aa266c49988f322f23e2c7de80610eae09b4023810f025e3e9409d864f304a00d47f3413ba02613443718705101a04ec80c87d50d8248bc35e413b82d20a7421586212dc20f6c2818d4f06be3f9c0029602826b036c3ab8009015a051a052c0df001201bc09d8009015a037c052813509a2055c3ab817a82af002423695cb0d0202b493c8f8b2b6226844f980ff2f4d029600480ad32c61d5cb898fd31f16404c0528fe6826f002406f806f026e05567e5901731860ada09bc0df001202b4cb1976d026d0506b7e8fc6826f002405692791f1656c44cc8e431fce0ac409b413b9f96405c15b80d31fc104de8b5919b2f62557a09ac1d101b5046e286856e82272494cd9410da0821d8481f41099fba1d847ef40f78662247c17440e59ff63f541988fe8814b0ac405240df816a0022055cf8105623e8203ec0ad001101c630586191f8501464328d3b0e92128c22b9342809f45ec20b403189ae50fa016d245020611ea004c009005a07a2004c02d01be103c0048031005a037ccb0804f021a01f40288f4700e203da028c1e700a101f626e810d00365b340de80aa809f037c0168009009d01c603382c50641013e7aa88c31e8d0026018802d01be002402780b11e8612ec20784dd00363d6c98681591ebd013e02780b100a3658c7ae976d1eb5013e26e8051044a59d4027400989ba037c016803100fa002400d80b11e8a3d0c25d80e51eae15b42ff807081cb137406f802d006201f4004801b0162042402180e482131374cb080df005a00c403e80090c46006c7ad825d03523d7a004c0b102123d147a18f5d00123d6a084c16b2cea0a844a584dd009d03967ac8f43304e3d6a069d70b2c6100c6014802d1ea200c407280d3005a037c08682c500ce0c842074031805200b47a880df005a103c072803101a600b406f9961021204367a398c31e85))) (q (ReplayFast.packedGroup 6 0x6b67a18115007a06b47ca8dbb08d23e349078f8a835b3d0c12d82031f15047e255811f03ae13240d6846928ee078408a84ef037204740f2803d30b6045423484c928ee4104822875518c907963908fdf1fb63f8cb5881810eaa3244ab98c2483c31c847ad8f571ebe1d5442b81b9023a043c0efca65017e32420ebc11f03a2075c08a803d252a616c46e90112f6a41020ebcf5b1ea23d3c9a88f5683a31b547ea411f823e06b40dec4691b7506b60a181ad028600f408a812503724eec46e8977037a4054aa3844a837b556c8c790130ea6047464541ad9eb603747a7804524f623ea0a1cfdd1e923f4c7ef8bcd2331047eaa9861f099615cc08c811f145a3d44811900b01d303a4b35411f91b625d4b9f8f5b231e3d3a08cd5531e923f4cc868fd481bb3d643a98f5a814b02e400240598c3e67a2002c00f000a0162020c04d00810166038816b02c6013426382b1013a23ac46f966b01b50106a2c80da800b003c02080592c6605ec37180db008e09e403884c703721c840a1811b0232058c1588005032e00340b296f3014a047a006c1790b2a64ec04f40058a22010c087815b03a60a54226864f000a23a404e800d00160374a1e400591e624cc002828682871444021810f2a5e461c4ba897b02ca45ac47b81630562074ca9d819702ee0a740b4939f10a50106007807101be043c02081bd01b614440b186eb056207fc0d6819705425b1c3278142835b056c17b81ad066106f606f817b01b6463c0c5c97d126e639c0b14059b382036c0de807100b2074414f84af04da131c0c580c303721c840878511230e05940b186eb0562075c0cb884702d210fc2fa81df000e18e42ae92cd13521bc48b594110321077e42384af0856518c0f781c083af010c288810f053e056c0e9844d0c9e462400f8161000e0bcc30d8003136215720e9c15b0a2225f44bd893711ee4f4c0018011050e0e2c14641d184da034c06d8439098e02340bd86e30ea6195c08785110086461ca97898d25da05944ba897b0abe0a3c8b588f7273e058c1588295013e065c0bb98228387027471588ea837b037c06d804501a6196c0de817b0dc61d4c976829302c506f606f80db008a034c32d8071037a065c15081630dd60ac40ff8143908e036c288844d12fa25ec49b88f7051a16541af8165028605a4a938a0507b906f6069865b02c60ac4bd541b1abba48eca1841ab8c3e2cf427599e883532cf4cf487b7239e002600485ea82633d447ab985f1e9d001e003813080eb001c03a4199800e4da20cbc0071ff9062e0038ecc830f001c7654185800e40c20bec0071d9d05ee003902e82e7001c7824171800e3c1a0b5c0071ea5059e0038fc082cb001c7d44163800e3faa0b0c007206505660038f3682af001c3b64155800e42720a9c0072051051e00391208283001c815413d800e426a09dc0071edd04e60039128826f001c84f4135800e4262097c0071eed04a6003910e8237001c80d410d800e3cca07bc0071ec903ae0038f6881bf001c7eb40db800e4032069c0072059030e0038ed080e3001c7c7401391b645ac1b3809c801f003c0388f8301723d1c02684c725d2004c46d408190aa4a4203ecfe7009a4ba403bc8db05622892038c0bb001f001c7e080071f1e131c05a8f53009a4ba446d916b001e027202cc007205a3e3c80d8059253a262c47794311fd500d605780298eb24b8200ac3a50752054a007c2b11fd500268ee85e8800f0024056801500fa003cc5580070b12002200ac00709ba00a400d8f98801f3e2c003c4dd0052006c003901701be630c7e54007800e630c00740078052001c14f8009001e06e402380db002a19c464d811926c20d3c56684ce802b043400780db000e03fc0dc84bb0442266c4cc88f3126645ac04e809f001a0004005817702f206047d29011002a250c80740158afe00240148ec1053e09b425792cd1fce1b84146835f09ee052c33a9386801f003c00484bb016a3ef4a73950900022664009d16b03e60272007c009001e02d4c4b8fbc801f00240148007053e12ec05a8fbd1f8658cc8c4811b1f8e3ee432784e3056214fcb0f40078052001c26e801b00ee405a003c077010200d4038875d0976403c7e99019021a036c00a901103e2003c003801311e2250a00ac00900c211b413c80291d821be409484d11fce133c23185330a5e1a4434b91b301a621a419e86c30fba61940f693ad1ff220a42be880b002a0dd47d24035818601c43ae875b010212ec30c8035008a081201ad013006a4062061c08131863f4a038c07100ef630c040407180e21374014801b202d01c6014808100123f4c03b80db08da018476084bb0df204a426e8071006a406401084d1099e118c7f3852f0d020ac407b828f05225f347fc866f275a5b02038c081037249e43538fd301b612ec01486f90012403c272899b133226744d189b911e6003c4d6891720221344267979b22e2148c2cf8591298e043c2b281d501aa155a01ac0090052036c23680611d821be409484af107600d48088fe703024f74147829101864624c548ff90de219bc2678071239e07aa03bc1b9202603ac80c822100ee1f544ce900f135a036203bc1b9044226648b5812f2022060403b412f933245ac4cd89331fce1bac15881ff066204f41468ff902ee05e41af8fa502d25392075c0eb0012) (q (ReplayFast.packedGroup 6 0x1a9c01480c182ba043c02285090c1e11249a0950712c225ec2b282f7122a26bc06c80d503a900a6284818b2899000e04b800f001a183c0d685090b0e000c0ce851901723d6408e810f2a5e4fac637897b1eae26bc312987b1ebd000e0d6819d000603ac01480f68007025c007800d01be034c2848045089225d44c095dd0236018408d80450a1211244bd88f712ea196c307818702fa4fac087815d043a5cf44a18003028212242b285630a46004406082fb09a214b423389a50d0226444e941ad81b602e47a741ab82ba1b8c3aa8817286a26fc4dd85f111ea60243828219000506760dc818d812e003a02dc1db00b5053e26581aa827710ac0e040ed894603b201bc037082100e601c956a826300e4a5f412f80724dda08fc039276d03fe6cd801a81eb662c00d40dd96d6006a05fc039088902be04a9231029e3eb404981811f0102ae21c898c813b142421c898d1232195c4ba945f1eb101de463841b119101be7ab8f5f1e9e158440b8439291500e6256801a806f133400d4035988230d41c48c32805f0114087815b05ee144422691d1000500a623d81b9023a04bc09d810f0a22196c62e834318c500567b08f6a80270134104966a800b00147c881530026003a006c005001a3f62009c4c7201e02e47aa804d002659aa006c0051f22003c263900f008a00247aa804d00264eea004c0b902a500160078005001a002425581b90e420a7c0148009053e005425587211f2a00bc7c9806f1f36659401a402f802a3e5405c8f4300123e2c14f81150c3e00bc7cd80af0c361d64bc6402f8c3e00fc255883b21864624cf485030c9e0534226897b12fe23dc4729424802b002425581b90e420a7c00a802984de19c4c6786452f86462401b86f11d021b642348038802b005400480b90e4201bc14f84c7095600a4026802f025a59ac03b8fee80df0a7c314883b2312641433a86f301fa47243f5835530dd00a67ab8f590e42659405780291ebd0056004829f017212ac0dc87210996187c6dd801508ee09bc33898cf0c8a5f0c8c480370de21b6401cd6db2df21a9200ac5732502658414f84c7002a013408a802f007e59ac99f88db02ee05e48b585eb013a14cc29780ab2f9a501c01c402f809a131c07f81c2802b65842b992810e423d3c7a586eb0562010c08791870a223d1404a942b259a026c7a681d3089a193c8c4819d2f9900260178f9709561c840048f93002a3e2c3568f8d099211a4a3b8f9b0eaa215c5ce80bf1ca1005601780091f263e5c37180b91e8604542558f950ea63e2c21c91b10cae46644be897512f617c4b5989af2ff63e044068511002a02047c498371f35002605c802f1e86045439085730996187c037826f1f1636ec01f84691f1a12fc029943911ba236c4bb89810892112c22984550a06193c291868127e21b642f488ab001101be30f802f1f2e02e47a1811509563e547c5806f0cae466446e897d12f617c447b97fb101a081c9f840818c365a62017c02f099202e4255808101ba11a4a3b80e503c1037604080b901ba039602680a522d648a407a40dd810202e47ac80dd1eae3d3c21c86031eb6195c3718e931d1e131c0468227021e1444b94897d12ea25ec4c685c70a4a14ac4f98615135e1ccc39b855d0d061a2415a823c810300bc0de80b90102013426380a522d6027415894591fcd020605c802f0c3e13242638f5b1eb203747a786e31e960ac403788e913de027c39b8177010101be32b917912ee01bcbfd408b81160cca017c0b901ca00bc7a880a18142407a017d553005e51148088fef2cd6239ca18402f898e3d2c0178f568233554c098944501eb516480840e581720346aa980a52fe63d44a2c900a814b25d446d92d5044d0286096900a812306040d6406f888e2034c19402f83022bb415880a0801b001400780a503721c8408f800d1f0a3d0c08a806f1f1a132404884691b7651dc7c98f9b10ae3d0c7c58e9d1d360474c398c6b14a6641c0174091801a3e147a1803d1f2a096c7c5865b256101be0378f930a522fb44c389af01a214447c5406f822a014c21d803d0c3e3e1c7c59177012207fc46e88f3119a5544288942b031a3e22006c11f09560394264800d01ea11a46dd947700de00f408c41ad82f23eb208cc1b9023a045402684c70e424eec52988db017e45ac993821481eb003402684c700de00f49dd88dd11b625dc8b5809d05623fc49a78fe680df01342638fd31f9e01dcb35400d823e039426484c71e9200347ab81810c0601bc23494771e963d7c37582b103fe4f7404f80f5051e5b4c4748f451e9a24ccb63884702d20a341af829680df3d640728f49001a3d5c0c08f4f0cb601142638511089a25d48b593c51e950036263861f1b763d2c23482b11eb23d3c006806f1e8a50ac7a640e5835a03940e8803d022a616c9dd901f11b645aca188fee81cb0454263861f023200f49dd933f11ba236c0bc89332fe63e9ca1580e4835b554c7a48f51035a06c47ab8f4f2f2a2bb20d8c7210c3e36ec7a5943111d223ac4998985066256047a685232d8e5b0436786f32bde36f20d6cf511eb206c47a5411f895606e4390811f1f0a3d0c7cb8115035a3e4c0eb84c903ca11a4a3b8f9b0eaa215c0ef8cd310f239420f2c11f1f0a3e5c7a1803d1f2a3e2c2a3981483af3e4c7a18f8d17da260c4bb918f1f15) (ReplayFast.packedGroup 6 0x4042021c04328a900060268007017e018402c80012001018602680070dde006c2568095099a0f1c2bc80bf00b24004699940b1ed9016600386ef003612b404a84cd078e15e405f811d000e006c26684ad0dde146469382a10c6a03b407a94bb0d8a11dc04797ea809b001c023c0b9003500c628c8c170a1a1444880402f820e072c00e402980520244a2390110bfa402a014cfad288a3e9a00ecc231a5e071c65040118c06183c0a3400989562cf4a958058800f001c0048003001a405c001904d030a01cc7ae8ccf11ba236c4bb97f3233240940de9048801b000c80b80032086000c0968f5d0c060614c2f973d01c24092003c00d1d22002404b801d02f6043c28880292a5e461c4be897b02ca24dc48a89af005e0504301818130be5cf42ae811b0a461f44269806129ae119c0038031032e056ca008961039e00441c1839729ee058a018c0430062058c3a186e5009a037c136850a806320fc9b5402f821e1444014952f12f626bc06184d7005e124c01880d301020584127897310ca148c08099dd0ab246cc3e897328063124c26b810f12ea26048b5897d126e461c0b280c304f2535c08d85bd0d0200c43a5874702c60a9c43586e52e1a56640e980df0b56220c0cb866b053a0642017c029230e05940b180952a5e25ec4d789750a22043c21c8047005e046a02ac295103227a2023c0c329ae034c0408161049e188443285230a5e1564af287d1117d00be26b85bf02ca15e44c0916b030e05f42c380030982160451694490b7a56048b7944b00aa05842fa817f048e149c040855d0fae255c4f082510ae100a6020816a803b02e4006801d230e2de47a2401d801a010c014801d01ca3d347ab815b0a22011a00ec029099a00242558579023a0034748861f1b764a040689859005e00740d081a72b4201bc9e793f1079e1ed43dc87ad003e4f8c0db89ff05a25a0cc9191d480df187c25598591b7602542668579078e1bd408791b700de0b741688051029e13ac74c814d0116413c03e90088117186c1f7407d98b25d442068f5e80df025426684ab0af20f1c37a861f30b246dc9c3801f25860f8cb08962305c2015c02785e8803b187c2559859099a15e49408dbb012a0f1c4b995e90bd6282c0a7841722321cec299852f08b2568473f83cf23aa022c180801d03b2467c0db402f821e0a94aa38143024a30f401798da805302542668009095615e41e386f50dee1b840068043021e0474748809702d200a40728f5b1eae3d2c30181810a220134c2f8f491ea20a7403799bf00fa50742da8c71107e302c4418f5f18ee31ca03ecf5b00fa46dc7ac91d70cae18a4645875f1ebd01f62668469331101be60f8c251842308c38085a5184d01360b485790cc2463c14981ff12fa17c449189370e16087ca7b880d05e60d7cb72814907b203241fd402982d2025426684ab0af20f1c37a810f0c3e2cf46dd928100b2256c068852f2a4e11a4730925d06de0ef41d991b7082e068417095a12a8e31fc60d81c918ad003603e9015012e003405e40278cb20a4c73e400d823a00240068f4f281e3e92006c029004e402c037808d0956025430f8dbb0bba65847a78fe720263fe4721804d022a574c05288dd11c2466c47989af013a140c9e793f12bca406430d875f0019027608a8e490102004480c8109287901fe23b8dba8053009c014806f00fe02360728f4e80ff05a403f84cd012a12ac2bc83c70dea187c59e99e90bba256c7a78d4f108a20fca93811524b2406430d91d680df11a47a78dbb01c900a67a880d10141009e22780d1023100260138e9100de0024014406f804e3a44014806f00e7000c05c818480df009c037817b0c1e541c98e880d103a205c4bd819702c226bc21581e301b101be0138e91017200a60148b791ea900a628494230c1e000c0468f5b1eba00a47ab84c50ac201cc037978f013901be74a816b08d23d2c51b86e500dd00a6a118f5b02d61424307811d0a32043c0148c6e804f009c03ec0b901b5009e80780db1e9e0454307811d0a325e6c0134073aaa63d442948bae80d311bca5d40018a1a057408793d70002011e08793cc804f31bc2768c5c8007000c04b8005031a508c263807c801f04440398c38801b31942768c828007009c04b8003001a0014007860f035a14242c3820d033a131c0468519023a043c0ae8c1702ea0e0414e8c39008e3d6c14d84ad2fca4d6c49e8c711eb21594514950712c21d64a944047835a025c00680050a12003c307819d004e04742c38519021e31bc0ae8439098e023437194171eae00a6312812b1ebd009e05c800c801f00340ce80b91e8d0036001800d053e05ac1368097000a06740b3860f035a1424087815d001e326cc6782f3101a01a2007c19d02ce025c002815d021e011c30785090e42034ca9793eb2e7a25844ba81410a460bcc4c0801f2b7608ccaee9365004e348c08d400d801a1a9c0bd8003035a025c002819d02ce08340ae810f0086183c28493112a0e25844bd8817103a26bc0d980d8801b131c04b8005033a059c0d6850902f61b8c04680d30cae0ae42c580ab12fa23a42f897fb0b1a058c0df9400800706b404b800d0a12161c007860f000600a43538439033a146405c8f49023a043c63780c102ba043c263808d0dc606aca0b8f5f0c4a3d5a014c003035a037c04b800d001e)))) (q (q (ReplayFast.packedGroup 6 0x18cc8d381a506424c549a24037830a005c08d4033816202b40b3816b021e0594307850d0076064a018c13d0272099c094402f8522037a014c47b18b900760bd919901a50066372805480271e04c004001802602ec0004013808205ac05a8000801b07fc1499174800f0b745a640018002001c7a38b791f79002604a8579078d001e05c800102cd000e3a384571cc100060018009003a001c000800d02de05b4423805900fa4fc42818fb309063d72006c001000e002402c800d00264834001801d023a006200ec00900e5006608780308027132c25685730026187c0d4400d80120032009c4ad107618a42dc806f290500260008009241a05bc003801b095a1bbc04b8013002a0064023811d003a00a4605966f0f5a0c649258033013230440178c98806713342768a8708865df417c40298036133425686ef026236a438a401d800e0024000816f241a14640098019008e047400d84cd095a1bbc014801d01ba27fc01986c501ea0b74168809901fe179c1dc40338e8e1d2c2f185e705ae293c1e3401d8dde006c25686450092133404b801d09da03d454387b50cd20f1c17c85d5265a399a014c00700321bbc00d84ad0e2a19c40988009000205bc9068013002a133400e82a11a3603bc16e93a50402402200cc0070026005400485190036133425686ef011e013408e801901ba27fc23b845708b21d1c3a585e705ae293c02740198032001c0008013002a0024906816f0036133425686ef09da2a1c00e83eb088603d407f87470f6a486416b86472fea0be200cc0070002004c00a808f001248340b7801b095a1bbc09887150032047428c801b099a1bbc00e80dd13fe0b4423b84570e95007600d84ad0dde13b41688a87088603fa00cc5190036133425686ef0032037423580831b9e27fc2f18a93078d006626684ed150e0f1c22185d50e8e4c3c02e40158036133437796b7260a18944328747002a1b240dd401580364c143128865002a20d426686ef0e8e5adca9080b908ee0b54168869908ae03d433d934300325c9407d4015803613343778747095a1c5446288bf0d8a0d54216401380121464003801b099a12b43778001003a18d406e8029002a01a408e801301ea0b741509625018d005600380090c6a037404b8001035e48340b7801b099a12b4377808f006611ac0418085002a0ee40738d628067025c00081af241a05bc08e80428053001c004801d0c6a037400d84cd095a1bbc38a802900d2004a014c0070012007431a8097000206bc28c920d02de023c68d8131054200da00ec007003a03d4026811d005200cc04b8001035e002428c920d02de0b7416880ff115a4d8c04c83b8803b013408e8029003a025c00081af00121464906816f000e004c06e88b7008702441dc4029803a00cc00480070036133425686ef000204c438a8671274a013403680ef0051004e08e8097000206bc0048519241a05bc003801b099a1bbc36786c500860ee43a5847f02f2060406582a700263d8a014c001241a05bc16e8029040201848004043812e00040d785190d9e0ee40bc81810196010c83d406d85a24e3200ec0330002002428c920d02de001c00d84cd095a1bbc036801d01160f1cbcd8a8a811720a400d84cd0dde1e242c284fd261e5dec45693630139007604b8001035e48340b7811d01220ee46088c9d116e59bc2a6801c80db00cc43e8097000206bc0048519241a05bc00380378dde006c2568715099a1be435193a504c203bc1e38a7f154a2a2c5388a7b0f4605e40bf838f249d00ce003801b095a1bbc6934029800200a200acdcf006652f2004c04d023a001c00d84cd0dde000404b80150ae6110430f96c102da023459e80090bd6492c4c4890516fe0aa480481511f69005600386ef00360004026998302da023400a809f012e047426684ad0c8a0124050882f108201b401b80f50116589427682d105b603fc183982e8117650416780fe806f001c417800102da025c0d787110116006c26686ef0da61b1401b961480db54841e3806d2a3603b2050c04d000e1bbc00a801b095a19140248001330605b4046809f012e06bc38a80a1094a02942dc40a18dde006c2669521095a0f1c0369554813f11a45644015800e0004026998302da023400d84cd0dde005423b80dd013e20bc05084a8813f006c26684ad0dde1a8c1c38714802b001c000804d330605b4046808f023a0054417809f014302840038001009a660c0b68097035e047400d9625014b13b404540a1b2820b5c07f409f8036133425686ef078e12a407685a32fd6037200ac001000e660c0b6801b095a1bbc0988715002a008cc3187bb239e552c7294015800e1bbc00d86a3095a1c54000804d33064e9426680ef026205b404683c701da1a6472987bb0b6e13b41ca9001002a55b4902409d841e0372046c01b095a121c41d862900dd022e54380af157d01be2dc85b72a8a13e428e4001800201bc0018f5d16f2405a03ec0031eba405c096904280df0004039405980060612000c001000e1bbc00d84ad012a13341e3855f017e01bc03e804d00b10206327812e80fb057c30781812816011c7a792bd00fa26da037c007017e1bbc00d84ad012a13341e3857900de000203ec4c522d626d404f85cf054e215407f406f870234cc02680611ef62de487d4061a8163d5202ccf572846) (q (ReplayFast.packedGroup 6 0x17dc09e402782f6058c0b380df004e0454015402580060124016800b10760094150842b02d207bc1ef813b26d6514c18540258076008c0b38003000a02b4011803b002e12bc0cb803109aa04742bc83c70de6019c01e81151076036c01285f502c614440ad8d85122607340ea81770816452caf8803505824624017839f072e0e1407c8281086e3712018c003007600b401e802301b600fc00580390061012601d8023005a00a201ac00309aa57c48a58035058203e2016c03b0046002c01e80db007e059c0a0802d00734c7c08d402d800602b401d80250046036c0b3803d022a17d40164025804600ec0b38003015a00f401d80db007e00940058141022a180c98f811b005b019cbb0802c804b000c2bc802300760094b1c8028804b00ec01181670076002c012860302810096001803b007a045401280a702ee008c0a681cd122626b401480050af2002c257883b078e38fc37985032fa603f2012c003007200ec0b480ad004604742bc800b007a01240a59203004a37fc01881150c0631e4025c529023500960019961015a452cac982c1057a0b5c012847a8093000c9b3804922960b041574049800600f429d8dff006204543018c231912172463c4039800605a40568023023a15e4005831f06560cbc031819f0192041401c804927ea14d2024c00332c20abc079404580061e54953868f00bd010e001831f0656067c9f340398006067cb76400d8076006c01e817b0236034c06f800d02c500de00192e327cd00ce0018329142e00e4bec40178006025c00b863f02b1009603b97e92589005608e95708017002c02280148017000c059800309b20694011800b004a02a2005c003057a002c16280ad00460124257803319ca0b040d2803701b636e49fd804300f101260018023058a00a2005c0030afe0694011803b008a0c8416282c100160514a7280cd008e000c00284d90afe06949418e0b095e026c8fc862a8017000c01d804506420b14160857f034a13640118169008e12bc07c800b0295011e01480028017001400180c9027e00ec011804506425a9416082d702d20b1415e857f034a136401b8047001616b41f58a3b2fa220ec014400b800600ec26c857f034a4a0c705800b0b66084c9c285d90b3a0582023c5a70b62015c0054045800600ec0118025804a01e406d8043829a00f4ba88166802b000c19082c5002900ae12d802a808319640898026807b010c01dc0b3000500e637a86a0804702c4001401581660002005c19507ae065a003c7ad1091001604980038082000c05c80690106015405d97770119000e2c380a50006027c0028041000e01fc0264007813e01a4001951100e1000e020809d00aa00140368111001601843ea8003009a180401d80070a2215744d5897723321134040804e8017010431484ab08d601a402a800b0a220444001804d000a01b400380bb0072023408e804f0c06195c6378d4f18fd002e2888041000a01b441f883b00e6013c8cc945912f6002c47b8e4901760232001c041099a011c02e861f002a5f3c127886500a214bc16b8003254e20dc4624015808200140308023000a01b43ea80410176023430d801480473a64b2b93f0802b010430f800500da39c45ed875f0882013a002c0410b0e0154002806f017201a400a80712f4658aa00ac041017201a4029945900a9001e02a80490156023400a8071000e0114988897f11ca010405c975700d1001e020809d002a01c4055808d0092014c00380e9009d001e020800500de133404184ab015602340248045002a01c43779983001201cc03e813302a2013430f83e900b203bc8bb829106c6237458080070c81005604f80690156023408a8049013e01a402a8015024201b200ac049013e0054055808d01060154034860f008211a401e84c928be142408a897f235e2394291966b0096118200ac041017601042c38055013e01a42648049011a0014037801508d251dcb1586931b76008c02580ed2cd6047c46e97b5009d0056024805500da196c04f806904b6161c002806f011a045402084ab0992028400a8061015e1f5430d91a9237609ec6468a69190a0494220811f016e1684b678c9505b25c2200ac587000a01bc046811500aa01ec46e88fd12ee466402786ef03365b0400a807d00e60134b558058815f012402a806d0cb6027c034825b011a045403087d5015e047461840af9aae467c61740a18092027c034806d04b6161c002806f011a045402097cf00c21f540508d57235630aa055c0bb00810296002806e8143353413d8c66813f02e4020409d817201a204cc02f02c5025eb66810c8087010c0b540338126090a000c001006502560008902812300040c4408f800246b2046c0011f05022e000818e810b000415d408380023e4203ec0011f0101ce0008f8880e300047c6406f80023e62036c0011f2901a60008f4280c300047cd405d80023a7202cc0011f0d01560008f8a809f00047cb404d80023e4a024c0011f09011e0008e9a806f13640498573078e52842f986210e7e00dc43a4043815a0102003cb59038a001a020c00100e100de2be8801078d00ce038800f82a602c4007802982ce05ec0628184801f02c401b8033016202b408e8167021e183c286815d00820a840b5851901b6003c0148c172fca037a020c0ad023a019c0ba8c19182e) (ReplayFast.packedGroup 5 0x4dc0aa88171b6e385404a8241048e357c3658e6e803f320c6228c551896007c64340078006136c00387f90059007e1f2839b113200ba00ac03d066a045c0918c55066e312a009c0030076658400082c503b6136c021801b001a033c31b80ad00220fbc0448013297a1fe429b8cd310921edc4ff401180760584006c0030076658443e800b0046009400086330e42136c00d82c503b6010c008800d002a007c01586a7006246cc94f886704ee00dc17083350fc6009c464853b238a21446a887970066384c6da8e7107ca09040ab8085127e27da019c1991cca150472f40318006065c162801b0e4202b401e823f04d2636434a82a501321d241708d951876364c3fb811700ea365a015c03b004a000400a8023003600ac01e401f8006136c5074015800600ec00681970016008c012801132c2000416281db09b6010c00d8633003e019c8a592fb05924b8c8d995a12fbe0b8401380152c521f7c17a885132f600b637b874c802b000c05688c9118e21848e288510f020052013c00309b6283c34987e30db20774464401f800600ec0128001058a076ccb0800d0016008c00884db0086006c31980ad0a76007c507806523664a7c43380370fc623248e28e5a803f000c0cb82c503b61c84cb080ad006611e4ad08dab1a8a38b43e380270862453416e8e2f2c521fac3d7801e804f000c12080ad007a5f7c7018def07ca0cfc1728383011e374408593bd18c10036001803b32c2009400082c503b6136c021842b004e452c006980704de00ccad0400d800600ec0128001058a009c8a5802d001a000c01d80250002136c1628027001665840ed8043229614ec215838100460044390863310fa049c0188e0d1b4e384407883f102ae27dc484804b011500c600180ad07ce00c46d9815713ee280448492090122104c01a8c448063000c1f380ad005e00c40428945127e24344b4809133e6320c01ac335024500c600183e7015a0c4412084131ab625a41ab89090122320a016c003004e10ac1c0803b0016008c012801100020b14390863310fa34d46978d2907ca00b4017c15713ee280449f9209010a0c44cf9402d800600ec0128001058a009c8a5800d8d4e0032013c003007a00ec0118025005a034c0d1800132c20b140ed84db0086006c017981b2b42009a017c03d053a009a016c003005a20e441681a3007665840128001058a076c26d804304ee606c02283bd07a60334122402d800600b4051803b004a0004011800b002200bc08180db0a465cf40b3402f82ee004401e8153028255bc08d402d8076008c012842b00020e8400d803d2c525a0414e802b804e034a008c011026a))) (q (q (ReplayFast.packedGroup 4 0x47f4364801500b60d441aa8167021e18e4628801f11463192007c003058a004400480070016136c000800d0076005c71f8905063610fc9c480f900490026001800b058a076c26d8001001a6584007801300121bdcca087490d2a009c1fb8379084600da013c003058a0034005800f0002136c00980090dee65043a486950af200eccb081db008600540d192e32f6e108c1a98025832e000c01d80ad02ce043c23981831891004e001800b001e0b140ed84db000215e400684930e9a47f4ca080150026651c1a9801701ae16bc4ff40178076003431c400f8076003431c800e802b5b54001400f87de01ac007889b11263862007c06b1c36228474340018016000c01d800f0006000401d800d019e18dccb084db00360b140ed804301c600543a4874d0d2a124c01282dd002d00960069961066610740ba9972802f003401d831b08460d2c427819701f20e8c0b1829502f5005600180050076136c00d800d07fa12c405b401380062004cb084db00be21b434a8036800f000c056835b0076005ccb084db0086048a000c0030076003406786370d4e658405680010e42136c00d82c503b6010c0099389000e0054a70801e802b000c006803b0002006c1628013000e02b431b80cf32c2076c26d804327120054390803d022a042c0b98171026a) (ReplayFast.packedGroup 3 0x340b08029000b002c0104001800602c401d8001001a002c023802102c10006001800d058a000403386932296040c8ce87488003000c002803b32c20b140ed84db0086000400d8579001a02b4005800700121d243a686950926003c009801525c614ec31c8011023a108c27589fe8027000c00782c5001a00042bc800b000e002401d97c5002318e40448160801f000c16284db001a00042bc800b000e00243a686f709261d240ed803b003665843d686cb254e212c0668169291a63fc92c82e0801347f40438014800f000c005803b32c20b140ed84db0086000439085790d4e00340088009000e003c249874d00be)) (q (ReplayFast.packedGroup 2 0x584002803d0076036c01f800101a600340b08007032e05ec32b801902c5001e01d800700160502003c03b0046059c003811b2cf600f2003c003000e00ec0b1801b02f61b9400681610002034c3af82c52296658401e80db003a195c8d8804112fa0a3c06f85f125f61c14079880d0369001e001803b0046) (ReplayFast.packedGroup 0 0xc05980030162059c0008165230e036a000c03b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44031 : (runProg 6 (evenMask 217) (s44031,get4 s44031 0) p44031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h70 h72 h74 h85 h88 h98 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s44031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3142 121),(R (R Z6987 u6 6) u70 70),(R u1 Z3 1)⟩,⟨(R u1 Z842 1),Z3832,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1591 91),(R Z4710 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2441 44),(R Z5708 u36 36),(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨(R u72 Z184 72),Z3266,Z7394,(R u72 Z184 72)⟩,⟨Z1051,Z4144,Z1051,Z1051⟩,⟨(R u37 Z1880 37),Z5037,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2594,(R Z5857 u120 120),Z2594,Z2594⟩⟩,⟨⟨(R u91 Z557 91),Z3446,(R Z7757 u98 98),(R u91 Z557 91)⟩,⟨Z1348,Z4322,Z1348,Z1348⟩,⟨Z2112,Z5163,Z2112,Z2112⟩,⟨Z2768,(R Z6254 u98 98),Z2768,Z2768⟩⟩,⟨⟨Z733,Z3642,Z733,Z733⟩,⟨Z1500,(R Z4540 u120 120),Z1500,Z1500⟩,⟨(R u101 Z2320 101),(R Z5454 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2933 121),(R (R Z6885 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3180,(R (R Z7005 u6 6) u70 70),(R u65 Z23 65)⟩,⟨Z913,Z3873,Z913,Z913⟩,⟨(R u88 Z1641 88),Z4928,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2464,Z5751,Z2464,Z2464⟩⟩,⟨⟨Z326,Z3283,Z7474,Z326⟩,⟨(R u88 Z1136 88),Z4178,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1899 101),Z5066,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2644,(R (R Z6040 u6 6) u70 70),Z2644,Z2644⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3493,Z7803,(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1382 91),(R Z4384 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5191,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2806,(R Z6552 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z763,Z3694,Z763,Z763⟩,⟨Z1516,(R Z4578 u36 36),Z1516,Z1516⟩,⟨Z2358,(R Z5505 u120 120),Z2358,Z2358⟩,⟨(R u57 Z2951 57),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3201,(R (R Z7028 u6 6) u70 70),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u27 Z941 27),Z4052,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4964,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2499 57),(R (R Z5775 u36 36) u120 120),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z3312 u120 120),Z7559,(R u10 (R u1 Z408 1) 10)⟩,⟨(R u88 Z1182 88),(R Z4216 u36 36),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u37 Z1971 37),Z5096,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2673 u36 36),(R (R (R Z6064 u6 6) u70 70) u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z656,Z3539,Z656,Z656⟩,⟨(R u27 Z1400 27),Z4448,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2226 44),(R Z5363 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2849,Z6696,Z2849,Z2849⟩⟩,⟨⟨Z783,Z3749,Z783,Z783⟩,⟨Z1537,Z4628,Z1537,Z1537⟩,⟨Z2388,Z5591,Z2388,Z2388⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6938 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3239,(R Z7135 u98 98),(R u65 Z118 65)⟩,⟨(R Z1015 u24 24),Z4100,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1813,(R Z5014 u36 36),Z1813,Z1813⟩,⟨Z2560,Z5799,Z2560,Z2560⟩⟩,⟨⟨(R u10 Z481 10),Z3355,(R Z7696 u98 98),(R u10 Z481 10)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4272,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5136,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2700,(R (R Z6085 u6 6) u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u10 Z690 10),Z3595,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1449,Z4496,Z1449,Z1449⟩,⟨(R u37 Z2278 37),Z5403,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2871,Z6768,Z2871,Z2871⟩⟩,⟨⟨Z810,Z3792,Z810,Z810⟩,⟨Z1553,Z4670,Z1553,Z1553⟩,⟨Z2418,(R Z5634 u120 120),Z2418,Z2418⟩,⟨Z3093,(R (R Z6957 u6 6) u70 70),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3150 121),(R (R Z6991 u6 6) u70 70),(R u1 Z8 1)⟩,⟨(R u65 Z866 65),Z3839,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),Z4724,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2445,(R Z5716 u36 36),Z2445,Z2445⟩⟩,⟨⟨Z191,Z3271,(R Z7444 u98 98),Z191⟩,⟨Z1066,(R Z4152 u36 36),Z1066,Z1066⟩,⟨(R u37 Z1885 37),Z5041,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2601,(R Z5870 u120 120),Z2601,Z2601⟩⟩,⟨⟨Z570,Z3460,(R Z7764 u98 98),Z570⟩,⟨(R Z1356 u74 74),(R Z4332 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2128 44),(R Z5174 u120 120),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2777 u38 38),(R Z6362 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z745,Z3649,Z745,Z745⟩,⟨Z1504,Z4550,Z1504,Z1504⟩,⟨Z2330,(R Z5466 u36 36),Z2330,Z2330⟩,⟨(R u121 Z2939 121),(R (R Z6890 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3186,(R (R Z7010 u6 6) u70 70),(R u65 Z27 65)⟩,⟨Z923,Z3879,Z923,Z923⟩,⟨(R u88 Z1646 88),Z4939,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2475,(R Z5758 u36 36),Z2475,Z2475⟩⟩,⟨⟨Z352,Z3289,Z7482,Z352⟩,⟨Z1160,Z4188,Z1160,Z1160⟩,⟨(R u101 Z1904 101),Z5077,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2648,(R (R Z6044 u6 6) u70 70),Z2648,Z2648⟩⟩,⟨⟨Z619,Z3509,Z7810,Z619⟩,⟨(R u91 Z1387 91),Z4404,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2175 44),Z5228,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2813,(R Z6560 u98 98),Z2813,Z2813⟩⟩,⟨⟨Z768,Z3725,Z768,Z768⟩,⟨Z1520,(R Z4588 u36 36),Z1520,Z1520⟩,⟨Z2369,Z5537,Z2369,Z2369⟩,⟨(R u57 Z2955 57),(R (R Z6924 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z3205,(R (R Z7032 u6 6) u70 70),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨(R u91 Z971 91),Z4064,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4981 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2525 121),(R Z5780 u36 36),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3316 u120 120),(R Z7587 u85 85),(R u65 Z443 65)⟩,⟨Z1194,Z4226,Z1194,Z1194⟩,⟨(R u101 Z1985 101),Z5115,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2681,(R (R Z6068 u6 6) u70 70),Z2681,Z2681⟩⟩,⟨⟨Z669,Z3564,Z669,Z669⟩,⟨(R u27 Z1404 27),Z4464,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2233 44),(R Z5377 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2854 u120 120),(R (R Z6717 u6 6) u70 70),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z793,Z3754,Z793,Z793⟩,⟨Z1541,Z4644,Z1541,Z1541⟩,⟨Z2401,Z5601,Z2401,Z2401⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6943 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3247,Z7158,(R u65 Z129 65)⟩,⟨(R u88 Z1022 88),Z4110,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1850,(R Z5019 u36 36),Z1850,Z1850⟩,⟨Z2568,Z5829,Z2568,Z2568⟩⟩,⟨⟨(R u10 Z485 10),Z3384,(R Z7735 u98 98),(R u10 Z485 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4284,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5142,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u37 Z2714 37),(R (R Z6089 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z707,Z3614,Z707,Z707⟩,⟨Z1468,Z4508,Z1468,Z1468⟩,⟨(R u37 Z2287 37),Z5409,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z2881 u24 24),Z6798,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u72 Z814 72),Z3813,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u27 Z1560 27),(R Z4678 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,Z5656,Z2429,Z2429⟩,⟨(R Z3101 u108 108),(R (R (R Z6962 u6 6) u70 70) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3161,(R (R (R Z6996 u6 6) u70 70) u98 98),(R u1 Z15 1)⟩,⟨Z894,Z3858,Z894,Z894⟩,⟨(R Z1627 u24 24),Z4904,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2449,(R Z5734 u120 120),Z2449,Z2449⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3275,(R Z7449 u98 98),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1100,Z4160,Z1100,Z1100⟩,⟨(R u101 Z1891 101),(R Z5053 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2623,(R (R Z5954 u6 6) u70 70),Z2623,Z2623⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3470,Z7773,(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1364 27),Z4348,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 (R u10 Z2132 10) 44),(R Z5179 u120 120),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨Z2797,(R Z6494 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z751,Z3665,Z751,Z751⟩,⟨Z1508,(R Z4562 u36 36),Z1508,Z1508⟩,⟨Z2342,Z5488,Z2342,Z2342⟩,⟨(R u121 Z2943 121),(R (R Z6895 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3193,(R (R Z7014 u6 6) u70 70),(R u65 Z31 65)⟩,⟨Z929,Z3883,Z929,Z929⟩,⟨(R u88 Z1650 88),Z4949,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2482 u108 108),(R Z5767 u36 36),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3296,(R Z7523 u98 98),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1164,Z4202,Z1164,Z1164⟩,⟨(R (R Z1957 u70 70) u98 98),Z5083,(R (R Z1957 u70 70) u98 98),(R (R Z1957 u70 70) u98 98)⟩,⟨Z2654,(R (R (R Z6049 u6 6) u70 70) u85 85),Z2654,Z2654⟩⟩,⟨⟨Z639,Z3517,Z7834,Z639⟩,⟨(R u91 Z1392 91),Z4420,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2211,(R (R Z5273 u36 36) u120 120),Z2211,Z2211⟩,⟨Z2824,Z6570,Z2824,Z2824⟩⟩,⟨⟨Z773,Z3732,Z773,Z773⟩,⟨Z1529,Z4600,Z1529,Z1529⟩,⟨Z2374,(R Z5550 u36 36),Z2374,Z2374⟩,⟨(R u121 Z2975 121),(R (R Z6929 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3209,(R (R Z7036 u6 6) u70 70),(R u1 Z91 1)⟩,⟨Z985,Z4080,Z985,Z985⟩,⟨(R Z1786 u36 36),(R Z5002 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2547,(R (R Z5785 u36 36) u120 120),Z2547,Z2547⟩⟩,⟨⟨(R u10 Z463 10),Z3323,(R (R Z7595 u85 85) u98 98),(R u10 Z463 10)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z4240 u120 120),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u101 Z1995 101),Z5120,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2688,(R (R Z6072 u6 6) u70 70),Z2688,Z2688⟩⟩,⟨⟨Z674,Z3572,Z674,Z674⟩,⟨(R u91 Z1424 91),(R Z4474 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2242 44),Z5382,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2858,(R (R Z6722 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨(R Z801 u8 8),Z3765,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1545,Z4656,Z1545,Z1545⟩,⟨Z2407,(R Z5610 u36 36),Z2407,Z2407⟩,⟨Z3052,(R (R Z6948 u6 6) u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z149,Z3257,Z7170,Z149⟩,⟨Z1029,Z4122,Z1029,Z1029⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5025 u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2580,(R Z5847 u120 120),Z2580,Z2580⟩⟩,⟨⟨(R u27 Z531 27),Z3412,(R Z7743 u98 98),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4296,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2067 57),(R Z5150 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2732 101),(R (R Z6094 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z721 u70 70),Z3619,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1477,Z4520,Z1477,Z1477⟩,⟨Z2299,(R Z5433 u36 36),Z2299,Z2299⟩,⟨(R u57 Z2914 57),(R Z6842 u98 98),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z819,Z3823,Z819,Z819⟩,⟨(R u27 Z1570 27),Z4686,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,(R Z5667 u36 36),Z2433,Z2433⟩,⟨(R u57 Z3106 57),(R (R (R Z6967 u6 6) u70 70) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3173,(R (R (R Z7000 u6 6) u70 70) u98 98),(R u65 Z19 65)⟩,⟨Z901,Z3862,Z901,Z901⟩,⟨(R Z1631 u24 24),Z4914,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u44 Z2453 44),(R Z5747 u120 120),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R Z321 u8 8),Z3279,Z7462,(R Z321 u8 8)⟩,⟨(R Z1117 u24 24),Z4168,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u101 Z1895 101),Z5062,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2632,Z6027,Z2632,Z2632⟩⟩,⟨⟨Z608,Z3479,Z7789,Z608⟩,⟨(R u91 Z1378 91),Z4364,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5187 u120 120),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R Z2802 u120 120),(R Z6536 u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z757,Z3689,Z757,Z757⟩,⟨Z1512,(R Z4570 u36 36),Z1512,Z1512⟩,⟨(R Z2351 u38 38),Z5492,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2947 57),(R (R Z6899 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z35,Z3197,(R (R Z7024 u6 6) u70 70),Z35⟩,⟨Z933,Z3914,Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4957,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2486 u108 108),(R Z5771 u36 36),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3303,(R Z7529 u98 98),(R u88 (R u72 Z398 72) 88)⟩,⟨(R Z1170 u24 24),Z4208,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u37 Z1961 37),Z5090,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2662,(R (R Z6060 u6 6) u70 70),Z2662,Z2662⟩⟩,⟨⟨Z644,Z3525,Z7846,Z644⟩,⟨(R u27 Z1396 27),Z4436,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2220 u108 108),(R Z5317 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2831,Z6661,Z2831,Z2831⟩⟩,⟨⟨Z777,Z3743,Z777,Z777⟩,⟨Z1533,Z4616,Z1533,Z1533⟩,⟨Z2379,Z5578,Z2379,Z2379⟩,⟨(R u121 Z2979 121),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3220,Z7127,(R u1 Z101 1)⟩,⟨Z1004,Z4092,Z1004,Z1004⟩,⟨Z1800,(R Z5008 u120 120),Z1800,Z1800⟩,⟨Z2554,Z5793,Z2554,Z2554⟩⟩,⟨⟨(R u10 Z475 10),Z3341,(R Z7691 u98 98),(R u10 Z475 10)⟩,⟨(R u88 Z1238 88),Z4256,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z1999 101),Z5127,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2695 u120 120),(R (R Z6080 u6 6) u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z681,Z3589,Z681,Z681⟩,⟨(R u91 Z1429 91),Z4486,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z5394,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨Z2864,(R (R Z6727 u6 6) u70 70),Z2864,Z2864⟩⟩,⟨⟨Z806,Z3780,Z806,Z806⟩,⟨Z1549,(R Z4660 u120 120),Z1549,Z1549⟩,⟨Z2414,(R Z5616 u36 36),Z2414,Z2414⟩,⟨(R u44 Z3072 44),(R (R Z6953 u6 6) u70 70),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3262,(R Z7359 u98 98),(R Z165 u36 36)⟩,⟨(R u88 Z1034 88),Z4132,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1869 u108 108),Z5029,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2590 u98 98),Z5851,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u91 Z548 91),Z3420,(R Z7747 u98 98),(R u91 Z548 91)⟩,⟨(R u10 Z1326 10),Z4312,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R u121 Z2096 121),(R Z5154 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2753,(R (R Z6098 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨Z726,Z3635,Z726,Z726⟩,⟨(R Z1495 u85 85),Z4530,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2311 101),(R Z5444 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2925 57),Z6860,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u72 Z823 72),Z3827,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1584 91),(R Z4696 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,Z5673,Z2437,Z2437⟩,⟨(R u121 Z3132 121),(R (R (R Z6982 u6 6) u70 70) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3143 121),(R (R Z6988 u6 6) u70 70),(R u1 Z5 1)⟩,⟨(R u1 Z849 1),Z3833,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1592 91),(R Z4712 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2442 44),(R Z5710 u36 36),(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨(R u72 Z185 72),Z3268,(R Z7401 u98 98),(R u72 Z185 72)⟩,⟨Z1053,Z4146,Z1053,Z1053⟩,⟨(R u37 Z1881 37),(R Z5038 u120 120),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2595,(R Z5863 u120 120),Z2595,Z2595⟩⟩,⟨⟨(R u91 Z558 91),Z3447,(R Z7760 u98 98),(R u91 Z558 91)⟩,⟨Z1351,Z4324,Z1351,Z1351⟩,⟨Z2117,Z5165,Z2117,Z2117⟩,⟨Z2771,Z6316,Z2771,Z2771⟩⟩,⟨⟨Z737,Z3644,Z737,Z737⟩,⟨Z1501,Z4542,Z1501,Z1501⟩,⟨(R u101 Z2322 101),Z5457,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2934 121),(R (R Z6886 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3181,(R (R Z7006 u6 6) u70 70),(R u65 Z24 65)⟩,⟨Z918,Z3874,Z918,Z918⟩,⟨(R u88 Z1643 88),Z4930,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2465,Z5752,Z2465,Z2465⟩⟩,⟨⟨(R u72 Z331 72),Z3284,Z7478,(R u72 Z331 72)⟩,⟨Z1139,Z4180,Z1139,Z1139⟩,⟨(R u101 Z1901 101),Z5070,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2645,(R (R Z6041 u6 6) u70 70),Z2645,Z2645⟩⟩,⟨⟨(R Z616 u108 108),Z3495,Z7805,(R Z616 u108 108)⟩,⟨(R u91 Z1383 91),Z4396,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2170,Z5192,Z2170,Z2170⟩,⟨Z2808,(R Z6554 u98 98),Z2808,Z2808⟩⟩,⟨⟨Z764,Z3696,Z764,Z764⟩,⟨Z1517,(R Z4580 u36 36),Z1517,Z1517⟩,⟨Z2361,Z5507,Z2361,Z2361⟩,⟨(R u57 Z2952 57),(R (R Z6921 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3202,(R (R Z7029 u6 6) u70 70),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u27 Z945 27),Z4054,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4969 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2503 57),(R Z5776 u36 36),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3313,Z7561,(R u10 (R u1 Z411 1) 10)⟩,⟨(R u88 Z1183 88),Z4218,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u37 Z1972 37),(R Z5098 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2675,(R (R Z6065 u6 6) u70 70),Z2675,Z2675⟩⟩,⟨⟨Z665,Z3540,Z665,Z665⟩,⟨(R u27 Z1401 27),Z4452,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2227 44),(R Z5373 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2850,(R (R Z6713 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z784,Z3750,Z784,Z784⟩,⟨Z1538,Z4632,Z1538,Z1538⟩,⟨Z2389,(R Z5594 u120 120),Z2389,Z2389⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6940 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3240,Z7142,(R u65 Z125 65)⟩,⟨(R u88 Z1016 88),Z4104,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1814,(R Z5015 u36 36),Z1814,Z1814⟩,⟨Z2561,Z5801,Z2561,Z2561⟩⟩,⟨⟨(R u10 Z482 10),Z3357,Z7702,(R u10 Z482 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4274 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5138 u36 36),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z6086 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z695 u6 6),Z3598,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1455,(R Z4498 u120 120),Z1455,Z1455⟩,⟨(R u37 Z2281 37),(R Z5404 u120 120),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2873,Z6774,Z2873,Z2873⟩⟩,⟨⟨(R u72 Z811 72),Z3799,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1554 27),Z4672,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2420,Z5635,Z2420,Z2420⟩,⟨Z3096,(R (R Z6958 u6 6) u70 70),Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3155,(R (R (R Z6992 u6 6) u70 70) u98 98),(R u1 Z9 1)⟩,⟨(R Z878 u85 85),Z3840,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,Z4726,Z1606,Z1606⟩,⟨(R u44 Z2446 44),Z5718,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z194,Z3272,(R Z7445 u98 98),Z194⟩,⟨Z1067,Z4154,Z1067,Z1067⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5043 u120 120),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2604,(R Z5871 u120 120),Z2604,Z2604⟩⟩,⟨⟨(R u44 Z574 44),Z3463,(R Z7766 u98 98),(R u44 Z574 44)⟩,⟨(R Z1357 u74 74),Z4336,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2129 44),Z5175,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2778 u38 38),(R Z6364 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z747,Z3651,Z747,Z747⟩,⟨Z1505,Z4552,Z1505,Z1505⟩,⟨Z2335,(R Z5470 u36 36),Z2335,Z2335⟩,⟨(R u121 Z2940 121),(R (R (R Z6891 u6 6) u70 70) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3187,(R (R Z7011 u6 6) u70 70),(R u65 Z28 65)⟩,⟨Z924,Z3880,Z924,Z924⟩,⟨(R u88 Z1647 88),(R Z4942 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2476,(R Z5760 u36 36),Z2476,Z2476⟩⟩,⟨⟨(R u72 Z384 72),Z3291,(R (R Z7491 u85 85) u98 98),(R u72 Z384 72)⟩,⟨Z1161,Z4192,Z1161,Z1161⟩,⟨(R u101 Z1933 101),(R Z5078 u36 36),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2649,(R (R Z6045 u6 6) u70 70),Z2649,Z2649⟩⟩,⟨⟨Z621,Z3510,Z7811,Z621⟩,⟨(R u91 Z1388 91),(R Z4408 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2177 44),(R Z5248 u36 36),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2815,(R Z6561 u98 98),Z2815,Z2815⟩⟩,⟨⟨Z770,Z3726,Z770,Z770⟩,⟨Z1526,Z4592,Z1526,Z1526⟩,⟨Z2370,(R Z5544 u36 36),Z2370,Z2370⟩,⟨(R u57 Z2956 57),(R (R Z6926 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z88,Z3206,(R (R Z7033 u6 6) u70 70),Z88⟩,⟨(R u91 Z977 91),Z4072,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4984,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2529 121),(R Z5782 u36 36),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3317,(R (R Z7589 u85 85) u98 98),(R u65 Z447 65)⟩,⟨(R Z1200 u85 85),Z4228,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1986 101),Z5116,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2682,(R (R Z6069 u6 6) u70 70),Z2682,Z2682⟩⟩,⟨⟨Z670,Z3566,Z670,Z670⟩,⟨(R u91 Z1421 91),Z4468,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2235 44),(R (R Z5378 u36 36) u120 120),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2855 u120 120),(R (R (R Z6718 u6 6) u70 70) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z796,Z3756,Z796,Z796⟩,⟨Z1542,Z4648,Z1542,Z1542⟩,⟨Z2403,(R Z5604 u120 120),Z2403,Z2403⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6944 u6 6) u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3251,Z7160,(R u65 Z130 65)⟩,⟨(R u88 Z1026 88),Z4112,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1851,(R Z5020 u36 36),Z1851,Z1851⟩,⟨Z2571,Z5840,Z2571,Z2571⟩⟩,⟨⟨Z512,Z3385,(R Z7738 u98 98),Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4288,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u72 Z2044 72),(R Z5144 u120 120),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u37 Z2716 37),(R (R Z6090 u6 6) u70 70),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z713,Z3615,Z713,Z713⟩,⟨Z1469,Z4512,Z1469,Z1469⟩,⟨(R u37 Z2290 37),(R Z5412 u120 120),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z2883 u24 24),(R Z6829 u98 98),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z816,Z3816,Z816,Z816⟩,⟨(R u27 Z1564 27),(R Z4680 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,(R Z5659 u120 120),Z2430,Z2430⟩,⟨(R Z3102 u108 108),(R (R (R Z6963 u6 6) u70 70) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3166,(R (R (R Z6997 u6 6) u70 70) u98 98),(R u1 Z16 1)⟩,⟨Z895,Z3859,Z895,Z895⟩,⟨(R Z1628 u24 24),Z4908,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2450,Z5735,Z2450,Z2450⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3276,(R Z7450 u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1102,Z4162,Z1102,Z1102⟩,⟨(R u101 Z1892 101),Z5054,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2626,(R (R Z5955 u6 6) u70 70),Z2626,Z2626⟩⟩,⟨⟨Z582,Z3471,Z7774,Z582⟩,⟨(R u27 Z1368 27),Z4352,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2134,Z5180,Z2134,Z2134⟩,⟨Z2798,(R Z6496 u98 98),Z2798,Z2798⟩⟩,⟨⟨Z752,Z3666,Z752,Z752⟩,⟨Z1509,(R Z4564 u36 36),Z1509,Z1509⟩,⟨Z2345,Z5489,Z2345,Z2345⟩,⟨(R u121 Z2944 121),(R (R Z6896 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3194,(R (R Z7015 u6 6) u70 70),(R u65 Z32 65)⟩,⟨Z930,Z3884,Z930,Z930⟩,⟨(R u88 Z1652 88),Z4954,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2483 u108 108),(R Z5768 u36 36),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3297,(R Z7525 u98 98),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1167,Z4204,Z1167,Z1167⟩,⟨Z1958,(R Z5084 u120 120),Z1958,Z1958⟩,⟨Z2656,(R (R (R Z6050 u6 6) u70 70) u85 85),Z2656,Z2656⟩⟩,⟨⟨Z640,Z3519,Z7835,Z640⟩,⟨(R u91 Z1393 91),Z4424,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2214,(R Z5276 u36 36),Z2214,Z2214⟩,⟨Z2827,Z6572,Z2827,Z2827⟩⟩,⟨⟨Z774,Z3739,Z774,Z774⟩,⟨Z1530,Z4604,Z1530,Z1530⟩,⟨Z2376,(R Z5568 u120 120),Z2376,Z2376⟩,⟨(R u121 Z2976 121),(R (R Z6930 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3210,(R Z7058 u98 98),(R u1 Z92 1)⟩,⟨Z989,(R Z4082 u36 36),Z989,Z989⟩,⟨(R Z1787 u36 36),Z5003,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2548,(R Z5787 u36 36),Z2548,Z2548⟩⟩,⟨⟨(R u10 Z469 10),Z3325,(R Z7609 u85 85),(R u10 Z469 10)⟩,⟨(R u88 Z1232 88),Z4248,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z1996 101),Z5121,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2689,(R (R Z6077 u6 6) u70 70),Z2689,Z2689⟩⟩,⟨⟨Z675,Z3574,Z675,Z675⟩,⟨(R u91 Z1426 91),(R Z4476 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5383,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2860,(R (R Z6723 u6 6) u70 70),Z2860,Z2860⟩⟩,⟨⟨(R Z802 u8 8),Z3773,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1546,(R Z4657 u120 120),Z1546,Z1546⟩,⟨Z2408,(R Z5612 u36 36),Z2408,Z2408⟩,⟨(R u44 Z3066 44),(R (R (R Z6949 u6 6) u70 70) u98 98),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3258,(R Z7343 u98 98),(R Z162 u8 8)⟩,⟨Z1030,Z4124,Z1030,Z1030⟩,⟨(R (R Z1866 u98 98) u108 108),Z5026,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2582,(R Z5848 u120 120),Z2582,Z2582⟩⟩,⟨⟨(R u91 Z541 91),Z3413,(R Z7744 u98 98),(R u91 Z541 91)⟩,⟨Z1307,(R Z4300 u120 120),Z1307,Z1307⟩,⟨(R u57 Z2076 57),(R Z5151 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u101 Z2734 101),(R (R Z6095 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z3620,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1483,Z4524,Z1483,Z1483⟩,⟨(R u101 Z2304 101),Z5436,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2915 57),(R Z6845 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u72 Z820 72),Z3824,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1571 27),Z4688,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,(R (R Z5668 u36 36) u120 120),Z2434,Z2434⟩,⟨(R u57 Z3112 57),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3174,(R (R Z7001 u6 6) u70 70),(R u65 Z20 65)⟩,⟨Z904,Z3864,Z904,Z904⟩,⟨(R Z1632 u24 24),Z4915,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u44 Z2454 44),(R Z5748 u120 120),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R Z322 u8 8),Z3280,Z7463,(R Z322 u8 8)⟩,⟨(R (R Z1121 u6 6) u24 24),Z4172,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R u101 Z1896 101),(R Z5063 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2639,(R (R Z6030 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R Z612 u74 74),Z3488,Z7792,(R Z612 u74 74)⟩,⟨(R u91 Z1379 91),Z4368,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5188 u120 120),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2803 u120 120),(R Z6538 u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z759,Z3690,Z759,Z759⟩,⟨Z1513,(R Z4572 u36 36),Z1513,Z1513⟩,⟨(R Z2353 u38 38),Z5493,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2948 57),(R (R Z6900 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3198,(R (R Z7025 u6 6) u70 70),(R u10 (R u1 Z37 1) 10)⟩,⟨Z934,Z3951,Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4959,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2487 u108 108),(R Z5772 u36 36),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3306,Z7536,(R u88 (R u72 Z399 72) 88)⟩,⟨(R Z1173 u24 24),Z4210,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z1962 37),Z5091,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2665,(R (R (R Z6061 u6 6) u70 70) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z645,Z3531,Z7849,Z645⟩,⟨(R u27 Z1397 27),Z4440,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2221 u108 108),Z5320,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2843,Z6662,Z2843,Z2843⟩⟩,⟨⟨Z778,Z3745,Z778,Z778⟩,⟨Z1534,Z4620,Z1534,Z1534⟩,⟨Z2380,Z5580,Z2380,Z2380⟩,⟨(R u121 Z2980 121),(R (R Z6935 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3233,(R Z7132 u98 98),(R u1 Z104 1)⟩,⟨Z1005,Z4094,Z1005,Z1005⟩,⟨Z1808,Z5010,Z1808,Z1808⟩,⟨Z2557,Z5796,Z2557,Z2557⟩⟩,⟨⟨(R u10 Z478 10),Z3351,(R Z7693 u98 98),(R u10 Z478 10)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4260,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u101 Z2000 101),(R Z5128 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2696 u120 120),(R (R Z6081 u6 6) u70 70),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u10 Z683 10),Z3591,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1430 91),Z4488,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5399 u120 120),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2865,(R (R Z6728 u6 6) u70 70),Z2865,Z2865⟩⟩,⟨⟨Z807,Z3784,Z807,Z807⟩,⟨Z1550,Z4662,Z1550,Z1550⟩,⟨Z2415,Z5618,Z2415,Z2415⟩,⟨Z3074,(R (R Z6954 u6 6) u70 70),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3263,Z7383,(R (R Z167 u8 8) u36 36)⟩,⟨Z1039,Z4138,Z1039,Z1039⟩,⟨(R (R Z1870 u98 98) u108 108),Z5033,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2591 u98 98),Z5852,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u91 Z550 91),Z3441,(R Z7754 u98 98),(R u91 Z550 91)⟩,⟨(R u10 Z1327 10),Z4316,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u121 Z2100 121),(R Z5155 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2755,(R (R Z6099 u6 6) u70 70),Z2755,Z2755⟩⟩,⟨⟨Z728,Z3637,Z728,Z728⟩,⟨Z1496,Z4532,Z1496,Z1496⟩,⟨(R u101 Z2313 101),Z5447,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2929 57),Z6869,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z826,Z3828,Z826,Z826⟩,⟨(R u91 Z1585 91),Z4700,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,(R Z5689 u120 120),Z2438,Z2438⟩,⟨(R u121 Z3136 121),(R (R Z6983 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3144 121),(R (R Z6989 u6 6) u70 70),(R u1 Z6 1)⟩,⟨Z852,Z3835,Z852,Z852⟩,⟨(R u91 Z1596 91),(R Z4716 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,(R (R Z5713 u36 36) u120 120),Z2443,Z2443⟩⟩,⟨⟨(R u72 Z186 72),Z3269,Z7403,(R u72 Z186 72)⟩,⟨Z1063,Z4148,Z1063,Z1063⟩,⟨(R u37 Z1882 37),Z5039,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2597,(R Z5865 u120 120),Z2597,Z2597⟩⟩,⟨⟨Z560,Z3449,(R Z7761 u98 98),Z560⟩,⟨(R Z1354 u74 74),Z4328,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2119 44),Z5171,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2774 u38 38),Z6317,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z739,Z3645,Z739,Z739⟩,⟨Z1502,Z4544,Z1502,Z1502⟩,⟨Z2325,Z5462,Z2325,Z2325⟩,⟨(R u121 Z2935 121),(R (R Z6887 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3182,(R (R Z7007 u6 6) u70 70),(R u65 Z25 65)⟩,⟨Z920,Z3875,Z920,Z920⟩,⟨Z1644,(R Z4933 u120 120),Z1644,Z1644⟩,⟨Z2469,(R Z5754 u36 36),Z2469,Z2469⟩⟩,⟨⟨(R u72 Z334 72),Z3285,Z7480,(R u72 Z334 72)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4182,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1902 101),Z5072,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2646,(R (R Z6042 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3496,Z7807,(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1384 91),Z4398,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2171 44),Z5210,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2810,(R Z6556 u98 98),Z2810,Z2810⟩⟩,⟨⟨Z765,Z3718,Z765,Z765⟩,⟨Z1518,(R Z4584 u36 36),Z1518,Z1518⟩,⟨Z2367,(R Z5532 u36 36),Z2367,Z2367⟩,⟨(R u57 Z2953 57),(R (R (R Z6922 u6 6) u70 70) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3203,(R (R Z7030 u6 6) u70 70),(R u1 Z45 1)⟩,⟨(R u27 Z951 27),Z4056,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4972,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2511,(R Z5778 u36 36),Z2511,Z2511⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z3314 u120 120),Z7565,(R u10 (R u1 Z415 1) 10)⟩,⟨(R u88 Z1184 88),Z4220,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u37 Z1973 37),Z5100,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2676,(R (R Z6066 u6 6) u70 70),Z2676,Z2676⟩⟩,⟨⟨Z666,Z3542,Z666,Z666⟩,⟨(R u27 Z1402 27),(R Z4456 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2229 44),(R Z5375 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2852,(R (R Z6715 u6 6) u70 70),Z2852,Z2852⟩⟩,⟨⟨Z787,Z3752,Z787,Z787⟩,⟨Z1539,(R Z4636 u120 120),Z1539,Z1539⟩,⟨Z2392,Z5596,Z2392,Z2392⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6941 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3245,Z7148,(R u65 Z126 65)⟩,⟨Z1018,(R Z4106 u120 120),Z1018,Z1018⟩,⟨Z1815,(R (R Z5017 u36 36) u120 120),Z1815,Z1815⟩,⟨Z2562,(R Z5819 u120 120),Z2562,Z2562⟩⟩,⟨⟨(R u10 Z483 10),Z3359,Z7703,(R u10 Z483 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4276 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5139,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u37 Z2710 37),(R (R Z6087 u6 6) u70 70),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z700,Z3599,Z700,Z700⟩,⟨Z1456,(R Z4500 u120 120),Z1456,Z1456⟩,⟨(R u37 Z2284 37),Z5405,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2876,Z6785,Z2876,Z2876⟩⟩,⟨⟨(R u72 Z812 72),Z3810,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1558 27),Z4674,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2424,Z5636,Z2424,Z2424⟩,⟨(R Z3099 u108 108),(R (R (R Z6960 u6 6) u70 70) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3158,(R (R (R Z6993 u6 6) u70 70) u98 98),(R u1 Z10 1)⟩,⟨Z883,Z3841,Z883,Z883⟩,⟨Z1622,Z4728,Z1622,Z1622⟩,⟨(R u44 Z2447 44),Z5725,(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3273,(R Z7447 u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1068,Z4156,Z1068,Z1068⟩,⟨(R u101 Z1889 101),Z5044,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2616,Z5872,Z2616,Z2616⟩⟩,⟨⟨(R u10 Z576 10),Z3465,Z7770,(R u10 Z576 10)⟩,⟨(R Z1358 u74 74),Z4344,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5176,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2784,Z6370,Z2784,Z2784⟩⟩,⟨⟨Z749,Z3661,Z749,Z749⟩,⟨Z1506,(R Z4556 u36 36),Z1506,Z1506⟩,⟨Z2339,(R Z5472 u36 36),Z2339,Z2339⟩,⟨(R u121 Z2941 121),(R (R Z6892 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3188,(R (R Z7012 u6 6) u70 70),(R u65 Z29 65)⟩,⟨Z925,Z3881,Z925,Z925⟩,⟨Z1648,Z4945,Z1648,Z1648⟩,⟨Z2477,(R Z5761 u36 36),Z2477,Z2477⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3293,(R Z7512 u98 98),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1162,Z4194,Z1162,Z1162⟩,⟨(R u101 Z1934 101),Z5081,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2651,(R (R Z6046 u6 6) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z630,Z3512,Z7814,Z630⟩,⟨(R u91 Z1389 91),Z4412,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2196,Z5256,Z2196,Z2196⟩,⟨Z2819,(R Z6562 u98 98),Z2819,Z2819⟩⟩,⟨⟨Z771,Z3727,Z771,Z771⟩,⟨Z1527,Z4596,Z1527,Z1527⟩,⟨Z2371,(R Z5545 u36 36),Z2371,Z2371⟩,⟨(R u121 Z2973 121),(R (R Z6927 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3207,(R (R Z7034 u6 6) u70 70),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z4076,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1737 u38 38),(R Z4987 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2537,(R (R Z5783 u36 36) u120 120),Z2537,Z2537⟩⟩,⟨⟨(R u65 Z450 65),Z3319,(R (R Z7593 u85 85) u98 98),(R u65 Z450 65)⟩,⟨(R u88 Z1228 88),Z4230,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z1987 101),(R Z5117 u36 36),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2683,(R (R Z6070 u6 6) u70 70),Z2683,Z2683⟩⟩,⟨⟨Z671,Z3568,Z671,Z671⟩,⟨(R u91 Z1422 91),Z4470,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2236 44),(R Z5379 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2856 u120 120),(R (R Z6720 u6 6) u70 70),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z799 u8 8),Z3757,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1543,Z4650,Z1543,Z1543⟩,⟨Z2404,Z5606,Z2404,Z2404⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6945 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z139,Z3252,Z7164,Z139⟩,⟨(R u88 Z1027 88),Z4116,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1854,Z5021,Z1854,Z1854⟩,⟨Z2574,(R Z5843 u120 120),Z2574,Z2574⟩⟩,⟨⟨(R u27 Z518 27),Z3386,(R Z7739 u98 98),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4290,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u72 Z2055 72),Z5145,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u37 Z2720 37),(R (R Z6091 u6 6) u70 70),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3616,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1470,(R Z4514 u36 36),Z1470,Z1470⟩,⟨(R u37 Z2291 37),Z5431,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2884 u24 24),Z6833,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u72 Z817 72),Z3817,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u27 Z1565 27),Z4682,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,Z5661,Z2431,Z2431⟩,⟨(R Z3103 u108 108),(R (R (R Z6965 u6 6) u70 70) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3170,(R (R (R Z6998 u6 6) u70 70) u98 98),(R u1 Z17 1)⟩,⟨Z896,Z3860,Z896,Z896⟩,⟨Z1629,Z4910,Z1629,Z1629⟩,⟨Z2451,Z5736,Z2451,Z2451⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3277,(R Z7451 u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1104,Z4164,Z1104,Z1104⟩,⟨(R u101 Z1893 101),Z5055,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2627,(R (R Z5956 u6 6) u70 70),Z2627,Z2627⟩⟩,⟨⟨(R u44 Z583 44),Z3472,Z7784,(R u44 Z583 44)⟩,⟨(R u27 Z1371 27),(R Z4356 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u10 Z2135 10),(R Z5183 u120 120),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R Z2800 u120 120),Z6510,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z753,Z3668,Z753,Z753⟩,⟨Z1510,(R Z4566 u36 36),Z1510,Z1510⟩,⟨Z2348,(R Z5490 u120 120),Z2348,Z2348⟩,⟨(R u121 Z2945 121),(R (R Z6897 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3195,(R (R Z7022 u6 6) u70 70),(R u65 Z33 65)⟩,⟨Z931,Z3886,Z931,Z931⟩,⟨Z1655,Z4955,Z1655,Z1655⟩,⟨(R Z2484 u108 108),(R Z5769 u36 36),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3300,(R Z7526 u98 98),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1168,Z4206,Z1168,Z1168⟩,⟨(R u37 Z1959 37),Z5085,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2658,(R (R (R Z6052 u6 6) u70 70) u85 85),Z2658,Z2658⟩⟩,⟨⟨Z642,Z3521,Z7836,Z642⟩,⟨Z1394,Z4428,Z1394,Z1394⟩,⟨(R Z2217 u108 108),(R Z5294 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2829,Z6618,Z2829,Z2829⟩⟩,⟨⟨Z775,Z3741,Z775,Z775⟩,⟨Z1531,(R Z4608 u120 120),Z1531,Z1531⟩,⟨Z2377,Z5569,Z2377,Z2377⟩,⟨(R u121 Z2977 121),(R (R Z6931 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3211,(R Z7072 u98 98),(R u1 Z99 1)⟩,⟨Z992,(R Z4084 u36 36),Z992,Z992⟩,⟨(R Z1788 u36 36),Z5005,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2551,(R Z5788 u36 36),Z2551,Z2551⟩⟩,⟨⟨(R u10 Z471 10),Z3326,(R Z7629 u85 85),(R u10 Z471 10)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4250,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u101 Z1997 101),(R Z5123 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2693,(R (R Z6078 u6 6) u70 70),Z2693,Z2693⟩⟩,⟨⟨(R u10 Z677 10),Z3575,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1427 91),Z4480,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5387,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2861,(R (R Z6725 u6 6) u70 70),Z2861,Z2861⟩⟩,⟨⟨(R Z803 u8 8),Z3776,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1547,(R Z4658 u120 120),Z1547,Z1547⟩,⟨Z2409,(R (R Z5613 u36 36) u120 120),Z2409,Z2409⟩,⟨(R u44 Z3069 44),(R (R Z6950 u6 6) u70 70),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3259,(R Z7357 u98 98),(R (R Z163 u8 8) u36 36)⟩,⟨Z1031,Z4126,Z1031,Z1031⟩,⟨(R Z1867 u98 98),Z5027,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2585,(R Z5849 u120 120),Z2585,Z2585⟩⟩,⟨⟨(R u91 Z544 91),Z3415,(R Z7745 u98 98),(R u91 Z544 91)⟩,⟨(R u10 Z1321 10),Z4304,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u57 Z2083 57),(R Z5152 u36 36),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u101 Z2738 101),(R (R Z6096 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3632,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1489,Z4526,Z1489,Z1489⟩,⟨(R u101 Z2307 101),Z5441,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2916 57),Z6857,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u72 Z821 72),Z3825,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u27 Z1572 27),Z4690,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,(R Z5670 u36 36),Z2435,Z2435⟩,⟨(R u57 Z3117 57),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3178,(R (R Z7003 u6 6) u70 70),(R u65 Z21 65)⟩,⟨Z906,Z3866,Z906,Z906⟩,⟨(R u88 Z1634 88),(R Z4917 u120 120),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2455,(R Z5749 u120 120),Z2455,Z2455⟩⟩,⟨⟨(R Z323 u8 8),Z3281,Z7465,(R Z323 u8 8)⟩,⟨(R u88 Z1132 88),(R Z4174 u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1897 101),Z5064,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2641,(R (R Z6032 u6 6) u70 70),Z2641,Z2641⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3489,Z7793,(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1380 91),Z4372,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5189 u120 120),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2804,(R Z6540 u98 98),Z2804,Z2804⟩⟩,⟨⟨Z760,Z3691,Z760,Z760⟩,⟨Z1514,(R (R Z4574 u36 36) u120 120),Z1514,Z1514⟩,⟨(R Z2354 u38 38),(R Z5503 u120 120),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2949 57),(R (R Z6917 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3199,(R (R Z7026 u6 6) u70 70),(R u1 Z38 1)⟩,⟨Z935,(R Z3958 u120 120),Z935,Z935⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4960,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2490 57),(R Z5773 u36 36),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z3309,Z7540,(R u72 (R Z401 u70 70) 72)⟩,⟨(R u88 Z1180 88),Z4212,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u37 Z1969 37),(R Z5092 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2668 u36 36),(R (R (R Z6062 u6 6) u70 70) u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z647,Z3534,Z7852,Z647⟩,⟨(R u27 Z1398 27),Z4444,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2222,(R Z5342 u36 36),Z2222,Z2222⟩,⟨Z2845,Z6676,Z2845,Z2845⟩⟩,⟨⟨Z780,Z3746,Z780,Z780⟩,⟨Z1535,Z4624,Z1535,Z1535⟩,⟨Z2381,Z5587,Z2381,Z2381⟩,⟨(R u121 Z2981 121),(R (R (R Z6936 u6 6) u70 70) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3234,(R Z7133 u98 98),(R u65 Z116 65)⟩,⟨(R Z1011 u24 24),Z4096,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1811,(R Z5012 u36 36),Z1811,Z1811⟩,⟨Z2558,Z5797,Z2558,Z2558⟩⟩,⟨⟨(R u10 Z479 10),Z3352,(R Z7694 u98 98),(R u10 Z479 10)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4264,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2011,Z5131,Z2011,Z2011⟩,⟨(R Z2698 u120 120),(R (R Z6082 u6 6) u70 70),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u10 Z684 10),Z3593,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1446,Z4490,Z1446,Z1446⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5400,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2867,(R (R Z6729 u6 6) u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z808 72),Z3786,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1551,Z4664,Z1551,Z1551⟩,⟨Z2416,Z5619,Z2416,Z2416⟩,⟨Z3089,(R (R Z6955 u6 6) u70 70),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3264,Z7385,(R u72 Z174 72)⟩,⟨Z1044,Z4140,Z1044,Z1044⟩,⟨(R u37 Z1878 37),Z5034,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2592 u98 98),(R Z5853 u120 120),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u91 Z554 91),Z3443,(R Z7755 u98 98),(R u91 Z554 91)⟩,⟨Z1329,Z4318,Z1329,Z1329⟩,⟨(R u121 Z2102 121),(R Z5156 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2764,(R (R Z6100 u6 6) u70 70),Z2764,Z2764⟩⟩,⟨⟨Z729,Z3639,Z729,Z729⟩,⟨(R Z1498 u85 85),Z4536,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2316 101),(R Z5450 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2931 121),Z6873,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z830,Z3829,Z830,Z830⟩,⟨(R u91 Z1586 91),Z4704,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2439,Z5691,Z2439,Z2439⟩,⟨(R u121 Z3137 121),(R (R Z6984 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3149 121),(R (R Z6990 u6 6) u70 70),(R u1 Z7 1)⟩,⟨(R u65 Z859 65),Z3837,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),(R Z4720 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2444,(R Z5714 u36 36),Z2444,Z2444⟩⟩,⟨⟨Z187,Z3270,(R Z7415 u85 85),Z187⟩,⟨Z1065,(R Z4150 u36 36),Z1065,Z1065⟩,⟨(R u37 Z1883 37),Z5040,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2600,(R Z5869 u120 120),Z2600,Z2600⟩⟩,⟨⟨Z565,Z3456,(R Z7763 u98 98),Z565⟩,⟨Z1355,(R Z4330 u36 36),Z1355,Z1355⟩,⟨Z2122,Z5172,Z2122,Z2122⟩,⟨(R Z2776 u38 38),Z6319,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z740,Z3647,Z740,Z740⟩,⟨Z1503,Z4548,Z1503,Z1503⟩,⟨Z2329,(R Z5464 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2938 121),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3184,(R (R Z7008 u6 6) u70 70),(R u65 Z26 65)⟩,⟨Z922,Z3876,Z922,Z922⟩,⟨Z1645,Z4935,Z1645,Z1645⟩,⟨Z2471,(R (R Z5757 u36 36) u120 120),Z2471,Z2471⟩⟩,⟨⟨(R u72 Z335 72),Z3288,Z7481,(R u72 Z335 72)⟩,⟨Z1148,Z4184,Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z5076,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2647,(R (R Z6043 u6 6) u70 70),Z2647,Z2647⟩⟩,⟨⟨Z618,Z3508,Z7809,Z618⟩,⟨(R u91 Z1385 91),Z4400,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2172 44),(R Z5212 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2811,(R Z6558 u98 98),Z2811,Z2811⟩⟩,⟨⟨Z766,Z3724,Z766,Z766⟩,⟨Z1519,(R Z4586 u36 36),Z1519,Z1519⟩,⟨Z2368,Z5535,Z2368,Z2368⟩,⟨(R u57 Z2954 57),(R (R Z6923 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3204,(R (R Z7031 u6 6) u70 70),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),Z4060,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1733 u36 36) u38 38),Z4980,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2516 121),(R (R Z5779 u36 36) u120 120),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z3315 u120 120),(R Z7585 u85 85),(R u1 Z417 1)⟩,⟨Z1193,Z4224,Z1193,Z1193⟩,⟨(R u37 Z1974 37),(R Z5105 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2677,(R (R Z6067 u6 6) u70 70),Z2677,Z2677⟩⟩,⟨⟨Z668,Z3563,Z668,Z668⟩,⟨(R u27 Z1403 27),Z4460,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2230 44),(R Z5376 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2853 u120 120),(R (R Z6716 u6 6) u70 70),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z789,Z3753,Z789,Z789⟩,⟨Z1540,Z4640,Z1540,Z1540⟩,⟨Z2394,Z5599,Z2394,Z2394⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6942 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3246,Z7149,(R u65 Z127 65)⟩,⟨Z1019,(R Z4108 u120 120),Z1019,Z1019⟩,⟨Z1817,(R Z5018 u36 36),Z1817,Z1817⟩,⟨Z2563,Z5820,Z2563,Z2563⟩⟩,⟨⟨(R u10 Z484 10),Z3382,(R Z7733 u98 98),(R u10 Z484 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4280,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2036 u8 8) u36 36),Z5141,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u37 Z2712 37),(R (R Z6088 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z701,Z3613,Z701,Z701⟩,⟨Z1461,Z4504,Z1461,Z1461⟩,⟨(R u37 Z2285 37),(R Z5408 u120 120),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2880,Z6790,Z2880,Z2880⟩⟩,⟨⟨Z813,Z3811,Z813,Z813⟩,⟨(R u27 Z1559 27),Z4676,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,(R Z5647 u120 120),Z2427,Z2427⟩,⟨Z3100,(R (R (R (R Z6961 u6 6) u70 70) u85 85) u98 98),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3160,(R (R (R Z6995 u6 6) u70 70) u98 98),(R u1 Z11 1)⟩,⟨Z887,Z3854,Z887,Z887⟩,⟨Z1625,Z4732,Z1625,Z1625⟩,⟨(R u44 Z2448 44),Z5732,(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3274,(R Z7448 u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,Z4158,Z1095,Z1095⟩,⟨(R u101 Z1890 101),(R Z5052 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2621,(R (R Z5953 u6 6) u70 70),Z2621,Z2621⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3469,Z7771,(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1363 27),Z4346,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2131 44),Z5177,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2796,(R (R Z6410 u85 85) u98 98),Z2796,Z2796⟩⟩,⟨⟨Z750,Z3663,Z750,Z750⟩,⟨Z1507,(R Z4560 u36 36),Z1507,Z1507⟩,⟨Z2341,Z5473,Z2341,Z2341⟩,⟨(R u121 Z2942 121),(R (R Z6893 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3192,(R (R Z7013 u6 6) u70 70),(R u65 Z30 65)⟩,⟨Z927,Z3882,Z927,Z927⟩,⟨(R u88 Z1649 88),Z4946,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2481,(R Z5765 u36 36),Z2481,Z2481⟩⟩,⟨⟨(R u72 Z386 72),Z3294,(R Z7522 u98 98),(R u72 Z386 72)⟩,⟨Z1163,Z4196,Z1163,Z1163⟩,⟨(R u101 Z1939 101),Z5082,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2652,(R (R Z6047 u6 6) u70 70),Z2652,Z2652⟩⟩,⟨⟨Z634,Z3515,Z7833,Z634⟩,⟨(R u91 Z1390 91),Z4416,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,Z5261,Z2207,Z2207⟩,⟨Z2821,(R Z6564 u98 98),Z2821,Z2821⟩⟩,⟨⟨Z772,Z3729,Z772,Z772⟩,⟨Z1528,Z4598,Z1528,Z1528⟩,⟨Z2373,(R Z5548 u36 36),Z2373,Z2373⟩,⟨(R u121 Z2974 121),(R (R Z6928 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3208,(R (R Z7035 u6 6) u70 70),(R u1 Z90 1)⟩,⟨(R u91 Z982 91),Z4078,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,(R Z4992 u36 36),Z1765,Z1765⟩,⟨Z2541,(R (R Z5784 u36 36) u120 120),Z2541,Z2541⟩⟩,⟨⟨(R Z455 u74 74),Z3321,(R (R Z7594 u85 85) u98 98),(R Z455 u74 74)⟩,⟨(R u88 Z1229 88),Z4232,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z1988 101),Z5118,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2687,(R (R Z6071 u6 6) u70 70),Z2687,Z2687⟩⟩,⟨⟨(R u10 Z672 10),Z3570,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1423 91),Z4472,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2239 44),(R Z5381 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2857 u120 120),(R (R (R Z6721 u6 6) u70 70) u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z800,Z3763,Z800,Z800⟩,⟨Z1544,Z4652,Z1544,Z1544⟩,⟨Z2406,(R Z5608 u36 36),Z2406,Z2406⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨Z141,Z3253,Z7169,Z141⟩,⟨(R u88 Z1028 88),Z4120,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1863,Z5022,Z1863,Z1863⟩,⟨Z2578,Z5845,Z2578,Z2578⟩⟩,⟨⟨(R u27 Z522 27),Z3390,(R Z7742 u98 98),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4292,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2058 u120 120),Z5146,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u101 Z2729 101),(R (R Z6093 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3617,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1476,(R Z4516 u36 36),Z1476,Z1476⟩,⟨(R u37 Z2296 37),Z5432,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z2885 u24 24),(R Z6840 u98 98),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u72 Z818 72),Z3820,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u27 Z1566 27),Z4684,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,(R Z5665 u36 36),Z2432,Z2432⟩,⟨Z3105,(R (R (R Z6966 u6 6) u70 70) u85 85),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3172,(R (R (R Z6999 u6 6) u70 70) u98 98),(R u1 Z18 1)⟩,⟨Z898,Z3861,Z898,Z898⟩,⟨(R Z1630 u24 24),Z4912,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u44 Z2452 44),Z5737,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z300,Z3278,Z7458,Z300⟩,⟨Z1113,Z4166,Z1113,Z1113⟩,⟨(R u101 Z1894 101),Z5061,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2630,Z5999,Z2630,Z2630⟩⟩,⟨⟨(R u44 Z585 44),Z3475,Z7788,(R u44 Z585 44)⟩,⟨(R u27 Z1377 27),Z4360,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5184,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2801 u120 120),(R Z6534 u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z754,Z3670,Z754,Z754⟩,⟨Z1511,(R Z4568 u36 36),Z1511,Z1511⟩,⟨(R Z2350 u38 38),Z5491,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2946,(R (R Z6898 u6 6) u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3196,(R (R Z7023 u6 6) u70 70),(R u65 Z34 65)⟩,⟨Z932,Z3891,Z932,Z932⟩,⟨Z1659,(R Z4956 u36 36),Z1659,Z1659⟩,⟨Z2485,(R (R Z5770 u36 36) u120 120),Z2485,Z2485⟩⟩,⟨⟨(R u72 Z397 72),Z3302,(R Z7528 u98 98),(R u72 Z397 72)⟩,⟨(R Z1169 u24 24),Z4207,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u37 Z1960 37),Z5089,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2660,(R (R Z6058 u6 6) u70 70),Z2660,Z2660⟩⟩,⟨⟨Z643,Z3524,Z7845,Z643⟩,⟨(R u27 Z1395 27),(R Z4432 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2219 u108 108),Z5297,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2830,Z6624,Z2830,Z2830⟩⟩,⟨⟨Z776,Z3742,Z776,Z776⟩,⟨Z1532,Z4612,Z1532,Z1532⟩,⟨Z2378,Z5570,Z2378,Z2378⟩,⟨(R u121 Z2978 121),(R (R Z6932 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3219,Z7124,(R u1 Z100 1)⟩,⟨Z1003,Z4088,Z1003,Z1003⟩,⟨Z1799,Z5006,Z1799,Z1799⟩,⟨Z2553,Z5789,Z2553,Z2553⟩⟩,⟨⟨(R u10 Z472 10),Z3339,(R Z7688 u98 98),(R u10 Z472 10)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4252,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u101 Z1998 101),Z5125,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2694 u120 120),(R (R Z6079 u6 6) u70 70),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u10 Z678 10),Z3579,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1428 91),Z4484,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2246 44),Z5390,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2862,(R (R Z6726 u6 6) u70 70),Z2862,Z2862⟩⟩,⟨⟨(R u72 Z805 72),Z3778,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1548,(R Z4659 u120 120),Z1548,Z1548⟩,⟨Z2411,(R Z5615 u36 36),Z2411,Z2411⟩,⟨(R u44 Z3071 44),(R (R Z6951 u6 6) u70 70),(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3260,(R Z7358 u98 98),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 Z1033 88),Z4128,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5028,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2588 u98 98),Z5850,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u91 Z546 91),Z3417,(R Z7746 u98 98),(R u91 Z546 91)⟩,⟨(R u10 Z1324 10),Z4308,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u121 Z2093 121),(R (R Z5153 u36 36) u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2740 101),(R (R Z6097 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z724,Z3633,Z724,Z724⟩,⟨(R Z1494 u85 85),Z4528,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2310 101),Z5443,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2923 57),Z6859,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z822,Z3826,Z822,Z822⟩,⟨(R u91 Z1580 91),Z4692,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2436 44),(R Z5671 u36 36),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u57 Z3118 57),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3179,(R (R Z7004 u6 6) u70 70),(R u65 Z22 65)⟩,⟨Z908,Z3868,Z908,Z908⟩,⟨(R u88 Z1640 88),Z4922,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2463,Z5750,Z2463,Z2463⟩⟩,⟨⟨(R Z324 u8 8),Z3282,Z7467,(R Z324 u8 8)⟩,⟨(R u88 Z1134 88),(R Z4176 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1898 101),Z5065,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2642,(R (R Z6038 u6 6) u70 70),Z2642,Z2642⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3491,Z7794,(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z4376,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5190,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2805 u120 120),(R Z6550 u98 98),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z761,Z3692,Z761,Z761⟩,⟨Z1515,(R (R Z4576 u36 36) u120 120),Z1515,Z1515⟩,⟨(R Z2355 u38 38),(R Z5504 u120 120),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2950 57),(R (R Z6918 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3200,(R (R Z7027 u6 6) u70 70),(R u1 Z39 1)⟩,⟨Z936,Z4050,Z936,Z936⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4963,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2493 57),(R Z5774 u36 36),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z406,(R Z3311 u120 120),Z7552,Z406⟩,⟨(R u88 Z1181 88),(R Z4214 u36 36),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u37 Z1970 37),Z5095,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2670 u36 36),(R (R (R Z6063 u6 6) u70 70) u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z650,Z3536,Z650,Z650⟩,⟨(R u27 Z1399 27),Z4446,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2224 44),Z5345,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2847,Z6677,Z2847,Z2847⟩⟩,⟨⟨Z781,Z3747,Z781,Z781⟩,⟨Z1536,Z4626,Z1536,Z1536⟩,⟨Z2382,(R Z5588 u36 36),Z2382,Z2382⟩,⟨(R u121 Z2982 121),(R (R Z6937 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3236,(R Z7134 u98 98),(R u65 Z117 65)⟩,⟨(R Z1014 u24 24),Z4098,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1812,(R Z5013 u36 36),Z1812,Z1812⟩,⟨Z2559,(R Z5798 u120 120),Z2559,Z2559⟩⟩,⟨⟨(R u10 Z480 10),Z3353,(R Z7695 u98 98),(R u10 Z480 10)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4268,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5134 u120 120),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2699 u120 120),(R (R Z6083 u6 6) u70 70),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z687,Z3594,Z687,Z687⟩,⟨Z1447,Z4492,Z1447,Z1447⟩,⟨Z2276,Z5401,Z2276,Z2276⟩,⟨Z2870,(R (R Z6730 u6 6) u70 70),Z2870,Z2870⟩⟩,⟨⟨Z809,Z3787,Z809,Z809⟩,⟨Z1552,Z4668,Z1552,Z1552⟩,⟨Z2417,Z5633,Z2417,Z2417⟩,⟨Z3091,(R (R Z6956 u6 6) u70 70),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3265,Z7388,(R u72 Z180 72)⟩,⟨Z1046,Z4142,Z1046,Z1046⟩,⟨(R u37 Z1879 37),Z5036,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2593 u98 98),Z5854,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u91 Z555 91),Z3445,(R Z7756 u98 98),(R u91 Z555 91)⟩,⟨Z1344,Z4320,Z1344,Z1344⟩,⟨(R u121 Z2106 121),Z5158,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2766,Z6112,Z2766,Z2766⟩⟩,⟨⟨Z732,Z3641,Z732,Z732⟩,⟨(R Z1499 u85 85),(R Z4538 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2317 101),Z5452,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2932 121),Z6877,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z836 1),Z3830,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1590 91),Z4708,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2440 44),(R Z5703 u120 120),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3138 121),(R (R Z6986 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44031 ok44031)
